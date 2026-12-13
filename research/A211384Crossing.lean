import A211384SquareInterval

/-!
# Crossing multiples in the last interval at a prime square

If a multiple of t occurs before one of t−1, where t is prime,
the quotient for the latter term must be strictly larger. This
forces either a substantial increase in the sequence or a large
term. In the last interval [p(p−1), p²] a short increase therefore
puts a quadratic lower bound on a(p²) in terms of a(t), for t > p.
No primality or prime-power assumption is made on any sequence value.
-/

namespace A211384Crossing
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1000000

/-- A bound for any interval containing two multiples in the opposite
order to the prime and its predecessor. -/
theorem lower {d e t W : ℕ} (ht : t.Prime) (ht3 : 3 ≤ t)
    (hd : t ∣ d) (he : t-1 ∣ e) (hlt : d < e)
    (hw : a e ≤ a d+W) :
    a (t-1)*(a t-W) ≤ a e := by
  obtain ⟨k,hk⟩ := term_dvd hd
  obtain ⟨l,hl⟩ := term_dvd he
  have h := increasing hlt
  have ht' := OMA.A211384.prime_increment t ht3 ht
  have h₁ := Nat.lt_of_mul_lt_mul_left (show a (t-1)*k < a (t-1)*l by
    rw [← hl]
    exact (Nat.mul_le_mul_right _ (by omega : a (t-1) ≤ a t)).trans_lt (hk ▸ h))
  have h₂ := Nat.mul_le_mul_left (a (t-1)) h₁
  rw [Nat.mul_succ,← hl] at h₂
  rw [hk,ht',add_mul,one_mul] at hw
  rw [hl]
  exact Nat.mul_le_mul_left _ (by omega)

theorem interval {p d e t : ℕ} (ht : t.Prime) (ht3 : 3 ≤ t)
    (hd : t ∣ d) (he : t-1 ∣ e)
    (h₀ : p*(p-1) ≤ d) (h₁ : d < e) (h₂ : e < p^2)
    (hshort : a (p^2) ≤ a (p*(p-1))+a p) :
    a (t-1)*(a t-a p+1) < a (p^2) := by
  have hleft := increasing.monotone h₀
  have hright := increasing h₂
  have hgap := increasing h₁
  have hh := lower ht ht3 hd he h₁ (W:=a p-1) (by omega)
  have htp : a p ≤ a t ∨ a t < a p := le_or_gt _ _
  rcases htp with htp|htp
  · rw [show a t-(a p-1)=a t-a p+1 by omega] at hh
    exact hh.trans_lt hright
  rw [show a t-a p = 0 by omega,zero_add,mul_one]
  exact (increasing (show t-1<t by omega)).trans (htp.trans (increasing (show p<p^2 by
    have h : 1 < p := by
      by_contra! h
      have : a p ≤ a t := increasing.monotone (by omega)
      omega
    nlinarith)))

/-- A crossing at t excludes equality a(p²) = a(p)² as soon as
a(t−1) is at least twice a(p). -/
theorem strict {p d e t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ht : t.Prime) (ht3 : 3 ≤ t)
    (hd : t ∣ d) (he : t-1 ∣ e)
    (h₀ : p*(p-1) ≤ d) (h₁ : d < e) (h₂ : e < p^2)
    (hsize : 2*a p ≤ a (t-1)) :
    (a p)^2 < a (p^2) := by
  have hbase := A211384Strict.product hp.one_lt hp hp3 (dvd_refl _)
  rw [← sq,← sq,show p^2-p=p*(p-1) by rw [sq,Nat.mul_sub,mul_one]] at hbase
  refine lt_of_le_of_ne hbase.1 ?_
  intro h
  have hh := hbase.2 h
  have hs : a (p^2) ≤ a (p*(p-1))+a p := by
    rw [hh,← h,sq]
    have hx := positive p hp.pos
    rw [← Nat.mul_succ,show (a p-1).succ=a p by omega]
  have hb := interval ht ht3 hd he h₀ h₁ h₂ hs
  have ht' := OMA.A211384.prime_increment t ht3 ht
  have hle : (a p)^2 ≤ a (t-1)*(a t-a p+1) := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem alternative {p d e t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1)
    (ht : t.Prime) (ht3 : 3 ≤ t)
    (hd : t ∣ d) (he : t-1 ∣ e)
    (h₀ : p*(p-1) ≤ d) (h₁ : d < e) (h₂ : e < p^2) :
    a (t-1)*(a t-a p+1) < a (p^2) ∨
    a (p*(p-1))+(a p)^2 ≤ a (p^2) := by
  rcases A211384SquareInterval.dichotomy hp hp3 hu with ⟨h,_⟩|h
  · exact Or.inl (interval ht ht3 hd he h₀ h₁ h₂ h.le)
  exact Or.inr h

/-- Index-only test for a crossing, avoiding evaluations of terms
above t. The remainder is precisely p² minus the chosen multiple. -/
theorem test {p t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ht : t.Prime) (hlt : p < t)
    (hr : p^2 % t ≤ p) (hu : t-1 < p^2/t + p^2 % t)
    (hsize : 2*a p ≤ a (t-1)) :
    (a p)^2 < a (p^2) := by
  let i := p^2/t
  let r := p^2%t
  have he : t*i+r = p^2 := Nat.div_add_mod _ _
  have hi : i < p := by
    apply (Nat.div_lt_iff_lt_mul ht.pos).mpr
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_left hlt hp.pos
  have h₁ : p*(p-1) ≤ t*i := by
    rw [Nat.mul_sub,mul_one,← sq]
    unfold r at he
    omega
  have he' : (t-1)*(i+1)+i = t*i+(t-1) := by
    rw [Nat.mul_add,mul_one,Nat.sub_mul,one_mul]
    have : i ≤ t*i := Nat.le_mul_of_pos_left _ ht.pos
    omega
  have h₂ : t*i < (t-1)*(i+1) := by omega
  have h₃ : (t-1)*(i+1) < p^2 := by
    change t-1 < i+r at hu
    omega
  exact strict hp hp3 ht (by omega) (dvd_mul_right ..) (dvd_mul_right ..) h₁ h₂ h₃ hsize

theorem near {p s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hs : 2 ≤ s) (hs' : s^2 ≤ p) (ht : (p+s).Prime)
    (hsize : 2*a p ≤ a (p+s-1)) :
    (a p)^2 < a (p^2) := by
  have hsp : s < p := by nlinarith
  have he : (p+s)*(p-s)+s^2=p^2 := by
    rw [Nat.mul_sub,add_mul,add_mul,sq,sq,mul_comm s p]
    have := Nat.mul_le_mul_left p hsp.le
    have := Nat.mul_le_mul_right s hsp.le
    omega
  have h₁ : p*(p-1) ≤ (p+s)*(p-s) := by
    rw [Nat.mul_sub,mul_one,← sq]
    omega
  have h₂ : (p+s-1)*(p-s+1) + (p-s) = (p+s)*(p-s)+(p+s-1) := by
    rw [Nat.mul_add,mul_one,Nat.sub_mul,one_mul]
    have : p-s ≤ (p+s)*(p-s) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h₃ : 2*s ≤ s^2 := by nlinarith
  exact strict hp hp3 ht (by omega) (dvd_mul_right ..) (dvd_mul_right ..) h₁
    (show (p+s)*(p-s) < (p+s-1)*(p-s+1) by omega) (by omega) hsize

end A211384Crossing
