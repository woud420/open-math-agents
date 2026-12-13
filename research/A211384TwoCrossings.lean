import A211384Crossing
import A211384SquareRatios
import A211384GapDescent

/-!
# Two prime crossings after a potential square equality

If a(p²) = a(p)², the total value width of [p(p−1),p²] is a(p).
Each prime p+s with s² ≤ p supplies a crossing in the disjoint
subinterval [p²−s²,p²−(s−1)²]. If a(p+1) is at least 3a(p)/2,
one such subinterval already uses more than half the total width.

Combining this with divisibility at the earlier primes excludes square
equality when their predecessor terms in the top half have gcd 3,
a(p) is prime and there are two primes in the indicated interval.
-/

namespace A211384TwoCrossings
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1200000

private theorem endpoints {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) :
    a (p*(p-1)) = a (p-1)*a p ∧ a (p^2-1) = a (p-1)*(a p+1) ∧
    a (p^2) = a (p*(p-1))+a p := by
  obtain ⟨h₁,h₂,_⟩ := A211384SquareInterval.equality hp hp3
    (A211384GapDescent.equality hp hp3 he) he
  exact ⟨h₁,h₂,by rw [he,h₁,OMA.A211384.prime_increment p hp3 hp]; ring⟩

private theorem factor (p s : ℕ) (hs : s ≤ p) :
    p^2-s^2 = (p+s)*(p-s) := by
  apply (Nat.sub_eq_iff_eq_add (Nat.pow_le_pow_left hs 2)).mpr
  rw [Nat.mul_sub,add_mul,add_mul,sq,sq,mul_comm s p]
  have h₁ := Nat.mul_le_mul_left p hs
  have h₂ := Nat.mul_le_mul_right s hs
  omega

theorem more_than_half {p s : ℕ} (hs : 2 ≤ s) (hs' : s^2 ≤ p)
    (ht : (p+s).Prime)
    (he : a (p^2) = (a p)^2) (hsize : 3*a p ≤ 2*a (p+1)) :
    a p < 2*(a (p^2-(s-1)^2)-a (p^2-s^2)) := by
  let d := p^2-s^2
  let e := p^2-(s-1)^2
  let w := a e-a d
  have hsp : s ≤ p := by nlinarith
  have hp2 : p ≤ p^2 := by nlinarith
  have hs2 := Nat.pow_lt_pow_left (by omega : s-1 < s) (by decide : 2 ≠ 0)
  have hde : d < e := by unfold d e; omega
  have hd : p+s ∣ d := by unfold d; rw [factor p s hsp]; exact dvd_mul_right ..
  have he' : p+s-1 ∣ e := by
    unfold e
    rw [factor p (s-1) (by omega),show p+s-1=p+(s-1) by omega]
    exact dvd_mul_right ..
  have h₁ := increasing hde
  have h₂ := A211384Crossing.lower ht (by omega) hd he' hde
    (show a e ≤ a d+w by unfold w; omega)
  have h₃ := increasing.monotone (show p+1 ≤ p+s-1 by omega)
  have h₄ := OMA.A211384.prime_increment _ (by omega) ht
  have h₅ := increasing (show e < p^2 by
    have : 0 < (s-1)^2 := pow_pos (by omega) _
    unfold e
    omega)
  change a p < 2*w
  by_contra! h
  have h₆ : (a p)^2 ≤ a (p+s-1)*(a (p+s)-w) := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem successor_small {p s r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hs : 2 ≤ s) (hr : s < r) (hr' : r^2 ≤ p)
    (ht : (p+s).Prime) (hu : (p+r).Prime)
    (he : a (p^2) = (a p)^2) :
    2*a (p+1) < 3*a p := by
  by_contra! h
  have hs' := (Nat.pow_le_pow_left hr.le 2).trans hr'
  have h₁ := more_than_half hs hs' ht he h
  have h₂ := more_than_half (by omega) hr' hu he h
  have h₃ := increasing.monotone (show p^2-(r-1)^2 ≤ p^2-s^2 from
    Nat.sub_le_sub_left (Nat.pow_le_pow_left (by omega : s ≤ r-1) 2) _)
  have h₄ := increasing.monotone (show p*(p-1) ≤ p^2-r^2 by
    rw [Nat.mul_sub,mul_one,← sq]
    omega)
  have h₅ := increasing.monotone (Nat.sub_le (p^2) ((s-1)^2))
  have h₆ := (endpoints hp hp3 he).2.2
  omega

def Top (p i : ℕ) : Prop :=
  i.Prime ∧ 3 ≤ i ∧ i < p ∧ a (p-1) < 2*a (i-1)

private theorem cancel {q x w : ℕ} (hq : 0 < q) (h : q ∣ w*x) :
    q / q.gcd x ∣ w := by
  have hg := Nat.gcd_pos_of_pos_left x hq
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact h

theorem common {p s r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hx : (a p).Prime)
    (hs : 2 ≤ s) (hr : s < r) (hr' : r^2 ≤ p)
    (ht : (p+s).Prime) (hu : (p+r).Prime)
    (he : a (p^2) = (a p)^2) :
    ∃ d : ℕ, 3 < d ∧ d ∣ a (p-1) ∧ ∀ i, Top p i → d ∣ a (i-1) := by
  let q := a (p+1)
  let x := a p+1
  let g := q.gcd x
  let d := q/g
  obtain ⟨hc,hb,_⟩ := endpoints hp hp3 he
  have hq : 0 < q := positive _ (by omega)
  have hq' : q ∣ a (p-1)*x := by
    unfold q x
    rw [← hb]
    apply term_dvd
    rw [show p^2-1 = (p+1)*(p-1) by simpa using factor p 1 (by omega)]
    exact dvd_mul_right ..
  have hh := successor_small hp hp3 hs hr hr' ht hu he
  have hq1 : x < q := by
    have ho : 2 ∣ p+1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega); omega
    have hne := OMA.A211384.even_after_prime (p+1) (by omega) ho (by simpa using hp)
    rw [Nat.add_sub_cancel] at hne
    have hh' := increasing (show p < p+1 by omega)
    unfold q x
    omega
  have hg : g*d = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hg' : g ∣ x := Nat.gcd_dvd_right ..
  have hd : 3 < d := by
    by_contra! h
    obtain ⟨k,hk⟩ := hg'
    have h₂ : k < d := Nat.lt_of_mul_lt_mul_left (show g*k < g*d by omega)
    have h₃ : 2*q < 3*x := by unfold q x; omega
    have h₄ := Nat.lt_of_mul_lt_mul_left (show g*(2*d) < g*(3*k) by
      rw [mul_left_comm g 2,mul_left_comm g 3,hg,← hk]
      exact h₃)
    omega
  refine ⟨d,hd,cancel hq hq',?_⟩
  rintro i ⟨hi,hi3,hlt,hhalf⟩
  exact cancel hq (A211384SquareRatios.failure hp hx hc hi hi3 hlt hhalf).2.2

theorem strict {p s r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hx : (a p).Prime)
    (hs : 2 ≤ s) (hr : s < r) (hr' : r^2 ≤ p)
    (ht : (p+s).Prime) (hu : (p+r).Prime)
    (hg : ∀ d, d ∣ a (p-1) → (∀ i, Top p i → d ∣ a (i-1)) → d ≤ 3) :
    (a p)^2 < a (p^2) := by
  have hbase := (A211384Strict.product hp.one_lt hp hp3 (dvd_refl _)).1
  rw [← sq,← sq] at hbase
  refine lt_of_le_of_ne hbase ?_
  intro he
  obtain ⟨d,hd,hd',htop⟩ := common hp hp3 hx hs hr hr' ht hu he.symm
  exact hd.not_ge (hg _ hd' htop)

end A211384TwoCrossings
