import A211384SuperTripleDualSharp

/-!
# Two intervals of primes at a common factor of four

The consecutive product equality extends to all primes t≥q with
t(t−1)≤2pq. Every prime t>2p, on the other hand, has t(t−1)>4pq.
-/

namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open PairWindow
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
variable {p q n t : ℕ}

theorem empty_above (hp : p.Prime) (hq : q.Prime) (hl : 5≤p) (ho : p<q)
    (hu : q≤2*p) (hv : Q 2 (p*q)≤3)
    (hprev : ∀ t, 8≤t → t<p*q → 4≤Q 2 t) (hg : (a p).gcd (a q)=4)
    (ht : t.Prime) (hl' : 2*p<t) :
    4*(p*q) < t*(t-1) ∧ 5*p+3*q < 4*t := by
  have hl₀ := (run hp hq hl ho hu hv hprev hg).1
  have hn := Nat.mul_lt_mul_of_pos_left (show 1<q by omega) hp.pos
  rw [mul_one] at hn
  have hv' : 6≤Q 2 p := by
    have := hprev p (by omega) hn
    have := three_at hp (by omega)
    omega
  have hw : Q 2 (p*q)<Q 2 (p*q-1) := by
    have := hprev (p*q-1) (by omega) (by omega)
    omega
  have h₀ : 4*(p*q)<t*(t-1) := by
    by_contra! hh
    have ht' := ht.eq_two_or_odd
    let s := (t-1)/2
    have hs : t-1=2*s := by unfold s;omega
    have hi : t*s≤2*(p*q) := by rw [hs,mul_left_comm] at hh;omega
    have h₁ := Nat.mul_le_mul_right (a p) hv'
    rw [mul_Q] at h₁
    have h₂ := Nat.mul_le_mul (h₁.trans (increasing hl').le)
      (increasing.monotone (show p≤s by omega))
    have h₃ := h₂.trans (consecutive (by omega) ht ⟨2,hs.trans (mul_comm 2 s)⟩ hi)
    rw [mul_assoc,←sq] at h₃
    have := (small_range hp hq hl ho hu hv hw hg).1
    have := pow_pos (apos hp.pos) 2
    omega
  refine ⟨h₀,?_⟩
  by_contra! hh
  have h₁ : (5*p+3*q)^2 ≤64*(p*q) := by
    nlinarith only [Nat.mul_le_mul_left (25*p) ho.le,
      Nat.mul_le_mul_left (9*(q-p)) hu, Nat.mul_sub q q p, Nat.sub_add_cancel ho.le,
      Nat.zero_le (q-p)]
  have h₂ := Nat.pow_le_pow_left hh 2
  nlinarith only [h₂,h₁,h₀,Nat.mul_le_mul_left t (Nat.sub_le t 1)]

theorem zone (hp : p.Prime) (hq : q.Prime) (hl : 5≤p) (ho : p<q)
    (hu : q≤2*p) (hv : Q 2 (p*q)≤3)
    (hprev : ∀ t, 8≤t → t<p*q → 4≤Q 2 t) (hg : (a p).gcd (a q)=4)
    (ht : t.Prime) (hl' : q≤t) (hu' : t*(t-1)≤2*(p*q)) :
    a (t*(t-1))=a t*a (t-1) ∧ Q 2 t∣a (t-1) := by
  obtain ⟨h₁,_,_,h₂,_⟩ := sharp hp hq hl ho hu hv hprev hg
  have h₃ := increasing.monotone hl
  rw [show a 5 = 7 by decide] at h₃
  have h₄ := increasing.monotone hl'
  have h₅ := OMA.A211384.prime_increment t (by omega) ht
  apply least_product ht (by omega)
  have h₆ := Nat.mul_lt_mul_of_pos_right (show 9*a p<8*a (t-1) by omega) (apos hq.pos)
  rw [mul_assoc,mul_assoc,mul_comm (a (t-1))] at h₆
  have := increasing.monotone hu'
  have := Nat.mul_le_mul_right (a (t-1)) h₄
  omega

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.empty_above
#print axioms SuperGrowth.Triple.Dual.zone
