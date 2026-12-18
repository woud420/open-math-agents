import A211384Track21InteriorFraction
import A211384Track21InteriorClass

/-!
# No small aligned gap for even lower cofactors

The only surviving candidate is l = 2^j with j even. Then l equals
one modulo three and the width is a multiple of six. The midpoint
of the interval [p−1,q−1] is an odd multiple of 3(q−p)/2. Thus
absence of an earlier decrease and monotonicity in the interval
contradict the verified growth of the quotient at this scale.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


theorem even_midpoint_cap (h : Aligned n p q l V) (he : ¬Decrease n)
    (hl : 2∣l) (hr : l%3=1) (hd : q-p=6*d) :
    mult 2 (9*d) ≤ mult 2 (6*d) := by
  have hp := h.odd
  have hq := h.order
  have hn := h.limits.2.2
  have ht := h.grid_gap.1
  let j := (2*l+1)/3
  have hj : 3*j=2*l+1 := by unfold j;omega
  have ho : ¬2∣j := by omega
  have hm : j*(9*d)=l*(q-p)+3*d := by
    rw [hd,show j*(9*d)=3*j*(3*d) by ring,hj]
    ring
  have hm₁ : p-1≤j*(9*d) := by rw [hm,←h.cofactor.1];omega
  have hm₂ : j*(9*d)≤q-1 := by rw [hm,←h.cofactor.1];omega
  have h₀ := mono_product he (by decide : 0<2) (by omega : 1<9*d) (by omega : 0< j)
    (.inr ho) (by rw [mul_assoc];omega)
  have h₁ := h₀.trans (h.monotone h.limits.2.1 hm₁ hm₂ (by omega))
  rwa [(h.doubling he).2.1 hl,hd] at h₁

theorem even_far (h : Aligned n p q l V) (he : ¬Decrease n)
    (hl : 2∣l) : 2500000<q-p := by
  by_contra! hs
  obtain ⟨j,hj,h₀⟩ := even_small_gap h he hl hs
  have hj' : 2∣j := by
    by_cases hh : j=2
    · omega
    exact dvd_trans (by decide : 2∣4) (aligned_exponent h h₀ (by omega))
  have hr : l%3=1 := by
    obtain ⟨c,rfl⟩ := hj'
    rw [h₀,pow_mul,Nat.pow_mod]
    norm_num
  obtain ⟨d,hd⟩ := (aligned_gap_six h h₀ hj).1
  have ht := (long_gap h he).1
  exact (strict_two_fraction (by omega : 17501≤d) (by omega)).not_ge
    (even_midpoint_cap h he hl hr hd)

theorem even_decrease (h : Aligned n p q l V)
    (hl : 2∣l) (hs : q-p≤2500000) : Decrease n := by
  by_contra he
  exact hs.not_gt (even_far h he hl)

end A211384Track20
#print axioms A211384Track20.even_midpoint_cap
#print axioms A211384Track20.even_far
#print axioms A211384Track20.even_decrease
