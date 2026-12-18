import A211384Track20FirstScale

/-!
# Growth at an explicit later base for every first odd prime pair
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
theorem First.scale (h : First p q z) (hp : 3≤p) (hq : p≤q) :
    factorG p q z*a z<(factorG p q z-1)*a (fitBase p z) ∧
    mult (p-2) (fitBase p z)< mult p (q*z) ∧
    rowProd p q z*a z< mult (p*q) z*a (fitBase p z) := by
  obtain ⟨y,hy,hb,hu⟩ := fit_scale h.hz hp hq
  obtain ⟨ha,_,hz⟩ := fit_lower h.hz hp
  have hx := h.hz.trans hz
  have hi : 0<p-2 := by omega
  have ho : ¬2∣p-2 := by have := h.hp.eq_two_or_odd;omega
  have hs := h.right hx hi hy (.inl ho) hu ha hb
  exact ⟨hs.2,h.later hx hi hy (.inl ho) hu hb,hs.1⟩

theorem First.small_gap (h : First p q z) (hp : 3≤p) (hq : p≤q)
    (hx : z<x) (ha : p*z≤(p-2)*x) :
    a x<factorG p q z*(a x-a z) := by
  have h₀ : fitBase p z≤x := by
    rw [fitBase,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (by omega),mul_comm x]
    have h₁ := Nat.mul_pos h.hp.pos (show 0<z by have := h.hz;omega)
    omega
  have h₁ := (h.scale hp hq).1.trans_le (Nat.mul_le_mul_left _ (increasing.monotone h₀))
  have h₂ := increasing hx
  rw [Nat.sub_mul,one_mul] at h₁
  rw [Nat.mul_sub]
  omega

end A211384Track20
#print axioms A211384Track20.First.scale
#print axioms A211384Track20.First.small_gap
