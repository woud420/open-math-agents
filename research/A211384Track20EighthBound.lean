import A211384Track20EighthLeftEnd

/-!
# A uniform eighth power bound on both sides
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
variable {G h W Y F A b c f U S V X : ℕ}
variable {R : ℕ} {σ : ℤ}

namespace Eighth
variable (a : Eighth A U S W G c m R σ)
include a

theorem bound : W^8<R^24*G^3 := by
  obtain ⟨hu₀,_,hg⟩ := a.size
  have hr := a.hr
  by_cases hw : R≤W
  case neg =>
    have h₀ := Nat.pow_lt_pow_left (lt_of_not_ge hw) (by decide : 8≠0)
    have h₁ := Nat.pow_le_pow_right hr (by decide : 8≤24)
    exact h₀.trans_le (h₁.trans (Nat.le_mul_of_pos_right _ (pow_pos hg _)))
  obtain ⟨i,hi⟩ := a.pu
  obtain ⟨j,hj⟩ := a.ps
  rcases le_total i j with h|h
  · obtain ⟨V,hv⟩ := (show U∣S by rw [hi,hj];exact pow_dvd_pow _ h)
    exact (a.right hw hv).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr (by decide : 18≤24)))
  obtain ⟨V,hv⟩ := (show S∣U by rw [hi,hj];exact pow_dvd_pow _ h)
  obtain ⟨q,hq⟩ := a.ht S dvd_rfl ⟨V,hv⟩
  by_contra! hh
  obtain ⟨_,_,X,hx⟩ := a.first_scale hv hq hh
  obtain ⟨t,ht,hz⟩ := a.third hv hq (a.split_scale hv hq hh)
  obtain ⟨y,hy,hd⟩ := a.fourth ht hz hx
  have h₀ := a.last_scale hv hq ht hy hh
  have h₁ := Nat.pos_of_mul_pos_left (show 0<S*q by omega)
  have h₂ := Nat.mul_le_mul_right (A^3*W) (Nat.le_of_dvd (by omega) hd)
  rw [hv,a.hs,hx] at h₀
  linarith only [h₀,h₂]

end Eighth

end A211384Track20
#print axioms A211384Track20.Eighth.bound
