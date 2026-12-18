import A211384Track21TripleBand
import A211384Track21Scale
import A211384Aligned21Prefix

/-!
# A bounded interval for every proper factor of an odd aligned cofactor
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


theorem odd_factor_reach (h : Aligned n p q l V) (he : ¬Decrease n)
    (ho : ¬2∣l) (hl : r*s=l) (hr : 1<r) (hs : 1< s)
    (ht : q-p≤1666666) :
    2500000<r*(q-p) ∧ r*(q-p)<5007974400 := by
  have hd : r∣l := ⟨s,hl.symm⟩
  have hr' : ¬2∣r := fun hv => ho (hv.trans hd)
  have hs' : ¬2∣s := fun hv => ho (hv.trans (show s∣l from ⟨r,hl.symm.trans (mul_comm ..)⟩))
  refine ⟨(width_scale h he (by omega : 3≤r) (.inr ⟨by omega,hd⟩)).2,?_⟩
  by_contra! hx
  have hk := h.grid_gap.1
  have hu : 3*(r*(q-p))≤n := by
    have h₀ := Nat.mul_le_mul_left r (show 3≤ s by omega)
    rw [hl,mul_comm] at h₀
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right (q-p) (h₀.trans (Nat.le_mul_of_pos_left l (Nat.succ_pos l)))).trans h.grid_gap.2.le
  have h₀ := triple_high_band he hk hx hu (le_refl (3*(q-p))) (by omega)
  have h₁ := (h.exact_prefix he ho hl hs (by decide : 0<3) (by omega)).1
  omega

theorem odd_factor_box (h : Aligned n p q l V) (he : ¬Decrease n)
    (ho : ¬2∣l) (hl : r*s=l) (hr : 1<r) (hs : 1< s)
    (ht : q-p≤1666666) :
    r≤47647 ∧ s≤47647 ∧ l≤47647^2 := by
  have hx := (odd_factor_reach h he ho hl hr hs ht).2
  have hy := (odd_factor_reach h he ho ((mul_comm ..).trans hl) hs hr ht).2
  have hz := (long_gap h he).1
  have h₁ := Nat.mul_le_mul_left r hz
  have h₂ := Nat.mul_le_mul_left s hz
  have hr' : r≤47647 := by omega
  have hs' : s≤47647 := by omega
  exact ⟨hr',hs',by rw [←hl,sq];exact Nat.mul_le_mul hr' hs'⟩

end A211384Track20
#print axioms A211384Track20.odd_factor_reach
#print axioms A211384Track20.odd_factor_box
