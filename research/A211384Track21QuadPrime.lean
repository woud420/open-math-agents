import A211384Track21QuadFloor
import A211384Track21InteriorEvenFar
import A211384Direct20Split

/-!
# The residual odd prime and the order of its upper cofactor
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


open A211384Direct20
set_option exponentiation.threshold 5000
theorem odd_multiple_four (h : Aligned n p q l V) (he : ¬Decrease n)
    (ho : ¬2∣l) (hd : 4∣l+1) :
    1250000<q-p := by
  by_contra! ht
  have hr := h.limits.2.1
  have hx := (width_scale h he (show 3≤l by omega) (.inr ⟨by omega,dvd_refl _⟩)).2
  have hu : 4*(l*(q-p))<n := by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right (q-p) (Nat.mul_le_mul_right l (by omega : 4≤l+1))).trans_lt h.grid_gap.2
  have hf := far_q4 he hu hx.le
  have h₀ := h.rectangle (mt h.cross_decrease he) (dvd_refl _) hd
  have h₁ := factor_identity l 4 (Nat.sub_pos_of_lt h.order)
  rw [h₀,mul_comm (mult 4 (q-p))] at h₁
  have h₂ := Nat.eq_of_mul_eq_mul_left
    (h.size.trans (mult_lower (Nat.sub_pos_of_lt h.order) l)) h₁
  rw [h₂] at hf
  exact hf.not_ge (early_q4 (long_gap h he).1 ht)

theorem small_width_prime (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤1250000) :
    l.Prime ∧ l%4=1 ∧ l≥5 := by
  have ho : ¬2∣l := fun hl => (even_far h he hl).not_ge (by omega)
  have hp : l.Prime := by by_contra hc;exact ht.not_gt (odd_composite_far h he ho hc)
  have hx : ¬4∣l+1 := fun hd => ht.not_gt (odd_multiple_four h he ho hd)
  have hl := h.limits.2.1
  exact ⟨hp,by omega,by omega⟩

end A211384Track20
#print axioms A211384Track20.odd_multiple_four
#print axioms A211384Track20.small_width_prime
