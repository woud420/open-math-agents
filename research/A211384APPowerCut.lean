import A211384APPowerBest
import A211384TriCost

/-!
# A quadratic obstruction for drops from arbitrary large prime divisors
-/
noncomputable section
namespace A211384AP
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong A211384Tri
variable {m h b : ℕ}

theorem power_cut (hc : Cut h 2 m 2 2 b) (hp : h.Prime)
    (hm : 600 ≤ m) (hh : 1025 ≤ h) (hb : 0 < b) (hb' : b ≤ h^2)
    (hv : mult 2 (h*m)=2) (ha : a (h*m) = M (h*m) ∨ a (h*m) = 2*M (h*m)) :
    Earlier (2*(h*m)) := by
  have hd : 8 ≤ h*m := (show 8≤h by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  by_contra he
  have h₀ := drop_quadratic hm hh hv he
  rcases ha with h₁|h₁
  · have h₂ := (hc.weaken hp (by decide) (by decide : 2*1 ∣ 2*2)).dvd hp (by omega)
      (by omega) (by decide) hb (by simpa using h₁) hv
    have h₃ := Nat.le_of_dvd (by omega : 0 < 1*b) h₂
    omega
  have h₂ := hc.dvd hp (by omega) (by omega) (by decide) hb h₁ hv
  have h₃ := Nat.le_of_dvd (by omega : 0 < 2*b) h₂
  omega

theorem quadratic_fall (hc : Cut h 2 m 2 2 b) (hp : h.Prime)
    (hm : 600 ≤ m) (hh : 1025 ≤ h) (hb : 0 < b) (hb' : b ≤ h^2)
    (hv : mult 2 (h*m)=2) (hw : 2 < mult 2 (h*m-1)) : Earlier (2*(h*m)) := by
  have hd : 8 ≤ h*m := (show 8≤h by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  exact power_cut hc hp hm hh hb hb' hv (drop_two hd hv hw).2.1

end A211384AP
#print axioms A211384AP.power_cut
#print axioms A211384AP.quadratic_fall
