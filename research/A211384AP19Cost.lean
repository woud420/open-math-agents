import A211384AP19Charge

/-!
# A lower bound for the weighted von Mangoldt sum
-/
noncomputable section
namespace A211384AP19
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
open A211384Band18 (base rep pick offset pick_rep pick_add)
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

variable {L : List Row} {A B z k : ℕ}

def fees (z : ℕ) : List Row → ℝ
  | [] => 0
  | r::rs => charge r (z/r.d) + fees z rs

theorem fees_formula (h : clean L) (z : ℕ) :
    fees z L = ∑ i ∈ Ioc 0 z, ((twisted (z/i) i L:ℝ)-offsetSum L)*Λ i := by
  induction L with
  | nil => simp [fees,twisted,offsetSum]
  | cons r L ih =>
    simp only [clean,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [fees,charge_formula h.1 _ _ (Nat.div_le_self z _),ih h.2,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.div_div_eq_div_mul,mul_comm r.d i,←Nat.div_div_eq_div_mul]
    simp only [R,twisted,offsetSum,List.length_cons,add_mul,one_mul]
    push_cast
    ring

theorem fees_bound (h : clean L) (z : ℕ) :
    |fees z L| ≤ 2*(offsetSum L:ℝ)*(log z+1) := by
  induction L with
  | nil => simp [fees,offsetSum]
  | cons r L ih =>
    simp only [clean,Bool.and_eq_true,decide_eq_true_eq] at h
    have h₀ : log (z/r.d:ℕ) ≤ log z+1 := by
      by_cases h₁ : z/r.d=0
      · rw [h₁,Nat.cast_zero,log_zero]
        linarith [log_natCast_nonneg z]
      have hh := log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h₁ : (0:ℝ)<(z/r.d:ℕ))
        (by exact_mod_cast Nat.div_le_self z r.d : ((z/r.d:ℕ):ℝ)≤z)
      linarith
    rw [fees,show offsetSum (r::L)=offsetSum L+offset by simp [offsetSum,add_mul],Nat.cast_add]
    exact (abs_add_le ..).trans ((add_le_add
      ((charge_bound h.1 _).trans (mul_le_mul_of_nonneg_left h₀ (by positivity)))
      (ih h.2)).trans_eq (by ring))

def cost (A k z : ℕ) (L : List Row) :=
  bill A k (posRows L) - bill A k (negRows L) + fees z L

theorem cost_formula (h : clean L) (hz : z=30*A*k)
    (hP : divides A (posRows L)) (hM : divides A (negRows L)) :
    cost A k z L = ∑ i ∈ Ioc 0 z, value L (z/i) i * Λ i := by
  rw [cost,plain_formula hz hP,plain_formula hz hM,fees_formula h,←sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold value;ring

theorem cost_lower (h : clean L) (ha : 0<A) (hx : 10^37 ≤ z) (hz : z=30*A*k)
    (hP : divides A (posRows L)) (hM : divides A (negRows L))
    (hs : B*A + A211384Short.size A (negRows L) ≤ A211384Short.size A (posRows L))
    (hc : 3*coeff (posRows L) + 3*coeff (negRows L) + 2*offsetSum L ≤ 10^15) :
    921*(B:ℝ)*z ≤ 1000*cost A k z L + z := by
  have hk : 0<k := Nat.pos_of_mul_pos_left (by rw [←hz]; omega : 0<30*A*k)
  have h₀ : (10:ℝ)^37≤z := by exact_mod_cast hx
  have h₁ := (abs_le.mp (plain_bound ha hk hz hP)).1
  have h₂ := (abs_le.mp (plain_bound ha hk hz hM)).2
  have h₃ := (abs_le.mp (fees_bound h z)).1
  have h₅ : (B:ℝ)*A + A211384Short.size A (negRows L) ≤ A211384Short.size A (posRows L) := by
    exact_mod_cast hs
  have h₆ : 3*(coeff (posRows L):ℝ) + 3*coeff (negRows L) + 2*offsetSum L ≤ 10^15 := by
    exact_mod_cast hc
  have h₇ := mul_le_mul_of_nonneg_right h₆ (show 0≤log z + 1 by have := log_natCast_nonneg z;linarith)
  have h₈ := log_small h₀
  have h₉ : (B:ℝ)*z = 30*B*A*k := by rw [hz];push_cast;ring
  have h₁₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅
    (le_trans (by norm_num) A211384SixthBand.rates.1)) (Nat.cast_nonneg (α:=ℝ) k)
  have h₁₁ := mul_le_mul_of_nonneg_right A211384SixthBand.rates.1
    (show 0 ≤ (B:ℝ)*A*k by positivity)
  rw [mul_assoc 921,h₉,cost]
  linarith only [h₀,h₁,h₂,h₃,h₇,h₈,h₁₀,h₁₁]

end A211384AP19
#print axioms A211384AP19.cost_formula
#print axioms A211384AP19.cost_lower
