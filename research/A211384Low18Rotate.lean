import A211384Six18Count

/-!
# Rotating a prime-counting certificate through the odd classes modulo sixteen

Multiplying the column index by a fixed odd number changes the target class
while preserving the divisor sum identity. All the large finite checks are
therefore shared with the class eleven certificate.
-/
noncomputable section
namespace A211384Low18.Rotate
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
open A211384Band18 hiding tailCost allows passes window bounds clean_data common data prize mass tail_upper ceiling
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

variable {L : List Row} {A B z k : ℕ} {r : Row}

def charge (c : ℕ) (r : Row) : ℕ → ℝ
  | 0 => 0
  | m+1 => charge c r m + R r 1 (c*(m+1))*log (m+1:ℕ)

theorem charge_bound (c : ℕ) (h : Good r) (m : ℕ) : |charge c r m| ≤ 2*(offset:ℝ)*log m := by
  have h₀ : |charge c r m - R r m c * log m| ≤ (offset:ℝ)*log m := by
    induction m with
    | zero => simp [charge]
    | succ m ih =>
      have hl : log m ≤ log (m+1:ℕ) := by
        by_cases h' : m=0
        · simp [h']
        exact log_le_log (by positivity) (by push_cast;linarith)
      have hu := mul_le_mul_of_nonneg_right (h.small m c) (sub_nonneg.mpr hl)
      rw [← abs_of_nonneg (sub_nonneg.mpr hl),←abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)] at hu
      rw [charge,h.stepReal m c,mul_comm (m+1) c,show charge c r m+R r 1 (c*(m+1))*log (m+1:ℕ) -
        (R r m c + R r 1 (c*(m+1)))*log (m+1:ℕ) =
        (charge c r m-R r m c*log m)-R r m c*(log (m+1:ℕ)-log m) by ring]
      exact (abs_sub ..).trans ((add_le_add ih hu).trans_eq (by ring))
  have h₁ := mul_le_mul_of_nonneg_right (h.small m c) (log_natCast_nonneg m)
  rw [← abs_of_nonneg (log_natCast_nonneg m),←abs_mul,abs_of_nonneg (log_natCast_nonneg m)] at h₁
  have h₂ := (abs_sub_abs_le_abs_sub (charge c r m) (R r m c * log m)).trans h₀
  linarith

theorem charge_formula (c : ℕ) (h : Good r) (m b : ℕ) (hb : m≤b) :
    charge c r m = ∑ i ∈ Ioc 0 b, R r (m/i) (c*i)*Λ i := by
  induction m with
  | zero => simp [charge,R,h.zero]
  | succ m ih =>
    have hu : (m+1).divisors ⊆ Ioc 0 b := by
      intro i hi
      obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hi
      exact mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hd (by omega),
        (Nat.le_of_dvd (by omega) hd).trans hb⟩
    have hf : (Ioc 0 b).filter (· ∈ (m+1).divisors) = (m+1).divisors :=
      filter_mem_eq_inter |>.trans (inter_eq_right.mpr hu)
    rw [charge, ih (by omega), ←vonMangoldt_sum, ←hf, sum_filter, mul_sum, ←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [Nat.mem_divisors, and_iff_left (by omega : m+1≠0)]
    by_cases h₀ : i ∣ m+1
    · have he := h.stepReal (m/i) (c*i)
      rw [←Nat.succ_div_of_dvd h₀,mul_left_comm _ c i,Nat.div_mul_cancel h₀] at he
      rw [if_pos h₀,he]
      ring
    rw [if_neg h₀,Nat.succ_div_of_not_dvd h₀,mul_zero,add_zero]

def fees (c z : ℕ) : List Row → ℝ
  | [] => 0
  | r::rs => charge c r (z/r.d) + fees c z rs

theorem fees_formula (c : ℕ) (h : clean L) (z : ℕ) :
    fees c z L = ∑ i ∈ Ioc 0 z, ((twisted (z/i) (c*i) L:ℝ)-offsetSum L)*Λ i := by
  induction L with
  | nil => simp [fees,twisted,offsetSum]
  | cons r L ih =>
    simp only [clean,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [fees,charge_formula c h.1 _ _ (Nat.div_le_self z _),ih h.2,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.div_div_eq_div_mul,mul_comm r.d i,←Nat.div_div_eq_div_mul]
    simp only [R,twisted,offsetSum,List.length_cons,add_mul,one_mul]
    push_cast
    ring

theorem fees_bound (c : ℕ) (h : clean L) (z : ℕ) :
    |fees c z L| ≤ 2*(offsetSum L:ℝ)*(log z+1) := by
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
      ((charge_bound c h.1 _).trans (mul_le_mul_of_nonneg_left h₀ (by positivity)))
      (ih h.2)).trans_eq (by ring))

def cost (c A k z : ℕ) (L : List Row) :=
  bill A k (posRows L) - bill A k (negRows L) + fees c z L

theorem cost_formula (c : ℕ) (h : clean L) (hz : z=30*A*k)
    (hP : divides A (posRows L)) (hM : divides A (negRows L)) :
    cost c A k z L = ∑ i ∈ Ioc 0 z, value L (z/i) (c*i) * Λ i := by
  rw [cost,plain_formula hz hP,plain_formula hz hM,fees_formula c h,←sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold value;ring

theorem cost_lower (c : ℕ) (h : clean L) (ha : 0<A) (hx : 10^37 ≤ z) (hz : z=30*A*k)
    (hP : divides A (posRows L)) (hM : divides A (negRows L))
    (hs : B*A + A211384Short.size A (negRows L) ≤ A211384Short.size A (posRows L))
    (hc : 3*coeff (posRows L) + 3*coeff (negRows L) + 2*offsetSum L ≤ 10^15) :
    921*(B:ℝ)*z ≤ 1000*cost c A k z L + z := by
  have hk : 0<k := Nat.pos_of_mul_pos_left (by rw [←hz]; omega : 0<30*A*k)
  have h₀ : (10:ℝ)^37≤z := by exact_mod_cast hx
  have h₁ := (abs_le.mp (plain_bound ha hk hz hP)).1
  have h₂ := (abs_le.mp (plain_bound ha hk hz hM)).2
  have h₃ := (abs_le.mp (fees_bound c h z)).1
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

end A211384Low18.Rotate
#print axioms A211384Low18.Rotate.cost_formula
#print axioms A211384Low18.Rotate.cost_lower
