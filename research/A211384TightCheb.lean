import A211384BoxEffective

/-!
# An elementary five-fourths prime interval

The factorial quotient at 30m, 15m, 10m, 6m and m gives the first
Chebyshev weight. Its value is zero or one on each prime power, and
is one on the entire top sixth through the endpoint.
-/

noncomputable section
namespace A211384Tight.Cheb
open Finset Real Chebyshev
open ArithmeticFunction hiding log
set_option maxHeartbeats 2400000

def fac (m : ℕ) : ℝ := Real.log (m.factorial : ℝ)

theorem fac_sum (m b : ℕ) (hb : m ≤ b) :
    fac m = ∑ i ∈ Ioc 0 b, (↑(m/i) : ℝ)*Λ i := by
  induction m with
  | zero => simp [fac]
  | succ m ih =>
    have hu : (m+1).divisors ⊆ Ioc 0 b := by
      intro i hi
      obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hi
      exact mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hd (by omega),
        (Nat.le_of_dvd (by omega) hd).trans hb⟩
    have he : fac (m+1) = fac m + Real.log (↑(m+1:ℕ)) := by
      unfold fac
      rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_comm]
    have hf : (Ioc 0 b).filter (· ∈ (m+1).divisors) = (m+1).divisors :=
      filter_mem_eq_inter |>.trans (inter_eq_right.mpr hu)
    rw [he, ih (by omega), ← vonMangoldt_sum, ← hf, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [Nat.mem_divisors, and_iff_left (by omega : m+1≠0)]
    by_cases h : i ∣ m+1
    · rw [ite_eq_left h,Nat.succ_div_of_dvd h, Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [ite_eq_right h,Nat.succ_div_of_not_dvd h,add_zero]

def weight (m : ℕ) := fac (30*m) - fac (15*m) - fac (10*m) - fac (6*m) + fac m

private theorem floor_rule (t : ℕ) :
    let w : ℤ := (t:ℤ) - ↑(t/2) - ↑(t/3) - ↑(t/5) + ↑(t/30)
    0 ≤ w ∧ w ≤ 1 ∧ (1 ≤ t → t < 6 ∨ 7 ≤ t ∧ t < 10 → w=1) := by
  dsimp
  omega
private theorem factor (m i : ℕ) :
    let x (j : ℕ) := (↑((j*m)/i) : ℝ)*Λ i
    let y := x 30 - x 15 - x 10 - x 6 + (↑(m/i) : ℝ)*Λ i
    y ≤ Λ i ∧ (5*m < i ∨ (3*m < i ∧ 7*i≤30*m) → i ≤ 30*m → y = Λ i) ∧ 0 ≤ y := by
  let t := 30*m/i
  let w : ℤ := (t:ℤ) - ↑(t/2) - ↑(t/3) - ↑(t/5) + ↑(t/30)
  have a : t/2=15*m/i := by unfold t; rw [Nat.div_div_eq_div_mul,mul_comm i,← Nat.div_div_eq_div_mul,show 30*m=2*(15*m) by ring,Nat.mul_div_cancel_left _ (by decide)]
  have b : t/3=10*m/i := by unfold t; rw [Nat.div_div_eq_div_mul,mul_comm i,← Nat.div_div_eq_div_mul,show 30*m=3*(10*m) by ring,Nat.mul_div_cancel_left _ (by decide)]
  have c : t/5=6*m/i := by unfold t; rw [Nat.div_div_eq_div_mul,mul_comm i,← Nat.div_div_eq_div_mul,show 30*m=5*(6*m) by ring,Nat.mul_div_cancel_left _ (by decide)]
  have d : t/30=m/i := by unfold t; rw [Nat.div_div_eq_div_mul,mul_comm i,← Nat.div_div_eq_div_mul,show 30*m=30*(m) by ring,Nat.mul_div_cancel_left _ (by decide)]
  obtain ⟨h₀,h₁,h₂⟩ := floor_rule t
  have he : (w:ℝ)*Λ i = (↑(30*m/i):ℝ)*Λ i - (↑(15*m/i):ℝ)*Λ i -
      (↑(10*m/i):ℝ)*Λ i - (↑(6*m/i):ℝ)*Λ i + (↑(m/i):ℝ)*Λ i := by
    unfold w
    rw [a,b,c,d]
    simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast]
    unfold t
    ring
  dsimp
  rw [← he]
  refine ⟨mul_le_of_le_one_left vonMangoldt_nonneg (by exact_mod_cast (show w ≤ 1 from h₁)),?_,
    mul_nonneg (by exact_mod_cast (show 0 ≤ w from h₀)) vonMangoldt_nonneg⟩
  intro hi hi'
  have hl : 1 ≤ t := Nat.div_pos hi' (by omega)
  have hu : t < 6 ∨ 7≤t ∧ t<10 := by
    rcases hi with hi|hi
    · exact Or.inl ((Nat.div_lt_iff_lt_mul (by omega : 0 < i)).mpr (by omega))
    exact Or.inr ⟨(Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr hi.2,
      (Nat.div_lt_iff_lt_mul (by omega : 0 < i)).mpr (by omega)⟩
  rw [show w = 1 from h₂ hl hu,Int.cast_one,one_mul]

theorem cheb (m : ℕ) :
    weight m ≤ ψ (30*m:ℕ) ∧ ψ (30*m:ℕ) ≤ weight m + ψ (5*m:ℕ) := by
  have h : ψ (5*m:ℕ) = ∑ i ∈ Ioc 0 (30*m), if i ≤ 5*m then Λ i else 0 := by
    rw [psi,Nat.floor_natCast,← sum_filter]
    congr 1
    ext i
    simp only [mem_Ioc,mem_filter]
    omega
  rw [h,psi,Nat.floor_natCast,weight,fac_sum _ _ (le_refl (30*m)),fac_sum _ (30*m) (by omega),
    fac_sum _ (30*m) (by omega),fac_sum _ (30*m) (by omega),fac_sum _ (30*m) (by omega),
    ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  refine ⟨sum_le_sum fun i _ => (factor m i).1,sum_le_sum fun i hi => ?_⟩
  by_cases h : i ≤ 5*m
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_left (factor m i).2.2
  rw [ite_eq_right h,add_zero]
  exact ((factor m i).2.1 (by omega) (mem_Ioc.mp hi).2).ge

private theorem sharpen (m : ℕ) :
    ψ (30*(7*m):ℕ) + ψ (30*m:ℕ) ≤
      weight (7*m) + ψ (5*(7*m):ℕ) + ψ (3*(7*m):ℕ) := by
  have h (k : ℕ) (hk : k≤30*(7*m)) :
      ψ (k:ℕ) = ∑ i ∈ Ioc 0 (30*(7*m)), if i ≤ k then Λ i else 0 := by
    rw [psi,Nat.floor_natCast,←sum_filter]
    congr 1
    ext i
    simp only [mem_Ioc,mem_filter]
    omega
  rw [h (30*m) (by omega),h (5*(7*m)) (by omega),h (3*(7*m)) (by omega),
    psi,Nat.floor_natCast,weight,fac_sum _ _ (le_refl (30*(7*m))),
    fac_sum _ (30*(7*m)) (by omega),fac_sum _ (30*(7*m)) (by omega),
    fac_sum _ (30*(7*m)) (by omega),fac_sum _ (30*(7*m)) (by omega),
    ←sum_add_distrib,←sum_sub_distrib,←sum_sub_distrib,
    ←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨h₁,h₂,h₃⟩ := factor (7*m) i
  have h₄ := (mem_Ioc.mp hi).2
  split_ifs <;> first | omega | linarith only [h₃] | linarith only [h₂ (by omega) h₄]

def main (y : ℝ) := y * log y - y

theorem fac_error {n : ℕ} (hn : 0 < n) :
    main n ≤ fac n ∧ fac n ≤ main n + log n + 1 := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [main,fac]
  | succ n hn ih =>
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have hs : fac (n+1) = fac n + Real.log ((n:ℝ)+1) := by
      unfold fac
      rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_comm]
      simp
    rw [hs]
    have hl := Real.log_le_sub_one_of_pos (show 0<((n:ℝ)+1)/n by positivity)
    have hu := Real.log_le_sub_one_of_pos (show 0<(n:ℝ)/(n+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at hl hu
    have hl' := mul_le_mul_of_nonneg_left hl hp.le
    have hu' := mul_le_mul_of_nonneg_left hu (show 0≤(n:ℝ)+1 by positivity)
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity)] at hl' hu'
    unfold main at *
    push_cast
    constructor <;> linarith

def rate := 15*log 2 + 10*log 3 + 6*log 5 - log 30

theorem rates : 2763/100 ≤ rate ∧ rate ≤ 2764/100 := by
  unfold rate
  rw [show (30:ℝ) = 2*3*5 by norm_num,log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,
    log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

theorem rate_lower : 27 ≤ rate := by linarith [rates.1]

private theorem scales {x : ℝ} (hx : 0 < x) :
    main (30*x) - main (15*x) - main (10*x) - main (6*x) + main x = rate * x := by
  unfold main rate
  have h₁ : log 30 = log 2 + log 15 := by
    rw [←log_mul (by norm_num) (by norm_num)]
    norm_num
  have h₂ : log 30 = log 3 + log 10 := by
    rw [←log_mul (by norm_num) (by norm_num)]
    norm_num
  have h₃ : log 30 = log 5 + log 6 := by
    rw [←log_mul (by norm_num) (by norm_num)]
    norm_num
  simp only [log_mul (by norm_num : (30:ℝ) ≠ 0) hx.ne',
    log_mul (by norm_num : (15:ℝ) ≠ 0) hx.ne',log_mul (by norm_num : (10:ℝ) ≠ 0) hx.ne',
    log_mul (by norm_num : (6:ℝ) ≠ 0) hx.ne']
  linear_combination 15*x*h₁ + 10*x*h₂ + 6*x*h₃

theorem weight_error {m : ℕ} (hm : 0 < m) :
    rate*m - 3*(log (30*m)+1) ≤ weight m ∧
      weight m ≤ rate*m + 2*(log (30*m)+1) := by
  have hu (k : ℕ) (hk : 0 < k) (hk' : k ≤ 30) :
      main (k*m:ℕ) ≤ fac (k*m) ∧ fac (k*m) ≤ main (k*m:ℕ) + log (30*m) + 1 := by
    obtain ⟨h₀,h₁⟩ := fac_error (Nat.mul_pos hk hm)
    refine ⟨h₀,h₁.trans ?_⟩
    gcongr
    exact_mod_cast Nat.mul_le_mul_right m hk'
  have h₁ := hu 30 (by decide) (by decide)
  have h₂ := hu 15 (by decide) (by decide)
  have h₃ := hu 10 (by decide) (by decide)
  have h₄ := hu 6 (by decide) (by decide)
  have h₅ := hu 1 (by decide) (by decide)
  rw [one_mul] at h₅
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at h₁ h₂ h₃ h₄
  unfold weight
  constructor <;> linarith [scales (show 0 < (m:ℝ) by positivity)]

open A211384Effective

theorem theta_error {x : ℝ} (hx : 10^64 ≤ x) :
    Real.log (x+2) + 2 * Real.sqrt x * Real.log x ≤ x / 10^12 := by
  have h₀ : 1 ≤ x := (by norm_num : (1:ℝ) ≤ 10^64).trans hx
  have hx₀ : 0 < x := by linarith
  let y := x^((4:ℝ)⁻¹)
  have hy : y^4 = x := by
    simpa [y] using Real.rpow_inv_natCast_pow hx₀.le (by decide : 4≠0)
  have hy₀ : 10^16 ≤ y := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by unfold y; positivity)
    rw [hy,←pow_mul]
    exact hx
  have ht : Real.log x ≤ 4*y := by
    have h := Real.log_le_rpow_div hx₀.le (by norm_num : 0 < (4:ℝ)⁻¹)
    rwa [div_inv_eq_mul,mul_comm] at h
  have hl := Real.log_le_log (by positivity : 0 < x+2) (by linarith : x+2 ≤ 3*x)
  rw [Real.log_mul (by norm_num) hx₀.ne'] at hl
  have hr : Real.sqrt x = y^2 := by rw [←hy,show y^4=(y^2)^2 by ring,
    Real.sqrt_sq (by positivity)]
  rw [hr]
  have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*y^2 by positivity)
  have hy₁ : 1 ≤ y := (by norm_num : (1:ℝ) ≤ 10^16).trans hy₀
  have hs := mul_le_mul_of_nonneg_right hy₀ (show 0 ≤ y^3 by unfold y; positivity)
  linarith only [hl,Real.log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ)),ht,he,
    le_self_pow₀ hy₁ (by decide : 3≠0),hy₁,hs,hy]


private theorem light {x y : ℝ} (hx : 10^64 ≤ x) (hy : x ≤ y) :
    log x + 1 ≤ y/10^8 ∧ 2 * √x * log x ≤ y/10^8 := by
  have h₀ : 1 ≤ x := (by norm_num : (1:ℝ)≤10^64).trans hx
  have h := theta_error hx
  have h₁ : log x ≤ log (x+2) := log_le_log (by linarith) (by linarith)
  have h₂ : 0 ≤ 2 * √x * log x := mul_nonneg (by positivity) (log_nonneg h₀)
  have h₃ := log_nonneg h₀
  constructor <;> linarith

private theorem upper_step (i j n : ℕ) (hn : 64≤n) (hi : i ≤ 1400)
    (hj : 1000*790 + 267*i ≤ 1000*j) (hi' : 1000≤ i)
    (h : ∀ {x : ℝ}, 10^n ≤ x → ψ x ≤ i/1000*x)
    {x : ℝ} (hx : 10^(n+1) ≤ x) : ψ x ≤ j/1000*x := by
  have h₀ : (10:ℝ)^64 ≤ 10^n := pow_le_pow_right₀ (by norm_num) hn
  rw [pow_succ] at hx
  let m := ⌊x/210⌋₊+1
  have hx₀ : 0 < x := by linarith
  have h₁ : x ≤ 210*(m:ℝ) := by
    have hm := Nat.lt_floor_add_one (x/210)
    unfold m
    push_cast
    linarith
  have h₂ : 210*(m:ℝ) ≤ x+210 := by
    have hm := Nat.floor_le (show 0≤x/210 by positivity)
    unfold m
    push_cast
    linarith
  have hm₀ : 0<m := Nat.succ_pos _
  have h₃ := h (x:=35*m) (by linarith)
  have h₄ := h (x:=21*m) (by linarith)
  have h₅ := (weight_error hm₀).1.trans (cheb m).1
  have h₆ := (weight_error (Nat.mul_pos (by decide : 0<7) hm₀)).2
  have h₇ := psi_mono (show x ≤ ↑(30*(7*m):ℕ) by push_cast;linarith)
  have h₈ := sharpen m
  have h₉ := (light (x:=210*m) (y:=2*x) (by linarith) (by linarith)).1
  have h₁₀ := (light (x:=30*m) (y:=2*x) (by linarith) (by linarith)).1
  have hs : 1000*790 + 267*(i:ℝ) ≤ 1000*j := by exact_mod_cast hj
  have hi₀ : (1000:ℝ)≤ i := by exact_mod_cast hi'
  have hi₁ : (i:ℝ)≤1400 := by exact_mod_cast hi
  push_cast at h₅ h₆ h₇ h₈
  rw [show (5:ℝ)*(7*m)=35*m by ring,show (3:ℝ)*(7*m)=21*m by ring] at h₈
  rw [show (30:ℝ)*(7*m)=210*m by ring] at h₆ h₇ h₈
  linarith only [h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₀,hx,h₂,
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) i),
    mul_le_mul_of_nonneg_right hi₀ hx₀.le,hi₁,mul_le_mul_of_nonneg_right hs hx₀.le,
    mul_le_mul_of_nonneg_right rates.2 (Nat.cast_nonneg (α:=ℝ) m)]

private theorem upper {x : ℝ} (hx : 10^69 ≤ x) : ψ x ≤ 1079/1000*x := by
  have h₀ {x : ℝ} (hx : 10^64 ≤ x) : ψ x ≤ (1400:ℝ)/1000*x := by
    have h₁ := psi_le (show 1≤x by linarith)
    have h₂ : log 4 ≤ 139/100 := by
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
      norm_num
      linarith [log_two_lt_d9]
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (by linarith : 0≤x),
      (light hx le_rfl).2,hx]
  have h₁ := @upper_step 1400 1164 64 (by decide) (by decide) (by decide) (by decide) @h₀
  have h₂ := @upper_step 1164 1101 65 (by decide) (by decide) (by decide) (by decide) h₁
  have h₃ := @upper_step 1101 1084 66 (by decide) (by decide) (by decide) (by decide) h₂
  have h₄ := @upper_step 1084 1080 67 (by decide) (by decide) (by decide) (by decide) h₃
  have h₅ := @upper_step 1080 1079 68 (by decide) (by decide) (by decide) (by decide) h₄
  simpa only [Nat.cast_ofNat] using h₅ hx

theorem broad {b : ℝ} {p : ℕ} (hb : 1 ≤ b) (hp : (10:ℝ)^69 ≤ p) :
    b/14 ≤ A211384Box.W b (5*b/4) p := by
  have hp₀ : (0:ℝ)<p := by linarith
  have hbp := hp.trans (le_mul_of_one_le_left hp₀.le hb)
  let m := ⌊b*p/24⌋₊
  have hl : (m:ℝ)≤b*p/24 := Nat.floor_le (by linarith)
  have hu : b*p/24 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : (10:ℝ)^64 ≤ m := by linarith
  have hm' : 0<m := by exact_mod_cast (by linarith : (0:ℝ)<m)
  have h₁ : θ (30*m:ℕ) ≤ θ (5*b/4*p) :=
    theta_mono (by push_cast;linarith)
  have h₂ : θ (b*p) ≤ 1079/1000*(b*p) := (theta_le_psi _).trans (upper hbp)
  have h₃ := psi_sub_theta_le (by push_cast;linarith : (1:ℝ) ≤ ↑(30*m:ℕ))
  have h₄ := (weight_error hm').1.trans (cheb m).1
  have he := light (x:=30*m) (y:=30*m) (by linarith) le_rfl
  push_cast at h₁ h₃ h₄
  rw [mass_eq (by linarith : b<5*b/4),le_div_iff₀ hp₀]
  linarith only [h₁,h₂,h₃,h₄,he.1,he.2,hu,hm,
    mul_le_mul_of_nonneg_right rates.1 (Nat.cast_nonneg (α:=ℝ) m)]

end A211384Tight.Cheb
