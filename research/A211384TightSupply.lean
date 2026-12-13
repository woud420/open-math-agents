import A211384TightCheb

/-!
# An explicit supply of primes for the nineteenth square

The interval (210m,270m] splits into 120 short intervals. A
Chebyshev estimate gives a total of more than 120·1,206,577,273
primes as soon as m reaches 10^13.
-/

noncomputable section
namespace A211384Product
open Finset Real Chebyshev A211384Tight.Cheb
set_option maxHeartbeats 2600000

private theorem errors {m : ℝ} (hm : 10^13 ≤ m) {x : ℝ} (hx : 1≤x) (hx' : x≤270*m) :
    log x ≤ m/75000000000 ∧ 2*√x*log x ≤ m/100 := by
  have hm₀ : 0<m := by linarith
  have hb : 3*10^6≤√m := (le_sqrt (by norm_num) hm₀.le).mpr (by linarith)
  have he : x≤(2:ℝ)^48*(√m/10^6)^2 := by
    rw [div_pow,sq_sqrt hm₀.le]
    linarith
  have hl : log x ≤ 40*√m/10^6 := by
    apply (log_le_log (by linarith) he).trans
    rw [log_mul (by norm_num) (by positivity),log_pow,log_pow]
    norm_num
    linarith [log_two_lt_d9,log_le_sub_one_of_pos (show 0<√m/10^6 by positivity)]
  have hs : √x ≤ 17*√m := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt hm₀.le]
    exact ⟨by positivity,by linarith⟩
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg m),sq_sqrt hm₀.le,
      hl,hm]
  calc
    _ ≤ 2*(17*√m)*(40*√m/10^6) := by gcongr; exact log_nonneg hx
    _ ≤ _ := by nlinarith [sq_sqrt hm₀.le]

private theorem bulk {m : ℕ} (hm : 10^13 ≤ m) :
    θ (210*m:ℕ) + 3*m < θ (270*m:ℕ) := by
  have hm' : (10:ℝ)^13 ≤ m := by exact_mod_cast hm
  have h₁ := (weight_error (show 0 < 9*m by omega)).1.trans (cheb (9*m)).1
  have h₂ := (cheb (7*m)).2.trans
    (add_le_add_left (weight_error (show 0 < 7*m by omega)).2 _)
  have h₃ := psi_le (show (1:ℝ) ≤ ↑(5*(7*m)) by exact_mod_cast (by omega : 1 ≤ 5*(7*m)))
  have h₄ := psi_sub_theta_le (show (1:ℝ) ≤ ↑(30*(9*m)) by exact_mod_cast (by omega : 1 ≤ 30*(9*m)))
  have h₅ := theta_le_psi (↑(30*(7*m):ℕ))
  have he := errors hm' (x:=270*m) (by linarith) le_rfl
  have hf := errors hm' (x:=210*m) (by linarith) (by linarith)
  have hg := errors hm' (x:=35*m) (by linarith) (by linarith)
  have h₆ : log 4 ≤ 14/10 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  norm_num [←mul_assoc] at h₁ h₂ h₃ h₄ h₅ he hf hg ⊢
  linarith [mul_le_mul_of_nonneg_right rate_lower (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_right h₆ (Nat.cast_nonneg (α:=ℝ) m)]

theorem bulk_count {m H : ℕ} (hm : 10^13 ≤ m) (hb : 0<H)
    (hlog : log (270*(m:ℝ)) ≤ m/H) :
    2*H < #((Ioc (210*m) (270*m)).filter Nat.Prime) := by
  have h := bulk hm
  let s := (Ioc (210*m) (270*m)).filter Nat.Prime
  have hf : θ (270*m:ℕ) ≤ θ (210*m:ℕ) + ∑ i∈s, log i := by
    rw [Chebyshev.theta,Chebyshev.theta,Nat.floor_natCast,Nat.floor_natCast]
    let t := (Ioc 0 (210*m)).filter Nat.Prime
    have hdis : Disjoint t s := by
      rw [disjoint_left]
      intro i hi hi'
      exact (mem_Ioc.mp (mem_filter.mp hi').1).1.not_ge (mem_Ioc.mp (mem_filter.mp hi).1).2
    change _ ≤ (∑ i∈t, log i) + ∑ i∈s, log i
    rw [←sum_union hdis]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨hh,hp⟩ := mem_filter.mp hi
      rw [mem_union]
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hh
      rcases le_or_gt i (210*m) with h'|h'
      · exact .inl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,h'⟩,hp⟩)
      exact .inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h',hu⟩,hp⟩)
    exact fun _ _ _ => Real.log_natCast_nonneg _
  have ha : ∑ i∈s, log i ≤ ∑ _i∈s, (m:ℝ)/H := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hi).1
    exact (log_le_log (by exact_mod_cast (by omega : 0 < i))
      (by exact_mod_cast hu)).trans hlog
  rw [sum_const,nsmul_eq_mul] at ha
  by_contra! hn
  have he : (#s:ℝ) ≤ 2*H := by exact_mod_cast hn
  have h' := mul_le_mul_of_nonneg_right he
    (by positivity : (0:ℝ) ≤ m/H)
  rw [mul_assoc,mul_div_cancel₀ _ (by positivity : (H:ℝ)≠0)] at h'
  linarith only [hf,ha,h,h',Nat.cast_nonneg (α:=ℝ) m]

theorem stock {m : ℕ} (hm : 10^13 ≤ m) :
    120*1206577273 < #((Ioc (210*m) (270*m)).filter Nat.Prime) := by
  have hm' : (10:ℝ)^13 ≤ m := by exact_mod_cast hm
  have hl : log (270*(m:ℝ)) ≤ m/↑(75000000000 : ℕ) := by
    rw [Nat.cast_ofNat]
    exact (errors hm' (x:=270*m) (by linarith) le_rfl).1
  exact lt_of_le_of_lt (by norm_num) (bulk_count hm (by norm_num) hl)

theorem supply {m : ℕ} (hm : 10^13 ≤ m) :
    ∃ u v : ℕ, ∃ S : Finset ℕ, 210*m≤u ∧ u≤v ∧ v≤270*m ∧
      360*(v-u)≤u ∧ 1206577273 < #S ∧ (∀ t∈S, t.Prime ∧ u<t ∧ t≤v) := by
  let s := (Ioc (210*m) (270*m)).filter Nat.Prime
  let f (t : ℕ) := (2*t-1)/m
  have hm' : 0<m := by omega
  have hf : ∀ t∈s, f t ∈ Ico 420 540 := by
    intro t ht
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp ht).1
    exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hm').mpr (by omega),
      (Nat.div_lt_iff_lt_mul hm').mpr (by omega)⟩
  have he : ∃ i∈Ico 420 540, 1206577273 < #(s.filter (fun t => f t=i)) := by
    by_contra! hh
    have hd : #s ≤ ∑ _i∈Ico 420 540, 1206577273 := by
      rw [card_eq_sum_card_fiberwise hf]
      exact sum_le_sum hh
    rw [sum_const,smul_eq_mul,Nat.card_Ico] at hd
    exact (stock hm).not_ge hd
  obtain ⟨i,hi,hs⟩ := he
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  have h₁ := Nat.mul_le_mul_right m hl
  have h₂ := Nat.mul_le_mul_right m (show i+1≤540 by omega)
  rw [add_mul,one_mul] at h₂
  refine ⟨i*m/2,(i*m+m)/2,s.filter (fun t => f t=i),by omega,by omega,by omega,
    by omega,hs,?_⟩
  intro t ht
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  have h₃ := (Nat.le_div_iff_mul_le hm').mp (he.ge : i ≤ (2*t-1)/m)
  have h₄ := (Nat.div_lt_iff_lt_mul hm').mp (show (2*t-1)/m < i+1 by
    change f t < i+1;omega)
  rw [add_mul,one_mul] at h₄
  exact ⟨(mem_filter.mp ht).2,by omega,by omega⟩

end A211384Product

#print axioms A211384Product.supply
