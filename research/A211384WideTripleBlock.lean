import A211384WideTriple

/-!
# Prime-block error estimates for the simultaneous sieve
-/

noncomputable section
namespace A211384Wide.Triple
open Finset
set_option maxHeartbeats 2500000

theorem density_nonneg {T : Finset ℕ} (ht : valid T) :
    0≤density T := by
  refine Finset.prod_nonneg (fun q hq => sub_nonneg.mpr (div_le_one_of_le₀ ?_ (by positivity)))
  exact_mod_cast le_trans (by decide : 3≤5) (ht q hq).2

theorem density_le_one (T : Finset ℕ) (ht : valid T) : density T≤1 := by
  refine Finset.prod_le_one₀ (fun q hq => sub_nonneg.mpr
    (div_le_one_of_le₀ (by exact_mod_cast le_trans (by decide : 3≤5) (ht q hq).2) (by positivity)))
    (fun _ _ => sub_le_self _ (by positivity))

theorem inflation_ge_one (T : Finset ℕ) : 1≤ inflation T :=
  Finset.one_le_prod₀ (fun _ _ => le_add_of_nonneg_right (by positivity))

theorem inflation_bound {T : Finset ℕ} (ht : (∑ q ∈ T, 1/(q:ℝ)) ≤ 4) :
    inflation T≤2^51 := by
  have h : (∑ q ∈ T, 8/(q:ℝ)) ≤ 32 := by
    have h₀ := mul_le_mul_of_nonneg_left ht (show (0:ℝ)≤8 by norm_num)
    simpa only [Finset.mul_sum,←mul_div_assoc,mul_one,show (8:ℝ)*4=32 by norm_num] using h₀
  calc
    inflation T ≤ ∏ q ∈ T, Real.exp (8/(q:ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
      intro q _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp (∑ q ∈ T, 8/(q:ℝ)) := (Real.exp_sum ..).symm
    _ ≤ Real.exp 32 := Real.exp_le_exp.mpr h
    _ = Real.exp 1 ^ 32 := by rw [←Real.exp_nat_mul]; norm_num
    _ ≤ (3:ℝ)^32 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    _ ≤ _ := by norm_num

theorem density_inflation {T : Finset ℕ} (ht : valid T) :
    1≤density T*inflation T := by
  unfold density inflation
  rw [←prod_mul_distrib]
  apply Finset.one_le_prod₀
  intro q hq
  have h : (5:ℝ)≤q := by exact_mod_cast (ht q hq).2
  field_simp
  nlinarith

theorem main_nonneg {S : Finset ℕ} (hs : valid S) (w d : ℕ) : 0≤main w d S :=
  mul_nonneg (by positivity) (density_nonneg hs)

theorem main_union {S T : Finset ℕ} (h : Disjoint S T) (w d : ℕ) :
    main w d (S∪T)=main w d S*density T := by
  unfold main density
  rw [prod_union h,mul_assoc]

private theorem trivial_error {S T : Finset ℕ} {i w d r : ℕ} {ε E : ℝ}
    (hg : good i w S ε E) (hs : valid S) (ht : valid T)
    (hd : Disjoint S T) (hr : Sieve.regular (S∪T) d) (he : 0≤ε) (hE : 0≤E) :
    |err i w d r (S∪T)| ≤ (ε+2)*main w d S*inflation T + E := by
  have h₀ := main_nonneg hs w d
  have h₁ := density_nonneg ht
  have h₂ := density_le_one T ht
  have h₃ := count_mono (show S⊆S∪T from subset_union_left) i w d r
  have h₄ := (abs_le.mp (hg d r (Sieve.regular_left hr))).2
  have h₅ := mul_le_mul_of_nonneg_left (inflation_ge_one T)
    (show 0≤(ε+2)*main w d S by positivity)
  have h₆ := count_nonneg i w d r (S∪T)
  unfold err at *
  rw [main_union hd]
  apply abs_le.mpr
  constructor
  · linarith only [h₀,hE,h₅,h₆,mul_nonneg h₀ he,mul_le_mul_of_nonneg_left h₂ h₀]
  linarith only [h₀,h₃,h₄,h₅,mul_nonneg h₀ h₁]

private theorem add_error {m : ℕ} {ε E u g q t : ℝ}
    (he : 0≤ε) (hE : 0≤E) (hu : 0≤u) (hg : 0≤g) (hq : 0≤q) (ht : 0≤t) :
    ((ε+2*(1/2)^ (m+1))*u*g + E*(1+3*t)^(m+1)) +
    3*((ε+2*(1/2)^m)*(u/q)*g + E*(1+3*t)^m)
      ≤ (ε+2*(1/2)^(m+1))*u*((1+8/q)*g) + E*(1+3*(t+1))^(m+1) := by
  have h₀ : E*(1+3*t)^(m+1)+3*(E*(1+3*t)^m) ≤ E*(1+3*(t+1))^(m+1) := by
    rw [pow_succ,pow_succ (1+3*(t+1))]
    have h₁ := pow_le_pow_left₀ (by positivity : 0≤1+3*t) (show 1+3*t≤1+3*(t+1) by linarith) m
    have h₂ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₁ (show 0≤1+3*(t+1) by positivity)) hE
    linarith only [h₂]
  have h₁ := mul_nonneg (mul_nonneg (mul_nonneg he hu) hg) (inv_nonneg.mpr hq)
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg
    (show (0:ℝ)≤(1/2)^m by positivity) hu) hg) (inv_nonneg.mpr hq)
  simp only [div_eq_mul_inv] at *
  rw [pow_succ (1* (2:ℝ)⁻¹)]
  linarith only [h₀,h₁,h₂]

private theorem abs_three {x y z t a b : ℝ} (hx : |x|≤a) (hy : |y|≤b) (hz : |z|≤b)
    (ht : |t|≤b) : |x-y-z-t|≤a+3*b := by
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hx,abs_le.mp hy,abs_le.mp hz,abs_le.mp ht]

theorem extend {S T : Finset ℕ} {i w : ℕ} {ε E : ℝ}
    (hg : good i w S ε E) (hs : valid S) (ht : valid T)
    (hd : Disjoint S T) (he : 0≤ε) (hE : 0≤E)
    (m d r : ℕ) (hr : Sieve.regular (S∪T) d) :
    |err i w d r (S∪T)| ≤ (ε+2*(1/2)^m)*main w d S*inflation T+E*(1+3*(T.card:ℝ))^m := by
  induction T using Finset.induction_on generalizing d m r with
  | empty =>
    rw [union_empty] at hr ⊢
    have h₀ := main_nonneg hs w d
    simp only [inflation,prod_empty,mul_one,card_empty, Nat.cast_zero, mul_zero,add_zero,one_pow]
    exact (hg d r hr).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h₀) _)
  | @insert q T hq ih =>
    cases m with
    | zero => simpa using trivial_error (r:=r) hg hs ht hd hr he hE
    | succ m =>
      obtain ⟨hqS,hD⟩ := disjoint_insert_right.mp hd
      have hp := ht q (mem_insert_self ..)
      have hT : valid T := fun r h => ht r (mem_insert_of_mem h)
      have hq' : q∉S∪T := by simp [hqS,hq]
      have h₀ : valid (S∪T) := by
        intro r hr
        exact (mem_union.mp hr).elim (hs r) (hT r)
      rw [union_insert] at hr ⊢
      obtain ⟨h₁,h₂⟩ := Sieve.regular_insert hr
      have h₃ := Sieve.regular_mul h₁ hp.1 hq' (fun _ h => (h₀ _ h).1)
      obtain ⟨a,b,c,h⟩ := err_insert hq' hp.2 h₂ i w r
      rw [h,card_insert_of_notMem hq,Nat.cast_add,Nat.cast_one]
      refine (abs_three (ih hT hD (m+1) d r h₁) (ih hT hD m (d*q) a h₃)
        (ih hT hD m (d*q) b h₃) (ih hT hD m (d*q) c h₃)).trans ?_
      have h₄ : main w (d*q) S = main w d S /q := by
        unfold main
        rw [Nat.cast_mul,←div_div,div_mul_eq_mul_div]
      rw [h₄,show inflation (insert q T)=(1+8/(q:ℝ))*inflation T by
        unfold inflation;rw [prod_insert hq]]
      exact add_error he hE (main_nonneg hs w d) (le_trans zero_le_one (inflation_ge_one T))
        (by positivity) (by positivity)

theorem block {S T : Finset ℕ} {i w : ℕ} {ε E : ℝ}
    (hg : good i w S ε E) (hs : valid S) (ht : valid T)
    (hd : Disjoint S T) (he : 0≤ε) (hE : 0≤E)
    (ht' : (∑ q∈T, 1/(q:ℝ))≤4) (m : ℕ) :
    good i w (S∪T) ((ε+2*(1/2)^m)*(2^51)^2) (E*(1+3*(T.card:ℝ))^m) := by
  intro d r hr
  refine (extend hg hs ht hd he hE m d r hr).trans (add_le_add_left ?_ _)
  rw [main_union hd]
  have h₀ := density_nonneg ht
  have h₁ := inflation_bound ht'
  have h₂ : 1≤density T*(2^51) := (density_inflation ht).trans
    (mul_le_mul_of_nonneg_left h₁ h₀)
  have h₃ : inflation T ≤ (2^51)^2*density T := h₁.trans (by linarith only [h₂])
  have h₄ := main_nonneg hs w d
  apply le_trans (mul_le_mul_of_nonneg_left h₃ (show 0≤(ε+2*(1/2)^m)*main w d S by positivity))
  exact le_of_eq (by ring)

#print axioms block
end A211384Wide.Triple
