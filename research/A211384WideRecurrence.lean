import A211384WideCount

/-!
# A truncated inclusion-exclusion bound for one prime block

The recursion depth m counts times a new prime is included in d.
At depth zero use only monotonicity. At each higher depth, the
absolute error grows polynomially in the block cardinality and
the relative error is controlled by a product over the block.
-/

noncomputable section
namespace A211384Wide.Sieve
open Finset
set_option maxHeartbeats 2000000

private theorem trivial_error {S T : Finset ℕ} {i w d : ℕ} {ε E : ℝ}
    (hg : good i w S ε E) (hs : ∀ q∈S, Nat.Prime q) (ht : ∀ q∈T, Nat.Prime q)
    (hd : Disjoint S T) (hr : regular (S∪T) d) (he : 0≤ε) (hE : 0≤E) :
    |err i w d (S∪T)| ≤ (ε+2)*main w d S*inflation T + E := by
  have h₀ := main_nonneg hs w d
  have h₁ := density_nonneg ht
  have h₂ := density_le_one T ht
  have h₃ := count_mono (show S⊆S∪T from subset_union_left) i w d
  have h₄ := (abs_le.mp (hg d (regular_left hr))).2
  have h₅ := mul_le_mul_of_nonneg_left (inflation_ge_one T)
    (show 0≤(ε+2)*main w d S by positivity)
  have h₆ := count_nonneg i w d (S∪T)
  unfold err at *
  rw [main_union hd]
  apply abs_le.mpr
  constructor
  · linarith only [h₀,hE,h₅,h₆,mul_nonneg h₀ he,mul_le_mul_of_nonneg_left h₂ h₀]
  linarith only [h₀,h₃,h₄,h₅,mul_nonneg h₀ h₁]

private theorem add_error {m : ℕ} {ε E u g q t : ℝ}
    (he : 0≤ε) (hE : 0≤E) (hu : 0≤u) (hg : 0≤g) (hq : 0≤q) (ht : 0≤t) :
    ((ε+2*(1/2)^ (m+1))*u*g + E*(1+t)^(m+1)) +
    ((ε+2*(1/2)^m)*(u/q)*g + E*(1+t)^m)
      ≤ (ε+2*(1/2)^(m+1))*u*((1+2/q)*g) + E*(1+(t+1))^(m+1) := by
  have h₀ : E*(1+t)^(m+1)+E*(1+t)^m ≤ E*(1+(t+1))^(m+1) := by
    rw [pow_succ,pow_succ (1+(t+1))]
    have h₁ := pow_le_pow_left₀ (by positivity : 0≤1+t) (show 1+t≤1+(t+1) by linarith) m
    have h₂ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₁ (show 0≤1+(t+1) by positivity)) hE
    linarith only [h₂]
  have h₁ := mul_nonneg (mul_nonneg (mul_nonneg he hu) hg) (inv_nonneg.mpr hq)
  simp only [div_eq_mul_inv] at *
  rw [pow_succ (1* (2:ℝ)⁻¹)]
  linarith only [h₀,h₁]

theorem extend {S T : Finset ℕ} {i w : ℕ} {ε E : ℝ}
    (hg : good i w S ε E) (hs : ∀ q∈S, Nat.Prime q) (ht : ∀ q∈T, Nat.Prime q)
    (hd : Disjoint S T) (he : 0≤ε) (hE : 0≤E)
    (m d : ℕ) (hr : regular (S∪T) d) :
    |err i w d (S∪T)| ≤ (ε+2*(1/2)^m)*main w d S*inflation T+E*(1+(T.card:ℝ))^m := by
  induction T using Finset.induction_on generalizing d m with
  | empty =>
    rw [union_empty] at hr ⊢
    have h₀ := main_nonneg hs w d
    simp only [inflation,prod_empty,mul_one,card_empty, Nat.cast_zero, add_zero,one_pow]
    exact (hg d hr).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h₀) _)
  | @insert q T hq ih =>
    cases m with
    | zero => simpa using trivial_error hg hs ht hd hr he hE
    | succ m =>
      obtain ⟨hqS,hD⟩ := disjoint_insert_right.mp hd
      have hp := ht q (mem_insert_self ..)
      have hT : ∀ r∈T, Nat.Prime r := fun r h => ht r (mem_insert_of_mem h)
      have hq' : q∉S∪T := by simp [hqS,hq]
      have h₀ : ∀ r∈S∪T, Nat.Prime r := by
        intro r hr
        exact (mem_union.mp hr).elim (hs r) (hT r)
      rw [union_insert] at hr ⊢
      obtain ⟨h₁,h₂⟩ := regular_insert hr
      have h₃ := regular_mul h₁ hp hq' h₀
      rw [err_insert hq' h₂,card_insert_of_notMem hq,Nat.cast_add,Nat.cast_one]
      refine (abs_sub ..).trans ((add_le_add (ih hT hD (m+1) d h₁) (ih hT hD m (d*q) h₃)).trans ?_)
      have h₄ : main w (d*q) S = main w d S /q := by
        unfold main
        rw [Nat.cast_mul,←div_div,div_mul_eq_mul_div]
      rw [h₄,show inflation (insert q T)=(1+2/(q:ℝ))*inflation T by
        unfold inflation;rw [prod_insert hq]]
      exact add_error he hE (main_nonneg hs w d) (le_trans zero_le_one (inflation_ge_one T))
        (by positivity) (by positivity)

theorem block {S T : Finset ℕ} {i w : ℕ} {ε E : ℝ}
    (hg : good i w S ε E) (hs : ∀ q∈S, Nat.Prime q) (ht : ∀ q∈T, Nat.Prime q)
    (hd : Disjoint S T) (he : 0≤ε) (hE : 0≤E)
    (ht' : (∑ q∈T, 1/(q:ℝ))≤4) (m : ℕ) :
    good i w (S∪T) ((ε+2*(1/2)^m)*8192^2) (E*(1+(T.card:ℝ))^m) := by
  intro d hr
  refine (extend hg hs ht hd he hE m d hr).trans (add_le_add_left ?_ _)
  rw [main_union hd]
  have h₀ := density_nonneg ht
  have h₁ := inflation_bound ht'
  have h₂ : 1≤density T*8192 := (density_inflation ht).trans
    (mul_le_mul_of_nonneg_left h₁ h₀)
  have h₃ : inflation T ≤ 8192^2*density T := h₁.trans (by linarith only [h₂])
  have h₄ := main_nonneg hs w d
  apply le_trans (mul_le_mul_of_nonneg_left h₃ (show 0≤(ε+2*(1/2)^m)*main w d S by positivity))
  exact le_of_eq (by ring)

#print axioms block
end A211384Wide.Sieve
