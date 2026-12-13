import A211384SixthSchmidt

/-!
# A Liouville estimate uniform in both twists

For α⁶=B/A and any integer polynomial P of degree at most six,
either P is proportional to T⁶−B/A or the resultant bounds |P(α)|
from below. All six conjugates have the same norm.
-/

namespace A211384Sixth
open Polynomial Finset
set_option maxHeartbeats 2600000

private noncomputable def base (A B : ℕ) : ℤ[X] := C (A:ℤ)*X^6-C (B:ℤ)

private theorem degree_base {A B : ℕ} (ha : 0<A) :
    (base A B).natDegree=6 := by
  unfold base
  rw [natDegree_sub_C,natDegree_C_mul (by positivity),natDegree_X_pow]

private theorem split_base {A B : ℕ} (ha : 0<A) :
    (base A B).map (Int.castRingHom ℚ) =
      C (A:ℚ)*(X^6-C ((B:ℚ)/A)) := by
  have hp : (A:ℚ) ≠0 := by positivity
  have h : C (B:ℚ)=C (A:ℚ)*C ((B:ℚ)/A) := by rw [←C_mul,mul_div_cancel₀ _ hp]
  simpa [base,mul_sub] using h

private theorem divides {A B : ℕ} {P : ℤ[X]} (ha : 0<A) (hb : 0<B)
    (h₂ : ∀ t : ℕ, A*B≠t^2) (h₃ : ∀ t : ℕ, A^2*B≠t^3)
    (hp : P.natDegree ≤ 6) (hz : (base A B).resultant P=0) :
    ∃ q : ℚ, P.map (Int.castRingHom ℚ)=(X^6-C ((B:ℚ)/A))*C q := by
  let φ := Int.castRingHom ℚ
  let f := X^6-C ((B:ℚ)/A)
  have hi : Function.Injective φ := Int.cast_injective
  have h₀ : ((base A B).map φ).resultant (P.map φ)=0 := by
    rw [natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi,
      resultant_map_map,hz,map_zero]
  have hir : Irreducible f := (irreducible_twists ha hb h₂ h₃).1
  have hd : f ∣ P.map φ := by
    by_contra hn
    have hu : IsUnit (C (A:ℚ)) := (isUnit_iff_ne_zero.mpr (by positivity : (A:ℚ)≠0)).map C
    have hc : IsCoprime ((base A B).map φ) (P.map φ) := by
      rw [split_base ha]
      exact (isCoprime_mul_unit_left_left hu _ _).mpr (hir.coprime_iff_not_dvd.mpr hn)
    exact resultant_ne_zero _ _ hc h₀
  obtain ⟨Q,hQ⟩ := hd
  have hg : Q.natDegree=0 := by
    by_cases h : Q=0
    · simp [h]
    have h₁ : (P.map φ).natDegree≤6 := natDegree_map_le.trans hp
    rw [hQ,natDegree_mul hir.ne_zero h,show f.natDegree=6 by
      unfold f;rw [natDegree_X_pow_sub_C]] at h₁
    omega
  exact ⟨Q.coeff 0,hQ.trans (congrArg (f*·) (eq_C_of_natDegree_eq_zero hg))⟩

private theorem evaluate {A B : ℕ} {P : ℤ[X]} {M : ℝ}
    (ha : 0<A) (hb : 0<B) (hp : P.natDegree ≤6)
    (hm : ∀ i : ℕ, i≤6 → ‖(P.coeff i:ℂ)‖ ≤ M)
    {x : ℂ} (hx : x ∈ ((base A B).map (Int.castRingHom ℂ)).roots) :
    ‖(P.map (Int.castRingHom ℂ)).eval x‖ ≤ 7*M*B := by
  have hx' := mem_roots'.mp hx
  have h₀ : (A:ℂ)*x^6=(B:ℂ) := by
    simpa [base,IsRoot.def,sub_eq_zero] using hx'.2
  have h₁ : (A:ℝ)*‖x‖^6=(B:ℝ) := by simpa using congrArg (fun z : ℂ => ‖z‖) h₀
  have hA : 1 ≤ (A:ℝ) := by exact_mod_cast ha
  have hB : 1 ≤ (B:ℝ) := by exact_mod_cast hb
  have h₂ : ‖x‖^6≤B := by nlinarith only [h₁,mul_le_mul_of_nonneg_right hA (show 0≤‖x‖^6 by positivity)]
  have hg : (P.map (Int.castRingHom ℂ)).natDegree<7 := by
    exact Nat.lt_succ_of_le (natDegree_map_le.trans hp)
  rw [eval_eq_sum_range' hg]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range 7, M*B := by
      apply sum_le_sum
      intro i hi
      have hi' : i≤6 := by simp only [mem_range] at hi;omega
      have hx₀ : ‖x‖^i ≤ (B:ℝ) := by
        rcases le_total ‖x‖ 1 with h|h
        · exact (pow_le_one₀ (norm_nonneg _) h).trans hB
        exact (pow_le_pow_right₀ h hi').trans h₂
      rw [norm_mul,norm_pow,coeff_map]
      exact mul_le_mul (hm i hi') hx₀ (by positivity) ((norm_nonneg _).trans (hm i hi'))
    _ = _ := by simp;ring


private theorem others {P : ℂ[X]} {s : Multiset ℂ} {K : ℝ} (h : ∀ z∈s, ‖P.eval z‖≤K)
    (hk : 0≤K) : ‖(s.map P.eval).prod‖ ≤ K^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul (h z (by simp)) (ih (fun w hw => h w (by simp [hw]))) (norm_nonneg _) hk


private theorem nonzero_result {A B : ℕ} {P : ℤ[X]} {M α : ℝ}
    (ha : 0<A) (hb : 0<B) (hp : P.natDegree ≤6) (hα : α^6=(B:ℝ)/A)
    (hm : ∀ i : ℕ, i≤6 → |(P.coeff i:ℝ)| ≤ M)
    (hz : (base A B).resultant P ≠ 0) :
    1 ≤ (A:ℝ)^6*(7*M*B)^5*|aeval α P| := by
  let φ := Int.castRingHom ℂ
  let f := (base A B).map φ
  let g := P.map φ
  let R := (base A B).resultant P
  have hi : Function.Injective φ := Int.cast_injective
  have hd : f.natDegree=6 := (natDegree_map_eq_of_injective hi _).trans (degree_base ha)
  have hs : f.Splits := IsAlgClosed.splits f
  have hk : f.leadingCoeff=(A:ℂ) := by
    unfold f
    rw [leadingCoeff_map_of_injective hi,←coeff_natDegree,degree_base ha]
    simp [base,φ]
  have he : φ R=f.leadingCoeff^P.natDegree*(f.roots.map g.eval).prod := by
    rw [←resultant_eq_prod_eval _ _ _ natDegree_map_le hs]
    unfold f R
    rw [natDegree_map_eq_of_injective hi,resultant_map_map]
  have hx : (α:ℂ)∈f.roots := by
    apply mem_roots'.mpr
    refine ⟨fun h => by rw [h,natDegree_zero] at hd;omega,?_⟩
    have he' : (A:ℂ)*(α:ℂ)^6=(B:ℂ) := by
      exact_mod_cast (show (A:ℝ)*α^6=(B:ℝ) by
        rw [hα,mul_div_cancel₀ _ (by positivity)])
    simpa [f,base,φ,IsRoot.def,sub_eq_zero] using he'
  obtain ⟨s,hr⟩ := Multiset.exists_cons_of_mem hx
  have hcard := hs.natDegree_eq_card_roots
  rw [hd,hr,Multiset.card_cons] at hcard
  have hm' : 0≤M := (abs_nonneg _).trans (hm 0 (by decide))
  have hs' : ‖(s.map g.eval).prod‖ ≤ (7*M*B)^5 := by
    apply le_trans _ (le_of_eq (congrArg (fun n : ℕ => (7*M*B)^n) (show s.card=5 by omega)))
    apply others _ (by positivity)
    intro z h
    have h' : z∈f.roots := by rw [hr];simp [h]
    exact evaluate ha hb hp (by simpa only [Complex.norm_intCast] using hm) h'
  have hR : 1≤ ‖φ R‖ := by
    change 1≤ ‖(R:ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hz
  have hg : ‖g.eval (α:ℂ)‖ = |aeval α P| := by
    unfold g
    rw [eval_map]
    change ‖aeval (algebraMap ℝ ℂ α) P‖=_
    rw [aeval_algebraMap_apply]
    simp
  have hA : 1≤(A:ℝ) := by exact_mod_cast ha
  rw [he,hk,hr,Multiset.map_cons,Multiset.prod_cons,norm_mul,norm_mul,hg,
    norm_pow,Complex.norm_natCast] at hR
  apply hR.trans
  rw [mul_right_comm _ ((7*M*B)^5),mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ hA hp) (mul_le_mul_of_nonneg_left hs' (abs_nonneg _))
    (by positivity) (by positivity)

/-- The only exceptional polynomials are rational multiples of the minimal polynomial. -/
theorem liouville {A B : ℕ} {P : ℤ[X]} {M α : ℝ}
    (ha : 0<A) (hb : 0<B)
    (h₂ : ∀ t : ℕ, A*B≠t^2) (h₃ : ∀ t : ℕ, A^2*B≠t^3)
    (hp : P.natDegree ≤6) (hα : α^6=(B:ℝ)/A)
    (hm : ∀ i : ℕ, i≤6 → |(P.coeff i:ℝ)| ≤ M) :
    (∀ x : ℝ, aeval x P=(x^6-(B:ℝ)/A)*(P.coeff 6:ℝ)) ∧ (P.coeff 6=0 → P=0) ∨
    1 ≤ (A:ℝ)^6*(7*M*B)^5*|aeval α P| := by
  by_cases hz : (base A B).resultant P=0
  · left
    obtain ⟨q,hq⟩ := divides ha hb h₂ h₃ hp hz
    have he : (P.coeff 6:ℚ) = q := by
      have h := congrArg (fun R : ℚ[X] => R.coeff 6) hq
      simpa [coeff_map,coeff_mul_C,coeff_C,coeff_X_pow] using h
    subst q
    constructor
    · intro x
      rw [←aeval_map_algebraMap ℚ]
      change aeval x (P.map (Int.castRingHom ℚ))=_
      rw [hq]
      simp
    intro h
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hq,h]
    simp
  exact Or.inr (nonzero_result ha hb hp hα hm hz)

end A211384Sixth
