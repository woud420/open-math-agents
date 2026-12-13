import A211384SixthRows

/-!
# An unconditional local determinant theorem

All critical points with one pair of twists and
Q^5000 ≤ H ≤ Q^5005 lie in a single rational hyperplane.
No subspace theorem is used. Apply the eight simultaneous estimates
to the determinant of any eight integral points.
-/

namespace A211384Sixth
open Matrix Finset Equiv
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 30000

private theorem det_bound {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : n → ℝ) (h : ∀ i j, |A i j| ≤ b i) :
    |A.det| ≤ (Nat.factorial (Fintype.card n):ℝ) * ∏ i, b i := by
  let abv : AbsoluteValue ℝ ℝ := AbsoluteValue.abs
  change abv A.det ≤ _
  calc
    _ = abv (∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i) := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, abv (Perm.sign σ • ∏ i, A (σ i) i) := abv.sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, abv (A (σ i) i) := by
      simp only [abv.map_units_int_smul,abv.map_prod]
    _ ≤ ∑ _σ : Perm n, ∏ i, b i := by
      apply sum_le_sum
      intro σ _
      rw [←Equiv.prod_comp σ b]
      exact Finset.prod_le_prod (fun _ _ => abv.nonneg _) (fun _ _ => h _ _)
    _ = _ := by simp [Fintype.card_perm]

private theorem determinant {Q A B : ℕ} {α : ℝ}
    (ha : 0<A) (hb : 0<B) (hα : 0<α) (hα' : α^6=(B:ℝ)/A)
    (hq : 2≤Q) (Z : Matrix (Fin 8) (Fin 8) ℤ)
    (h : ∀ i : Fin 8, ∃ H X D L c f : ℕ,
      Q^5000≤H ∧ H≤Q^5005 ∧ Critical A B H X D L c f ∧
      ∀ j, Z j i=coordinates c f L j) : Z.det=0 := by
  let T := (forms A α) * Z.map (Int.castRingHom ℝ)
  have h₀ : ∀ i j, |T i j| ≤ rowBound Q i := by
    intro i j
    obtain ⟨H,X,D,L,c,f,hl,hu,hp,hz⟩ := h j
    unfold T
    simp only [Matrix.mul_apply,Matrix.map_apply,Int.coe_castRingHom,hz]
    exact rows ha hb hα hα' hq hl hu hp i
  have h₁ := det_bound T (rowBound Q) h₀
  have hq₀ : 2≤(Q:ℝ) := by exact_mod_cast hq
  have hq₁ : 0<(Q:ℝ) := by linarith
  rw [row_product hq₁,Fintype.card_fin] at h₁
  have h₂ : 40320 < (Q:ℝ)^51 := by
    exact lt_of_lt_of_le (by norm_num : (40320:ℝ)<2^51)
      (pow_le_pow_left₀ (by norm_num) hq₀ _)
  have h₃ : |T.det| < 1 := by
    apply h₁.trans_lt
    rw [←mul_div_assoc,div_lt_iff₀ (pow_pos hq₁ 51)]
    norm_num [Nat.factorial]
    exact h₂
  have h₄ : T.det=4*(Z.det:ℝ) := by
    unfold T
    rw [Matrix.det_mul,forms_det]
    exact congrArg (4*·) ((Int.castRingHom ℝ).map_det Z).symm
  rw [h₄,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at h₃
  have h₅ : |(Z.det:ℝ)| < 1 := by linarith only [h₃]
  have h₆ : |Z.det| < 1 := by exact_mod_cast h₅
  rw [abs_lt] at h₆
  omega


private def castRat (z : Fin 8 → ℤ) : Fin 8 → ℚ := fun i => z i

private theorem proper {S : Set (Fin 8 → ℤ)}
    (h : ∀ Z : Matrix (Fin 8) (Fin 8) ℤ, (∀ i, Z.col i ∈ S) → Z.det=0) :
    Submodule.span ℚ (castRat '' S) < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  have h₁ := Submodule.exists_fun_fin_finrank_span_eq ℚ (castRat '' S)
  rw [he,finrank_top,Module.finrank_pi,Fintype.card_fin] at h₁
  obtain ⟨f,hf,_,hi⟩ := h₁
  choose z hz hz' using hf
  let Z : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => z j i
  have h₂ : Z.det=0 := h Z hz
  let W := (Int.castRingHom ℚ).mapMatrix Z
  have h₃ : W.col=f := funext hz'
  have h₄ : W.det=0 := by
    unfold W
    rw [←RingHom.map_det,h₂,map_zero]
  have h₅ : IsUnit W :=
    Matrix.linearIndependent_cols_iff_isUnit.mp (by rwa [h₃])
  exact (W.isUnit_iff_isUnit_det.mp h₅).ne_zero h₄

private theorem covector {S : Set (Fin 8 → ℤ)}
    (h : Submodule.span ℚ (castRat '' S) < ⊤) :
    ∃ v : Fin 8 → ℚ, v≠0 ∧ ∀ z∈S, linearValue v z=0 := by
  obtain ⟨g,hg,hg'⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top h inferInstance
  let v := fun i => g (Pi.single i 1)
  have h₁ : ∀ x : Fin 8 → ℚ, g x=∑ i, v i*x i := by
    intro x
    have he : x=∑ i, x i • (Pi.single i 1 : Fin 8 → ℚ) := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [he,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
  have h₂ : v≠0 := by
    intro he
    apply hg
    ext x
    simp [h₁,he]
  refine ⟨v,h₂,?_⟩
  intro z hz
  have h₃ : g (castRat z)=0 := by
    rw [←Submodule.mem_bot ℚ,←hg',Submodule.mem_map]
    exact ⟨_,Submodule.subset_span (Set.mem_image_of_mem castRat hz),rfl⟩
  rw [h₁] at h₃
  have h₄ := congrArg (fun t : ℚ => (t:ℝ)) h₃
  simpa [linearValue,castRat] using h₄

theorem local_hyperplane {Q A B : ℕ} (ha : 0<A) (hb : 0<B) (hq : 2≤Q) :
    ∃ v : Fin 8 → ℚ, v≠0 ∧
      ∀ H X D L c f, Q^5000≤H → H≤Q^5005 → Critical A B H X D L c f →
        linearValue v (coordinates c f L)=0 := by
  obtain ⟨α,hα,hα'⟩ : ∃ α : ℝ, 0<α ∧ α^6=(B:ℝ)/A := by
    let b := (B:ℝ)/A
    have hb' : 0<b := by unfold b;positivity
    refine ⟨b^((6:ℝ)⁻¹),by positivity,?_⟩
    simpa using Real.rpow_inv_natCast_pow hb'.le (by decide : 6 ≠ 0)
  let S := {z : Fin 8 → ℤ | ∃ H X D L c f : ℕ,
    Q^5000≤H ∧ H≤Q^5005 ∧ Critical A B H X D L c f ∧ z=coordinates c f L}
  have ht : Submodule.span ℚ (castRat '' S) < ⊤ := by
    apply proper
    intro Z hZ
    apply determinant ha hb hα hα' hq
    intro i
    obtain ⟨H,X,D,L,c,f,hl,hu,hp,he⟩ := hZ i
    exact ⟨H,X,D,L,c,f,hl,hu,hp,congrFun he⟩
  obtain ⟨v,hv,h⟩ := covector ht
  exact ⟨v,hv,fun H X D L c f hl hu hp => h _ ⟨H,X,D,L,c,f,hl,hu,hp,rfl⟩⟩

end A211384Sixth
