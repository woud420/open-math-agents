import A211384SixthMatrix

/-!
# Fixed rational hyperplanes in eight-dimensional form

The matrix formulation uses all eight coordinates directly. A rational
hyperplane is represented by a degree-six polynomial and one coefficient.
-/

namespace A211384Sixth
open Polynomial Filter Topology Finset
set_option maxHeartbeats 2500000

def linearValue (v : Fin 8 → ℚ) (z : Fin 8 → ℤ) : ℝ :=
   ∑ j : Fin 8, (v j : ℝ)*(z j : ℝ)

private noncomputable def coefs (v : Fin 8 → ℚ) : ℚ[X] :=
   ∑ j : Fin 7, C (v j.castSucc)*X^j.val

private theorem degree {v : Fin 8 → ℚ} : (coefs v).natDegree ≤ 6 := by
  unfold coefs
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_X_pow]
  omega

private theorem nonzero {v : Fin 8 → ℚ} (hv : v ≠ 0) :
    coefs v ≠ 0 ∨ v (Fin.last 7) ≠ 0 := by
  by_contra! hn
  apply hv
  ext j
  induction j using Fin.lastCases with
  | last => exact hn.2
  | cast k =>
    have h : (coefs v).coeff k.val=v k.castSucc := by
      unfold coefs
      simp only [finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj]
      simp
    rw [hn.1] at h
    exact h.symm.trans (coeff_zero _)

private theorem recover {v : Fin 8 → ℚ} (c f L : ℕ) (hf : 0<f) :
    linearValue v (coordinates c f L) =
      aeval ((c:ℝ)/f) (coefs v) * (f:ℝ)^6 + (v (Fin.last 7):ℝ)*L := by
  unfold linearValue coefs
  rw [Fin.sum_univ_castSucc,map_sum,Finset.sum_mul]
  congr 1
  · apply sum_congr rfl
    intro j _
    have hj : j.val ≠ 7 := by omega
    simp only [coordinates,hj,ite_false,Fin.val_castSucc,map_mul,map_pow,
      aeval_C,aeval_X,eq_ratCast]
    push_cast
    rw [div_pow]
    have he : (f:ℝ)^6=(f:ℝ)^j.val*(f:ℝ)^(6-j.val) := by
      rw [←pow_add,Nat.add_sub_of_le (by omega)]
    rw [he]
    field_simp

theorem avoid_vector {ι : Type} {l : Filter ι} {A B : ℕ}
    {H D L c f : ι → ℕ} {α : ℝ}
    (ha : 0<A) (hb : 0<B)
    (h₂ : ∀ t : ℕ, A*B≠t^2) (h₃ : ∀ t : ℕ, A^2*B≠t^3)
    (hα : 0<α) (hα' : α^6=(B:ℝ)/A)
    (ht : Tendsto H l atTop)
    (hs : ∀ᶠ i in l,
      0<c i ∧ 0<f i ∧ 0<L i ∧ D i ≤ L i ∧
      A*(c i)^6+2*D i=B*(f i)^6+H i*L i ∧
      A*(c i)^6+B*(f i)^6+H i*D i=(H i)^2*L i)
    (v : Fin 8 → ℚ) (hv : v ≠ 0) :
    ∀ᶠ i in l, linearValue v (coordinates (c i) (f i) (L i)) ≠ 0 := by
  have hs' : ∀ᶠ i in l, 0 < (c i : ℝ) ∧ 0 < (f i : ℝ) ∧ 0 ≤ (D i : ℝ) ∧
      0 < (L i:ℝ) ∧ (D i:ℝ) ≤ L i ∧
      A*(c i:ℝ)^6+2*D i=B*(f i:ℝ)^6+(H i:ℝ)*L i ∧
      A*(c i:ℝ)^6+B*(f i:ℝ)^6+(H i:ℝ)*D i=(H i:ℝ)^2*L i := by
    filter_upwards [hs] with i h
    obtain ⟨hc,hf,hl,hd,he,hw⟩ := h
    exact ⟨by positivity,by positivity,by positivity,by positivity,
      by exact_mod_cast hd,by exact_mod_cast he,by exact_mod_cast hw⟩
  have he := avoid ha hb h₂ h₃ hα hα'
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht) hs'
    (coefs v) (v (Fin.last 7)) degree (nonzero hv)
  filter_upwards [he,hs] with i hi h
  rw [recover _ _ _ h.2.1]
  exact hi

end A211384Sixth
