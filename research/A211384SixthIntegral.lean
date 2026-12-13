import A211384SixthHeight

/-!
# Integral hyperplanes through the eight coordinates

The estimate also permits the coefficient of L to be H times larger
than any of the seven polynomial coefficients.
-/

namespace A211384Sixth
open Polynomial Finset
set_option maxHeartbeats 2500000

private noncomputable def coefs (v : Fin 8 → ℤ) : ℤ[X] :=
   ∑ j : Fin 7, C (v j.castSucc)*X^j.val

private theorem degree {v : Fin 8 → ℤ} : (coefs v).natDegree ≤ 6 := by
  unfold coefs
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_X_pow]
  omega

private theorem nonzero {v : Fin 8 → ℤ} (hv : v ≠ 0) :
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

private theorem recover {v : Fin 8 → ℤ} (c f L : ℕ) (hf : 0<f) :
    linearValue (fun i => (v i:ℚ)) (coordinates c f L) =
      aeval ((c:ℝ)/f) (coefs v) * (f:ℝ)^6 + (v (Fin.last 7):ℝ)*L := by
  unfold linearValue coefs
  rw [Fin.sum_univ_castSucc,map_sum,Finset.sum_mul]
  congr 1
  · apply sum_congr rfl
    intro j _
    have hj : j.val ≠ 7 := by omega
    simp only [coordinates,hj,ite_false,Fin.val_castSucc,map_mul,map_pow,
      map_intCast,aeval_X,eq_intCast]
    push_cast
    rw [div_pow]
    have he : (f:ℝ)^6=(f:ℝ)^j.val*(f:ℝ)^(6-j.val) := by
      rw [←pow_add,Nat.add_sub_of_le (by omega)]
    rw [he]
    field_simp


private theorem real_le {v : ℤ} {M : ℕ} (hm : v.natAbs ≤ M) : |(v:ℝ)| ≤ M := by
  exact_mod_cast (show |v| ≤ (M:ℤ) by
    simpa using (show (v.natAbs:ℤ) ≤ (M:ℤ) by exact_mod_cast hm))

private theorem coeff_le {v : Fin 8 → ℤ} {M : ℕ}
    (hu : ∀ i : Fin 7, (v i.castSucc).natAbs ≤ M) :
    ∀ i : ℕ, i≤6 → |((coefs v).coeff i:ℝ)| ≤ M := by
  intro i hi
  let j : Fin 7 := ⟨i,by omega⟩
  have h : (coefs v).coeff j.val=v j.castSucc := by
    unfold coefs
    simp only [finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj]
    simp
  change |((coefs v).coeff j.val:ℝ)| ≤ M
  rw [h]
  exact real_le (hu _)

theorem integral_height {A B H X D L c f M : ℕ}
    (ha : 0<A) (hb : 0<B) (hh : 4≤H) (p : Critical A B H X D L c f)
    (h₂ : ∀ t : ℕ, A*B≠t^2) (h₃ : ∀ t : ℕ, A^2*B≠t^3)
    (v : Fin 8 → ℤ) (hv : v≠0) (hm : ∀ i, (v i).natAbs ≤ M)
    (hz : linearValue (fun i => (v i:ℚ)) (coordinates c f L)=0) :
    H ≤ 100000000*(A*B)^6*M^6 := by
  have hl : 1≤M := by
    by_contra! hn
    apply hv
    ext i
    have h := hm i
    simp
    omega
  have hp := coeff_le (v:=v) (M:=M) (fun i => hm i.castSucc)
  rw [recover _ _ _ p.hf] at hz
  exact_mod_cast height ha hb hh p h₂ h₃ degree hp (real_le (hm _)) (by exact_mod_cast hl)
    hz (nonzero hv)


private theorem bounded_error {A B H X D L c f M : ℕ}
    (ha : 0<A) (hb : 0<B) (hh : 4≤H) (p : Critical A B H X D L c f)
    (h₂ : ∀ t : ℕ, A*B≠t^2) (h₃ : ∀ t : ℕ, A^2*B≠t^3)
    (v : Fin 8 → ℤ) (hm : ∀ i : Fin 7, (v i.castSucc).natAbs ≤ M)
    (hr : (v (Fin.last 7)).natAbs ≤ M*H)
    (hz : |linearValue (fun i => (v i:ℚ)) (coordinates c f L)| ≤ (M:ℝ)*D)
    (hH : 6400000000*(A*B)^6*M^6 < H) :
    (∀ x : ℝ, aeval x (coefs v)=(x^6-(B:ℝ)/A)*((coefs v).coeff 6:ℝ)) ∧
      ((coefs v).coeff 6=0 → coefs v=0) := by
  have hp : ∀ i : ℕ, i≤6 → |((coefs v).coeff i:ℝ)| ≤ 2*(M:ℝ) := by
    intro i hi
    exact (coeff_le hm i hi).trans (by linarith only [Nat.cast_nonneg (α:=ℝ) M])
  apply small_value ha hb hh p h₂ h₃ degree hp
  · have hr' : |(v (Fin.last 7):ℝ)| ≤ (M:ℝ)*H := by exact_mod_cast real_le hr
    rw [recover _ _ _ p.hf] at hz
    let y := aeval ((c:ℝ)/f) (coefs v)*(f:ℝ)^6
    let z := (v (Fin.last 7):ℝ)*L
    have h₀ : |y| ≤ |y+z|+|z| := by simpa using abs_sub (y+z) z
    have h₁ : |z| ≤ (M:ℝ)*H*L := by
      unfold z
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤(L:ℝ))]
      gcongr
    have hd : (D:ℝ)≤H*(L:ℝ) := by
      exact_mod_cast p.hl.trans (Nat.le_mul_of_pos_left L (by omega : 0<H))
    apply h₀.trans
    apply (add_le_add hz h₁).trans
    nlinarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0≤(M:ℝ))]
  rw [show 100000000*((A:ℝ)*B)^6*(2*M)^6=6400000000*((A:ℝ)*B)^6*M^6 by ring]
  exact_mod_cast hH

/-- A short sextic relation, allowing the coefficient of L to be as large
as MH and a residual error of MD, is forced by E−W=HL−2D. -/
theorem bounded_relation {A B H X D L c f M : ℕ}
    (ha : 0<A) (hb : 0<B) (hh : 4≤H) (p : Critical A B H X D L c f)
    (h₂ : ∀ t : ℕ, A*B≠t^2) (h₃ : ∀ t : ℕ, A^2*B≠t^3)
    (v : Fin 8 → ℤ) (hv : v≠0)
    (hm : ∀ i : Fin 7, (v i.castSucc).natAbs ≤ M)
    (hr : (v (Fin.last 7)).natAbs ≤ M*H)
    (hz : |linearValue (fun i => (v i:ℚ)) (coordinates c f L)| ≤ (M:ℝ)*D)
    (hH : 6400000000*(A*B)^6*M^6 < H) (hL : (A+2)*M*D < L) :
    ∃ m : ℤ, m≠0 ∧ m.natAbs≤M ∧ m*H+(A:ℤ)*v (Fin.last 7)=0 ∧
      (A:ℝ)*linearValue (fun i => (v i:ℚ)) (coordinates c f L)= -2*m*(D:ℝ) := by
  obtain ⟨h₀,h₁⟩ := bounded_error ha hb hh p h₂ h₃ v hm hr hz hH
  let m := (coefs v).coeff 6
  let r := v (Fin.last 7)
  let Z := linearValue (fun i => (v i:ℚ)) (coordinates c f L)
  have hf : 0<(f:ℝ) := by exact_mod_cast p.hf
  have h₂' : |(m:ℝ)| ≤ M := coeff_le hm 6 le_rfl
  have he : (A:ℝ)*c^6+2*D=B*(f:ℝ)^6+(H:ℝ)*L := by exact_mod_cast p.h₁
  have hs : ((m:ℝ)*H+(A:ℝ)*r)*L=(A:ℝ)*Z+2*m*(D:ℝ) := by
    unfold Z m r
    rw [recover _ _ _ p.hf,h₀,div_pow]
    field_simp
    linear_combination -((coefs v).coeff 6:ℝ)*he
  have h₃' : m*H+(A:ℤ)*r=0 := by
    by_contra h
    have h₄ : 1≤ |(m:ℝ)*H+(A:ℝ)*r| := by exact_mod_cast Int.one_le_abs h
    have h₅ : |(A:ℝ)*Z+2*m*(D:ℝ)| ≤ ((A:ℝ)+2)*M*D := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast,abs_of_pos (by norm_num : (0:ℝ)<2)]
      calc
        _ ≤ A*((M:ℝ)*D)+2*M*D := by gcongr
        _ = _ := by ring
    rw [←hs,abs_mul,Nat.abs_cast] at h₅
    have h₆ : ((A:ℝ)+2)*M*D < L := by exact_mod_cast hL
    nlinarith only [h₅,h₆,mul_le_mul_of_nonneg_right h₄ (by positivity : 0≤(L:ℝ))]
  have h₄' : m≠0 := by
    intro h
    rw [h,zero_mul,zero_add] at h₃'
    have h₅ : r=0 := (mul_eq_zero.mp h₃').resolve_left (by positivity)
    exact (nonzero hv).elim (fun h' => h' (h₁ h)) (fun h' => h' h₅)
  have h₅' : (m:ℝ)*H+(A:ℝ)*r=0 := by exact_mod_cast h₃'
  rw [h₅',zero_mul] at hs
  refine ⟨m,h₄',?_,h₃',?_⟩
  · have h : |m| ≤ (M:ℤ) := by exact_mod_cast h₂'
    exact_mod_cast (show (m.natAbs:ℤ) ≤ (M:ℤ) by simpa using h)
  change (A:ℝ)*Z=_
  linarith only [hs]


theorem weighted_height {A B H X D L c f M : ℕ}
    (ha : 0<A) (hb : 0<B) (hh : 4≤H) (p : Critical A B H X D L c f)
    (h₂ : ∀ t : ℕ, A*B≠t^2) (h₃ : ∀ t : ℕ, A^2*B≠t^3)
    (v : Fin 8 → ℤ) (hv : v≠0)
    (hm : ∀ i : Fin 7, (v i.castSucc).natAbs ≤ M)
    (hr : (v (Fin.last 7)).natAbs ≤ M*H)
    (hz : linearValue (fun i => (v i:ℚ)) (coordinates c f L)=0) :
    H ≤ 6400000000*(A*B)^6*M^6 ∨ L ≤ (A+2)*M*D := by
  by_contra! h
  obtain ⟨m,h₀,_,_,he⟩ := bounded_relation ha hb hh p h₂ h₃ v hv hm hr
    (by rw [hz,abs_zero];positivity) h.1 h.2
  rw [hz,mul_zero] at he
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-2:ℝ)≠0)
    (by exact_mod_cast h₀)) (by exact_mod_cast p.hd.ne')) he.symm

end A211384Sixth
