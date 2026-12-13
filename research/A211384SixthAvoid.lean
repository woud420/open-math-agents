import A211384SixthField
import A211384SixthTaylor

/-!
# Avoidance of every fixed rational hyperplane

In the sixth-power regime suppose H tends to infinity and A and B
are fixed. Then a homogeneous form of degree at most six in C,F,
plus a rational multiple of L, cannot vanish infinitely often.
This is the nondegeneracy condition for the linear form estimates.
-/

namespace A211384Sixth
open Polynomial Filter Topology
set_option maxHeartbeats 2100000

private theorem minimal {A B : ℕ} {α : ℝ} {P : ℚ[X]} (ha : 0<A) (hb : 0<B)
    (h₂ : ∀ t : ℕ, A*B≠t^2) (h₃ : ∀ t : ℕ, A^2*B≠t^3)
    (hα : α^6=(B:ℝ)/A)
    (hp : aeval α P=0) (hg : P.natDegree ≤ 6) :
    ∃ q : ℚ, P=(X^6-C ((B:ℚ)/A))*C q := by
  let f := X^6-C ((B:ℚ)/A)
  have h₀ : aeval α f=0 := by simp [f,hα]
  have h₁ : f=minpoly ℚ α := minpoly.eq_of_irreducible_of_monic
    (irreducible_twists ha hb h₂ h₃).1 h₀ (monic_X_pow_sub_C _ (by decide))
  have h₄ : f ∣ P := by rw [h₁];exact minpoly.dvd ℚ α hp
  obtain ⟨Q,hQ⟩ := h₄
  have h₅ : Q.natDegree=0 := by
    by_cases hz : Q=0
    · simp [hz]
    rw [hQ,natDegree_mul (irreducible_twists ha hb h₂ h₃).1.ne_zero hz,
      natDegree_X_pow_sub_C] at hg
    omega
  exact ⟨Q.coeff 0,hQ.trans (congrArg (f*·) (eq_C_of_natDegree_eq_zero h₅))⟩

private theorem hyperplane {A B : ℕ} {α : ℝ} {P : ℚ[X]} {r : ℚ}
    (ha : 0<A) (hb : 0<B)
    (h₂ : ∀ t : ℕ, A*B≠t^2) (h₃ : ∀ t : ℕ, A^2*B≠t^3)
    (hα : α^6=(B:ℝ)/A) (hg : P.natDegree ≤ 6)
    (hn : P ≠ 0 ∨ r ≠ 0) :
    ∀ {ι : Type} {l : Filter ι} {x y z : ι → ℝ},
      Tendsto x l (𝓝 α) → Tendsto y l (𝓝 0) → Tendsto z l atTop →
      ∀ᶠ i in l, 0<y i → (A:ℝ)*(x i)^6-B=y i*z i → aeval (x i) P+(r:ℝ)*y i ≠ 0 := by
  intro ι l x y z hx hy hz
  by_cases h : aeval α P=0
  · obtain ⟨q,hq⟩ := minimal ha hb h₂ h₃ hα h hg
    have h₀ : 0<(A:ℝ) := by positivity
    by_cases hq₀ : q=0
    · have hr : r≠0 := hn.resolve_left (by simp [hq,hq₀])
      filter_upwards with i
      intro hi _
      simp [hq,hq₀,hr,hi.ne']
    have hq₁ : (q:ℝ)≠0 := by exact_mod_cast hq₀
    filter_upwards [hz.eventually (eventually_gt_atTop (-(A:ℝ)*r/q))] with i hi
    intro hy₀ hxy he
    rw [hq,map_mul,map_sub,map_pow,aeval_X,aeval_C,aeval_C] at he
    simp only [eq_ratCast,Rat.cast_div,Rat.cast_natCast] at he
    have h₁ : z i=-(A:ℝ)*r/q := by
      apply (eq_div_iff hq₁).mpr
      apply mul_left_cancel₀ hy₀.ne'
      field_simp at he
      nlinarith only [he,congrArg ((q:ℝ)*·) hxy]
    exact hi.ne' h₁
  have h₀ : Tendsto (fun i => aeval (x i) P+(r:ℝ)*y i) l (𝓝 (aeval α P)) := by
    have hc : Continuous fun t : ℝ => aeval t P := P.continuous_aeval
    simpa using ((hc.continuousAt.tendsto.comp hx).add (hy.const_mul (r:ℝ)))
  filter_upwards [h₀.eventually (eventually_ne_nhds h)] with i hi
  exact fun _ _ => hi


private theorem ratio_bounds {A B H D L c f α : ℝ}
    (ha : 0<A) (hb : 0<B) (hc : 0<c) (hf : 0<f)
    (hh : 4 ≤ H) (hd : 0≤D) (hl : 0<L) (hD : D≤L)
    (hα : 0<α) (hα' : α^6=B/A)
    (h₁ : A*c^6+2*D=B*f^6+H*L) (h₂ : A*c^6+B*f^6+H*D=H^2*L) :
    0 ≤ c/f-α ∧ c/f-α ≤ 4*α/H ∧ 0<L/f^6 ∧ L/f^6 ≤ (128*B)/H ∧
    H-2 ≤ H-2*D/L ∧ A*(c/f)^6-B=(L/f^6)*(H-2*D/L) := by
  have hH : 0<H := by linarith
  have h₀ : B*f^6=A*(α*f)^6 := by rw [mul_pow,hα'];field_simp
  have h₃ : B*f^6 ≤ A*c^6 := by
    nlinarith only [h₁,hD,mul_le_mul_of_nonneg_right hh hl.le,hl]
  have h₄ : 0 ≤ c-α*f := by
    apply sub_nonneg.mpr
    by_contra! h
    exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hc.le (by decide : 6≠0)) ha).not_ge (h₀ ▸ h₃)
  have h₅ : H*(c-α*f) ≤ 2*c := by
    have h₇ : H*(c^6-(α*f)^6) ≤ c^6+(α*f)^6 := by
      apply le_of_mul_le_mul_left _ ha
      rw [h₀] at h₁ h₂
      nlinarith only [h₂,congrArg (H*·) h₁,mul_nonneg hH.le hd]
    have h₈ : (α*f)^6 ≤ c^6 :=
      pow_le_pow_left₀ (by positivity) (sub_nonneg.mp h₄) 6
    have h₉ : (c-α*f)*c^5 ≤ c^6-(α*f)^6 := by
      have h₁₀ := pow_le_pow_left₀ (by positivity : 0≤α*f) (sub_nonneg.mp h₄) 5
      nlinarith only [mul_le_mul_of_nonneg_left h₁₀ (by positivity : 0≤α*f)]
    apply le_of_mul_le_mul_right _ (pow_pos hc 5)
    nlinarith only [mul_le_mul_of_nonneg_left h₉ hH.le,h₇,h₈]
  have h₆ : c≤2*α*f := by nlinarith only [h₅,mul_le_mul_of_nonneg_right hh h₄]
  have h₇ : L/f^6 ≤ 128*B/H := by
    have h₈ : A*c^6≤64*(B*f^6) := by
      have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le h₆ 6) ha.le
      rw [h₀]
      nlinarith only [hpow]
    have h₉ : H*L ≤ 128*B*f^6 := by
      have ht := mul_le_mul_of_nonneg_left hD hH.le
      have ht' := mul_le_mul_of_nonneg_right hh (show 0≤H*L by positivity)
      nlinarith only [h₂,h₈,ht,ht',show 0≤B*f^6 by positivity]
    field_simp
    nlinarith only [h₉]
  refine ⟨?_,?_,by positivity,h₇,?_,?_⟩
  · exact sub_nonneg.mpr ((le_div_iff₀ hf).mpr (by linarith only [h₄]))
  · field_simp
    nlinarith only [h₅,h₆]
  · field_simp
    linarith only [hD]
  · field_simp
    nlinarith only [h₁]


/-- Along a sequence of solutions of unbounded height with fixed twists,
    every nonzero rational linear form on the seven sextic monomials
    and the extra coordinate L eventually stays nonzero. -/
theorem avoid {ι : Type} {l : Filter ι} {A B : ℕ}
    {H D L c f : ι → ℝ} {α : ℝ}
    (ha : 0<A) (hb : 0<B)
    (h₂ : ∀ t : ℕ, A*B≠t^2) (h₃ : ∀ t : ℕ, A^2*B≠t^3)
    (hα : 0<α) (hα' : α^6=(B:ℝ)/A)
    (ht : Tendsto H l atTop)
    (hs : ∀ᶠ i in l,
      0<c i ∧ 0<f i ∧ 0≤D i ∧ 0<L i ∧ D i ≤ L i ∧
      A*(c i)^6+2*D i=B*(f i)^6+H i*L i ∧
      A*(c i)^6+B*(f i)^6+H i*D i=(H i)^2*L i)
    (P : ℚ[X]) (r : ℚ) (hg : P.natDegree ≤ 6) (hn : P ≠ 0 ∨ r ≠ 0) :
    ∀ᶠ i in l, aeval (c i/f i) P * (f i)^6 + (r:ℝ)*L i ≠ 0 := by
  let x := fun i => c i/f i
  let y := fun i => L i/(f i)^6
  let z := fun i => H i-2*D i/L i
  have hbds : ∀ᶠ i in l, 0≤x i-α ∧ x i-α ≤ 4*α/H i ∧
      0<y i ∧ y i ≤ (128*B:ℝ)/H i ∧ H i-2 ≤ z i ∧
      (A:ℝ)*(x i)^6-B=y i*z i := by
    filter_upwards [ht.eventually (eventually_ge_atTop 4),hs] with i hh h
    obtain ⟨hc,hf,hd,hl,hD,he,hw⟩ := h
    exact ratio_bounds (by positivity) (by positivity) hc hf hh hd hl hD hα hα' he hw
  have hx : Tendsto x l (𝓝 α) := by
    have he : Tendsto (fun i => x i-α) l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop ht) (hbds.mono (fun _ h => h.1)) (hbds.mono (fun _ h => h.2.1))
    simpa using he.add_const α
  have hy : Tendsto y l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop ht) (hbds.mono (fun _ h => h.2.2.1.le))
      (hbds.mono (fun _ h => h.2.2.2.1))
  have hz : Tendsto z l atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [ht.eventually (eventually_ge_atTop (b+2)),hbds] with i h₁ h
    exact le_trans (by linarith only [h₁]) h.2.2.2.2.1
  filter_upwards [hyperplane ha hb h₂ h₃ hα' hg hn hx hy hz,hbds,hs] with i hp h h₁
  intro he
  apply hp h.2.2.1 h.2.2.2.2.2
  unfold x y
  have hf := h₁.2.1
  field_simp
  nlinarith only [he]

end A211384Sixth
