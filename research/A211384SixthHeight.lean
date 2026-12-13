import A211384SixthLiouville

/-!
# An effective lower bound on the height of an integral hyperplane

The constants apply even when the two twists vary with the critical point.
-/

namespace A211384Sixth
open Polynomial Finset
set_option maxHeartbeats 2600000

private theorem powers {H x α : ℝ} (ha : 0≤α) (hx : α≤x)
    (hd : H*(x-α) ≤ 2*x) (j : ℕ) :
    H*(x^j-α^j) ≤ 2*j*x^j := by
  have h : 0≤x := ha.trans hx
  induction j with
  | zero => simp
  | succ j ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih h
    have h₂ := mul_le_mul hd (pow_le_pow_left₀ ha hx j) (by positivity) (by positivity)
    rw [pow_succ,pow_succ]
    push_cast
    nlinarith only [h₁,h₂]

private theorem variation {H x α M B : ℝ} {P : ℤ[X]} (hh : 0≤H)
    (ha : 0≤α) (hx : α≤x) (hd : H*(x-α) ≤ 2*x)
    (hb : 1≤B) (hu : x^6 ≤ 64*B) (hp : P.natDegree ≤ 6)
    (hm : ∀ i : ℕ, i≤6 → |(P.coeff i:ℝ)| ≤ M) :
    H*|aeval α P-aeval x P| ≤ 5376*M*B := by
  have h : 0≤x := ha.trans hx
  have hn : P.natDegree<7 := Nat.lt_succ_of_le hp
  have hm' : 0≤M := (abs_nonneg _).trans (hm 0 (by decide))
  rw [abs_sub_comm,aeval_eq_sum_range' hn,aeval_eq_sum_range' hn,←sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hh).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i ∈ range 7, 768*M*B := by
      apply sum_le_sum
      intro i hi
      have hi' : i≤6 := by simp only [mem_range] at hi;omega
      have hx₀ : x^i ≤ 64*B := by
        rcases le_total x 1 with h'|h'
        · exact (pow_le_one₀ h h').trans (by linarith)
        exact (pow_le_pow_right₀ h' hi').trans hu
      have h₁ : H*(x^i-α^i) ≤ 768*B := by
        calc
          _ ≤ 2*i*x^i := powers ha hx hd i
          _ ≤ 2*(6:ℝ)*(64*B) := by gcongr; exact_mod_cast hi'
          _ = _ := by ring
      rw [zsmul_eq_mul,zsmul_eq_mul,←mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hx i)),
        mul_left_comm]
      apply le_trans (mul_le_mul (hm i hi') h₁ (mul_nonneg hh
        (sub_nonneg.mpr (pow_le_pow_left₀ ha hx i))) hm')
      exact le_of_eq (by ring)
    _ = _ := by simp;ring

variable {A B H X D L c f : ℕ}

private theorem upper {P : ℤ[X]} {M α : ℝ}
    (ha : 0<A) (hb : 0<B) (hh : 4≤H) (p : Critical A B H X D L c f)
    (hα : 0<α) (hα' : α^6=(B:ℝ)/A)
    (hp : P.natDegree ≤ 6) (hm : ∀ i : ℕ, i≤6 → |(P.coeff i:ℝ)| ≤ M)
    (hz : |aeval ((c:ℝ)/f) P * (f:ℝ)^6| ≤ M*H*L) :
    (H:ℝ)*|aeval α P| ≤ 5632*M*B := by
  let x := (c:ℝ)/f
  have hm' := (abs_nonneg _).trans (hm 0 (by decide))
  have hf : 0<(f:ℝ) := by exact_mod_cast p.hf
  have hH : 4≤(H:ℝ) := by exact_mod_cast hh
  have hA : 1≤(A:ℝ) := by exact_mod_cast ha
  have hB : 1≤(B:ℝ) := by exact_mod_cast hb
  obtain ⟨h₁,h₂,_⟩ := taylor ha (by omega : 0<H) p.hc hα hα' p.h₁ p.h₂ p.h₃
  have hx : α≤x := (le_div_iff₀ hf).mpr (sub_nonneg.mp h₁)
  have h₃ : H*(x-α)≤2*x := by unfold x;field_simp;linarith only [h₂]
  have h₄ : x≤2*α := by nlinarith only [h₃,mul_le_mul_of_nonneg_right hH (sub_nonneg.mpr hx)]
  have h₅ : (A:ℝ)*x^6≤64*B := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hα.le.trans hx) h₄ 6)
      (by positivity : 0≤(A:ℝ))).trans
    rw [mul_pow,hα']
    field_simp
    norm_num
  have h₆ : x^6≤64*B := by
    nlinarith only [h₅,mul_le_mul_of_nonneg_right hA (show 0≤x^6 by positivity)]
  have h₇ := variation (by positivity : 0≤(H:ℝ)) hα.le hx h₃ hB h₆ hp hm
  have h₈ : (H:ℝ)^2*L ≤ 256*B*(f:ℝ)^6 := by
    have he : (A:ℝ)*c^6+B*(f:ℝ)^6+(H:ℝ)*D=(H:ℝ)^2*L := by exact_mod_cast p.h₂
    have hw : B*(f:ℝ)^6≤(A:ℝ)*c^6 := by exact_mod_cast p.h₃
    have hd : (D:ℝ)≤L := by exact_mod_cast p.hl
    have h' : (A:ℝ)*c^6 ≤ 64*B*(f:ℝ)^6 := by
      unfold x at h₅
      rw [div_pow,←mul_div_assoc] at h₅
      exact (div_le_iff₀ (by positivity)).mp h₅
    nlinarith only [he,hw,h',mul_le_mul_of_nonneg_left hd (by positivity : 0≤(H:ℝ)),
      mul_le_mul_of_nonneg_right hH (show 0≤(H:ℝ)*L by positivity),
      show 0≤(H:ℝ)*L by positivity]
  have h₉ : (H:ℝ)*|aeval x P| ≤ 256*M*B := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(f:ℝ)^6)] at hz
    apply le_of_mul_le_mul_right _ (pow_pos hf 6)
    unfold x
    nlinarith only [mul_le_mul_of_nonneg_left hz (by positivity : 0≤(H:ℝ)),
      mul_le_mul_of_nonneg_left h₈ hm']
  have h₁₀ : |aeval α P| ≤ |aeval α P-aeval x P| + |aeval x P| := by
    simpa using abs_add_le (aeval α P-aeval x P) (aeval x P)
  nlinarith only [h₇,h₉,mul_le_mul_of_nonneg_left h₁₀ (by positivity : 0≤(H:ℝ))]

private theorem proportional {P : ℤ[X]} {M : ℝ} {r : ℤ}
    (ha : 0<A) (p : Critical A B H X D L c f)
    (hr : |(r:ℝ)| ≤ M) (hz : aeval ((c:ℝ)/f) P * (f:ℝ)^6 + (r:ℝ)*L=0)
    (hn : P≠0 ∨ r≠0)
    (h : (∀ x : ℝ, aeval x P=(x^6-(B:ℝ)/A)*(P.coeff 6:ℝ)) ∧ (P.coeff 6=0 → P=0)) :
    (H:ℝ) ≤ 2+A*M := by
  have hl : 0<(L:ℝ) := by exact_mod_cast p.hd.trans_le p.hl
  have hf : 0<(f:ℝ) := by exact_mod_cast p.hf
  have h₀ : P.coeff 6≠0 := by
    intro h₀
    rw [h.2 h₀,map_zero,zero_mul,zero_add] at hz
    have hr₀ : r=0 := by exact_mod_cast (mul_eq_zero.mp hz).resolve_right hl.ne'
    exact hn.elim (fun hp => hp (h.2 h₀)) (fun hr' => hr' hr₀)
  have hm : 1≤ |(P.coeff 6:ℝ)| := by exact_mod_cast Int.one_le_abs h₀
  have he : (A:ℝ)*c^6+2*D=B*(f:ℝ)^6+(H:ℝ)*L := by exact_mod_cast p.h₁
  have hd : (D:ℝ)≤L := by exact_mod_cast p.hl
  have he' : 0≤(A:ℝ)*c^6-B*(f:ℝ)^6 := sub_nonneg.mpr (by exact_mod_cast p.h₃)
  have hw : ((A:ℝ)*c^6-B*(f:ℝ)^6)*(P.coeff 6:ℝ) = -(A*r*L:ℝ) := by
    rw [h.1] at hz
    field_simp at hz
    linarith only [hz]
  have hs := congrArg (fun z : ℝ => |z|) hw
  simp only [abs_mul,abs_of_nonneg he',abs_neg,Nat.abs_cast] at hs
  apply le_of_mul_le_mul_right _ hl
  nlinarith only [mul_le_mul_of_nonneg_left hm he',hs,he,hd,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
      (by positivity : 0≤(A:ℝ))) hl.le]

theorem small_value {P : ℤ[X]} {M : ℝ}
    (ha : 0<A) (hb : 0<B) (hh : 4≤H) (p : Critical A B H X D L c f)
    (h₂ : ∀ t : ℕ, A*B≠t^2) (h₃ : ∀ t : ℕ, A^2*B≠t^3)
    (hp : P.natDegree ≤ 6) (hm : ∀ i : ℕ, i≤6 → |(P.coeff i:ℝ)| ≤ M)
    (hz : |aeval ((c:ℝ)/f) P * (f:ℝ)^6| ≤ M*H*L)
    (hH : 100000000*((A:ℝ)*B)^6*M^6 < H) :
    (∀ x : ℝ, aeval x P=(x^6-(B:ℝ)/A)*(P.coeff 6:ℝ)) ∧ (P.coeff 6=0 → P=0) := by
  obtain ⟨α,hα,hα'⟩ : ∃ α : ℝ, 0<α ∧ α^6=(B:ℝ)/A := by
    let b := (B:ℝ)/A
    have hb' : 0<b := by unfold b;positivity
    refine ⟨b^((6:ℝ)⁻¹),by positivity,?_⟩
    simpa using Real.rpow_inv_natCast_pow hb'.le (by decide : 6 ≠ 0)
  rcases liouville ha hb h₂ h₃ hp hα' hm with h|h
  · exact h
  have hM := (abs_nonneg _).trans (hm 0 (by decide))
  exfalso
  apply hH.not_ge
  have hu := upper ha hb hh p hα hα' hp hm hz
  calc
    _ ≤ (H:ℝ)*((A:ℝ)^6*(7*M*B)^5*|aeval α P|) := le_mul_of_one_le_right (by positivity) h
    _ = (A:ℝ)^6*(7*M*B)^5*(H*|aeval α P|) := by ring
    _ ≤ (A:ℝ)^6*(7*M*B)^5*(5632*M*B) := by gcongr
    _ = 94657024*((A:ℝ)*B)^6*M^6 := by ring
    _ ≤ _ := by gcongr;norm_num

theorem height {P : ℤ[X]} {M : ℝ} {r : ℤ}
    (ha : 0<A) (hb : 0<B) (hh : 4≤H) (p : Critical A B H X D L c f)
    (h₂ : ∀ t : ℕ, A*B≠t^2) (h₃ : ∀ t : ℕ, A^2*B≠t^3)
    (hp : P.natDegree ≤ 6) (hm : ∀ i : ℕ, i≤6 → |(P.coeff i:ℝ)| ≤ M)
    (hr : |(r:ℝ)| ≤ M) (hM : 1≤M)
    (hz : aeval ((c:ℝ)/f) P * (f:ℝ)^6 + (r:ℝ)*L=0)
    (hn : P≠0 ∨ r≠0) :
    (H:ℝ) ≤ 100000000*((A:ℝ)*B)^6*M^6 := by
  by_contra! hg
  have h₀ : |aeval ((c:ℝ)/f) P * (f:ℝ)^6| ≤ M*H*L := by
    rw [show aeval ((c:ℝ)/f) P * (f:ℝ)^6= -((r:ℝ)*L) by linarith only [hz],
      abs_neg,abs_mul,abs_of_nonneg (by positivity : 0≤(L:ℝ))]
    exact mul_le_mul_of_nonneg_right (hr.trans (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast (show 1≤H by omega)))) (by positivity)
  have h := small_value ha hb hh p h₂ h₃ hp hm h₀ hg
  apply hg.not_ge
  apply (proportional ha p hr hz hn h).trans
  have hA : 1≤(A:ℝ) := by exact_mod_cast ha
  have hB : 1≤(B:ℝ) := by exact_mod_cast hb
  have h₁ : 1≤A*M := one_le_mul_of_one_le_of_one_le hA hM
  have h₂' : A*M ≤ ((A:ℝ)*B)^6*M^6 := by
    rw [←mul_pow]
    exact (show A*M ≤ A*B*M by nlinarith only [mul_le_mul_of_nonneg_left hB (show 0≤A*M by positivity)]).trans (le_self_pow₀
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hB) hM)
        (by decide))
  linarith only [h₁,h₂']

end A211384Sixth
