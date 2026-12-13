import A211384BoxBlock

/-!
# A first difference bound for a short exponential sum

If the consecutive phase differences decrease inside one closed interval
[j+d, j+1−d], partial summation with the multiplier 1/(1−E(x)) costs
at most 1/d. Its real part is constant and its imaginary part is monotone.
-/

noncomputable section
namespace A211384Tight
open A211384Box Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 1400000

private def mult (x : ℝ) := (1 - E x)⁻¹

private theorem frac_mult {x : ℝ} (hx : 0 < x) (hy : x < 1) :
    mult x = 1 / 2 + (↑(Real.cos (Real.pi*x) / (2*Real.sin (Real.pi*x))) : ℂ) * I := by
  have hpos := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < Real.pi*x)
    (by simpa using mul_lt_mul_of_pos_left hy Real.pi_pos)
  have e : E x = (↑(Real.cos (Real.pi*x)) + ↑(Real.sin (Real.pi*x))*I : ℂ)^2 := by
    rw [ofReal_cos,ofReal_sin,←exp_mul_I, ← exp_nat_mul]
    unfold E
    push_cast
    congr 1
    ring
  have htrig : (↑(Real.cos (Real.pi*x)) : ℂ)^2 + (↑(Real.sin (Real.pi*x)) : ℂ)^2=1 :=
    by exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi*x)
  unfold mult
  apply inv_eq_of_mul_eq_one_right
  rw [e,ofReal_div,ofReal_mul,ofReal_ofNat]
  have hsin : (↑(Real.sin (Real.pi*x)):ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  field_simp
  generalize (↑(Real.sin (Real.pi*x)):ℂ)=s at *
  generalize (↑(Real.cos (Real.pi*x)):ℂ)=c at *
  ring_nf
  simp only [I_sq,show I^3 = -I by rw [pow_succ,I_sq,neg_one_mul]]
  linear_combination (s-c*I) * htrig

private theorem periodic (x : ℝ) (j : ℤ) : E (x-j) = E x := by
  have h : E j = 1 := by
    apply exp_eq_one_iff.mpr
    exact ⟨j,by simp⟩
  rw [sub_eq_add_neg,E_add,←E_conj,h,map_one,mul_one]

private theorem change_mult {x y : ℝ} {j : ℤ} (hx : j < x) (hy : y < j+1) (h : x ≤ y) :
    ‖mult x - mult y‖ = (mult x).im - (mult y).im := by
  have he (z : ℝ) : mult z = mult (z-j) := by unfold mult; rw [periodic]
  rw [he x,he y]
  have hx' : 0<x-j := by linarith
  have hy' : y-j<1 := by linarith
  have h' : x-j ≤ y-j := by linarith
  clear hx hy h
  generalize x-j=u, y-j=v at *
  have hp : 0<v := hx'.trans_le h'
  have hq : u<1 := h'.trans_lt hy'
  rw [frac_mult hx' hq,frac_mult hp hy']
  have hs (a : ℝ) (ha : 0<a) (hb : a<1) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < Real.pi*a)
      (by simpa using mul_lt_mul_of_pos_left hb Real.pi_pos)
  have ha := hs u hx' hq
  have hb := hs v hp hy'
  have hc : Real.cos (Real.pi*v)/(2*Real.sin (Real.pi*v)) ≤
      Real.cos (Real.pi*u)/(2*Real.sin (Real.pi*u)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ht := Real.sin_nonneg_of_nonneg_of_le_pi
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h' Real.pi_pos.le))
      (show Real.pi*v-Real.pi*u ≤ Real.pi by
        linarith [mul_lt_mul_of_pos_left hy' Real.pi_pos,mul_pos Real.pi_pos hx'])
    rw [Real.sin_sub] at ht
    linarith
  rw [add_sub_add_left_eq_sub,←sub_mul,←ofReal_sub,norm_mul,norm_I,mul_one,norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hc)]
  simp only [add_im,mul_I_im,ofReal_re]
  ring

private theorem bounded_mult {x d : ℝ} {j : ℤ} (hd : 0<d)
    (hx : j + d ≤ x) (hy : x ≤ j+1-d) :
    0 < ‖1-E x‖ ∧ ‖mult x‖ ≤ 1/(4*d) := by
  have hr : d ≤ |x-round x| := by
    by_cases h : round x ≤ j
    · apply le_trans _ (le_abs_self _)
      linarith [show (round x:ℝ) ≤ j by exact_mod_cast h]
    · apply le_trans _ (neg_le_abs _)
      linarith [show (j:ℝ)+1 ≤ round x by exact_mod_cast (show j+1 ≤ round x by omega)]
  have h : 4*d ≤ ‖1-E x‖ := by
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hr (by norm_num)).trans (E_separation x)
  refine ⟨lt_of_lt_of_le (by positivity) h,?_⟩
  rw [mult,norm_inv,←one_div]
  exact one_div_le_one_div_of_le (by positivity) h

theorem run {L R : ℕ} {j : ℤ} {f : ℕ → ℂ} {x : ℕ → ℝ} {d : ℝ}
    (hd : 0<d) (hLR : L<R)
    (hf : ∀ i, ‖f i‖=1) (hstep : ∀ i ∈ Ico L R, f (i+1)=f i*E (x i))
    (h₁ : ∀ i ∈ Ico L R, j+d ≤ x i) (h₂ : ∀ i ∈ Ico L R, x i ≤ j+1-d)
    (h₃ : ∀ i ∈ Ico L R, ∀ k ∈ Ico L R, i ≤ k → x k ≤ x i) :
    ‖∑ i ∈ Ico L R, f i‖ ≤ 1/d := by
  have hb (i) (hi : i ∈ Ico L R) := bounded_mult hd (h₁ i hi) (h₂ i hi)
  have hi (i) (hi : i ∈ Ico L R) : f i = (f i-f (i+1))*mult (x i) := by
    have hn := norm_pos_iff.mp (hb i hi).1
    rw [hstep i hi, show f i - f i * E (x i) = f i*(1 - E (x i)) by ring]
    unfold mult
    rw [mul_assoc,mul_inv_cancel₀ hn,mul_one]
  let b (i : ℕ) := mult (x (min i (R-1)))
  have hm (i) (h : i ∈ Ico L R) : b i = mult (x i) := by
    rw [show b i=mult (x (min i (R-1))) by rfl,
      min_eq_left (by have := mem_Ico.mp h;omega)]
  have ht (i) (h : i ∈ Ico L R) : ‖b (i+1)-b i‖ = (b (i+1)).im-(b i).im := by
    have h' : min (i+1) (R-1) ∈ Ico L R := mem_Ico.mpr (by
      have := mem_Ico.mp h
      omega)
    rw [hm i h]
    exact change_mult (j:=j) (lt_of_lt_of_le (by linarith) (h₁ _ h'))
      (lt_of_le_of_lt (h₂ i h) (by linarith))
      (h₃ i h _ h' (by have := mem_Ico.mp h;omega))
  let g (i : ℕ) := -(f i*b i)
  have he : (∑ i ∈ Ico L R, f i) = g R - g L +
      ∑ i ∈ Ico L R, f (i+1)*(b (i+1)-b i) := by
    rw [←sum_Ico_sub g hLR.le, ←sum_add_distrib]
    refine sum_congr rfl fun i h => ?_
    unfold g
    rw [hm i h]
    linear_combination hi i h
  have hu : ‖∑ i ∈ Ico L R, f (i+1)*(b (i+1)-b i)‖ ≤ (b R).im-(b L).im := by
    apply (norm_sum_le ..).trans
    rw [← sum_Ico_sub (fun i => (b i).im) hLR.le]
    apply sum_le_sum
    intro i h
    rw [norm_mul,hf,one_mul,ht i h]
  have hL : ‖b L‖ ≤ 1/(4*d) := by
    rw [hm _ (mem_Ico.mpr ⟨le_rfl,hLR⟩)]
    exact (hb _ (mem_Ico.mpr ⟨le_rfl,hLR⟩)).2
  have hR : ‖b R‖ ≤ 1/(4*d) := by
    unfold b
    exact (hb _ (mem_Ico.mpr (by omega))).2
  have hg (i) : ‖g i‖ = ‖b i‖ := by unfold g; rw [norm_neg,norm_mul,hf,one_mul]
  rw [he]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_sub_le ..) hu).trans
  rw [hg,hg,show 1/d=4*(1/(4*d)) by ring]
  linarith only [hL,hR,(le_abs_self _).trans (abs_im_le_norm (b R)),
    (neg_le_abs _).trans (abs_im_le_norm (b L))]

end A211384Tight
