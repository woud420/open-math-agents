import A211384ABCMass

/-!
# A radical bound for an auxiliary equation with repeated factors

Normalize an additive triple by its gcd. If all the factors except two
controlled terms are supported on V, then effective abc bounds the
product of the primes occurring exactly once in V. For V = XH+1
the loss when restricting to primes outside XY is at most H+1.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Finset

set_option maxHeartbeats 1600000

theorem abc_cubic {A B C J V M D k : ℕ} {η : ℝ}
    (hη : 0 < η) (hη' : η < 1/2) (ha : 0 < A) (hb : 0 < B)
    (hv : 0 < V) (hm : 0 < M) (hd : 0 < D)
    (he : A+B=C) (hg : A.gcd B ≤ J)
    (hf : A*B*C ∣ M*V^k*D) (ht : (heightThreshold η : ℝ) ≤ L C - L J) :
    (1-η)*(L C - L J) < L (radical V) + L M + L D := by
  let g := A.gcd B
  have hg₀ : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hc : 0 < C := by omega
  have ha' : g ∣ A := Nat.gcd_dvd_left ..
  have hb' : g ∣ B := Nat.gcd_dvd_right ..
  have hc' : g ∣ C := by rw [← he]; exact dvd_add ha' hb'
  have h₁ : 0 < A/g := Nat.div_pos (Nat.le_of_dvd ha ha') hg₀
  have h₂ : 0 < B/g := Nat.div_pos (Nat.le_of_dvd hb hb') hg₀
  have h₃ : 0 < C/g := Nat.div_pos (Nat.le_of_dvd hc hc') hg₀
  have h₄ : A/g + B/g = C/g := by
    apply Nat.eq_of_mul_eq_mul_left hg₀
    rw [mul_add,Nat.mul_div_cancel' ha',Nat.mul_div_cancel' hb',Nat.mul_div_cancel' hc',he]
  have h₅ : L C - L J ≤ L (C/g) := by
    have h := lmul hg₀ h₃
    rw [Nat.mul_div_cancel' hc'] at h
    linarith only [h,lmono hg₀ hg]
  have h₆ := log_radical_bound η hη hη' (A/g) (B/g) (C/g)
    h₁ h₂ h₄ (Nat.coprime_div_gcd_div_gcd hg₀) (ht.trans h₅)
  change (1-η)*L (C/g) < L (radical (A/g*(B/g)*(C/g))) at h₆
  have h₇ : A/g*(B/g)*(C/g) ∣ M*V^(k+1)*D := by
    refine dvd_trans ?_ (hf.trans ?_)
    · exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.div_dvd_of_dvd ha') (Nat.div_dvd_of_dvd hb'))
        (Nat.div_dvd_of_dvd hc')
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl (pow_dvd_pow V (Nat.le_succ _))) dvd_rfl
  have h₈ := Nat.mul_pos hm (pow_pos hv (k+1))
  have h₉ := Nat.mul_pos h₈ hd
  have h₁₀ : radical (A/g*(B/g)*(C/g)) ∣ radical (M*V^(k+1)*D) :=
    prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono h₇ h₉.ne')
  have hh := lmono (rad_pos (Nat.mul_pos (Nat.mul_pos h₁ h₂) h₃))
    (Nat.le_of_dvd (rad_pos h₉) h₁₀)
  have h₁₁ := rad_mul hm (pow_pos hv (k+1))
  rw [rad_pow V (Nat.succ_pos _)] at h₁₁
  exact ((mul_le_mul_of_nonneg_left h₅ (by linarith : 0 ≤ 1-η)).trans_lt h₆).trans_le
    (by linarith only [hh,h₁₁,rad_mul h₈ hd,rad_le hm,rad_le hd])

theorem mass_cubic {A B C J V M D k : ℕ} {η : ℝ}
    (hη : 0 < η) (hη' : η < 1/2) (ha : 0 < A) (hb : 0 < B)
    (hv : 0 < V) (hm : 0 < M) (hd : 0 < D)
    (he : A+B=C) (hg : A.gcd B ≤ J)
    (hf : A*B*C ∣ M*V^k*D) (ht : (heightThreshold η : ℝ) ≤ L C - L J) :
    (1-η)*(L C - L J) < L M + L D + (L V + L (mass V 1 1))/2 := by
  have h := abc_cubic hη hη' ha hb hv hm hd he hg hf ht
  have hs := mass_estimate (A:=V) (B:=1) (X:=1) (Y:=1) hv (by decide) (by simp) 1
  have h₀ : L (radical 1) = 0 := by simp [radical,L]
  rw [gain,mul_one,mul_one,h₀] at hs
  norm_num at hs
  linarith only [h,hs]

theorem mass_v_sharp {A B X Y H V : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hv : V = X*H+1) (ha : A = X*(Y*H+1)) (hb : B = Y*V) (k : ℕ) :
    mass V 1 k ∣ mass (A*B) (X*Y) k * (H+1) := by
  have hv₀ : 0 < V := by omega
  have hx₀ : 0 < X := by omega
  have hab : A = B+1 := by rw [ha,hb,hv,hx]; ring
  have hb₀ : 0 < B := by rw [hb]; positivity
  have ha₀ : 0 < A := by omega
  let s := light V 1 k
  let t := s.filter fun r => r ∣ X*Y
  have h₀ (r : ℕ) (hr : r ∈ s) : r.Prime ∧ r ∣ V ∧ V.factorization r ≤ k := by
    obtain ⟨hr',hr''⟩ := mem_filter.mp hr
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp (mem_sdiff.mp hr').1
    exact ⟨hpr,hd,hr''⟩
  have h₁ : t ⊆ (H+1).primeFactors := by
    intro r hr
    obtain ⟨hr',hd⟩ := mem_filter.mp hr
    obtain ⟨hpr,hdiv,_⟩ := h₀ r hr'
    have hy' : r ∣ Y := (hpr.dvd_mul.mp hd).resolve_left (by
      intro h
      rw [hv] at hdiv
      exact hpr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left h H)).mp hdiv))
    rw [hv,hx,add_mul,one_mul,add_assoc] at hdiv
    exact Nat.mem_primeFactors.mpr ⟨hpr,(Nat.dvd_add_right (dvd_mul_of_dvd_left hy' H)).mp hdiv,
      Nat.succ_ne_zero _⟩
  have h₂ : s \ t ⊆ light (A*B) (X*Y) k := by
    intro r hr
    obtain ⟨hr',ht⟩ := mem_sdiff.mp hr
    obtain ⟨hpr,hdiv,hk⟩ := h₀ r hr'
    have hxy : ¬r ∣ X*Y := fun h => ht (mem_filter.mpr ⟨hr',h⟩)
    have hY : ¬r ∣ Y := fun h => hxy (dvd_mul_of_dvd_right h _)
    have hB : r ∣ B := by rw [hb]; exact dvd_mul_of_dvd_right hdiv _
    have hA : ¬r ∣ A := by
      rw [hab]
      exact fun h => hpr.not_dvd_one ((Nat.dvd_add_right hB).mp h)
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hpr,dvd_mul_of_dvd_right hB _,(Nat.mul_pos ha₀ hb₀).ne'⟩,
      fun h => hxy (Nat.dvd_of_mem_primeFactors h)⟩,?_⟩
    rw [Nat.factorization_mul ha₀.ne' hb₀.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hA,zero_add,hb,
      Nat.factorization_mul hy.ne' hv₀.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hY,zero_add]
    exact hk
  have h₃ : mass V 1 k = (∏ r ∈ s \ t, r)*(∏ r ∈ t, r) :=
    (prod_sdiff (f:=id) (show t ⊆ s from filter_subset ..)).symm
  rw [h₃]
  exact Nat.mul_dvd_mul (prod_dvd_prod_of_subset _ _ id h₂)
    ((prod_dvd_prod_of_subset _ _ id h₁).trans (Nat.prod_primeFactors_dvd _))

theorem mass_v_le {A B X Y H V : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (hv : V = X*H+1) (ha : A = X*(Y*H+1)) (hb : B = Y*V) :
    L (mass V 1 1) ≤ L (mass (A*B) (X*Y) 1) + 2*L H := by
  have h := lmono (mass_pos ..) (Nat.le_of_dvd (Nat.mul_pos (mass_pos ..) (Nat.succ_pos _))
    (mass_v_sharp hx hy hv ha hb 1))
  have h₁ := lmono (Nat.succ_pos H) (show H+1 ≤ H^2 by nlinarith)
  rw [lpow] at h₁
  rw [lmul (mass_pos ..) (Nat.succ_pos _)] at h
  norm_num at h₁
  exact h.trans (by linarith only [h₁])

end A211384ABC

#print axioms A211384ABC.abc_cubic
#print axioms A211384ABC.mass_cubic
#print axioms A211384ABC.mass_v_le
