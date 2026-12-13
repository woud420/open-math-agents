import A211384SixthNearby

/-!
# Overlap between common predecessor indices

Removing the overlap with (X−1)²(Z−1)² leaves a divisor of both
split second factors B f⁶ and K v⁶. The bound uses the mixed
comparison at nearby multipliers and is uniform in the twists.
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2500000

variable {H X D A B c f J Z N G K u v : ℕ}

/-- The full value, including repetitions outside the predecessor pair. -/
def reduced (s X Z : ℕ) : ℕ := s / s.gcd ((X-1)^2*(Z-1)^2)

private theorem strip {s E W : ℕ} (hs : 0<s) (hd : s ∣ E*W) :
    s/s.gcd E ∣ W := by
  have hg := Nat.gcd_pos_of_pos_left E hs
  have h₀ : s/s.gcd E ∣ E/s.gcd E*W := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
    exact hd
  exact (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left h₀

private theorem clear (p : Twisted H X D A B c f) :
    (X-1)*(X*H+1) ∣ (X-1)^2*(B*f^6) := by
  have hx := p.pos.1
  let V := X*H+1
  have hd : V ∣ (H+1)*(B*f^6) := by rw [←p.hv]; exact dvd_mul_left ..
  have hd' : V ∣ (X-1)*(B*f^6) := by
    have h₁ : V ∣ X*((H+1)*(B*f^6)) := dvd_mul_of_dvd_right hd _
    have h₂ : V ∣ V*(B*f^6) := dvd_mul_right ..
    rw [show (X-1)*(B*f^6)= X*((H+1)*(B*f^6))-V*(B*f^6) by
      unfold V
      apply Nat.eq_sub_of_add_eq
      nlinarith only [congrArg (·*(B*f^6)) (Nat.sub_add_cancel (by omega : 1≤X))]]
    exact Nat.dvd_sub h₁ h₂
  rw [sq,mul_assoc]
  exact Nat.mul_dvd_mul dvd_rfl hd'

private theorem residual {s : ℕ} (p : Twisted H X D A B c f)
    (q : Twisted J Z N G K u v) (hs : 0<s)
    (hx : s ∣ (X-1)*(X*H+1)) (hz : s ∣ (Z-1)*(Z*J+1)) :
    reduced s X Z ∣ B*f^6 ∧ reduced s X Z ∣ K*v^6 := by
  have hd := hx.trans p.clear
  have hd' := hz.trans q.clear
  constructor
  · apply strip hs
    exact hd.trans (Nat.mul_dvd_mul (dvd_mul_right ..) dvd_rfl)
  apply strip hs
  exact hd'.trans (Nat.mul_dvd_mul (dvd_mul_left ..) dvd_rfl)

private theorem powers_gcd {s a b : ℕ} (ha : 0<a) (hb : 0<b)
    (h₁ : s ∣ a^6) (h₂ : s ∣ b^6) : s ∣ (a.gcd b)^6 := by
  have hs := Nat.pos_of_dvd_of_pos h₁ (pow_pos ha 6)
  have hg := Nat.gcd_pos_of_pos_left b ha
  have h₃ := (Nat.factorization_le_iff_dvd hs.ne' (pow_pos ha 6).ne').mpr h₁
  have h₄ := (Nat.factorization_le_iff_dvd hs.ne' (pow_pos hb 6).ne').mpr h₂
  apply (Nat.factorization_le_iff_dvd hs.ne' (pow_pos hg 6).ne').mp
  rw [Nat.factorization_pow,Nat.factorization_gcd ha.ne' hb.ne']
  rw [Nat.factorization_pow] at h₃ h₄
  intro r
  specialize h₃ r
  specialize h₄ r
  simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.inf_apply] at h₃ h₄ ⊢
  omega

private theorem residual_full {s : ℕ} (p : Twisted H X D A B c f)
    (q : Twisted J Z N G K u v) (hs : 0<s)
    (hx : s ∣ (X-1)*(X*H+1)) (hz : s ∣ (Z-1)*(Z*J+1)) :
    reduced s X Z ∣ A*B*(G*K)*((c*f).gcd (u*v))^6 := by
  obtain ⟨hd,hd'⟩ := residual p q hs hx hz
  have hr := Nat.pos_of_dvd_of_pos hd p.factors.2
  let T := A*B*(G*K)
  have h₁ : reduced s X Z ∣ T*(c*f)^6 := by
    apply hd.trans
    exact Nat.mul_dvd_mul ((dvd_mul_left ..).trans (dvd_mul_right ..))
      (pow_dvd_pow_of_dvd (dvd_mul_left ..) 6)
  have h₂ : reduced s X Z ∣ T*(u*v)^6 := by
    apply hd'.trans
    exact Nat.mul_dvd_mul ((dvd_mul_left ..).trans (dvd_mul_left ..))
      (pow_dvd_pow_of_dvd (dvd_mul_left ..) 6)
  obtain ⟨_,_,_,hc,hf⟩ := p.pos
  obtain ⟨_,_,_,hu,hv⟩ := q.pos
  have h₃ := powers_gcd (Nat.mul_pos hc hf) (Nat.mul_pos hu hv)
    (strip hr h₁) (strip hr h₂)
  have h₄ := Nat.mul_dvd_mul (Nat.gcd_dvd_right (reduced s X Z) T) h₃
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] at h₄

theorem predecessors {s : ℕ} (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hh : 4≤H) (hj : H<J) (hj' : J≤2*H)
    (hl : 10000*L 2 ≤ L H) (ht : 2*(heightThreshold (1/10000) : ℝ) ≤ L H)
    (hx : 332*L X < 1000*L H) (hz : 332*L Z < 1000*L J)
    (hs : 0<s) (hx' : s ∣ (X-1)*(X*H+1)) (hz' : s ∣ (Z-1)*(Z*J+1)) :
    25*L (radical (reduced s X Z)) < 25*L (J-H)+L H ∧
    100*L (reduced s X Z) < 600*L (J-H)+27*L H := by
  obtain ⟨h₀,h₁⟩ := nearby p q hh hj hj' hl ht hx hz
  obtain ⟨hd,hd'⟩ := residual p q hs hx' hz'
  have hr := Nat.pos_of_dvd_of_pos hd p.factors.2
  constructor
  · have h₂ := rad_mono (Nat.gcd_pos_of_pos_left (G*u^6*(K*v^6))
      (Nat.mul_pos p.factors.1 p.factors.2))
      (Nat.dvd_gcd (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hd' _))
    linarith only [h₁,h₂]
  obtain ⟨_,ha,hb,hc,hf⟩ := p.pos
  obtain ⟨_,hg,hk,_,_⟩ := q.pos
  have ha' := Nat.mul_pos ha hb
  have hg' := Nat.mul_pos hg hk
  have hc' := Nat.gcd_pos_of_pos_left (u*v) (Nat.mul_pos hc hf)
  have h₂ := lmono hr (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ha' hg') (pow_pos hc' 6))
    (p.residual_full q hs hx' hz'))
  rw [lmul (Nat.mul_pos ha' hg') (pow_pos hc' 6),lmul ha' hg',lpow] at h₂
  have h₃ := lmono (pow_pos ha' 100) p.hs
  have h₄ := lmono (pow_pos hg' 100) q.hs
  have h₅ := lmono (show 0<J by omega) hj'
  rw [lmul (by decide) (show 0<H by omega)] at h₅
  rw [lpow] at h₃ h₄
  norm_num at h₂ h₃ h₄
  linarith only [h₀,h₂,h₃,h₄,h₅,hl,lpos p.hh]

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 in
theorem common_index {i j d : ℕ}
    (p : Twisted H (a i) D A B c f) (q : Twisted J (a j) N G K u v)
    (hh : 4≤H) (hj : H<J) (hj' : J≤2*H)
    (hl : 10000*L 2 ≤ L H) (ht : 2*(heightThreshold (1/10000) : ℝ) ≤ L H)
    (hx : 332*L (a i) < 1000*L H) (hz : 332*L (a j) < 1000*L J)
    (hi : a (i^2-1)=(a i-1)*(a i*H+1)) (hj₀ : a (j^2-1)=(a j-1)*(a j*J+1))
    (hd : 0<d) (hdi : d ∣ i^2-1) (hdj : d ∣ j^2-1) :
    25*L (radical (reduced (a d) (a i) (a j))) < 25*L (J-H)+L H ∧
    100*L (reduced (a d) (a i) (a j)) < 600*L (J-H)+27*L H := by
  apply predecessors p q hh hj hj' hl ht hx hz (A211384ABC.pos d hd)
  · rw [←hi]
    exact term_dvd hdi
  rw [←hj₀]
  exact term_dvd hdj

end A211384ABC.Twisted
