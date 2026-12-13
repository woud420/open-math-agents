import A211384SixthShiftLoss

/-!
# GCD restrictions for the original shifts

Assume 1≤m,n≤T and m≠n. The part of (mH−n)(mH+n) that also
divides H²−1 divides |m²−n²|. All remaining overlap with UV
also occurs in the product of the two split sixth powers.
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2500000

variable {H X D A B c f n m T : ℕ}

private theorem gcd_product {b e w : ℕ} (hb : 0<b) :
    b.gcd (e*w) ∣ b.gcd e * b.gcd w := by
  let g := b.gcd e
  let d := b.gcd (e*w)
  have hd₀ : d ∣ b := Nat.gcd_dvd_left ..
  have hd₁ : d ∣ e*w := Nat.gcd_dvd_right ..
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hb
  have hgb : b=g*(b/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
  have hge : e=g*(e/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
  have hgd : g ∣ d := Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _)
  obtain ⟨t,ht⟩ := hgd
  rw [ht] at hd₀ hd₁
  have ht₀ : t ∣ b/g := (Nat.dvd_of_mul_dvd_mul_left hg) (by rw [←hgb];exact hd₀)
  have ht₁ : t ∣ e/g*w := (Nat.dvd_of_mul_dvd_mul_left hg)
    (by rw [←mul_assoc,←hge];exact hd₁)
  have ht₂ : t ∣ w :=
    ((Nat.coprime_div_gcd_div_gcd hg).of_dvd_left ht₀).dvd_of_dvd_mul_left ht₁
  change d ∣ g * b.gcd w
  rw [ht]
  exact Nat.mul_dvd_mul dvd_rfl (Nat.dvd_gcd (ht₀.trans
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..))) ht₂)

private theorem shifted (hh : 1<H) (hs : n ≤ m*H)
    (hnt : n≤T) (hmt : m≤T) (he : n≠m) :
    ((m*H-n)*(m*H+n)).gcd ((H-1)*(H+1)) ≤ T^2 := by
  let Z := (m*H-n)*(m*H+n)
  let F := (H-1)*(H+1)
  let d := Z.gcd F
  have h₁ : Z+n^2=m^2*H^2 := by
    rw [←mul_pow]
    unfold Z
    nlinarith only [congrArg (·*(m*H+n)) (Nat.sub_add_cancel hs)]
  have h₂ : F+1=H^2 := by
    unfold F
    nlinarith only [congrArg (·*(H+1)) (Nat.sub_add_cancel (by omega : 1≤H))]
  have h₃ : Z+n^2=m^2*F+m^2 := by rw [h₁,←h₂];ring
  have hd : d ∣ Z := Nat.gcd_dvd_left ..
  have hd' : d ∣ m^2*F := dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _
  rcases lt_or_gt_of_ne he with h|h
  · have h₄ := Nat.pow_lt_pow_left h (by decide : 2≠0)
    have h₅ : d ∣ m^2-n^2 := by
      rw [show m^2-n^2=Z-m^2*F by omega]
      exact Nat.dvd_sub hd hd'
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h₄) h₅).trans
      ((Nat.sub_le ..).trans (Nat.pow_le_pow_left hmt _))
  have h₄ := Nat.pow_lt_pow_left h (by decide : 2≠0)
  have h₅ : d ∣ n^2-m^2 := by
    rw [show n^2-m^2=m^2*F-Z by omega]
    exact Nat.dvd_sub hd' hd
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h₄) h₅).trans
    ((Nat.sub_le ..).trans (Nat.pow_le_pow_left hnt _))

theorem shift_gcd (p : Twisted H X D A B c f)
    (hn : 0<n) (hm : 0 < m) (hn' : n≤T) (hm' : m≤T) (he : n≠m)
    (hh : (2*T)^(2*T+4)<H) (hl : 1000*L (10*T^4)≤L H)
    (ht : (heightThreshold (1/(10000*T)) : ℝ) ≤ L H)
    (h₁ : 999*L H < 334*L X) (h₂ : 332*L X < 1000*L H) :
    36*L ((((X-1)*H+1)*(X*H+1)).gcd ((m*H-n)*(m*H+n))) < L H := by
  let U := (X-1)*H+1
  let V := X*H+1
  let S := (m*H-n)*(m*H+n)
  let F := (H-1)*(H+1)
  let P := A*c^6*(B*f^6)
  have hh₀ := p.hh
  have hg := (Nat.le_self_pow (by omega : 2*T+4≠0) (2*T)).trans_lt hh
  have hs : n < m*H := lt_of_lt_of_le (by omega : n<H) (Nat.le_mul_of_pos_left _ hm)
  have hs₀ : 0<S := Nat.mul_pos (Nat.sub_pos_of_lt hs) (by omega)
  have hp₀ : 0<P := Nat.mul_pos p.factors.1 p.factors.2
  have h₃ := (p.shift_combined hn hm hn' hm' hh hl ht h₁ h₂).1
  have h₄ : U*V ∣ F*P := by
    use D^2
    unfold F P U V
    nlinarith only [congrArg₂ (·*·) p.hu p.hv]
  have h₅ : (U*V).gcd S ∣ (S.gcd F)*(P.gcd S) := by
    rw [Nat.gcd_comm P S]
    exact dvd_trans (Nat.dvd_gcd (Nat.gcd_dvd_right ..) ((Nat.gcd_dvd_left ..).trans h₄))
      (gcd_product hs₀)
  have h₆ : 0<(U*V).gcd S := Nat.gcd_pos_of_pos_right _ hs₀
  have h₇ : 0<S.gcd F := Nat.gcd_pos_of_pos_left _ hs₀
  have h₈ : 0<P.gcd S := Nat.gcd_pos_of_pos_left _ hp₀
  have h₉ := lmono h₆ (Nat.le_of_dvd (Nat.mul_pos h₇ h₈) h₅)
  rw [lmul h₇ h₈] at h₉
  have h₁₀ := lmono h₇ (shifted p.hh hs.le hn' hm' he)
  have ht₀ := hn.trans_le hn'
  have h₁₁ := lmono (pow_pos ht₀ 2) (show T^2≤10*T^4 by
    nlinarith only [Nat.pow_le_pow_right ht₀ (by decide : 2≤4),Nat.zero_le (T^2)])
  change 36*L ((U*V).gcd S) < L H
  change 40*L (P.gcd S) < L H at h₃
  linarith only [h₃,h₉,h₁₀,h₁₁,hl,lpos p.hh]

end A211384ABC.Twisted
