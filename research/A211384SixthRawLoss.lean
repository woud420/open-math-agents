import A211384SixthRawGCD

/-!
# Repeated primes in the cross difference

If z=x+y is the cross identity for the two raw pairs, normalize by
the gcd before applying ABC. The gcd divides both raw pairs and is
already bounded, so this also controls y/rad(y).
-/

namespace A211384ABC.Twisted
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2900000

variable {H X D A B c f J Z N G K u v : ℕ}

private theorem radical_abc {x y z : ℕ} {η : ℝ}
    (hη : 0<η) (hη' : η<1/2)
    (hx : 0<x) (hy : 0<y) (he : x+y=z)
    (ht : (heightThreshold η : ℝ) ≤ L z-L y) :
    (1-η)*L z < L (radical (x*z)) + L (radical y) + L (x.gcd y) := by
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hz : 0 < z := by omega
  have hgx : g ∣ x := Nat.gcd_dvd_left ..
  have hgy : g ∣ y := Nat.gcd_dvd_right ..
  have hgz : g ∣ z := he ▸ dvd_add hgx hgy
  have h₁ : 0 < x/g := Nat.div_pos (Nat.le_of_dvd hx hgx) hg
  have h₂ : 0 < y/g := Nat.div_pos (Nat.le_of_dvd hy hgy) hg
  have h₃ : 0 < z/g := Nat.div_pos (Nat.le_of_dvd hz hgz) hg
  have h₄ : x/g + y/g = z/g := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [mul_add,Nat.mul_div_cancel' hgx,Nat.mul_div_cancel' hgy,Nat.mul_div_cancel' hgz,he]
  have e₁ := lmul hg h₂
  have e₂ := lmul hg h₃
  rw [Nat.mul_div_cancel' hgy] at e₁
  rw [Nat.mul_div_cancel' hgz] at e₂
  have ht' : (heightThreshold η : ℝ) ≤ L (z/g) := by
    linarith only [ht,e₂,lmono hg (Nat.le_of_dvd hy hgy)]
  have h₅ := log_radical_bound η hη hη' (x/g) (y/g) (z/g)
    h₁ h₂ h₄ (Nat.coprime_div_gcd_div_gcd hg) ht'
  change (1-η)*L (z/g) < L (radical (x/g*(y/g)*(z/g))) at h₅
  have hg' : 0 ≤ L g := Real.log_nonneg (by exact_mod_cast hg)
  rw [mul_right_comm] at h₅
  have hm := rad_mono (Nat.mul_pos hx hz)
    (Nat.mul_dvd_mul (Nat.div_dvd_of_dvd hgx) (Nat.div_dvd_of_dvd hgz))
  have hn := rad_mono hy (Nat.div_dvd_of_dvd hgy)
  change (1-η)*L z < L (radical (x*z)) + L (radical y) + L g
  linarith only [h₅,rad_mul (Nat.mul_pos h₁ h₃) h₂,
    hm,hn,e₂,mul_nonneg hη.le hg',congrArg (η * ·) e₂]

private theorem raw_coprime (p : Twisted H X D A B c f) :
    Nat.Coprime ((X-1)*H+1) (X*H+1) := by
  have hx := p.pos.1
  rw [show X*H+1=(X-1)*H+1+H by
    nlinarith only [congrArg (·*H) (Nat.sub_add_cancel (by omega : 1≤X))],
    Nat.coprime_self_add_right]
  rw [Nat.coprime_mul_right_add_left]
  exact Nat.coprime_one_left _

private theorem raw_cross {a b x y t : ℕ} (ha : a.Coprime b) (hx : x.Coprime y)
    (he : a*y+t=b*x) :
    (a*y).gcd t ∣ (a*b).gcd (x*y) := by
  let g := (a*y).gcd t
  have h₁ : g ∣ a*y := Nat.gcd_dvd_left ..
  have h₂ : g ∣ b*x := by rw [←he];exact dvd_add h₁ (Nat.gcd_dvd_right ..)
  apply Nat.dvd_gcd
  · have h₄ : g ∣ a*b*y := by rw [mul_right_comm];exact dvd_mul_of_dvd_left h₁ _
    have h₅ : g ∣ a*b*x := by rw [mul_assoc];exact dvd_mul_of_dvd_right h₂ _
    have h₆ := Nat.dvd_gcd h₅ h₄
    rwa [Nat.gcd_mul_left,hx.gcd_eq_one,mul_one] at h₆
  have h₄ : g ∣ a*(x*y) := by rw [mul_comm x y,←mul_assoc];exact dvd_mul_of_dvd_left h₁ _
  have h₅ : g ∣ b*(x*y) := by rw [←mul_assoc];exact dvd_mul_of_dvd_left h₂ _
  have h₆ := Nat.dvd_gcd h₄ h₅
  rwa [Nat.gcd_mul_right,ha.gcd_eq_one,one_mul] at h₆

private theorem raw_cross_rad (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v) :
    L (radical (((X-1)*H+1)*(Z*J+1)*((X*H+1)*((Z-1)*J+1)))) ≤
      L (carrier H A B c f)+L (carrier J G K u v) := by
  have hd := Nat.mul_dvd_mul p.raw_cover q.raw_cover
  rw [←mul_pow] at hd
  have h₀ := rad_mono (pow_pos (Nat.mul_pos p.carrier_pos q.carrier_pos) 6) hd
  rw [rad_pow _ (by decide)] at h₀
  rw [show ((X-1)*H+1)*(Z*J+1)*((X*H+1)*((Z-1)*J+1))=
      ((X-1)*H+1)*(X*H+1)*(((Z-1)*J+1)*(Z*J+1)) by ring,
    ←lmul p.carrier_pos q.carrier_pos]
  exact h₀.trans (rad_le (Nat.mul_pos p.carrier_pos q.carrier_pos))

theorem raw_loss (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hx : X<Z)
    (hl : 10000*L 2≤L H) (hl' : 10000*L 2≤L J)
    (ht : (heightThreshold (1/10000) : ℝ) ≤ L H)
    (hx₁ : 999*L H < 334*L X) (hx₂ : 332*L X < 1000*L H)
    (hz₁ : 999*L J < 334*L Z) (hz₂ : 332*L Z < 1000*L J) :
    let y := (Z-X)*H*J+H-J
    5*(L y-L (radical y)) < 35*L (Z-X)+L H+L J := by
  obtain ⟨y,hy,he,hy₀,hy'⟩ := raw_identity p q hx
  obtain ⟨h₁,h₂⟩ := raw_sizes p q hx hy hy'
  have h₃ := lmono (Nat.sub_pos_of_lt hx) (Nat.sub_le Z X)
  have h₄ : (heightThreshold (1/10000) : ℝ) ≤ L ((X*H+1)*((Z-1)*J+1))-L y := by
    linarith only [hl,ht,hx₁,h₁,h₂,h₃,lpos p.hh]
  have h₅ := radical_abc (by norm_num) (by norm_num)
    (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hy he h₄
  have h₆ := raw_cross p.raw_coprime q.raw_coprime he
  have h₇ := lmono (Nat.gcd_pos_of_pos_right _ hy)
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))) h₆)
  have h₈ := (raw_gcd p q hx hl hl' ht hx₁ hx₂ hz₁ hz₂).1
  dsimp only
  rw [show (Z-X)*H*J+H-J=y by omega]
  linarith only [hl,hl',hx₁,hz₁,h₁,h₂,h₅,h₇,h₈,p.raw_cross_rad q,p.carrier_size hl hx₂,
    q.carrier_size hl' hz₂,lpos p.hh,lpos q.hh]

theorem raw_not_square (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hx : X<Z)
    (hl : 10000*L 2≤L H) (hl' : 10000*L 2≤L J)
    (ht : (heightThreshold (1/10000) : ℝ) ≤ L H)
    (hx₁ : 999*L H < 334*L X) (hx₂ : 332*L X < 1000*L H)
    (hz₁ : 999*L J < 334*L Z) (hz₂ : 332*L Z < 1000*L J)
    (hg : 50*L (Z-X)≤L H+L J)
    {s t : ℕ} (hs : 0<s) (hst : 10*L s≤L H+L J) :
    (Z-X)*H*J+H-J ≠ s*t^2 := by
  intro he
  have hh := p.hh
  have hj := q.hh
  have h₀ : H*J≤2*(s*t^2) := by
    have h : H*J≤(Z-X)*H*J :=
      Nat.mul_le_mul_right J (Nat.le_mul_of_pos_left H (by omega))
    have h' := Nat.mul_le_mul_right J (show 2≤H by omega)
    have h'' : s*t^2+J=(Z-X)*H*J+H := by omega
    omega
  have h₁ := lmono (Nat.mul_pos (show 0<H by omega) (show 0<J by omega)) h₀
  have ht₀ : 0<t := Nat.pos_of_ne_zero fun h => by
    simp [h] at h₀
    omega
  rw [lmul (show 0<H by omega) (show 0<J by omega),
    lmul (by decide) (Nat.mul_pos hs (pow_pos ht₀ 2))] at h₁
  have h₂ := rad_mul hs (pow_pos ht₀ 2)
  rw [rad_pow _ (by decide)] at h₂
  have h₃ := raw_loss p q hx hl hl' ht hx₁ hx₂ hz₁ hz₂
  dsimp only at h₃
  rw [he] at h₃
  rw [lmul hs (pow_pos ht₀ 2),lpow] at h₁ h₃
  norm_num at h₁ h₃
  linarith only [h₁,h₂,h₃,hg,hst,hl,hl',rad_le hs,rad_le ht₀,lpos hh,lpos hj]

/-- Three possible small gaps are ruled out by the exact square
appearing when the product of differences is four. -/
theorem no_four (p : Twisted H X D A B c f) (q : Twisted J Z N G K u v)
    (hx : X<Z)
    (hl : 10000*L 2≤L H) (hl' : 10000*L 2≤L J)
    (ht : (heightThreshold (1/10000) : ℝ) ≤ L H)
    (hx₁ : 999*L H < 334*L X) (hx₂ : 332*L X < 1000*L H)
    (hz₁ : 999*L J < 334*L Z) (hz₂ : 332*L Z < 1000*L J) :
    (H-J)*(Z-X) ≠ 4 := by
  intro he
  have hd : 0<Z-X := by omega
  have hh : 0<H-J := Nat.pos_of_mul_pos_right (show 0<(H-J)*(Z-X) by omega)
  have h₀ := Nat.le_mul_of_pos_left (Z-X) hh
  have h₁ := lmono hd (show Z-X ≤ 2^2 by omega)
  rw [lpow] at h₁
  norm_num at h₁
  have hm : 50*L (Z-X)≤L H+L J := by linarith only [h₁,hl,hl',lpos p.hh,lpos q.hh]
  have h₂ := @raw_not_square H X D A B c f J Z N G K u v p q hx hl hl' ht hx₁ hx₂ hz₁ hz₂ hm
  have he' : (H-J)*((Z-X)*H*J+H-J)=(H+J)^2 := by
    have h₃ : (Z-X)*H*J+H-J=(Z-X)*H*J+(H-J) := by omega
    rw [h₃]
    have h₄ := congrArg (·^2) (Nat.sub_add_cancel (by omega : J≤H))
    nlinarith only [congrArg (·*(H*J)) he,h₄,
      congrArg (·*J) (Nat.sub_add_cancel (by omega : J≤H))]
  have h₃ := (Nat.le_mul_of_pos_right (H-J) hd).trans he.le
  have hcases : H-J=1 ∨ H-J=2 ∨ H-J=4 := by
    by_cases h : H-J=3
    · rw [h] at he;omega
    omega
  rcases hcases with h|h|h
  · apply @h₂ 1 (H+J) (by decide) (by rw [show L 1=0 by simp [L]];linarith only [lpos p.hh,lpos q.hh])
    rw [h,one_mul] at he'
    rwa [one_mul]
  · apply @h₂ 2 (J+1) (by decide) (by linarith only [hl,hl',lpos p.hh,lpos q.hh])
    rw [h,show H+J=2*(J+1) by omega,mul_pow] at he'
    omega
  · apply @h₂ 1 (J+2) (by decide) (by rw [show L 1=0 by simp [L]];linarith only [lpos p.hh,lpos q.hh])
    rw [h,show H+J=2*(J+2) by omega,mul_pow] at he'
    omega

end A211384ABC.Twisted
