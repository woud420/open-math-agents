import A211384CompositeMixed
import A211384CompositeSquare

/-!
# The two possible factors at the first Pell solution

Suppose Y+1=gh and
    (h+Yj)(g+Yℓ)=(4Y+1)²,   j,ℓ>0.
Then jℓ≤16. Unless jℓ=16, one of g,h is bounded. Reducing the
linear coefficient modulo Y shows that this smaller factor divides
three. For 3∣Y this gives g=1 or h=1, and the two factors are
both equal to 4Y+1.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter

set_option maxHeartbeats 2600000

variable {Y g h j l X Z A : ℕ}

private theorem small_factor (hy : 20000≤Y) (hy' : 3∣Y) (hg : 0<g) (hg' : g≤32)
    (_hh : 0<h) (hj : 0 < j) (hl : 0<l) (hjl : j*l≤16) (he : g*h=Y+1)
    (h₁ : g*j+h*l+Y*(j*l)=7+16*Y) :
    g=1 ∧ j=3 ∧ l=4 := by
  have hj' := (Nat.le_mul_of_pos_right j hl).trans hjl
  have hl' := (Nat.le_mul_of_pos_left l hj).trans hjl
  have h₂ : g^2*j+l+Y*(l+g*j*l)=7*g+16*g*Y := by
    nlinarith only [congrArg (g*·) h₁,congrArg (·*l) he]
  have h₃ : g^2*j+l ≡ 7*g [MOD Y] := by
    have h' := (dvd_mul_right Y (l+g*j*l)).modEq_zero_nat.add_left (g^2*j+l)
    have h'' := (dvd_mul_left Y (16*g)).modEq_zero_nat.add_left (7*g)
    rw [h₂] at h'
    simpa using h'.symm.trans h''
  have h₄ : g^2*j+l=7*g := by
    apply h₃.eq_of_lt_of_lt
    · have := Nat.mul_le_mul (Nat.pow_le_pow_left hg' 2) hj'
      omega
    omega
  have h₅ : l+g*j*l=16*g := by
    rw [h₄,show 16*g*Y=Y*(16*g) by ring] at h₂
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<Y) (Nat.add_left_cancel h₂)
  have h₆ : (g*j)^2+9=6*(g*j) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    nlinarith only [h₄,h₅,congrArg (·*(g*j)) h₄]
  have h₇ : g*j=3 := by
    have hd : ((g*j:ℕ)-3:ℤ)^2=0 := by
      zify at h₆
      rw [Nat.cast_mul]
      nlinarith only [h₆]
    have hz := sq_eq_zero_iff.mp hd
    omega
  have h₈ : g∣3 := ⟨j,h₇.symm⟩
  have h₉ := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h₈
  rcases h₉ with hh|hh
  · rw [hh,one_mul] at h₇
    rw [hh,h₇] at h₄
    omega
  rw [hh] at he
  omega

theorem first_factors (hy : 20000≤Y) (hy' : 3∣Y) (hg : 0<g)
    (hh : 0<h) (hj : 0 < j) (hl : 0<l) (he : g*h=Y+1)
    (h₀ : (h+Y*j)*(g+Y*l)=(4*Y+1)^2) :
    (g=1 ∧ j=3 ∧ l=4) ∨ (h=1 ∧ j=4 ∧ l=3) := by
  have h₁ : g*j+h*l+Y*(j*l)=7+16*Y := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<Y)
    nlinarith only [he,h₀]
  have h₂ : j*l<16 := by
    by_contra! hn
    have h₃ := Nat.mul_le_mul_left Y hn
    have h₄ := Nat.le_mul_of_pos_right g hj
    have h₅ := Nat.le_mul_of_pos_right h hl
    have := Nat.mul_le_mul (by omega : g≤7) (by omega : h≤7)
    omega
  by_cases h₃ : g≤32
  · exact Or.inl (small_factor hy hy' hg h₃ hh hj hl h₂.le he h₁)
  have h₄ : h≤32 := by
    by_contra! h'
    have hj' := (Nat.le_mul_of_pos_right j hl).trans h₂.le
    have hl' := (Nat.le_mul_of_pos_left l hj).trans h₂.le
    have h₅ := Nat.mul_le_mul_left Y (show j*l≤15 by omega)
    have h₆ := Nat.mul_le_mul_left g (show 33≤h by omega)
    have h₇ := Nat.mul_le_mul_right h (show 33≤g by omega)
    have h₈ := Nat.mul_le_mul_left g hj'
    have h₉ := Nat.mul_le_mul_left h hl'
    omega
  obtain ⟨h₅,h₆,h₇⟩ := small_factor hy hy' hh h₄ hg hl hj
    (by rw [mul_comm l j];exact h₂.le) (by rwa [mul_comm]) (by rwa [mul_comm l j,add_comm (h*l)])
  exact Or.inr ⟨h₅,h₇,h₆⟩


theorem pell_factors (hy : 20000≤Y) (hy' : 3∣Y)
    (hx : X=Y+1) (hz : X<Z) (hh : Y∣Z-1)
    (he : A=X*(4*Y+1)^2) (hd : X.lcm Z*Y∣A-X*Z) (h₀ : X*Z<A) :
    Z=4*Y+1 ∨ Z=X*(4*Y+1) := by
  let g := X.gcd Z
  let h := X/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (show 0<X by omega)
  have hgx : g∣X := Nat.gcd_dvd_left ..
  have hgz : g∣Z := Nat.gcd_dvd_right ..
  have h₁ : g*h=Y+1 := (Nat.mul_div_cancel' hgx).trans hx
  have hh' : 0<h := Nat.div_pos (Nat.le_of_dvd (by omega) hgx) hg
  have h₂ : X.Coprime Y := by
    rw [hx,Nat.coprime_self_add_left];exact Nat.coprime_one_left _
  have h₃ : Y∣Z-X := by
    rw [hx,add_comm Y,←Nat.sub_sub]
    exact Nat.dvd_sub hh (dvd_refl _)
  obtain ⟨j,hj⟩ := (h₂.of_dvd_left hgx).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_sub hgz hgx) h₃
  have hj₀ := Nat.pos_of_mul_pos_left (show 0<g*Y*j by omega)
  have hZ : Z=g*(h+Y*j) := by rw [mul_add,h₁,←mul_assoc];omega
  have hlcm : X.lcm Z=X*(h+Y*j) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.gcd_mul_lcm,mul_left_comm g X,←hZ]
  obtain ⟨l,hl⟩ := hd
  have hl₀ := Nat.pos_of_mul_pos_left (show 0<X.lcm Z*Y*l by omega)
  have h₄ : (h+Y*j)*(g+Y*l)=(4*Y+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<X)
    have hh : A=X*Z+X.lcm Z*Y*l := by omega
    rw [←he,hh,hlcm,hZ]
    ring
  rcases first_factors hy hy' hg hh' hj₀ hl₀ h₁ h₄ with ⟨hg',hj',_⟩|⟨hh₁,hj',_⟩
  · left
    rw [hg',one_mul] at h₁ hZ
    rw [hZ,h₁,hj']
    ring
  right
  rw [hh₁,mul_one] at h₁
  rw [hZ,h₁,hj',hx,hh₁]
  ring

end A211384Composite

#print axioms A211384Composite.pell_factors
