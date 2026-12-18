import A211384Track20ShortLargeSize

/-!
# Comparing all powers of two without a relative gap assumption
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {G h W Y D A T e j : ℕ}

theorem upper_power (hh : 0<h) (hj : j<e) (hr : 0<r) (hb₀ : 0<B)
    (hG : G=2^j) (hW : W=2^(e-j)) (hD : 0<D)
    (ha : A=B.gcd G) (ht : Y=B+T) (hy : Y≤r*B)
    (h₁ : h*B*B+D=G*Y) (h₂ : C=D*W+T) (h₃ : G*C=B*(1+h*T)) :
    W^2<2*r^10*G := by
  have hw : 2≤W := by
    rw [hW]
    simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤e-j by omega)
  have hG₀ : 0<G := by rw [hG];positivity
  have ha' : A∣B := ha.symm ▸ Nat.gcd_dvd_left ..
  have hg : A∣G := ha.symm ▸ Nat.gcd_dvd_right ..
  have h₀ : 0<A := by rw [ha];exact Nat.gcd_pos_of_pos_left _ hb₀
  let b := B/A
  have hb : 0<b := Nat.div_pos (Nat.le_of_dvd hb₀ ha') h₀
  have he : B=A*b := (Nat.mul_div_cancel' ha').symm
  obtain ⟨h₄,h₅⟩ := upper_bounds hb₀ hh hD hG₀ ht hy h₁ h₂ h₃
  have h₆ : B∣G*C := by rw [h₃];exact dvd_mul_right ..
  have h₇ : b∣C := by
    have hr' : b.Coprime (G/A) := by
      unfold b
      rw [ha]
      exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hb₀)
    exact hr'.dvd_of_dvd_mul_left (by
      apply (Nat.mul_dvd_mul_iff_left h₀).mp
      rw [←mul_assoc,Nat.mul_div_cancel' hg,←he]
      exact h₆)
  obtain ⟨c,hc⟩ := h₇
  have h₈ : c≤r^2*A := Nat.le_of_mul_le_mul_right (c:=b)
    (by rw [mul_assoc (r^2),←he,mul_comm c,←hc];exact h₄) hb
  obtain ⟨w,_,hw'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hG ▸ hg : A∣2^j)
  by_cases h₉ : A^2∣G
  case neg =>
    have hn := h₉
    have hg' : G∣A^2 := by
      rw [hG,hw',←pow_mul] at hn ⊢
      exact pow_dvd_pow _ (le_of_not_ge (fun hl => hn (pow_dvd_pow _ hl)))
    have h₁₀ : G∣h*B*B := (hg'.trans (pow_dvd_pow_of_dvd ha' 2)).trans
      (by rw [sq,mul_assoc];exact dvd_mul_left ..)
    have h₁₁ : G∣D := (Nat.dvd_add_right h₁₀).mp (by rw [h₁];exact dvd_mul_right ..)
    have h₁₂ := Nat.mul_le_mul_left h (Nat.le_of_dvd hD h₁₁)
    have h₁₃ := Nat.le_mul_of_pos_left G hh
    have h₁₄ : W<r^3 := Nat.lt_of_mul_lt_mul_right
      (((by rw [mul_comm W];exact Nat.mul_le_mul_right _ (h₁₃.trans h₁₂)) :
        W*G≤h*D*W).trans_lt h₅)
    have h₁₅ := Nat.pow_lt_pow_left h₁₄ (by decide : 2≠0)
    rw [←pow_mul] at h₁₅
    have h₁₆ := Nat.pow_le_pow_right hr (by decide : 3*2≤10)
    have h₁₇ := Nat.le_mul_of_pos_right (2*r^10) hG₀
    omega
  have h₁₀ : A^2∣h*B*B := (pow_dvd_pow_of_dvd ha' 2).trans
    (by rw [sq,mul_assoc];exact dvd_mul_left ..)
  have h₁₁ : A^2∣D := (Nat.dvd_add_right h₁₀).mp (by rw [h₁];exact dvd_mul_of_dvd_left h₉ _)
  obtain ⟨U,hu⟩ := h₉
  obtain ⟨f,hf⟩ := h₁₁
  have h₁₂ : h*f*W<r^3*U := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A^2)
    rw [mul_left_comm (A^2) (r^3),←hu,show A^2*(h*f*W)=h*(A^2*f)*W by ring,←hf]
    exact h₅
  have h₁₃ : 0<h*f := Nat.mul_pos hh (Nat.pos_of_mul_pos_left (show 0<A^2*f by omega))
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show U∣2^j by rw [←hG,hu];exact dvd_mul_left ..)
  have h₁₄ : A^2*W=2^(w*2+(e-j)) := by rw [hw',hW,pow_add,pow_mul]
  have h₁₅ (m : ℕ) := upper_mod (m:=m) h₀ hb he hu hf hc
    (show A^2*W=A^2*W from rfl) h₁ h₂ h₃
  apply upper_size hr hw h₀ h₁₃ rfl hu h₈ h₁₂
  rcases le_total v (w*2+(e-j)) with h|h
  · exact .inr (Nat.le_of_dvd (by omega) (h₁₅ U (by rw [hv,h₁₄];exact pow_dvd_pow _ h) dvd_rfl))
  exact .inl (Nat.le_of_dvd (by omega) (h₁₅ (A^2*W) dvd_rfl (by rw [hv,h₁₄];exact pow_dvd_pow _ h)))

end A211384Track20
#print axioms A211384Track20.upper_power
