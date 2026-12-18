import A211384Track20FifthPower

/-!
# A complementary power bound for a strict decrease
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
variable {G h W Y F A b c f U S V X : ℕ}
variable {D e j : ℕ}

theorem fifth_power (hh : 0<h) (hj : j<e)
    (hG : G=2^j) (hW : W=2^(e-j)) (hD : 0<D) (hC : 0<C)
    (ha : A=B.gcd G) (hA : 64∣A) (ho : ¬2∣B/A)
    (h₁ : h*B*B+D=G*Y) (h₂ : B=D*W+Y+C) (h₃ : G*C+B*(1+h*Y)=h*B*B) :
    2^19*W^5<G^2 ∧ 5*e+20≤7*j := by
  have hw : 2≤W := by
    rw [hW]
    simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤e-j by omega)
  have ha' : A∣B := ha.symm ▸ Nat.gcd_dvd_left ..
  have hg : A∣G := ha.symm ▸ Nat.gcd_dvd_right ..
  have hb₀ : 0<B := by omega
  have h₀ : 0<A := by rw [ha];exact Nat.gcd_pos_of_pos_left _ hb₀
  let b := B/A
  have hb : 0<b := Nat.div_pos (Nat.le_of_dvd hb₀ ha') h₀
  have he : B=A*b := (Nat.mul_div_cancel' ha').symm
  obtain ⟨h₄,h₅⟩ := side_quarter hD hC hh h₁ h₂ h₃
  have h₆ : B∣G*C := (Nat.dvd_add_left (dvd_mul_right ..)).mp
    (h₃.symm ▸ (dvd_mul_left B (h*B)))
  have h₇ : b∣C := by
    have hr : b.Coprime (G/A) := by
      unfold b
      rw [ha]
      exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hb₀)
    exact hr.dvd_of_dvd_mul_left (by
      apply (Nat.mul_dvd_mul_iff_left h₀).mp
      rw [←mul_assoc,Nat.mul_div_cancel' hg,←he]
      exact h₆)
  obtain ⟨c,hc⟩ := h₇
  have h₈ : 4*c<A := Nat.lt_of_mul_lt_mul_right (a:=b)
    (by rw [←he,mul_assoc,mul_comm c,←hc];exact h₄)
  obtain ⟨⟨U,hu⟩,⟨f,hf⟩⟩ := side_square Nat.prime_two hG hD (by omega) h₁ h₅ hh ha' hg
  have h₉ : 4*(h*f)*W<U := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A^2)
    rw [←hu,show A^2*(4*(h*f)*W)=4*(h*(A^2*f))*W by ring,←hf]
    exact h₅
  have h₁₀ : 0<h*f := Nat.mul_pos hh (Nat.pos_of_mul_pos_left (show 0<A^2*f by omega))
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show U∣2^j by rw [←hG,hu];exact dvd_mul_left ..)
  obtain ⟨w,_,hw'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hG ▸ hg : A∣2^j)
  have h₁₁ : 8∣U := by
    have ht := Nat.mul_le_mul (show 1≤h*f from h₁₀) hw
    rw [one_mul] at ht
    rw [mul_assoc] at h₉
    have hu' : 2^3<(2:ℕ)^v := by omega
    exact hv.symm ▸ pow_dvd_pow 2 ((pow_right_strictMono₀ (by decide : 1<(2:ℕ))).lt_iff_lt.mp hu').le
  have h₁₂ := side_mod hA h₁₁ h₀ he hu hf h₁ ho h₃
  have h₁₃ : 2^19*W^5<G^2 := by
    have h₁₄ : A^2*W=2^(w*2+(e-j)) := by rw [hw',hW,pow_add,pow_mul]
    have h₁₅ (m : ℕ) := second_residue (m:=m) h₀ hb he hu hf hc (show A^2*W=A^2*W from rfl) h₁ h₂ h₃
    have h₁₆ := fifth_mod h₀ hb he hu hf hc (show A^2*W=A^2*W from rfl) h₁ h₂ h₃ rfl
      (show 0<U by omega)
    exact fifth_size h₈ (Nat.pos_of_mul_pos_left (show 0<b*c by omega)) (by omega)
      (by have := Nat.le_of_dvd h₀ hA;omega) hw h₉ rfl hu hw' hv h₁₄ h₁₅ h₁₆
  refine ⟨h₁₃,?_⟩
  rw [hW,hG,←pow_mul,←pow_add,←pow_mul] at h₁₃
  have := (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).lt_iff_lt.mp h₁₃
  omega

end A211384Track20
#print axioms A211384Track20.fifth_power
