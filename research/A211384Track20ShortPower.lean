import A211384Track20ShortBits

/-!
# An exponent separation for a binary predecessor in two blocks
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
variable {G h W Y D A e j : ℕ}

theorem side_power (hh : 0<h) (hj : j<e)
    (hG : G=2^j) (hW : W=2^(e-j))
    (hD : 0<D) (ha : A∣B) (hg : A∣G) (hA : 64∣A) (ho : ¬2∣B/A)
    (h₁ : h*B*B+D=G*Y) (h₃ : G*C+B*(1+h*Y)=h*B*B) (h₄ : 4*(h*D)*W<G) :
    28*A^2*W<G ∧ e+17≤2*j := by
  have hw : 2≤W := by
    rw [hW]
    simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤e-j by omega)
  obtain ⟨⟨U,hu⟩,⟨f,hf⟩⟩ := side_square Nat.prime_two hG hD (by omega) h₁ h₄ hh ha hg
  have h₅ : 4*(h*f)*W<U := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A^2)
    rw [←hu,show A^2*(4*(h*f)*W)=4*(h*(A^2*f))*W by ring,←hf]
    exact h₄
  have h₆ : 0<A := by
    by_contra! h₀
    rw [show A=0 by omega] at hf
    simp at hf
    omega
  have h₇ : 0<f := Nat.pos_of_mul_pos_left (by omega : 0<A^2*f)
  have h₈ := Nat.mul_le_mul (show 1≤h*f from Nat.mul_pos hh h₇) hw
  have h₉ : 8<U := by rw [one_mul] at h₈;rw [mul_assoc] at h₅;omega
  have h₁₀ : 8∣U := by
    have hv : U∣2^j := by rw [←hG,hu];exact dvd_mul_left ..
    obtain ⟨v,_,hv'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv
    rw [hv'] at h₉ ⊢
    have hv₀ : 3<v := (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).lt_iff_lt.mp h₉
    exact pow_dvd_pow 2 hv₀.le
  have h₁₁ := side_mod hA h₁₀ h₆ (Nat.mul_div_cancel' ha).symm hu hf h₁ ho h₃
  have h₁₂ : 7≤h*f := by omega
  have h₁₃ := Nat.mul_le_mul_right W h₁₂
  have h₁₄ : 28*A^2*W<G := by
    rw [hu,show 28*A^2*W=A^2*(28*W) by ring]
    apply Nat.mul_lt_mul_of_pos_left _ (pow_pos h₆ _)
    rw [mul_assoc] at h₅
    omega
  have h₁₅ := Nat.pow_le_pow_left (Nat.le_of_dvd h₆ hA) 2
  have h₁₆ : 2^(16+(e-j))<(2:ℕ)^j := by
    rw [←hG,pow_add,←hW]
    apply lt_of_le_of_lt _ h₁₄
    exact Nat.mul_le_mul_right _ (by omega)
  have := (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).lt_iff_lt.mp h₁₆
  omega

end A211384Track20
#print axioms A211384Track20.side_power
