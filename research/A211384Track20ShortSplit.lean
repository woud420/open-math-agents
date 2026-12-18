import A211384Track20ShortGapBound

/-!
# The part of the prime quotient coprime to the base divides the small residue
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
variable {G h W Y D : ℕ}

theorem gap_split (hr : r.Prime) (hG : G=r^k) (hB : 0<B) (hw : 0<W) (hD : 0<D) (hC : 0<C)
    (hc : C<Y) (hb : 2*Y≤B) (hh : 0<h)
    (h₁ : h*B*B+D=G*Y)
    (h₂ : B=D*W+Y+C) (h₃ : G*C+B*(1+h*Y)=h*B*B) :
    let A := B.gcd G
    B/A∣C ∧ A∣Y+C ∧ A*W< B/A ∧ B/A<Y := by
  intro A
  have hA : 0<A := Nat.gcd_pos_of_pos_left _ hB
  have ha : A∣B := Nat.gcd_dvd_left ..
  have hg : A∣G := Nat.gcd_dvd_right ..
  have h₄ : B∣G*C := (Nat.dvd_add_left (dvd_mul_right ..)).mp
    (h₃.symm ▸ (dvd_mul_left B (h*B)))
  have h₅ : B/A∣C := (Nat.coprime_div_gcd_div_gcd hA).dvd_of_dvd_mul_left (by
    apply (Nat.mul_dvd_mul_iff_left hA).mp
    rw [←mul_assoc,Nat.mul_div_cancel' ha,Nat.mul_div_cancel' hg];exact h₄)
  have h₆ : A∣D := (Nat.dvd_add_right (dvd_mul_of_dvd_right ha _)).mp
    (by rw [h₁];exact dvd_mul_of_dvd_left hg _)
  have h₇ : A∣Y+C := (Nat.dvd_add_right (dvd_mul_of_dvd_left h₆ W)).mp
    (by rw [←add_assoc,←h₂];exact ha)
  have h₈ : A*W<B/A := by
    have h₁₀ : B< G := by
      have := Nat.mul_le_mul_right B (Nat.mul_le_mul_right B (show 1≤h from hh))
      rw [one_mul] at this
      apply Nat.lt_of_mul_lt_mul_right (a:=Y)
      exact (Nat.mul_le_mul_left B (show Y≤B by omega)).trans_lt (by omega)
    have h₁₁ : A^2∣G := by
      obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow hr).mp (hG ▸ hg : A∣r^k)
      by_contra hn
      have hg' : G∣A^2 := by
        rw [hG,hv,←pow_mul] at hn ⊢
        exact pow_dvd_pow _ (le_of_not_ge (fun hl => hn (pow_dvd_pow _ hl)))
      have h₁₂ : G∣h*B*B := (hg'.trans (pow_dvd_pow_of_dvd ha 2)).trans
        (by rw [sq,mul_assoc];exact dvd_mul_left ..)
      have h₁₃ : G∣D := (Nat.dvd_add_right h₁₂).mp (by rw [h₁];exact dvd_mul_right ..)
      have h₁₄ := Nat.le_of_dvd hD h₁₃
      have h₁₅ := Nat.mul_le_mul_left D (show 1≤W from hw)
      rw [mul_one] at h₁₅
      omega
    have h₁₂ : A^2∣h*B*B := (pow_dvd_pow_of_dvd ha 2).trans
      (by rw [sq,mul_assoc];exact dvd_mul_left ..)
    have h₁₃ : A^2∣D := (Nat.dvd_add_right h₁₂).mp
      (by rw [h₁];exact dvd_mul_of_dvd_left h₁₁ _)
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    rw [Nat.mul_div_cancel' ha,←mul_assoc,←sq]
    have := Nat.mul_le_mul_right W (Nat.le_of_dvd hD h₁₃)
    omega
  exact ⟨h₅,h₇,h₈,(Nat.le_of_dvd hC h₅).trans_lt hc⟩

end A211384Track20
#print axioms A211384Track20.gap_split
