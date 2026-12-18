import A211384Track20ShortQuarter

/-!
# Extracting a square and lifting the remaining factor modulo eight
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
variable {G h W Y D A b f U : ℕ}

theorem side_square (hr : r.Prime) (hG : G=r^k) (hD : 0<D) (hW : 0<W)
    (h₁ : h*B*B+D=G*Y) (h₂ : 4*(h*D)*W<G) (hh : 0<h)
    (ha : A∣B) (hg : A∣G) :
    A^2∣G ∧ A^2∣D := by
  have h₃ : D<G := by
    have h₄ := Nat.le_mul_of_pos_left D hh
    have h₅ := Nat.le_mul_of_pos_right (4*(h*D)) hW
    omega
  have h₄ : A^2∣h*B*B := (pow_dvd_pow_of_dvd ha 2).trans
    (by rw [sq,mul_assoc];exact dvd_mul_left ..)
  have h₅ : A^2∣G := by
    obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow hr).mp (hG ▸ hg : A∣r^k)
    by_contra hn
    have hg' : G∣A^2 := by
      rw [hG,hv,←pow_mul] at hn ⊢
      exact pow_dvd_pow _ (le_of_not_ge (fun hl => hn (pow_dvd_pow _ hl)))
    have h₆ : G∣D := (Nat.dvd_add_right (hg'.trans h₄)).mp (by
      rw [h₁];exact dvd_mul_right ..)
    exact h₃.not_ge (Nat.le_of_dvd hD h₆)
  exact ⟨h₅,(Nat.dvd_add_right h₄).mp (by rw [h₁];exact dvd_mul_of_dvd_left h₅ _)⟩

theorem side_mod (ha : 64∣A) (hU : 8∣U) (h₀ : 0<A)
    (hb : B=A*b) (hg : G=A^2*U) (hd : D=A^2*f)
    (h₁ : h*B*B+D=G*Y) (ho : ¬2∣b) (h₃ : G*C+B*(1+h*Y)=h*B*B) :
    (h*f)%8=7 := by
  have h₄ : h*b*b+f=U*Y := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos h₀ 2)
    rw [hg,hb,hd] at h₁
    linarith only [h₁]
  have h₅ : 8∣h*b*b+f := by rw [h₄];exact dvd_mul_of_dvd_left hU _
  have h₆ : 2∣A*U*C := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left ((by decide : 2∣64).trans ha) _) _
  have h₇ : A*U*C+b*(1+h*Y)=h*A*b*b := by
    apply Nat.eq_of_mul_eq_mul_left h₀
    rw [hg,hb] at h₃
    linarith only [h₃]
  have h₈ : 2∣h*A*b*b := by
    rw [mul_assoc,mul_comm h A]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((by decide : 2∣64).trans ha) _) _
  have h₉ : ¬2∣h*b := by
    intro hh
    have hh' := (Nat.prime_two.dvd_mul.mp hh).resolve_right ho
    have h₁₀ := dvd_mul_of_dvd_left hh' Y
    have h₁₁ := dvd_mul_of_dvd_right h₁₀ b
    rw [mul_add b,mul_one] at h₇
    omega
  have h₁₀ := dvd_mul_of_dvd_left h₅ h
  rw [add_mul,show h*b*b*h=(h*b)^2 by ring,mul_comm f h] at h₁₀
  have h₁₁ : (h*b)^2%8=1 := by
    rw [Nat.pow_mod]
    have h₁₂ : h*b%8=1 ∨ h*b%8=3 ∨ h*b%8=5 ∨ h*b%8=7 := by omega
    rcases h₁₂ with e|e|e|e <;> rw [e]
  omega

end A211384Track20
#print axioms A211384Track20.side_square
#print axioms A211384Track20.side_mod
