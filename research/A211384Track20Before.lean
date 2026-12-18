import A211384Track20Cone
import A211384Aligned20Cross

/-!
# Prime comparisons inside the square of the predecessor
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
open A211384Reflect19.Aligned
variable {j c : ℕ}

theorem before (hp : p.Prime) (hp₀ : 3≤p)
    (hc : a (p*(p-1))=a (p-1)*(a p*c)) :
    a ((p-1)^2)+a (p-1) ≤ a (p-1)*((a (p-1)+1)*c) := by
  have h₁ := increasing (Nat.mul_lt_mul_of_pos_right
    (show p-1<p by omega) (by omega : 0<p-1))
  have h₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁)
    (Nat.dvd_sub (term_dvd (dvd_mul_left _ _)) (term_dvd (dvd_mul_left _ _)))
  rw [sq,←OMA.A211384.prime_increment p hp₀ hp,←hc]
  omega

theorem four_row (hj : 0<j) (hc : a ((2*j)^2) ≤ a (2*j)^2*c) :
    mult j (j*4)*mult 2 (2*j)^2 ≤ 6*c*mult j 4 := by
  have h₀ := pos _ (show 0<2*j by omega)
  have h₁ : mult j (j*4)*mult 2 (2*j) ≤ a (2*j)*c := by
    apply Nat.le_of_mul_le_mul_right _ h₀
    rw [mul_assoc,←mult_eq,show 2*(2*j)=j*4 by ring,←mult_eq,
      show j*(j*4)=(2*j)^2 by ring,mul_right_comm,←sq]
    exact hc
  have h₂ := Nat.mul_le_mul_right (mult 2 (2*j)) h₁
  rw [mul_assoc,←sq,mul_right_comm (a (2*j)),mul_comm (a (2*j)),←mult_eq,
    show 2*(2*j)=j*4 by ring,mult_eq j 4,show a 4=6 by decide] at h₂
  exact h₂.trans_eq (by ring)

theorem square_inside (hp : p.Prime)
    (ha : a (p^2)=a p^2) (hj : p-1=2*j) :
    A211384Tri.OddCross (p-1) ∨
    (16*mult j (j*4) ≤ 6*mult j 4 ∧ Cross j j 4) := by
  have h₁ := prime_exact_large hp (by rw [←sq,←sq,ha])
  have h₂ : 8≤p-1 := by
    by_contra! h
    have h₃ := Nat.pow_le_pow_left h₁ 2
    have h₄ := Nat.pow_le_pow_left (show p≤8 by omega) 2
    exact bounded (p^2) (by omega) ⟨by omega,Nat.Prime.not_prime_pow (by decide),
      by omega,by omega,square_exact_unit hp (by omega) ha⟩
  have hj' : 0<j := by omega
  by_cases ho : A211384Tri.OddCross (p-1)
  · exact Or.inl ho
  have h₃ := A211384Tri.odd_floor ho h₂ le_rfl
  rw [hj,A211384Tri.limit,if_pos (dvd_mul_right ..)] at h₃
  have h₄ := before (c:=1) hp (by omega) (by rw [mul_one,exact_start hp (by omega) ha])
  rw [hj,mul_one,mul_add,mul_one,←sq] at h₄
  have h₅ := four_row (c:=1) hj' (by rw [mul_one];omega)
  have h₆ := Nat.mul_le_mul_left (mult j (j*4)) (Nat.pow_le_pow_left h₃ 2)
  have h₇ := mult_lower (by decide : 0<4) j
  right
  exact ⟨by omega, find_cross hj' hj' (by decide : 0<4) (by omega)⟩

end A211384Track20
#print axioms A211384Track20.before
#print axioms A211384Track20.four_row
#print axioms A211384Track20.square_inside
