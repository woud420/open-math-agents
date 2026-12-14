import A211384GreedyTwoSquares

/-!
# An exact square gives a deficit at the preceding composite square
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem square_deficit {p : ℕ} (hp : p.Prime) (hp₀ : 26≤p)
    (hu : Bad (p^2)) (hm : ¬Earlier (p^2)) (ha : a (p^2)=a p^2) :
    let X := a p
    let Y := a (p-1)
    let Z := mult 2 (p-1)
    let g := a ((p-1)^2)-a ((p-1)^2-1)
    ∃ r s, 2≤r ∧ 0<s ∧ s≤r ∧ r<Y ∧ Z∣s+1 ∧
      a ((p-1)^2)+Y*(s-1)=Y^2 ∧ a (p*(p-2))+r*X=Y*X ∧
      Y*(Z-2)≤Y^2-a ((p-1)^2) ∧
      (s=r ∧ g=r ∨ s<r ∧ Y+r≤g) := by
  intro X Y Z g
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ : scale p=1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pos (p-1) (by omega)) (pos p hp.pos))
    have h₂ := hu.2.2.2.2
    rw [ha,(scale_eq hp (by omega) hu).2,h₀] at h₂
    rw [h₀]
    nlinarith only [h₂]
  obtain ⟨c,r,s,hc,hc',hr,hs,h₂,h₃,h₄,h₅,h₆,h₇⟩ := two_squares hp hp₀ hu hm
  rw [h₁] at hc' h₅
  rw [show c=1 by omega,mul_one] at h₂
  rw [show c=1 by omega,mul_one] at h₅
  have h₈ := pos _ (Nat.mul_pos hp.pos (by omega : 0<p-2))
  have h₉ : r<Y := Nat.lt_of_mul_lt_mul_right (show r*X<Y*X by
    unfold X Y;omega)
  change r=s ∧ g=r ∨ s<r ∧ Y+r≤g ∨ r<s ∧ Y+g≤r at h₇
  have h₁₀ : s≤r := by omega
  have h₁₁ : a ((p-1)^2)+Y*(s-1)=Y^2 := by
    rw [h₀] at h₂
    unfold Y
    rw [Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_right (a (p-1)) hs
    rw [mul_add,mul_one,←sq] at h₂
    rw [mul_comm s] at h₃
    omega
  have h₁₂ : Z≤s+1 := Nat.le_of_dvd (by omega) h₅
  have h₁₃ := Nat.mul_le_mul_left Y (show Z-2≤s-1 by omega)
  refine ⟨r,s,hr,hs,h₁₀,h₉,h₅,h₁₁,?_,by omega,by omega⟩
  exact h₄.symm.trans h₂

#print axioms square_deficit
end A211384Greedy
