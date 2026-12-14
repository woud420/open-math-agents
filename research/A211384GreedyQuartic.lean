import A211384GreedySquareWidth

/-!
# Strict quartic growth or a smaller counterexample at a prime square
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem quartic_gap {p : ℕ} (hp : p.Prime) (hp₀ : 6≤p)
    (hu : Bad (p^4)) (hm : ¬Earlier (p^4)) :
    let X := a p
    let A := a (p^2)
    let B := a (p^2-1)
    let g := A-B
    ∃ w, g<X ∧ g^2<B ∧ X<w ∧ B+1≤g*w ∧
      a (p^4)=A*(B+w) ∧ A*(A+2)≤a (p^4) := by
  intro X A B g
  have h₀ : p^4=(p^2)^2 := by rw [←pow_mul]
  have h₁ : p^2-1∣p^4-1 := Nat.pow_sub_one_dvd_pow_sub_one p (by decide)
  obtain ⟨h₂,h₃⟩ := aligned_gap hp (by omega) hu (pow_dvd_pow p (by decide)) h₁
  obtain ⟨w,_,h₄,h₅,_⟩ := squared_bound (by nlinarith : 26≤p^2)
    (Nat.Prime.not_prime_pow (by decide)) (h₀ ▸ hu) (h₀ ▸ hm)
  have h₆ := prime_square_minimum hp (by omega)
  have h₇ := increasing (show p^2-1<p^2 by have := pow_pos hp.pos 2;omega)
  have h₈ : B+g=A := Nat.add_sub_of_le h₇.le
  change g<X at h₂
  change B+1≤g*w at h₅
  change X^2≤A at h₆
  have h₉ : X<w := by
    by_contra! h
    have h₁₁ := Nat.mul_le_mul_left g h
    have h₁₂ := Nat.mul_le_mul_right X (show g+1≤X by omega)
    rw [add_mul,one_mul,←sq] at h₁₂
    omega
  rw [←h₀] at h₄
  change a (p^4)=A*(B+w) at h₄
  exact ⟨w,h₂,h₃,h₉,h₅,h₄,by rw [h₄];exact Nat.mul_le_mul_left _ (by omega)⟩

theorem quartic_descent {p : ℕ} (hp : p.Prime) (hp₀ : 6≤p)
    (hu : Bad (p^4)) (hs : a (p^4)<a (p^2)*(a (p^2)+2)) :
    Earlier (p^4) := by
  by_contra hm
  obtain ⟨_,_,_,_,_,_,h⟩ := quartic_gap hp hp₀ hu hm
  exact hs.not_ge h

#print axioms quartic_gap
#print axioms quartic_descent
end A211384Greedy
