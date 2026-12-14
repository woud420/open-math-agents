import A211384GreedyPreceding

/-!
# Descent from the preceding square or an exceptional doubling factor
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem previous_descent {p : ℕ} (hp : p.Prime) (hp₀ : 26≤p)
    (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (h : a (p-1)^2≤a ((p-1)^2)) :
    Earlier (p^2) ∨
      (a ((p-1)^2)=a (p-1)^2 ∧ a (2*(p-1))=2*a (p-1) ∧
        a (p-1)+2≤a ((p-1)^2)-a ((p-1)^2-1) ∧ a (p-1)+2≤M ((p-1)^2)) := by
  by_cases hm : Earlier (p^2)
  · exact .inl hm
  obtain ⟨r,s,hr,hs,_,_,hz,h₀,_,_,h₁⟩ := square_deficit hp hp₀ hu hm ha
  have h₂ : s=1 := by
    by_contra! hn
    have := Nat.mul_pos (pos _ (by omega : 0<p-1)) (by omega : 0<s-1)
    omega
  rw [h₂] at hz
  have h₃ := Nat.le_of_dvd (by decide : 0<1+1) hz
  have h₄ := mult_lower (by omega : 0<p-1) 2
  have h₅ : 3≤(p-1)^2 := by have := Nat.pow_le_pow_left (show 2≤p-1 by omega) 2;omega
  have h₆ := greedy _ h₅
  exact .inr ⟨by omega, by rw [mult_eq,show mult 2 (p-1)=2 by omega],by omega,by omega⟩

theorem earlier_square {p : ℕ} (hp : p.Prime) (hp₀ : 26≤p)
    (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (h : a (p-1)^2≤a ((p-1)^2))
    (h' : a (p-1)^2<a ((p-1)^2) ∨ 2*a (p-1)<a (2*(p-1)) ∨
      M ((p-1)^2)≤a (p-1)+1) :
    Earlier (p^2) := by
  rcases previous_descent hp hp₀ hu ha h with h₀|h₀
  · exact h₀
  omega

#print axioms previous_descent
#print axioms earlier_square
end A211384Greedy
