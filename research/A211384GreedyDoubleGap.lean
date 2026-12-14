import A211384GreedyDoubling

/-!
# Short growth between two successive doubles restricts the quotient difference
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem double_gap {p : ℕ} (hp : p.Prime) (hp₀ : 5≤p) (hu : Bad (p^2))
    (ha : a (p^2)=a p^2) :
    let B := mult 2 p
    let Z := mult 2 (p-1)
    let Y := a (p-1)
    let W := a (2*p-1)-a (2*(p-1))
    W≤M (2*p-1) ∧ (B-Z)*Y+B≤W+3*a p ∧
      ((W≤Z → B=Z+1 ∨ B=Z+2 ∨ B=Z+3) ∧
       (W<Z → B=Z+1 ∨ B=Z+2)) := by
  intro B Z Y W
  have h₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁ := (two_factors hp hp₀ hu ha).2.2.2.2.1
  have h₂ := greedy (2*p-1) (by omega)
  rw [show 2*p-1-1=2*(p-1) by omega] at h₂
  have h₃ := (greedy (2*p) (by omega)).trans (twice_modulus hp)
  have h₄ := increasing (show 2*(p-1)<2*p-1 by omega)
  have h₅ : a (2*p-1)=Z*Y+W := by
    rw [←show a (2*(p-1))=Z*Y from mult_eq ..]
    exact (Nat.add_sub_of_le h₄.le).symm
  have h₆ : a (2*p)=B*Y+B := by rw [mult_eq,h₀,mul_add,mul_one]
  have h₇ : (B-Z)*Y+B≤W+3*a p := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right Y (show Z≤B by omega)
    omega
  refine ⟨h₂,h₇,?_,?_⟩
  · intro h
    by_contra! hn
    have := Nat.mul_le_mul_right Y (show 4≤B-Z by omega)
    change a p=Y+1 at h₀
    omega
  intro h
  by_contra! hn
  have := Nat.mul_le_mul_right Y (show 3≤B-Z by omega)
  change a p=Y+1 at h₀
  omega

theorem prime_after_double {p : ℕ} (hp : p.Prime) (hp₀ : 5≤p) (hu : Bad (p^2))
    (ha : a (p^2)=a p^2) (hp' : (2*p-1).Prime) :
    mult 2 p=mult 2 (p-1)+1 ∨ mult 2 p=mult 2 (p-1)+2 := by
  apply (double_gap hp hp₀ hu ha).2.2.2
  have h := OMA.A211384.prime_increment _ (by omega) hp'
  rw [show 2*p-1-1=2*(p-1) by omega] at h
  have := mult_lower (by omega : 0<p-1) 2
  omega

#print axioms double_gap
#print axioms prime_after_double
end A211384Greedy
