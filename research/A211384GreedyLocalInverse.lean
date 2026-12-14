import A211384GreedyCrossLift

/-!
# A local inverse between two earlier multiples of the same divisor
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem inverse_jump {n x i y e : ℕ} (hi : i < n-1) (hy : y<x)
    (ha : x∣n) (hb : e∣n-1) (hc : x∣ i) (hd : e∣ i) (he : e∣y)
    (hu : Bad n) :
    let X := a x
    let Y := a e
    let S := a n-a i
    let g := X-a y
    ∃ u, 0<u ∧ S=X*u ∧ g*u ≡ 1 [MOD Y] ∧
      ((x=y+1 ∧ X=a y+1 ∧ u=1 ∧ S=X) ∨ X*(Y+1)≤g*S) := by
  intro X Y S g
  have h₀ := increasing hi
  have h₁ := increasing hy
  have h₂ := hu.2.2.2.2
  obtain ⟨u,hu'⟩ := Nat.dvd_sub (term_dvd ha) (term_dvd hc)
  change S=X*u at hu'
  have h₃ : 0<u := Nat.pos_of_mul_pos_left (show 0<X*u by unfold S at *;omega)
  have h₄ : S ≡ 1 [MOD Y] := by
    symm
    apply (Nat.modEq_iff_dvd' (show 1≤S by unfold S;omega)).mpr
    rw [show S-1=a (n-1)-a i by unfold S;omega]
    exact Nat.dvd_sub (term_dvd hb) (term_dvd hd)
  have h₅ : g ≡ X [MOD Y] := by
    apply (Nat.modEq_iff_dvd' (show g≤X from Nat.sub_le ..)).mpr
    rw [show X-g=a y from Nat.sub_sub_self h₁.le]
    exact term_dvd he
  have h₆ := (h₅.mul_right u).trans (hu' ▸ h₄ : X*u ≡ 1 [MOD Y])
  have h₇ : 0<g := Nat.sub_pos_of_lt h₁
  refine ⟨u,h₃,hu',h₆,?_⟩
  have h₈ := Nat.mul_pos h₇ h₃
  rcases (show 1≤g*u from h₈).eq_or_lt with h|h
  · have h₉ : g=1 := Nat.eq_one_of_dvd_one ⟨u,h⟩
    have h₁₀ : u=1 := by rw [h₉,one_mul] at h;omega
    have h₁₁ : X=a y+1 := by unfold g at h₉;omega
    have h₁₂ : x=y+1 := by
      by_contra! hn
      have := increasing (show y<y+1 by omega)
      have := increasing (show y+1<x by omega)
      unfold X at *;omega
    exact .inl ⟨h₁₂,h₁₁,h₁₀,by rw [hu',h₁₀,mul_one]⟩
  have h₉ := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp h₆.symm)
  right
  rw [hu',mul_left_comm g X]
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms inverse_jump
end A211384Greedy
