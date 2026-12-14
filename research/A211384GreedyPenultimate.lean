import A211384GreedyDichotomy

/-!
# A second restriction from the factor p minus two
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem last_factor {X Y U r : ℕ} (hu : 0<U) (h : r<Y)
    (hd : U∣X*(Y-r)) :
    missing U X ∣ Y-r ∧
    (Y=U+r ∨ Y+missing U X≤U+r ∨ U+r+missing U X≤Y) := by
  have h₀ := (lift_iff hu).mp hd
  have h₁ : missing U X∣U := by
    have h₁ : U.gcd X * missing U X=U := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    exact ⟨_,h₁.symm.trans (mul_comm ..)⟩
  refine ⟨h₀,?_⟩
  rcases lt_trichotomy U (Y-r) with h₂|h₂|h₂
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂) (Nat.dvd_sub h₀ h₁)
    omega
  · omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂) (Nat.dvd_sub h₁ h₀)
  omega

theorem penultimate {p : ℕ} (hp : p.Prime) (hp₀ : 26≤p)
    (hu : Bad (p^2)) (hm : ¬Earlier (p^2)) (ha : a (p^2)=a p^2) :
    let X := a p
    let Y := a (p-1)
    let U := a (p-2)
    let Z := mult 2 (p-1)
    let g := a ((p-1)^2)-a ((p-1)^2-1)
    ∃ r s, 2≤r ∧ 0<s ∧ s≤r ∧ r<Y ∧ Z∣s+1 ∧ Z≤r+1 ∧
      a ((p-1)^2)+Y*(s-1)=Y^2 ∧ a (p*(p-2))=X*(Y-r) ∧
      (s=r ∧ g=r ∨ s<r ∧ Y+r≤g) ∧ missing U X∣Y-r ∧
      (Y=U+r ∨ Y+missing U X≤U+r ∨ U+r+missing U X≤Y) := by
  intro X Y U Z g
  obtain ⟨r,s,h₁,h₂,h₃,h₄,h₅,h₆,h₇,_,h₈⟩ := square_deficit hp hp₀ hu hm ha
  have h₉ := Nat.le_of_dvd (by omega : 0<s+1) h₅
  have h₁₀ : a (p*(p-2))=X*(Y-r) := by
    unfold X Y
    rw [Nat.mul_sub (a p),mul_comm (a p) (a (p-1)),mul_comm (a p) r]
    omega
  have h₁₁ := term_dvd (dvd_mul_left (p-2) p)
  rw [h₁₀] at h₁₁
  exact ⟨r,s,h₁,h₂,h₃,h₄,h₅,by unfold Z;omega,h₆,h₁₀,h₈,
    last_factor (pos _ (by omega)) h₄ h₁₁⟩

#print axioms penultimate
end A211384Greedy
