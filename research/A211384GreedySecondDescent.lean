import A211384GreedyRepeat

/-!
# Strict descent one block earlier or an explicit exceptional inequality
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem descend_second {n d : ℕ} (hd : 26≤d) (hl : 3*d≤n) (ha : d∣n)
    (hb : d-1∣n-1) (hu : Bad n) :
    let j := twiceBack n d
    let S := a n-a (n-d)
    let R := a (n-d)-a (j-1)
    (a j=a (j-1)+1 ∧ Bad j ∧ Earlier n) ∨
      2*S≤R ∨ a (d-1)*a d+R≤M j*S := by
  intro j S R
  obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := second_indices (by omega) hl ha hb
  have hj : 26≤j := by unfold j twiceBack;omega
  have hi := increasing (show j-1<j by omega)
  by_cases h : a j=a (j-1)+1
  · have h' : Bad j := ⟨h₃,h₂,by omega,by omega,h⟩
    exact .inl ⟨h,h',j,h₁,h'⟩
  obtain ⟨u,v,r,s,_,_,_,_,h₄,_,h₅,_,h₆,h₇⟩ := second_blocks (by omega) hl ha hb hu
  have h₈ : S=u*a d := by unfold S;omega
  have h₉ : R=r*a d := by unfold R;change a (n-d)=a (j-1)+r*a d at h₅;omega
  right
  rw [h₈,h₉]
  rcases repeat_growth h₆ h₇ (show 2≤a j-a (j-1) by omega) (greedy j (by omega)) with h'|h'
  · left;rw [←mul_assoc]; exact Nat.mul_le_mul_right _ h'
  right;rw [←add_mul,←mul_assoc]; exact Nat.mul_le_mul_right _ h'

theorem greedy_second {n d : ℕ} (hd : 26≤d) (hl : 3*d≤n) (ha : d∣n)
    (hb : d-1∣n-1) (hu : Bad n)
    (h : a (n-d)-a (n-2*d)<2*a d)
    (h' : M (twiceBack n d)*(cost (n-d) (d-1)+1)≤a (d-1)*a d) :
    Earlier n := by
  have h₀ : twiceBack n d-1=n-2*d := Nat.add_sub_cancel ..
  have h₁ := increasing (show n-2*d<n-d by omega)
  have h₂ := increasing (show n-d<n by omega)
  have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂)
    (Nat.dvd_sub (term_dvd ha) (term_dvd (Nat.dvd_sub ha (dvd_refl d))))
  have h₄ := greedy_ceiling (by omega : 2≤n-d) (by omega) hu
  rw [show n-1-(n-d)=d-1 by omega] at h₄
  have h₅ := (Nat.mul_le_mul_left (M (twiceBack n d))
    (show a n-a (n-d)≤cost (n-d) (d-1)+1 by omega)).trans h'
  rcases descend_second hd hl ha hb hu with he|he|he
  · exact he.2.2
  · rw [h₀] at he;omega
  rw [h₀] at he;omega

#print axioms descend_second
#print axioms greedy_second
end A211384Greedy
