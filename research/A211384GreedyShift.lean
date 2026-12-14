import A211384GreedyMesh

/-!
# The second block on the two progressions through n and n minus one
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


def twiceBack (n d : ℕ) := n-2*d+1

theorem second_indices {n d : ℕ} (hd : 7≤d) (hl : 3*d≤n) (ha : d∣n)
    (hb : d-1∣n-1) :
    d∣n-d ∧ d-1∣n-d ∧ d∣n-2*d ∧ d-1∣twiceBack n d ∧
    twiceBack n d<n ∧ ¬(twiceBack n d).Prime ∧ 1<twiceBack n d := by
  have h₁ := Nat.dvd_sub ha (dvd_refl d)
  have h₂ : d-1∣n-d := by simpa only [show n-1-(d-1)=n-d by omega] using Nat.dvd_sub hb (dvd_refl (d-1))
  have h₃ := Nat.dvd_sub ha (dvd_mul_left d 2)
  have h₄ : d-1∣twiceBack n d := by
    rw [twiceBack,show n-2*d+1=n-d-(d-1) by omega]
    exact Nat.dvd_sub h₂ (dvd_refl _)
  have h₅ : d<twiceBack n d := by unfold twiceBack;omega
  refine ⟨h₁,h₂,h₃,h₄,by unfold twiceBack;omega,?_,by omega⟩
  intro hp
  exact ((Nat.dvd_prime hp).mp h₄).elim (by omega) (by omega)

theorem second_blocks {n d : ℕ} (hd : 7≤d) (hl : 3*d≤n) (ha : d∣n)
    (hb : d-1∣n-1) (hu : Bad n) :
    let X := a d
    let Y := a (d-1)
    let j := twiceBack n d
    let g := a j-a (j-1)
    ∃ u v r s, 0<u ∧ 0<v ∧ 0<r ∧ 0<s ∧
      a n=a (n-d)+u*X ∧ a (n-1)=a (n-d)+v*Y ∧
      a (n-d)=a (j-1)+r*X ∧ a (n-d)=a j+s*Y ∧
      u*X=v*Y+1 ∧ r*X=s*Y+g := by
  intro X Y j g
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := second_indices hd hl ha hb
  have hj : j-1=n-2*d := Nat.add_sub_cancel ..
  rw [←hj] at h₃
  have h₅ := increasing (show n-d<n by omega)
  have h₆ := increasing (show n-d<n-1 by omega)
  have h₇ := increasing (show j-1<n-d by omega)
  have h₈ := increasing (show j<n-d by omega)
  have h₉ := increasing (show j-1<j by unfold j twiceBack;omega)
  obtain ⟨u,hu'⟩ := Nat.dvd_sub (term_dvd ha) (term_dvd h₁)
  obtain ⟨v,hv⟩ := Nat.dvd_sub (term_dvd hb) (term_dvd h₂)
  obtain ⟨r,hr⟩ := Nat.dvd_sub (term_dvd h₁) (term_dvd h₃)
  obtain ⟨s,hs⟩ := Nat.dvd_sub (term_dvd h₂) (term_dvd h₄)
  rw [mul_comm] at hu' hv hr hs
  change a (n-d)-a j=s*Y at hs
  change a n-a (n-d)=u*X at hu'
  change a (n-1)-a (n-d)=v*Y at hv
  change a (n-d)-a (j-1)=r*X at hr
  have h := hu.2.2.2.2
  unfold g
  refine ⟨u,v,r,s,?_,?_,?_,?_,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · exact Nat.pos_of_mul_pos_right (show 0<u*X by omega)
  · exact Nat.pos_of_mul_pos_right (show 0<v*Y by omega)
  · exact Nat.pos_of_mul_pos_right (show 0<r*X by omega)
  exact Nat.pos_of_mul_pos_right (show 0<s*Y by omega)

#print axioms second_blocks
end A211384Greedy
