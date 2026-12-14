import A211384GreedyWindow

/-!
# A descent test involving only pre-existing sequence terms

Use the unique positive residue in the block when the cost is small.
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem prefix_descent {k d : ℕ} (hk : 2≤k) (hd : 26≤d)
    (hc : ¬d.Prime) (hu : Bad (k*d))
    (hs : window k d<2*mult k (d-1))
    (hg : mult k (d-1)*(a d-a (d-1))≤a d) :
    Earlier (k*d) := by
  obtain ⟨h₀,h₁,_,_,h₂,h₃⟩ := window_test (by omega) hk hu
  have h₄ : mult k (d-1)*(a d-a (d-1)) ≤ window k d := by
    rcases hg.eq_or_lt with h|h
    · have h₅ : residue k d=0 := by unfold residue;rw [h,Nat.mod_self]
      exact h.le.trans ((h₃.resolve_left (not_not.mpr h₅)).trans h₁)
    have h₅ : residue k d=mult k (d-1)*(a d-a (d-1)) := Nat.mod_eq_of_lt h
    omega
  have h₅ := increasing (show d-1<d by omega)
  have h₆ : a d=a (d-1)+1 := by
    by_contra! hn
    have h₇ := Nat.mul_le_mul_left (mult k (d-1)) (show 2≤a d-a (d-1) by omega)
    rw [mul_comm _ 2] at h₇
    omega
  exact ⟨d,by nlinarith,by omega,hc,by omega,by omega,h₆⟩

theorem prefix_minimal {k d : ℕ} (hk : 2≤k) (hd : 26≤d)
    (hu : Bad (k*d)) (hmin : ¬Earlier (k*d))
    (hs : window k d<a d) :
    let R := residue k d
    let j := left k d
    let B := k+((k*d-1)/2-j/2)
    B≤R ∧ R≤window k d ∧ a k∣R ∧ a (k*d)=a j+R ∧
      (d.Prime ∨ 2*mult k (d-1)≤window k d ∨ a d<mult k (d-1)*(a d-a (d-1))) := by
  intro R j B
  obtain ⟨_,h₁,h₂,_,h₃,_⟩ := window_test (by omega) hk hu
  have h₄ : a (k*d)-a j=R := h₃.resolve_right (by omega)
  have h₅ : k*d=j+k := by rw [show j=k*(d-1) from rfl,←Nat.mul_succ,show (d-1).succ=d by omega]
  have h₆ : 26≤j := by
    have h₇ := Nat.mul_le_mul_right (d-1) hk
    change 26≤k*(d-1)
    omega
  have h₇ := jump_count h₆ hmin (l:=k-1) (by omega)
  rw [show j+(k-1)=k*d-1 by omega] at h₇
  have h₈ := hu.2.2.2.2
  have h₉ : a (k*d)=a j+R := by omega
  refine ⟨by unfold B;omega, h₄ ▸ h₁, h₄ ▸ h₂, h₉,?_⟩
  by_contra! hn
  exact hmin (prefix_descent hk hd hn.1 hu hn.2.1 hn.2.2)

#print axioms prefix_minimal
end A211384Greedy
