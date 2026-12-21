import A211384Track22FiniteJointLossMild5Line

/-!
# Selecting shifts when the first prime is five or seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_mild5_five (h : JointMild5Line r u v) :
    JointMild5Pair 5 1 r u v := by
  rcases h with h|h|h|h|h|h
  · exact ⟨3,3,4,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
  · exact ⟨4,3,4,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
  · exact ⟨5,4,4,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
  · exact ⟨5,5,4,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
  · exact ⟨5,5,4,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
  exact ⟨7,7,4,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩

theorem joint_mild5_seven (h : JointMild5Line r u v) (hr : 7<r) :
    JointMild5Pair 7 5 r u v ∨ r=11 ∧ 19≤u ∧ 23≤v := by
  rcases h with h|h|h|h|h|h
  · omega
  · exact .inr h
  · exact .inl ⟨5,4,1,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
  · exact .inl ⟨5,5,1,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
  · exact .inl ⟨5,5,1,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
  exact .inl ⟨7,7,1,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.joint_mild5_five
#print axioms A211384Rounding.joint_mild5_seven
