import A211384Track22FiniteJointLossMild5Choice

/-!
# Shifts for larger least primes through a seventh copy
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_mild5_near (h : JointMild5Line r u v) (hr : p<r)
    (hp : p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23) :
    JointMild5Pair p 5 r u v := by
  rcases h with h|h|h|h|h|h
  · omega
  · omega
  · obtain rfl : p=11 := by omega
    exact ⟨5,4,2,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
  · rcases hp with rfl|rfl|h' <;> try omega
    · exact ⟨5,5,2,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
    exact ⟨5,5,2,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
  · rcases hp with rfl|rfl|rfl|h' <;> try omega
    · exact ⟨5,5,2,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
    · exact ⟨5,5,2,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
    exact ⟨5,5,3,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact ⟨7,7,2,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
  · exact ⟨7,7,2,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
  · exact ⟨7,7,3,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
  · exact ⟨7,7,3,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩
  exact ⟨7,7,4,by decide,by decide,by decide,by decide,by decide,by decide,
      by omega,by omega,by decide,by omega,by omega⟩

theorem joint_mild5_far (h : JointMild5Line r u v) (hr : p<r) (hp : 29≤p) :
    JointMild5Pair p 5 r u v := by
  have he : 37≤u ∧ 37≤v ∧ r<u ∧ r<v := by
    rcases h with h|h|h|h|h|h <;> omega
  let m := (p-1)/5
  have hm : 0<m ∧ m*5<p ∧ 5*p≤7*(m*5) := by unfold m;omega
  exact ⟨7,7,m,by decide,by decide,hm.1,by decide,by decide,by decide,by omega,by omega,
    hm.2.1,Nat.mul_le_mul hm.2.2 (by omega),Nat.mul_le_mul hm.2.2 (by omega)⟩

end A211384Rounding
#print axioms A211384Rounding.joint_mild5_near
#print axioms A211384Rounding.joint_mild5_far
