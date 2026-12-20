import A211384Track22FiniteJointLossTernStack

/-!
# A triple and a pair pay all but seven patterns
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_tern_pair (h : Prior n) (hn : 3*x≤n)
    (hr : JointTern x r) (hs : JointTern x s) (hi : r<s) (hh : 11≤s) :
    8*(jointTernQ x r*jointTernQ x s)≤a (3*x-1) := by
  have h₀ := hr.2
  have h₁ : 3*r≤r/2*s := by
    have := Nat.mul_le_mul_left (r/2) hh
    rw [Nat.mul_comm _ 11] at this
    omega
  have h₂ := h.joint_tern_move hn hr (m:=r/2) (by omega)
    (by have := odd_prime_not_even (prime_iff.mpr hr.prime) (by omega);omega)
  have h₃ := hs.move hr h₁
  have h₄ := hs.low hr (by omega)
  have hh' := le_trans (by decide : 8≤a 10) (term_mono h₄)
  rw [Nat.mul_comm 8, Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh'))
  unfold jointTernQ
  rw [quot]
  exact le_trans (Nat.mul_le_mul_left _ (term_mono h₃)) h₂

theorem Prior.joint_tern_triple (h : Prior n) (hn : 3*x≤n)
    (hr : JointTern x r) (hs : JointTern x s) (ht : JointTern x t)
    (hi : r<s) (hm : 0<m) (hh : 6*m<r) (hv : 3*r≤m*t) :
    jointTernQ x r*jointTernQ x s*jointTernQ x t≤a (3*x-1) := by
  have h₁ := h.joint_tern_stack hn hr hs hi hm hh
  have h₂ := ht.move hr hv
  apply le_trans (Nat.mul_le_mul_left _ _) h₁
  apply le_trans _ (term_mono h₂)
  exact le_trans (Nat.le_mul_of_pos_right _ (positive (Nat.zero_lt_of_lt ht.pos))) (quot ..).le

theorem joint_tern_fit (hr : Nat.Prime r) (_ht : Nat.Prime t)
    (hi : r<t) (hv : 23≤t) (hu : r=7 ∨ 13≤r)
    (he : r=17 → 29≤t) :
    ∃ m, 0<m ∧ 6*m<r ∧ 3*r≤m*t := by
  have hl : 7≤r := by omega
  have ho := odd_prime_not_even (prime_iff.mpr hr) (by omega)
  have hn : ¬3∣r := fun h=>by have := (prime_iff.mpr hr).factors 3 h;omega
  by_cases h₁ : r≤7
  · exact ⟨1,by omega,by omega,by rw [Nat.one_mul];omega⟩
  by_cases h₂ : r≤17
  · exact ⟨2,by omega,by omega,by have := he;omega⟩
  exact ⟨3,by omega,by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_tern_pair
#print axioms A211384Rounding.Prior.joint_tern_triple
#print axioms A211384Rounding.joint_tern_fit
