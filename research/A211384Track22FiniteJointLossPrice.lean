import A211384Track22FiniteJointLossTax

/-!
# The entire cost of small rows and cells fits in one quarter of the budget
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_tax_le (h : Prior n) (hz : 1<z) (hn : z≤n)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hv : v=405504)
    (hc : (c*z^u*z^u)^16≤a (z-1)) :
    jointTax p q z c u v^4≤a (z-1) := by
  have hy := positive (by omega : 0<z-1)
  obtain ⟨a₀,ha₀⟩ : ∃ i : Nat,i=25344 := ⟨_,rfl⟩
  have hh := le_trans (h.root_scale hz hn rfl rfl hj (Nat.le_refl _) ha₀)
    (Nat.pow_le_pow_left (term_mono (by have := Nat.sqrt_lt_self hz;omega : Nat.sqrt z≤z-1)) _)
  have hm : (c*z^u*z^u)^v≤a (z-1)^a₀ := by
    rw [show v=16*a₀ by omega,Nat.pow_mul]
    exact Nat.pow_le_pow_left hc _
  have ht := le_trans (joint_tax_bound (p:=p) (q:=q) (by omega : 0<z))
    (Nat.mul_le_mul hm (Nat.pow_le_pow_left hh 2))
  obtain ⟨a₁,ha₁⟩ : ∃ i : Nat,v=4*i := ⟨101376,by omega⟩
  rw [←Nat.pow_mul,←Nat.pow_add,ha₁,Nat.pow_mul] at ht
  by_contra! he
  rw [ha₁] at he
  exact Nat.not_lt_of_ge (le_trans ht (Nat.pow_le_pow_right hy (by omega : a₀+a₀*2≤a₁)))
    (Nat.pow_lt_pow_left he (by omega))

theorem joint_tax_uniform (d u m : Nat) :
    ∃ w, ∀ p q z c, Peak p q z → w≤z → c≤d*z^m →
      jointTax p q z c u 405504^4≤a (z-1) := by
  obtain ⟨w,hw⟩ := slot_root_power (d^16) ((m+u+u)*16)
  obtain ⟨a₀,ha₀⟩ : ∃ i : Nat,i=2^11 := ⟨_,rfl⟩
  refine ⟨w+27+(2^a₀)^2,?_⟩
  intro p q z c h hz hc
  have h₁ : 2^a₀≤Nat.sqrt z := Nat.le_sqrt.mpr (by rw [←Nat.pow_two];omega)
  have h₂ := Nat.le_log_of_pow_le (by decide : 1<2) h₁
  have hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1 := by
    exact Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) (by rw [←ha₀];exact h₂))
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos
    (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large))
  apply h.before.joint_tax_le h.base hn hj rfl
  have hv := hw _ z h.before (by omega) hn
  rw [Nat.pow_mul,←Nat.mul_pow,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc] at hv
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right (z^u) (Nat.mul_le_mul_right (z^u) hc)) _)
  exact le_trans (by omega : (d*z^m*z^u*z^u)^16≤a (Nat.sqrt z)) (term_mono
    (by have := Nat.sqrt_lt_self h.base;omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_tax_le
#print axioms A211384Rounding.joint_tax_uniform
