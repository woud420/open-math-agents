import A211384Track22FiniteJointLossGrowing

/-!
# An eighth of the logarithmic size suffices for every discarded cell
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_tax_small (h : Prior n) (hz : 1<z) (hn : z≤n)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hv : v=811008)
    (hc : (c*z^u*z^u)^32≤a (z-1)) :
    jointTax p q z c u v^8≤a (z-1) := by
  have hy := positive (by omega : 0<z-1)
  obtain ⟨a₀,ha₀⟩ : ∃ i : Nat,i=25344 := ⟨_,rfl⟩
  have hh := le_trans (h.root_scale hz hn rfl rfl hj (Nat.le_refl _) ha₀)
    (Nat.pow_le_pow_left (term_mono (by have := Nat.sqrt_lt_self hz;omega : Nat.sqrt z≤z-1)) _)
  have hm : (c*z^u*z^u)^v≤a (z-1)^a₀ := by
    rw [show v=32*a₀ by omega,Nat.pow_mul]
    exact Nat.pow_le_pow_left hc _
  have ht := le_trans (joint_tax_bound (p:=p) (q:=q) (by omega : 0<z))
    (Nat.mul_le_mul hm (Nat.pow_le_pow_left hh 2))
  obtain ⟨a₁,ha₁⟩ : ∃ i : Nat,v=8*i := ⟨101376,by omega⟩
  rw [←Nat.pow_mul,←Nat.pow_add,ha₁,Nat.pow_mul] at ht
  by_contra! he
  rw [ha₁] at he
  exact Nat.not_lt_of_ge (le_trans ht (Nat.pow_le_pow_right hy (by omega : a₀+a₀*2≤a₁)))
    (Nat.pow_lt_pow_left he (by omega))


def jointTall (z : Nat) := (jointLog z)^2/(1000000*jointBits z)

def jointNewPay (z c : Nat) := (Nat.lcmUpto (jointTall z))^4*c

theorem Prior.joint_tall_cost (h : Prior n) (hn : z≤n) (_hz : 1<z)
    (hh : 72≤jointBits z) :
    ((Nat.lcmUpto (jointTall z))^4)^64≤a (z-1) := by
  have hl : jointLog z=Nat.log 2 (z-1) := Nat.log2_eq_log_two
  have hu : jointBits z=Nat.log 2 (jointLog z)+1 := by rw [jointBits,Nat.log2_eq_log_two]
  have ho := h.dilation_log (by omega : z-1<n) hl hu (by omega)
  by_contra! hv
  have hx := Nat.pow_lt_pow_left hv (by omega : 352*jointBits z≠0)
  apply Nat.not_lt_of_ge _ (lt_of_le_of_lt ho hx)
  apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (tie_lcm_limit _) _) _) _)
  rw [←Nat.pow_mul 2 (10*jointTall z),←Nat.pow_mul 2 _ 64,←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [show 10*jointTall z*4*64*(352*jointBits z)=jointTall z*(901120*jointBits z) by ring]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 901120≤1000000)))
    (Nat.div_mul_le_self ..)

theorem Prior.joint_new_pay_cost (h : Prior n) (hn : z≤n) (hz : 1<z)
    (hh : 72≤jointBits z) (hc : (c*z^u*z^u)^64≤a (z-1)) :
    (jointNewPay z c*z^u*z^u)^32≤a (z-1) := by
  by_contra! he
  have hm := Nat.pow_lt_pow_left he (by decide : 2≠0)
  rw [jointNewPay,←Nat.pow_mul,Nat.mul_assoc _ c,Nat.mul_assoc,Nat.mul_pow,Nat.pow_two (a _)] at hm
  exact Nat.not_lt_of_ge (Nat.mul_le_mul (h.joint_tall_cost hn hz hh) hc) hm

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_tax_small
#print axioms A211384Rounding.Prior.joint_tall_cost
#print axioms A211384Rounding.Prior.joint_new_pay_cost
