import A211384Track22FiniteReturnBillDouble

/-!
# The small gaps force a single slot and a reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_bill_slots (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) (ht : ¬BothLarge p q z) :
    slots p q z = 1 ∧ a (p*q*z) = modulus (p*q*z) := by
  by_cases hu : 2*K p z ≤ (test p q z).first (a (z-1)+2)
  · have hv : (test q p z).first (a (z-1)+2)<2*K q z := by
      have hw := Nat.lt_of_not_ge (fun hw=>ht ⟨hu,hw⟩)
      simp only [Test.first,Test.second,test,G] at hw ⊢
      rwa [Nat.gcd_comm]
    obtain ⟨ha,hb⟩ := ((h.crossing (by omega)).ridge_iff (by omega) hs).mp hf
    have hw := h.symm.step_first hz (oneSided_swap hs)
      ((h.symm.crossing (by omega)).reset hb ha (by omega)) hv
    simpa only [slots,G,Nat.gcd_comm (Q q z),C,L,Nat.lcm_comm (a (q*z)),Nat.mul_comm q p] using hw
  exact h.step_first hz hs hf (Nat.lt_of_not_ge hu)

def ReturnGap (q z : Nat) : Prop :=
  Q 2 (z-1) ≤ Q 2 z+2 ∨ Q 2 (z-1) ≤ 2*Q 2 (q*z)+2 ∨
  Q q (z-1) ≤ Q q z+2*Q 2 z ∨ Q q (z-1) ≤ 2*Q q (2*z)+2*Q 2 z

theorem Peak.return_gap_large (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2)) (hm : ReturnGap q z) :
    ¬BothLarge 2 q z := by
  intro ht
  have hh := (h.return_bill_binary hz hs hf ht).1
  have hu := hh.two (h.crossing (by omega))
  have hq := h.pair.right.large
  have hne := h.pair.odd.resolve_left (fun hn=>hn rfl)
  have hv := hh.swap.odd (h.symm.crossing (by omega)) (by omega)
  unfold ReturnGap at hm
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.return_bill_slots
#print axioms A211384Rounding.Peak.return_gap_large
