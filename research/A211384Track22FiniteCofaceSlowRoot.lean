import A211384Track22FiniteCofaceSlowBound
import A211384Track22FiniteFourthJoint

/-!
# A radius depending only on the base for the exceptional prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slow_bound_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : slowBound z≤p) (hq : slowBound z≤q) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have ht : 4*(4*(z-1).log2+16)≤slowBound z := by
    have := Nat.le_self_pow (by decide : (2:Nat)≠0) (4*(z-1).log2+16)
    unfold slowBound
    omega
  rcases h.drop_high hz hs hf hh with hd|hd
  · rcases h.slow_side hz hd with ha|ha <;> omega
  rcases h.symm.slow_side hz hd with ha|ha <;> omega

def slowRadius (z : Nat) := slowBound z^(Nat.sqrt z.log2+2)

theorem Peak.slow_root (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p) (hl : p≤q)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hm : z^(4*b)≤a (Nat.sqrt z)) (ha : d=25344) :
    ∃ r∈z.primeFactors, r≠p ∧ r≤slowRadius z ∧
      r^b<spanRisePart p z r ∧ z<spanRisePart p z r^(2*d) := by
  obtain ⟨r,hr,he,ht,h₁,h₂⟩ := h.root_joint hz hs hf hh hp hj hm ha
  refine ⟨r,hr,he,le_trans ht ?_,h₁,h₂⟩
  apply le_trans (Nat.pow_le_pow_left (h.slow_bound hz hs hf hh hl).le _)
  have hv := Nat.pow_log_le_self p (show z≠0 by omega)
  have hu := Nat.pow_le_pow_left (by omega : 2≤p) (Nat.log p z)
  have hk := (Nat.le_log2 (by omega : z≠0)).mpr (le_trans hu hv)
  exact Nat.pow_le_pow_right (by have := h.slow_bound hz hs hf hh hl;omega)
    (Nat.add_le_add_right (Nat.sqrt_le_sqrt hk) 2)

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_bound_descent
#print axioms A211384Rounding.Peak.slow_root
