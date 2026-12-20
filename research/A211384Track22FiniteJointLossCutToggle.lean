import A211384Track22FiniteJointLossArrows

/-!
# Toggling the endpoints of a directed edge selects one in four cuts
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open scoped symmDiff

variable {l e : Finset Nat} {f : Finset Nat → Nat}

theorem joint_toggle_mem (he : e⊆l) (hi : i∈l) :
    e ∆ ({i} : Finset Nat) ⊆ l := by
  intro j hj
  rcases Finset.mem_symmDiff.mp hj with hj|hj
  · exact he hj.1
  rwa [Finset.mem_singleton.mp hj.1]

theorem joint_toggle_prod (hi : i∈l) (f : Finset Nat → Nat) :
    ∏ e∈l.powerset, f (e ∆ {i})=∏ e∈l.powerset, f e := by
  refine Finset.prod_bij' (fun e _=>e ∆ {i}) (fun e _=>e ∆ {i}) ?_ ?_ ?_ ?_ ?_
  · exact fun _ he=>Finset.mem_powerset.mpr (joint_toggle_mem (Finset.mem_powerset.mp he) hi)
  · exact fun _ he=>Finset.mem_powerset.mpr (joint_toggle_mem (Finset.mem_powerset.mp he) hi)
  · exact fun e _=>symmDiff_symmDiff_cancel_right _ _
  · exact fun e _=>symmDiff_symmDiff_cancel_right _ _
  exact fun _ _=>rfl

theorem joint_toggle_double (hi : i∈l) (hj : j∈l) (hn : i≠j)
    (hf : ∀ e⊆l, i∈e → j∉e → x∣f e) (he : e⊆l) :
    x∣f e*f (e ∆ {i})*(f (e ∆ {j})*f ((e ∆ {i}) ∆ {j})) := by
  by_cases h₁ : i∈e
  · by_cases h₂ : j∈e
    · apply Nat.dvd_mul_left_of_dvd
      apply Nat.dvd_mul_right_of_dvd
      apply hf _ (joint_toggle_mem he hj)
      · simp [Finset.mem_symmDiff,h₁,hn]
      simp [Finset.mem_symmDiff,h₂]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (hf _ he h₁ h₂) _) _
  have h₃ : i∈e ∆ ({i} : Finset Nat) := by simp [Finset.mem_symmDiff,h₁]
  by_cases h₂ : j∈e ∆ ({i} : Finset Nat)
  · apply Nat.dvd_mul_left_of_dvd
    apply Nat.dvd_mul_left_of_dvd
    apply hf _ (joint_toggle_mem (joint_toggle_mem he hi) hj)
    · simp only [Finset.mem_symmDiff,Finset.mem_singleton]
      exact .inl ⟨.inr ⟨trivial,h₁⟩,hn⟩
    rw [Finset.mem_symmDiff]
    simp [h₂]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (hf _
    (joint_toggle_mem he hi) h₃ h₂) _) _

end A211384Rounding
#print axioms A211384Rounding.joint_toggle_mem
#print axioms A211384Rounding.joint_toggle_prod
#print axioms A211384Rounding.joint_toggle_double
