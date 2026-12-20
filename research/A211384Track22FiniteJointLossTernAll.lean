import A211384Track22FiniteJointLossTernNineteen

/-!
# The sixth odd prime never suffices if the least is three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_tern_all (h : Prior n) (hn : 3*x≤n)
    (hr : JointTern x r) (hs : JointTern x s) (ht : JointTern x t)
    (hu : JointTern x u) (hv : JointTern x v)
    (hr' : r<s) (hs' : s<t) (ht' : t<u) (hu' : u<v) (hx : 10000≤x) :
    8*jointTernCost x r s t u v≤a (3*x-1)^2 := by
  let hfact : Fact (10000≤x) := ⟨hx⟩
  by_cases hh : 23≤v
  · by_cases hh' : r=5 ∧ s=11 ∧ t=17 ∧ u=19 ∧ v=23
    · rcases hh' with ⟨rfl,rfl,rfl,rfl,rfl⟩
      exact h.joint_tern_small23 hn hr hs ht hu hv
    exact h.joint_tern_high hn hr hs ht hu hv hr' hs' ht' hu' hh hh'
  have h₁ := hr.range
  have h₂ := hs.range
  have h₃ := ht.range
  have h₄ := hu.range
  have h₅ := hv.range
  rcases (show r=5 ∧ s=7 ∨ (r=5 ∨ r=7) ∧ s=11 ∧ t=13 ∧ u=17 ∧ v=19 by omega)
    with ⟨rfl,rfl⟩|⟨hr₀,rfl,rfl,rfl,rfl⟩
  · exact h.joint_tern_small7 hn hr hs ht hu hv (by omega) hu' (by omega) (by omega)
  rcases hr₀ with rfl|rfl
  · exact h.joint_tern_small11 hn hr hs ht hu hv
  exact h.joint_tern_small19 hn hr hs ht hu hv

theorem Prior.joint_tern_six (h : Prior n) (hn : 3*x≤n)
    (hx : 10000≤x) (ho : ¬2∣3*x) (hm : a (3*x)=modulus (3*x))
    (ha : a (2*(3*x))=modulus (2*(3*x))) (hc : (3*x).primeFactors.card=6) :
    8*a (2*(3*x))≤a (3*x-1)^3 := by
  have h₀ : 3∈(3*x).primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,Nat.dvd_mul_right ..,by omega⟩
  have hh : ((3*x).primeFactors.erase 3).card=5 := by
    rw [Finset.card_erase_of_mem h₀,hc]
  obtain ⟨r,s,t,u,v,hr,hs,ht,hu,hv,h₁,h₂,h₃,h₄,he⟩ := joint_tern_sort ho hh
  have hu' := h.joint_tern_all hn hr hs ht hu hv h₁ h₂ h₃ h₄ hx
  have hy := joint_tern_cover (by omega) ho hm ha
  rw [he] at hy
  rw [Nat.pow_succ]
  exact le_trans (Nat.mul_le_mul_left _ hy) (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul hu' (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_tern_all
#print axioms A211384Rounding.Prior.joint_tern_six
