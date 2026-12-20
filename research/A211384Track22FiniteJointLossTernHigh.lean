import A211384Track22FiniteJointLossTernTriple

/-!
# Packing whenever the largest prime reaches twenty-three except one support
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointTern.range (h : JointTern x r) :
    r=5 ∨ r=7 ∨ r=11 ∨ r=13 ∨ r=17 ∨ r=19 ∨ r=23 ∨ 29≤r := by
  have hl := h.2
  have ho := odd_prime_not_even (prime_iff.mpr h.prime) (by omega)
  have hn : ¬3∣r := fun hd=>by have := (prime_iff.mpr h.prime).factors 3 hd;omega
  have hd : 5∣r → r=5 := fun hd=>((prime_iff.mpr h.prime).factors 5 hd).resolve_left
    (by decide) |>.symm
  have h₂ : r≠25 := fun he=>by have := h.prime; rw [he] at this; exact (by decide : ¬Nat.Prime 25) this
  have h₃ : r≠27 := fun he=>by have := h.prime; rw [he] at this; exact (by decide : ¬Nat.Prime 27) this
  omega

theorem Prior.joint_tern_high (h : Prior n) (hn : 3*x≤n)
    (hr : JointTern x r) (hs : JointTern x s) (ht : JointTern x t)
    (hu : JointTern x u) (hv : JointTern x v)
    (hr' : r<s) (hs' : s<t) (ht' : t<u) (hu' : u<v)
    (hw : 23≤v) (he : ¬(r=5 ∧ s=11 ∧ t=17 ∧ u=19 ∧ v=23)) :
    8*jointTernCost x r s t u v≤a (3*x-1)^2 := by
  have h₁ := hr.range
  have h₂ := hs.range
  have h₃ := ht.range
  have h₄ := hu.range
  have h₅ := hv.range
  rcases (show ((s=7 ∨ 13≤s) ∧ (s=17 → 29≤v)) ∨
    (11≤s ∧ 13≤t ∧ (t=17 → 29≤v)) ∨ (r=7 ∧ 11≤u) by omega) with ha|hb|hc
  · obtain ⟨m,hm,hp,hq⟩ := joint_tern_fit hs.prime hv.prime (by omega) hw ha.1 ha.2
    have hj := h.joint_tern_pair hn hr hu (by omega) (by omega)
    have hk := h.joint_tern_triple hn hs ht hv hs' hm hp hq
    rw [Nat.pow_two]
    exact le_trans (le_of_eq (by unfold jointTernCost;ac_rfl)) (Nat.mul_le_mul hj hk)
  · obtain ⟨m,hm,hp,hq⟩ := joint_tern_fit ht.prime hv.prime (by omega) hw
      (.inr hb.2.1) hb.2.2
    have hj := h.joint_tern_pair hn hr hs hr' hb.1
    have hk := h.joint_tern_triple hn ht hu hv ht' hm hp hq
    rw [Nat.pow_two]
    exact le_trans (le_of_eq (by unfold jointTernCost;ac_rfl)) (Nat.mul_le_mul hj hk)
  obtain ⟨m,hm,hp,hq⟩ := joint_tern_fit hr.prime hv.prime (by omega) hw
    (.inl hc.1) (by have := hc.1;omega)
  have hj := h.joint_tern_pair hn ht hu ht' hc.2
  have hk := h.joint_tern_triple hn hr hs hv hr' hm hp hq
  rw [Nat.pow_two]
  exact le_trans (le_of_eq (by unfold jointTernCost;ac_rfl)) (Nat.mul_le_mul hj hk)

end A211384Rounding
#print axioms A211384Rounding.JointTern.range
#print axioms A211384Rounding.Prior.joint_tern_high
