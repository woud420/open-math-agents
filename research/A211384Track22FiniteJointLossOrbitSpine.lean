import A211384Track22FiniteJointLossOrbitUniform

/-!
# Only a single unbounded prime power can remain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointOrbitSpine (b z : Nat) :=
  ∃ p i w, p∈z.primeFactors ∧ 0< i ∧ 0<w ∧ w≤b ∧ z=w*p^i

theorem joint_orbit_spine_aux (hf : JointOrbitFinite z) (hl : z.primeFactors.card≤6)
    (hc : ∀ p r, p∈z.primeFactors → r∈z.primeFactors → p≠r → p^m∣z → ¬r^m∣z) :
    JointOrbitSpine ((63504^m)^5) z := by
  have h₀ : ∃ p, p∈z.primeFactors ∧ ∀ r∈z.primeFactors, r≠p → ¬r^m∣z := by
    by_cases hh : ∃ p∈z.primeFactors, p^m∣z
    · obtain ⟨p,hp,he⟩ := hh
      exact ⟨p,hp,fun r hr hn=>hc p r hp hr hn.symm he⟩
    obtain ⟨p,r,s,t,u,v,o,_⟩ := hf
    exact ⟨p,o.fp,fun r hr _ he=>hh ⟨r,hr,he⟩⟩
  obtain ⟨p,hp,hh⟩ := h₀
  obtain ⟨hp',hp'',hz⟩ := Nat.mem_primeFactors.mp hp
  have h₁ := Nat.prod_primeFactors_pow_factorization hz
  let w := ∏ r∈z.primeFactors.erase p, r^z.factorization r
  have h₂ : z=w*p^z.factorization p := by
    unfold w
    rw [Finset.prod_erase_mul _ _ hp]
    exact h₁
  have h₃ : 0<w := Nat.pos_of_mul_pos_right (by omega : 0<w*p^z.factorization p)
  refine ⟨p,z.factorization p,w,hp,hp'.factorization_pos_of_dvd hz hp'',h₃,?_,h₂⟩
  have h₄ : w≤∏ _∈z.primeFactors.erase p, 63504^m := by
    apply Finset.prod_le_prod (fun _ _=>Nat.zero_le _)
    intro r hr
    obtain ⟨hn,hr⟩ := Finset.mem_erase.mp hr
    have h₅ := (Nat.mem_primeFactors.mp hr).1
    have h₆ : z.factorization r<m := by
      by_contra! h₇
      have ht : r^z.factorization r∣z := by
        conv_rhs => rw [h₁]
        exact Finset.dvd_prod_of_mem (fun t=>t^z.factorization t) hr
      exact hh r hr hn (dvd_trans (pow_dvd_pow r h₇) ht)
    exact le_trans (Nat.pow_le_pow_right h₅.pos h₆.le)
      (Nat.pow_le_pow_left (hf.small hr).le _)
  rw [Finset.prod_const,Finset.card_erase_of_mem hp] at h₄
  exact le_trans h₄ (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by omega))

theorem joint_orbit_spine :
    ∃ m b, ∀ q z, m≤q → ¬2∣z → z.primeFactors.card≤6 →
      Peak 2 q z → 27≤z → (test 2 q z).oneSided (a (z-1)+2) →
      (test 2 q z).fits (a (z-1)+2) → a (z-1)<2*(slots 2 q z+1) →
      JointOrbitSpine b z := by
  obtain ⟨m,_,hm⟩ := joint_orbit_uniform
  refine ⟨m,(63504^m)^5,?_⟩
  intro q z hq ho hl h hz hs hf hh
  apply joint_orbit_spine_aux (h.joint_orbit_finite hz hs hf hh ho hl) hl
  intro p r hp hr hn he hu
  have := hm q z p r hq ho (joint_orbit_factor hp).prime (joint_orbit_factor hr).prime
    hn he hu h hz hs hf hh
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_orbit_spine_aux
#print axioms A211384Rounding.joint_orbit_spine
