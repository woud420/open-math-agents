import A211384Track22FiniteJointLossTernDescent

/-!
# An ordered list of the six possible factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

structure JointOrbit (z p r s t u v : Nat) : Prop where
  fp : p∈z.primeFactors
  fr : r∈z.primeFactors
  fs : s∈z.primeFactors
  ft : t∈z.primeFactors
  fu : u∈z.primeFactors
  fv : v∈z.primeFactors
  hl : 5≤p
  hr : p<r
  hs : r<s
  ht : s<t
  hu : t<u
  hv : u<v
  hset : z.primeFactors={p,r,s,t,u,v}

theorem Peak.joint_orbit (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card≤6) :
    ∃ p r s t u v, JointOrbit z p r s t u v := by
  have h₁ := h.span_double_six (by omega) ho hs hf hh
  have h₂ : ¬3∣z := fun hd=>by have := h.joint_tern_seven hz hs hf hh ho hd;omega
  obtain ⟨p,r,s,t,u,v,hp,hr,hs,ht,hu,hv,h₀,h₁,h₃,h₄,h₅,h₆⟩ := h₁
  have hm {w : Nat} (hw : Factor z w) : w∈z.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_iff.mp hw.prime,hw.dvd,by omega⟩
  have ha := odd_prime_not_even hp.prime h₀
  have hb : p≠3 := fun he=>h₂ (he ▸ hp.dvd)
  refine ⟨p,r,s,t,u,v,hm hp,hm hr,hm hs,hm ht,hm hu,hm hv,by omega,h₁,h₃,h₄,h₅,h₆,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le _ (le_trans hl _)
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hm hp
    · exact hm hr
    · exact hm hs
    · exact hm ht
    · exact hm hu
    exact hm hv
  repeat rw [Finset.card_insert_of_notMem (by simp;omega)]
  simp

theorem joint_orbit_factor (h : p∈z.primeFactors) : Factor z p := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  exact ⟨prime_iff.mpr hp,hd⟩

theorem JointOrbit.pos (o : JointOrbit z p r s t u v) : 0<z :=
  Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp o.fp).2.2

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_orbit
#print axioms A211384Rounding.joint_orbit_factor
#print axioms A211384Rounding.JointOrbit.pos
