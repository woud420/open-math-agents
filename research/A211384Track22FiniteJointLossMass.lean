import A211384Track22FiniteJointLossEligible

/-!
# A single divisor made entirely of eligible prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointMass (p q z k b w c u v d : Nat) :=
  (0<d) ∧ d∣residual (requirement p q z) c ∧
  ∀ t∈d.primeFactors,JointEligible p q z k b w c u v t (d.factorization t)

theorem JointMass.one :
    JointMass p q z k b w c u v 1 := by
  refine ⟨by decide,one_dvd _,?_⟩
  simp

theorem JointMass.add (h : JointMass p q z k b w c u v d)
    (he : JointEligible p q z k b w c u v t n) (hn : d.factorization t<n) :
    JointMass p q z k b w c u v (Nat.lcm d (t^n)) ∧ d<Nat.lcm d (t^n) := by
  have ht := prime_iff.mp he.prime
  have hd := h.1
  have hp := Nat.pow_pos ht.pos (n:=n)
  have hg := Nat.lcm_pos hd hp
  have hl : d<Nat.lcm d (t^n) := by
    apply lt_of_le_of_ne (Nat.le_of_dvd hg (Nat.dvd_lcm_left ..))
    intro hl
    have h₀ : t^n∣d := hl ▸ Nat.dvd_lcm_right d (t^n)
    exact hn.not_ge ((ht.pow_dvd_iff_le_factorization hd.ne').mp h₀)
  refine ⟨⟨hg,Nat.lcm_dvd h.2.1 he.dvd,?_⟩,hl⟩
  intro r hr
  rw [Nat.factorization_lcm hd.ne' hp.ne',Finsupp.sup_apply]
  by_cases hh : r=t
  · subst r
    rw [Nat.factorization_pow_self ht,sup_eq_right.mpr hn.le]
    exact he
  rw [ht.factorization_pow,Finsupp.single_eq_of_ne hh,sup_eq_left.mpr (Nat.zero_le _)]
  apply h.2.2
  obtain ⟨hr,hu,_⟩ := Nat.mem_primeFactors.mp hr
  have hx := Nat.dvd_trans hu (Nat.lcm_dvd_mul d (t^n))
  exact Nat.mem_primeFactors.mpr ⟨hr,(hr.dvd_mul.mp hx).resolve_right
    (fun hv=>hh ((Nat.prime_dvd_prime_iff_eq hr ht).mp (hr.dvd_of_dvd_pow hv))),hd.ne'⟩

theorem joint_mass_max (hp : 0<p) (hq : 0<q) (hz : 0<z) (k b w c u v : Nat) :
    ∃ d, JointMass p q z k b w c u v d ∧
      ∀ t n, JointEligible p q z k b w c u v t n → n≤d.factorization t := by
  let r := residual (requirement p q z) c
  have hr : 0<r := Nat.pos_of_dvd_of_pos (residual_dvd ..) (requirement_pos hp hq hz)
  have he : ∃ i, ∃ d, JointMass p q z k b w c u v d ∧ r-d=i :=
    ⟨_,_,JointMass.one,rfl⟩
  obtain ⟨_,⟨d,hd,rfl⟩,hm⟩ := least_of_exists he
  refine ⟨d,hd,?_⟩
  intro t n hn
  by_contra! hl
  obtain ⟨h₁,h₂⟩ := hd.add hn hl
  have h₃ := Nat.le_of_dvd hr h₁.2.1
  exact hm _ (by omega) ⟨_,h₁,rfl⟩

end A211384Rounding
#print axioms A211384Rounding.JointMass.one
#print axioms A211384Rounding.JointMass.add
#print axioms A211384Rounding.joint_mass_max
