import A211384Track22FiniteGreedyOriginTowerSparse

/-!
# Uniform alternatives for one large required prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OriginTrace.old (h : OriginTrace p q z t k b s i j)
    (hp : 0<p) (hq : 0<q) (hu : CornerIndex z u) (he : i∣u) (hf : j∣u) :
    t^(k+b+1)∣lossDiv p q u :=
  Nat.dvd_trans h.2.2.2.2.1 (corner_earlier hp hq h.1.1 h.2.1.1 hu.1 hu.2.1 hu.2.2 he hf)

theorem OriginTrace.diagonal (h : OriginTrace p p z t k b s i j)
    (hp : 0<p) (ht : IsPrime t) :
    t^(k+b+1)∣lossDiv p p i ∨ t^(k+b+1)∣lossDiv p p j := by
  have hi := h.1
  have hj := h.2.1
  have hu := positive (Nat.mul_pos hp hi.1)
  have hv := positive (Nat.mul_pos hp hj.1)
  have hx : 0<cornerRaw p p z i i := Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos hu hu)
  have hy : 0<cornerRaw p p z j j := Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos hv hv)
  have he := rise_two_powers hx hy ht (Nat.dvd_trans h.2.2.2.2.1 (origin_product_lcm hu hv _))
  exact he.imp
    (fun hh=>Nat.dvd_trans hh (corner_earlier hp hp hi.1 hi.1 hi.1 hi.2.1 hi.2.2
      (Nat.dvd_refl _) (Nat.dvd_refl _)))
    (fun hh=>Nat.dvd_trans hh (corner_earlier hp hp hj.1 hj.1 hj.1 hj.2.1 hj.2.2
      (Nat.dvd_refl _) (Nat.dvd_refl _)))

theorem OriginTrace.term (h : OriginTrace p q z t k b s i j)
    (hp : 1<p) (hq : 0<q) (hr : r∈(z/i).primeFactors) :
    t^(k+b+1)∣spanRisePart p z r := by
  have hi := h.1
  have hz := Nat.zero_lt_of_lt hi.2.1
  have hr' := (Nat.mem_primeFactors.mp hr).2.1
  have hv : r∈z.primeFactors := Nat.mem_primeFactors.mpr
    ⟨(Nat.mem_primeFactors.mp hr).1,Nat.dvd_trans hr' hi.complement.2.1,hz.ne'⟩
  have hu : i∣z/r := by
    obtain ⟨j,hj⟩ := hr'
    have hl : z=r*(j*i) := by rw [←Nat.mul_assoc,←hj,hi.complement.2.2]
    rw [hl,Nat.mul_div_cancel_left _ (Nat.mem_primeFactors.mp hr).1.pos]
    exact Nat.dvd_mul_left ..
  have hw := Nat.zero_lt_of_lt hp
  exact Nat.dvd_trans (Nat.dvd_trans h.2.2.2.2.1 (origin_raw_term hp hq hz hi h.2.1))
    (corner_restrict (positive (Nat.mul_pos hw hi.1))
      (positive (Nat.mul_pos hw (tie_mass_div hv).1)) (divides (Nat.mul_dvd_mul_left _ hu))
      (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.OriginTrace.old
#print axioms A211384Rounding.OriginTrace.diagonal
#print axioms A211384Rounding.OriginTrace.term
