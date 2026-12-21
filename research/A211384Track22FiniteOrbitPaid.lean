import A211384Track22FiniteOrbitAverage

/-!
# Bounding the cost of the common divisor by one of twenty-one triplings
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitDelete (z r : Nat) := a (2*(z/r))

theorem Prior.orbit_pair_paid (h : Prior n)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors) (hne : r≠s)
    (hl : 2^18≤r) (hu : 2^18≤s) (hn : z≤n) :
    Nat.lcm (orbitDelete z r) (orbitDelete z s)^21≤a (z-1)^22 := by
  obtain ⟨hp,hd,hz⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hs
  have he := (Nat.coprime_primes hp hp').mpr hne
  obtain ⟨x,hx⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd he hd hd'
  have hx' : 0<x := Nat.pos_of_mul_pos_left (by omega : 0<r*s*x)
  have h₁ := h.orbit_pair (by omega : 32≤r) (by omega : 32≤s) hx' hx.symm hn
  have h₂ := Nat.mul_le_mul hl hu
  have h₃ : 3^21*(1*(2*x))<z := by
    rw [Nat.one_mul,←Nat.mul_assoc,hx]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hx'
  have h₄ := h.orbit_triples (by omega : 1<2*x) (by decide : 0<1) (lt_of_lt_of_le h₃ hn)
  have h₅ := le_trans (Nat.le_mul_of_pos_right _ (positive (by omega : 0<1*(2*x))))
    (le_trans h₄ (term_mono (by omega : 3^21*(1*(2*x))≤z-1)))
  have h₆ := Nat.pow_le_pow_left h₁ 21
  rw [Nat.mul_pow] at h₆
  unfold orbitDelete
  rw [show z/r=s*x by rw [hx,Nat.mul_assoc,Nat.mul_div_cancel_left _ hp.pos],
    show z/s=r*x by rw [hx,Nat.mul_comm r s,Nat.mul_assoc,Nat.mul_div_cancel_left _ hp'.pos],
    Nat.lcm_comm]
  exact le_trans h₆ (Nat.mul_le_mul_left _ h₅)

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_pair_paid
