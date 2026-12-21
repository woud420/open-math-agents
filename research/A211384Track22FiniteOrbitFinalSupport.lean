import A211384Track22FiniteOrbitFinalSparse
import A211384Track22FiniteReturnCore

/-!
# Keeping the exact lcm when selecting the two deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_final_support (hp : IsPrime p) (hz : 0<z) (ha : a (p*z)=modulus (p*z))
    (hd : s∣Q p z) :
    ∃ e⊆z.primeFactors.erase p,e.card≤s.primeFactors.card ∧ s∣e.lcm (spanRisePart p z) := by
  have hm := hp.large
  apply return_lcm_support (Nat.pos_of_dvd_of_pos hd (q_pos (by omega) hz))
  · intro r hr
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (Nat.mul_pos (by omega : 0<p)
      (tie_mass_div (Finset.mem_erase.mp hr).2).1))
  apply Nat.dvd_trans hd
  rw [reset_quotient ha]
  by_contra he
  obtain ⟨r,x,hr,hn,hx,hh⟩ := factor_missing hp hz he
  have ht := Nat.pos_of_mul_pos_left (show 0<r*x by omega)
  have hv : r∈z.primeFactors.erase p := Finset.mem_erase.mpr ⟨hn,Nat.mem_primeFactors.mpr
    ⟨prime_iff.mp hr,⟨x,hx⟩,hz.ne'⟩⟩
  apply hh
  have hu := Finset.dvd_lcm (f:=spanRisePart p z) hv
  rw [hx]
  rwa [spanRisePart,hx,Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt hr.large),
    ←quot p x,←quot r x,residual_scale (q_pos (by omega) ht) (positive ht)] at hu

end A211384Rounding
#print axioms A211384Rounding.orbit_final_support
