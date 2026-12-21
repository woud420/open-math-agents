import A211384Track22FiniteOrbitTriples

/-!
# Comparing seventeen triplings with twenty-seven doublings
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_seventeen_index (hd : 1<d) (hl : d≤z)
    (hq : 2^40≤q) :
    ∃ i, 0< i ∧ 32*(3^17*(i*d))≤q*z ∧ q*z≤2^27*(32-1)*(i*d) := by
  have hp := Nat.mul_pos (by omega : 0<q) (by omega : 0<z)
  have h₁ := Nat.mul_le_mul_right z hq
  obtain ⟨i,hi,h₂,h₃⟩ := ceil_mul (by omega : 0<d) (by omega : 0<q*z/4160749568+1)
  refine ⟨i,hi,?_,?_⟩ <;> omega

theorem Peak.orbit_seventeen (h : Peak 2 q z) (hz : 2^34≤z)
    (hg : Q q z*a (z-1)<6*Q q (z-1)) (hq : 2^40≤q)
    (hd : 1<d) (hl : d≤z) :
    Q 3 d^17≤orbitCeiling z^27 := by
  obtain ⟨i,hi,hy,ht⟩ := orbit_seventeen_index hd hl hq
  exact h.orbit_trade (by omega) hg hd hi (by omega) (by omega) (by decide) hy ht

end A211384Rounding
#print axioms A211384Rounding.orbit_seventeen_index
#print axioms A211384Rounding.Peak.orbit_seventeen
