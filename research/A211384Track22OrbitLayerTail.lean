import A211384Track22OrbitLayerBound

/-!
# Products of greedy multipliers on prime power rectangles
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitLayerFees (p r x : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => G p r (r^j*x) * orbitLayerFees p r x j

def orbitLayerTerms (p r x : Nat) : Nat → Nat
  | 0 => Q p x
  | j+1 => multiplier (p*(r*(r^j*x))) * orbitLayerTerms p r x j

theorem orbit_layer_rectangle (hp : IsPrime p) (hr : IsPrime r) (j k : Nat) :
    cover p r (r^j*p^k) := by
  intro d hd he
  by_cases h : r ∣ d
  · exact .inr h
  have ht := ((hr.coprime_of_not_dvd h).symm.pow_right j).dvd_of_dvd_mul_left he
  rcases hp.power_cover p k d hd ht with hu | hu <;> exact .inl hu

theorem orbit_layer_tail (hp : IsPrime p) (hr : IsPrime r) (j k : Nat) :
    Q p (r^j*p^k)*orbitLayerFees p r (p^k) j = orbitLayerTerms p r (p^k) j := by
  induction j with
  | zero => rw [Nat.pow_zero,Nat.one_mul,orbitLayerFees,orbitLayerTerms,Nat.mul_one]
  | succ j ih =>
    have hc := orbit_layer_rectangle hp hr (j+1) k
    rw [Nat.pow_succ',Nat.mul_assoc] at hc
    rw [Nat.pow_succ',Nat.mul_assoc,orbitLayerFees,orbitLayerTerms,
      ← Nat.mul_assoc (Q ..), orbit_layer_row hp hr (Nat.mul_pos
        (Nat.pow_pos (Nat.zero_lt_of_lt hr.large)) (Nat.pow_pos (Nat.zero_lt_of_lt hp.large))) hc,
      Nat.mul_assoc,ih]

end A211384Rounding
#print axioms A211384Rounding.orbit_layer_rectangle
#print axioms A211384Rounding.orbit_layer_tail
