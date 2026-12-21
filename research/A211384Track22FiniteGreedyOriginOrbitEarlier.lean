import A211384Track22FiniteGreedyOriginOrbitInterval

/-!
# Every proper mixed face needs a sufficiently large product of multipliers reaching both sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_orbit_bill_pos (hp : 0<p) (hr : 0<r) (hx : 0<x) : 0<originOrbitBill p r x := by
  apply Finset.prod_pos
  intro i hi
  have hd := (Nat.mem_divisors.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1).1
  exact mul_pos_of_step (Nat.pos_of_dvd_of_pos hd (Nat.mul_pos (Nat.mul_pos hp hr) hx))

theorem origin_orbit_bill_bounds (h : Prior n) (hp : IsPrime p) (hr : IsPrime r)
    (hne : p≠r) (hx : 1<x) (hn : p*r*x<n) :
    G p r x ≤ H p r x ∧ H p r x ≤ originOrbitBill p r x := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have hx' := Nat.zero_lt_of_lt hx
  exact ⟨h.delete_upper hp hr hx hne hn,Nat.le_of_dvd (origin_orbit_bill_pos hp' hr' hx')
    (origin_orbit_bill hp hr hx)⟩

theorem OriginOrbitMixed.bill (h : OriginOrbitMixed p r x u v t w y)
    (he : Prior (p*r*x)) (hp : IsPrime p) (hr : IsPrime r) (hne : p≠r)
    (hk : y∣k) (hd : k∣x) (hl : k<x) :
    t^w ≤ G p r k ∧ G p r k ≤ H p r k ∧ H p r k ≤ originOrbitBill p r k := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have hk' := Nat.pos_of_dvd_of_pos hd (Nat.zero_lt_of_lt hl)
  have hv := lt_of_lt_of_le h.1 (Nat.le_of_dvd hk' hk)
  have ht := h.2.2.2.2.2.2.2 k hk hd
  exact ⟨Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (q_pos hp' hk')) ht,
    origin_orbit_bill_bounds he hp hr hne hv
      (Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos hp' hr'))⟩

theorem OriginOrbitMixed.first (h : OriginOrbitMixed p r x u v t w y)
    (he : Prior (p*r*x)) (hp : IsPrime p) (hr : IsPrime r) (hne : p≠r) (hy : y<x) :
    t^w ≤ originOrbitBill p r y ∧
      (∀ d,d∈originOrbitInside (p*r*y) (p*y) (r*y) → d≠Nat.lcm u v →
        (¬d∣u ∧ ¬u∣d) ∨ (¬d∣v ∧ ¬v∣d)) := by
  obtain ⟨hh,hg,ha⟩ := h.bill he hp hr hne (Nat.dvd_refl _) h.2.1 hy
  refine ⟨le_trans hh (le_trans hg ha),?_⟩
  intro d hd hn
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hd
  obtain ⟨h₃,h₄⟩ := Finset.mem_sdiff.mp h₁
  have hv := h.2.2.2.2
  have hy' := Nat.zero_lt_of_lt h.1
  have hu' : ¬d∣u := fun h=>h₂ (Nat.mem_divisors.mpr ⟨Nat.dvd_trans h hv.2.1,
    (Nat.mul_pos (Nat.zero_lt_of_lt hr.large) hy').ne'⟩)
  have hv' : ¬d∣v := fun h=>h₄ (Nat.mem_divisors.mpr ⟨Nat.dvd_trans h hv.2.2.1,
    (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hy').ne'⟩)
  by_cases hu : u∣d
  · exact Or.inr ⟨hv',fun hh=>hn (Nat.dvd_antisymm (by
      rw [hv.1];exact (Nat.mem_divisors.mp h₃).1) (Nat.lcm_dvd hu hh))⟩
  exact Or.inl ⟨hu',hu⟩

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_bill_pos
#print axioms A211384Rounding.origin_orbit_bill_bounds
#print axioms A211384Rounding.OriginOrbitMixed.bill
#print axioms A211384Rounding.OriginOrbitMixed.first
