import A211384Track22FiniteGreedyOriginOrbitSigned

/-!
# A mixed face is paid for by greedy multipliers that reach neither side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originOrbitInside (n x y : Nat) :=
  (n.divisors \ x.divisors) \ y.divisors

theorem origin_orbit_inside (hn : 0<n) (hx : x∣n) (hy : y∣n) :
    a n∣(∏ i∈originOrbitInside n x y,multiplier i)*Nat.lcm (a x) (a y) := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases ha : n∣x
    · exact Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (divides ha) (Nat.dvd_lcm_left ..)) _
    by_cases hb : n∣y
    · exact Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (divides hb) (Nat.dvd_lcm_right ..)) _
    have hx' := Nat.pos_of_dvd_of_pos hx hn
    have hy' := Nat.pos_of_dvd_of_pos hy hn
    rw [originOrbitInside,←Nat.insert_self_properDivisors hn.ne',
      Finset.insert_sdiff_of_notMem _ (by exact fun h=>ha (Nat.mem_divisors.mp h).1),
      Finset.insert_sdiff_of_notMem _ (by exact fun h=>hb (Nat.mem_divisors.mp h).1),
      Finset.prod_insert (fun h=>Nat.self_notMem_properDivisors
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1),
      Nat.mul_assoc,←multiplier_eq hn]
    apply Nat.mul_dvd_mul_left
    apply (part_spec ..).mpr
    intro u hu hl hd
    have hs : originOrbitInside u (Nat.gcd x u) (Nat.gcd y u)⊆
        (n.properDivisors \ x.divisors) \ y.divisors := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨h₃,h₄⟩ := Finset.mem_sdiff.mp h₁
      have hd' := (Nat.mem_divisors.mp h₃).1
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Nat.mem_properDivisors.mpr ⟨Nat.dvd_trans hd' hd,lt_of_le_of_lt (Nat.le_of_dvd hu hd') hl⟩,
          fun h=>h₄ (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.mem_divisors.mp h).1 hd',
            (Nat.gcd_pos_of_pos_left _ hx').ne'⟩)⟩,
          fun h=>h₂ (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.mem_divisors.mp h).1 hd',
            (Nat.gcd_pos_of_pos_left _ hy').ne'⟩)⟩
    apply Nat.dvd_trans (ih u hl hu (Nat.gcd_dvd_right x u) (Nat.gcd_dvd_right y u))
    exact Nat.mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ _ hs)
      (Nat.lcm_dvd (Nat.dvd_trans (divides (Nat.gcd_dvd_left ..)) (Nat.dvd_lcm_left ..))
        (Nat.dvd_trans (divides (Nat.gcd_dvd_left ..)) (Nat.dvd_lcm_right ..)))

def originOrbitBill (p r x : Nat) :=
  ∏ i∈originOrbitInside (p*r*x) (p*x) (r*x),multiplier i

theorem origin_orbit_bill (hp : IsPrime p) (hr : IsPrime r) (hx : 1<x) :
    H p r x ∣ originOrbitBill p r x := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have hx' := Nat.zero_lt_of_lt hx
  have hn := Nat.mul_pos (Nat.mul_pos hp' hr') hx'
  have hv := origin_orbit_inside hn
    (show p*x∣p*r*x by rw [Nat.mul_right_comm];exact Nat.dvd_mul_right ..)
    (show r*x∣p*r*x by rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..)
  apply Nat.dvd_of_mul_dvd_mul_right (pair_pos hp' hr' hx')
  have hd : L p r x∣a (p*r*x) := Nat.dvd_trans (pair_mod hp.large hr.large hx')
    (by rw [←multiplier_eq hn];exact Nat.dvd_mul_left ..)
  rw [H,Nat.div_mul_cancel hd]
  exact hv

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_inside
#print axioms A211384Rounding.origin_orbit_bill
