import A211384Track22FiniteGreedyOriginOrbitInside

/-!
# Repeated losses propagate upward, mixed collisions force compensation on all earlier mixed faces
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_orbit_interval (hp : IsPrime p) (hr : IsPrime r) (hne : p≠r) (hx : 0<x) :
    originOrbitInside (p*r*x) (p*x) (r*x) =
      (x.divisors.filter (fun i=>¬p∣x/i ∧ ¬r∣x/i)).image (fun i=>p*r*i) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have hn := Nat.mul_pos (Nat.mul_pos hp' hr') hx
  ext u
  rw [originOrbitInside,Finset.mem_sdiff,Finset.mem_sdiff,Finset.mem_image]
  constructor
  · rintro ⟨⟨hd,hn₁⟩,hn₂⟩
    have hd' := (Nat.mem_divisors.mp hd).1
    have hu : p∣u := origin_orbit_jump hp (by rw [←Nat.mul_assoc];exact hd')
      (fun h=>hn₂ (Nat.mem_divisors.mpr ⟨h,(Nat.mul_pos hr' hx).ne'⟩))
    have hv : r∣u := origin_orbit_jump hr (by rw [←Nat.mul_assoc,Nat.mul_comm r p];exact hd')
      (fun h=>hn₁ (Nat.mem_divisors.mpr ⟨h,(Nat.mul_pos hp' hx).ne'⟩))
    obtain ⟨i,rfl⟩ := ((Nat.coprime_primes (prime_iff.mp hp)
      (prime_iff.mp hr)).mpr hne).mul_dvd_of_dvd_of_dvd hu hv
    have hi := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hp' hr') hd'
    have aux {s : Nat} (h : s∣x/i) : s*i∣x := by
      apply Nat.dvd_trans (Nat.mul_dvd_mul_right h i)
      exact dvd_of_eq (Nat.div_mul_cancel hi)
    refine ⟨i,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hi,hx.ne'⟩,?_,?_⟩,rfl⟩
    · intro h
      exact hn₂ (Nat.mem_divisors.mpr ⟨by
        rw [Nat.mul_comm p r,Nat.mul_assoc];exact Nat.mul_dvd_mul_left _ (aux h),
        (Nat.mul_pos hr' hx).ne'⟩)
    intro h
    exact hn₁ (Nat.mem_divisors.mpr ⟨by
      rw [Nat.mul_assoc];exact Nat.mul_dvd_mul_left _ (aux h),(Nat.mul_pos hp' hx).ne'⟩)
  rintro ⟨i,hi,rfl⟩
  obtain ⟨hh,ha,hb⟩ := Finset.mem_filter.mp hi
  have hd := (Nat.mem_divisors.mp hh).1
  exact ⟨⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ hd,hn.ne'⟩,fun h=>hb
    (Nat.dvd_div_of_mul_dvd (by
      rw [Nat.mul_comm]
      apply Nat.dvd_of_mul_dvd_mul_left hp'
      rw [←Nat.mul_assoc]
      exact (Nat.mem_divisors.mp h).1))⟩,
    fun h=>ha (Nat.dvd_div_of_mul_dvd (by
      rw [Nat.mul_comm]
      apply Nat.dvd_of_mul_dvd_mul_left hr'
      rw [←Nat.mul_assoc,Nat.mul_comm r p]
      exact (Nat.mem_divisors.mp h).1))⟩

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_interval
