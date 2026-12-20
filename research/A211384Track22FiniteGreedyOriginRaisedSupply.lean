import A211384Track22FiniteGreedyOriginRaisedWide

/-!
# A valuation crossing from an earlier base is supplied by a large multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_raised_supply (hp : IsPrime p) (hx : 0<x) (t k m : Nat)
    (hk : (a x).factorization t≤k)
    (he : k+(x.log2+1)*m<(a (p*x)).factorization t) :
    ∃ u,0<u ∧ u∣x ∧ k<(a (p*u)).factorization t ∧
      m<(multiplier (p*u)).factorization t := by
  have hp' := Nat.zero_lt_of_lt hp.large
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hh : ∃ u,0<u ∧ u<x ∧ u∣x ∧ k+(u.log2+1)*m<(a (p*u)).factorization t
    · obtain ⟨u,hu,hl,hd,hw⟩ := hh
      obtain ⟨v,h₁,h₂,h₃⟩ := ih u hl hu (le_trans (joint_value_dvd
        (positive hu) (positive hx) (divides hd) t) hk) hw
      exact ⟨v,h₁,Nat.dvd_trans h₂ hd,h₃⟩
    have h₀ := Nat.mul_pos hp' hx
    have hv : (modulus (p*x)).factorization t≤k+x.log2*m := by
      apply origin_modulus_bound h₀
      intro i hi hl hd
      by_cases h : p∣i
      · obtain ⟨u,rfl⟩ := h
        have hu := Nat.pos_of_mul_pos_left hi
        have hl' := Nat.lt_of_mul_lt_mul_left hl
        have hd' := Nat.dvd_of_mul_dvd_mul_left hp' hd
        exact le_trans (Nat.le_of_not_lt (fun h=>hh ⟨u,hu,hl',hd',h⟩))
          (Nat.add_le_add_left (Nat.mul_le_mul_right m (tie_log_drop hu hl' hd')) _)
      have hd' := (hp.coprime_of_not_dvd h).symm.dvd_of_dvd_mul_left hd
      exact le_trans (joint_value_dvd (positive hi) (positive hx) (divides hd') t)
        (le_trans hk (Nat.le_add_right ..))
    refine ⟨x,hx,Nat.dvd_refl _,lt_of_le_of_lt (Nat.le_add_right ..) he,?_⟩
    rw [←multiplier_eq h₀,origin_value_mul (mul_pos_of_step h₀) (modulus_pos _),
      Nat.add_mul,Nat.one_mul] at he
    omega

theorem origin_raised_large (hp : IsPrime p) (hx : 0<x) (ht : IsPrime t)
    (hk : (a x).factorization t≤k)
    (he : k+(x.log2+1)*(Nat.lcmUpto b).factorization t<(a (p*x)).factorization t) :
    ∃ u,0<u ∧ u∣x ∧ k<(a (p*u)).factorization t ∧
      t^((Nat.lcmUpto b).factorization t+1)∣multiplier (p*u) := by
  obtain ⟨u,hu,hd,hh,hw⟩ := origin_raised_supply hp hx t k _ hk he
  exact ⟨u,hu,hd,hh,((prime_iff.mp ht).pow_dvd_iff_le_factorization
    (mul_pos_of_step (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hu)).ne').mpr hw⟩

end A211384Rounding
#print axioms A211384Rounding.origin_raised_large
