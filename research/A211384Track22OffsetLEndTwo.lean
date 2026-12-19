import A211384Track22OffsetLEndBound

/-!
# The two-prime support bound without a maximality assumption
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem end_pair_cost (hp : IsPrime p) (hs : IsPrime s) (hq : IsPrime q)
    (hl : p<s) (hx : 0<x) (hz : ¬ThreeDistinct (p*(s*x))) (hk : p*(s*x)≤k)
    (hc : Q 2 (p*(s*(q*x)))≤b)
    (hm : a (p*(s*(q*x)))≤b*modulus (p*(s*(q*x)))) :
    EndCost p s (q*x) (b*(b*a k)) := by
  have hi := hp.large
  have hj := hq.large
  have hh := hs.large
  have hv : ∀ r, IsPrime r → r∣x → r=p ∨ r=s ∨ r=q := by
    intro r hr hd
    have hl' := hr.large
    have he := all_or_extra hp hs (by omega) hz r hl' (Nat.dvd_trans hd (Nat.dvd_mul_left ..))
    rcases he with he|he
    · exact .inl ((hr.factors _ he).resolve_left (by omega)).symm
    exact .inr (.inl ((hr.factors _ he).resolve_left (by omega)).symm)
  have hu := fo_two_upper hp hs hq hx hv hm
  have hb : Q p (s*x)≤a k := by
    apply Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (Nat.mul_pos (by omega : 0<s) hx)))
    rw [quot]
    exact term_mono hk
  have h₁ := Nat.mul_le_mul_right (a (p*(s*(q*x)))) hc
  rw [quot] at h₁
  have h₂ := Nat.mul_le_mul_right (a (s*(q*x))) hu
  rw [quot] at h₂
  have h₃ := Nat.mul_le_mul_right (a (q*x)) (Nat.le_trans h₁ (Nat.mul_le_mul_left _ h₂))
  refine Nat.le_trans h₃ ?_
  rw [←quot p (q*x)]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.mul_le_mul (Nat.mul_le_mul_left b (Nat.mul_le_mul_left b hb)) (Nat.le_refl _))

theorem end_one_cost (hp : IsPrime p) (hq : IsPrime q)
    (hx : 0<x) (hz : cover p p x) (hk : p*x≤k)
    (hc : Q 2 (p*(q*x))≤b)
    (hm : a (p*(q*x))≤b*modulus (p*(q*x))) :
    a (3*(q*x))≤b*(b*a k)*a (q*x) := by
  have hi := hp.large
  have hj := hq.large
  have hv : cover p q (q*x) := by
    intro d hd ht
    by_cases hh : q∣d
    · exact .inr hh
    have he := (hq.coprime_of_not_dvd hh).symm.dvd_of_dvd_mul_left ht
    exact .inl ((hz d hd he).elim id id)
  have hu := Nat.dvd_trans (pitch_cover hp (by omega : 0<q) hx hv) (residual_dvd ..)
  have he := Nat.le_of_dvd (q_pos (by omega : 0<p) hx) hu
  have hf : K p (q*x)≤a k := by
    apply Nat.le_trans he
    apply Nat.le_trans (Nat.le_mul_of_pos_right _ (positive hx))
    rw [quot]
    exact term_mono hk
  have h₁ := Nat.mul_le_mul_right (a (p*(q*x))) hc
  rw [quot] at h₁
  rw [←pitch hi (Nat.mul_pos (by omega : 0<q) hx)] at hm
  have h₂ := Nat.le_trans h₁ (Nat.mul_le_mul_left _ hm)
  rw [Nat.mul_assoc b (b*a k),Nat.mul_assoc b (a k)]
  have h₃ : 3*(q*x)≤2*(p*(q*x)) := by
    rw [←Nat.mul_assoc 2]
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_trans (term_mono h₃) (Nat.le_trans h₂
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hf))))

end A211384Rounding
#print axioms A211384Rounding.end_pair_cost
#print axioms A211384Rounding.end_one_cost
