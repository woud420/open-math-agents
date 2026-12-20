import A211384Track22FiniteSpanProjectThird

/-!
# A close ternary pair beyond five must already be a close binary pair
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat}

theorem span_project_mul (h : SpanOddDiv z t) (hp : Factor z p)
    (hp' : 2<p) (he : ¬p∣t) : SpanOddDiv z (p*t) := by
  have ht := h.1
  have h₁ := Nat.mul_le_mul hp' ht
  refine ⟨by omega,?_,(hp.prime.coprime_of_not_dvd he).mul_dvd_of_dvd_of_dvd hp.dvd h.2.2⟩
  exact fun hd=>Or.elim (Nat.prime_two.dvd_mul.mp hd)
    (odd_prime_not_even hp.prime hp') h.2.1

theorem span_project_neq (fp : Factor z p) (h : 3<p) (_hr : 1<r) : p≠3*r := by
  intro he
  have := fp.prime.factors 3 ⟨r,he⟩
  omega

theorem SpanCeiling.third_lift (h : SpanCeiling z 2) (hf : SpanFriend z p r)
    (hv : Factor z t) (ht : 2<t)
    (hw : SpanNeighbor z t u) (hs : p≠t) (hr : r≠t) (hu : ¬p∣u) : False := by
  have hp := hf.2.2.1
  have hh : SpanNeighbor z (p*t) (p*u) := by
    refine ⟨span_project_mul hw.1 hf.1 hp hu,fun he=>hw.2.1
      (Nat.mul_left_cancel (by omega : 0<p) he),?_,?_⟩
    · rw [Nat.mul_left_comm 2 p]
      exact Nat.mul_lt_mul_of_pos_left hw.2.2.1 (by omega)
    rw [Nat.mul_left_comm 2 p]
    exact Nat.mul_lt_mul_of_pos_left hw.2.2.2 (by omega)
  exact h.second (span_packet_pair hf.1 hv hp ht hs) hh
    (hf.lift_right hv ht hr.symm) (hf.cross hv hs)

theorem SpanCeiling.ternary (h : SpanCeiling z 2) (hf : SpanFriend z p r)
    (hp : r<p) (f₃ : Factor z 3) (ft : Factor z t) (fu : Factor z u)
    (ht : 5<t) (hu : t<u) (hl : u<3*t) : u<2*t := by
  by_contra! hh
  have h₁ : SpanNeighbor z u (3*t) :=
    ⟨span_packet_pair f₃ ft (by decide) (by omega) (by omega),
      (span_project_neq fu (by omega) (by omega : 1<t)).symm,by omega,by omega⟩
  have h₂ := hf.2.2.2.1
  have h₃ := hf.2.2.2.2.2.2
  have h₄ := lane_small_prime hf.1.prime (by omega)
  have h₅ : p≠u := by
    rintro rfl
    exact h.second hf.start hf.neighbor h₁ (by omega)
  have h₆ : r≠u := by
    rintro rfl
    exact h.second hf.symm.start hf.symm.neighbor h₁ (span_project_neq hf.1 (by omega) (by omega))
  have h₇ : p≠t := by
    rintro rfl
    have h₈ : SpanNeighbor z (3*p) u := by
      refine ⟨⟨by omega,odd_prime_not_even fu.prime (by omega),fu.dvd⟩,?_,by omega,by omega⟩
      exact span_project_neq fu (by omega) (by omega)
    exact h.second h₁.1 h₈ (hf.lift f₃ (by decide) (by omega))
      (span_project_neq fu (by omega) (by omega))
  have h₈ : ¬p∣3*t := fun e=>h₇ ((ft.prime.factors p
    ((hf.1.coprime f₃ (by omega)).dvd_of_dvd_mul_left e)).resolve_left (by omega))
  exact h.third_lift hf fu (by omega) h₁ h₅ h₆ h₈

end A211384Rounding
#print axioms A211384Rounding.span_project_mul
#print axioms A211384Rounding.SpanCeiling.third_lift
#print axioms A211384Rounding.SpanCeiling.ternary
