import A211384Track22FiniteSpanGridShift

/-!
# Necessity of three and separation of ternary overlaps
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {l : Finset Nat}

theorem SpanFall.third (h : SpanFall q z) (hq : 24*(B^2)^2≤q)
    (hl : SpanGrid z B m l) (hh : a (z-1)<2*(Q 2 z+1)) : 3∣z := by
  have hz := h.2.1
  have hc := h.ceiling hq hl
  obtain ⟨p,r,hf,hr,ha,hb⟩ := hl.close hz hh
  by_contra ht
  have hp : p≠3 := by intro e;subst p;exact ht hf.1.dvd
  have hp' := hf.2.2.1
  have hp'' := lane_small_prime hf.1.prime (by omega)
  have hn := Nat.le_mul_of_pos_left z (by have := h.1.pair.right.large;omega : 0<2*q)
  have h₁ : SpanShiftable p ∨ SpanShiftable r := by
    have h₂ := lane_small_prime hf.2.1.prime (by omega)
    by_cases h₃ : r=13
    · have h₄ := hf.2.2.2.2.2.1
      exact .inl (span_project_shiftable hf.1.prime (by omega) (by omega))
    exact .inr (span_project_shiftable hf.2.1.prime (by omega) h₃)
  have h₀ := above (by omega : 1<z-1)
  rcases h₁ with hs|hs
  · have := hc.shift h.1.before hn hz hl hf hs ht ha
    omega
  have := hc.shift h.1.before hn hz hl hf.symm hs ht hb
  omega

theorem SpanLocal.third_lift (h : SpanLocal z (B^2) 2) (hf : SpanFriend z p r)
    (hv : Factor z t) (ht : 2<t)
    (hw : SpanNeighbor z t u) (hs : p≠t) (hr : r≠t) (hu : ¬p∣u) (ha : p≤B) (hb : t≤B) : False := by
  have hp := hf.2.2.1
  have hh : SpanNeighbor z (p*t) (p*u) := by
    refine ⟨span_project_mul hw.1 hf.1 hp hu,fun he=>hw.2.1
      (Nat.mul_left_cancel (by omega : 0<p) he),?_,?_⟩
    · rw [Nat.mul_left_comm 2 p]
      exact Nat.mul_lt_mul_of_pos_left hw.2.2.1 (by omega)
    rw [Nat.mul_left_comm 2 p]
    exact Nat.mul_lt_mul_of_pos_left hw.2.2.2 (by omega)
  exact h.second (by rw [Nat.pow_two];exact Nat.mul_le_mul ha hb) (span_packet_pair hf.1 hv hp ht hs) hh
    (hf.lift_right hv ht hr.symm) (hf.cross hv hs)

theorem SpanLocal.ternary (h : SpanLocal z (B^2) 2) (hf : SpanFriend z p r)
    (hp : r<p) (f₃ : Factor z 3) (ft : Factor z t) (fu : Factor z u)
    (ht : 5<t) (hu : t<u) (hl : u<3*t) (ha : p≤B) (hb : u≤B) : u<2*t := by
  by_contra! hh
  have h₁ : SpanNeighbor z u (3*t) :=
    ⟨span_packet_pair f₃ ft (by decide) (by omega) (by omega),
      (span_project_neq fu (by omega) (by omega : 1<t)).symm,by omega,by omega⟩
  have h₂ := hf.2.2.2.1
  have h₃ := hf.2.2.2.2.2.2
  have h₄ := lane_small_prime hf.1.prime (by omega)
  have h₉ : B≤B^2 := by rw [Nat.pow_two];exact Nat.le_mul_of_pos_left B (by omega)
  have h₅ : p≠u := by
    rintro rfl
    exact h.second (by omega) hf.start hf.neighbor h₁ (by omega)
  have h₆ : r≠u := by
    rintro rfl
    exact h.second (by omega) hf.symm.start hf.symm.neighbor h₁ (span_project_neq hf.1 (by omega) (by omega))
  have h₇ : p≠t := by
    rintro rfl
    have h₈ : SpanNeighbor z (3*p) u := by
      refine ⟨⟨by omega,odd_prime_not_even fu.prime (by omega),fu.dvd⟩,?_,by omega,by omega⟩
      exact span_project_neq fu (by omega) (by omega)
    exact h.second (by rw [Nat.pow_two];exact Nat.mul_le_mul (by omega) ha) h₁.1 h₈ (hf.lift f₃ (by decide) (by omega))
      (span_project_neq fu (by omega) (by omega))
  have h₈ : ¬p∣3*t := fun e=>h₇ ((ft.prime.factors p
    ((hf.1.coprime f₃ (by omega)).dvd_of_dvd_mul_left e)).resolve_left (by omega))
  exact h.third_lift hf fu (by omega) h₁ h₅ h₆ h₈ ha hb

end A211384Rounding
#print axioms A211384Rounding.SpanFall.third
#print axioms A211384Rounding.SpanLocal.third_lift
#print axioms A211384Rounding.SpanLocal.ternary
