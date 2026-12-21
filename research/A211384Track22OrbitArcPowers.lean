import A211384Track22OrbitArcStair

/-!
# Repeated quotient equality forces a power of each odd divisor term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_arc_power_step (ho : ¬2∣d) (hd : 1<d) (hx : 1<x)
    (h : Prior n) (hn : d*(d*x)<n) (he : Q d (d*x)=Q d x) (ht : d=r*t)
    (hr : 1<r) :
    Q r (d*x)=Q r x ∧ Q r (t*x)=Q r x := by
  have ht' := Nat.pos_of_mul_pos_left (by omega : 0<r*t)
  have hv : ¬2∣r := fun hh => ho (by rw [ht];exact Nat.dvd_mul_right_of_dvd hh _)
  have h₀ := Nat.le_mul_of_pos_left x ht'
  have h₁ := Nat.le_mul_of_pos_right r ht'
  have h₂ : r*(d*x)<n := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hn
  have h₃ := h.row (by omega : 0<r) (by omega : 0<d) hx (.inl hv) h₂
  have h₄ := h.row (by omega : 0<d) (by omega : 0<r) hx (.inl ho)
    (by rw [Nat.mul_left_comm];exact h₂)
  have h₅ : Q d (r*x)≤Q d (d*x) := by
    have h₆ : t*(r*x)=d*x := by rw [←Nat.mul_assoc,Nat.mul_comm t,←ht]
    have hi := lt_index hr (by omega : 0<x)
    simpa only [h₆] using h.row (by omega : 0<d) ht' (by omega : 1<r*x) (.inl ho)
      (by rw [h₆];exact hn)
  have h₇ : Q r (d*x)=Q r x := by
    apply Nat.eq_of_mul_eq_mul_right (q_pos (by omega : 0<d) (by omega : 0<x))
    rw [←q_mul (by omega : 0<d) (by omega),Nat.mul_comm r d,
      q_mul (by omega : 0<r) (by omega),show Q d (r*x)=Q d x by omega,Nat.mul_comm]
  have h₈ : r*(t*x)=d*x := by rw [←Nat.mul_assoc,←ht]
  have hi := lt_index hd (by omega : 0<x)
  have h₉ := h.row (by omega : 0<r) ht' hx (.inl hv)
    (by rw [h₈];have := lt_index hd (by omega : 0<d*x);omega)
  have h₁₀ := h.row (by omega : 0<r) (by omega : 0<r) (by omega : 1<t*x)
    (.inl hv) (by rw [h₈];exact h₂)
  rw [h₈] at h₁₀
  exact ⟨h₇,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_arc_power_step
