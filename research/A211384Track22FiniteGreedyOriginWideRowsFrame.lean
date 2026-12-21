import A211384Track22FiniteGreedyOriginWideRowsThree

/-!
# Families of earlier divisors with bounded intersections
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

structure OriginRowFrame (p z u i : Nat) (L : Finset Nat) : Prop where
  positive : 0<u
  odd : ¬2∣u
  cube : u*u*u≤p
  row : ∀ r∈L,0<r ∧ r<p*p*z ∧ r∣p*p*z
  gain : ∀ r∈L,a z^i*a (p*z)≤a (z-1)^i*a r
  pair : ∀ r∈L,∀ s∈L,r≠s → Nat.gcd r s≤u*(z-1)
  three : ∀ r∈L,∀ s∈L,∀ t∈L,r≠s → r≠t → s≠t → Nat.gcd (Nat.gcd r s) t<z

variable {L : Finset Nat}

theorem OriginRowFrame.fit (o : OriginRowFrame p z u i L) (h : Peak p p z)
    (hz : 27≤z) (hr : r∈L) (hs : s∈L) (ht : t∈L)
    (hrs : r≠s) (hrt : r≠t) (hst : s≠t) :
    a (Nat.gcd r s)*a (Nat.gcd r t)*a (Nat.gcd s t)≤a (p*z)*a (z-1)^2 := by
  have hu := o.positive
  have hp := h.pair.left.large
  have h₁ : u*u*u*(z-1)≤p*z := Nat.mul_le_mul o.cube (Nat.sub_le ..)
  have h₂ : p*z<p*p*z := by
    rw [Nat.mul_assoc]
    exact lt_mul_of_one_lt_left (by positivity) hp
  have h₃ : u*(u*(z-1))<p*p*z := by
    rw [←Nat.mul_assoc]
    exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ hu)) h₁) h₂
  have h₄ := h.before.origin_short_product hu hu (show 1<z-1 by omega) (.inl o.odd) h₃
    (o.pair r hr s hs hrs) (o.pair r hr t ht hrt) le_rfl le_rfl
  rw [←Nat.mul_assoc u] at h₄
  have h₅ := h.before.origin_short_product (Nat.mul_pos hu hu) hu (show 1<z-1 by omega)
    (.inr o.odd) (by rw [←Nat.mul_assoc];exact lt_of_le_of_lt h₁ h₂)
    le_rfl (o.pair s hs t ht hst) (r:=p*z) (by rw [←Nat.mul_assoc];exact h₁) le_rfl
  exact le_trans (Nat.mul_le_mul_right _ h₄) (le_trans (le_of_eq (by ac_rfl))
    (le_trans (Nat.mul_le_mul_right (a (z-1)) h₅) (le_of_eq (by ring))))

end A211384Rounding
#print axioms A211384Rounding.OriginRowFrame.fit
