import A211384Track22Odd

/-!
# A low doubling quotient controls every odd prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def small : Nat → Nat
  | 0 => 1
  | t+1 => small t*a (t+1)

theorem small_pos (t : Nat) : 0<small t := by
  induction t with
  | zero => exact Nat.zero_lt_one
  | succ t ih =>
    rw [small]
    exact Nat.mul_pos ih (positive (by omega))

theorem small_dvd (hl : i≤t) : a i∣small t ∨ i=0 := by
  induction t with
  | zero => exact .inr (by omega)
  | succ t ih =>
    rw [small]
    by_cases he : i=t+1
    · subst i
      exact .inl (Nat.dvd_mul_left ..)
    exact (ih (by omega)).imp_left fun h => Nat.dvd_trans h (Nat.dvd_mul_right ..)

def thin (x t : Nat) := ∀ r y, IsPrime r → r≠2 → x=r*y → y<t

theorem StrictBefore.thin (h : StrictBefore n) (ht : 4≤t) (hb : Lower n 2 t b)
    (hx : 12<x) (hl : 2*x<n) (hc : Q 2 x≤b) : thin x t := by
  intro r y hr ho he
  apply Nat.lt_of_not_ge
  intro hy
  have hm := lt_index hr.large (by omega : 0<y)
  have h₁ := hb y hy (by omega)
  have h₂ := h 2 r y ⟨twoPrime,hr,.inr ho⟩ (by omega)
    (by rw [Nat.mul_assoc,←he];omega) (by rw [Nat.mul_assoc,←he];omega)
  rw [←he] at h₂
  omega

theorem thin.mod_bound (h : thin x t) (hx : 1<x) :
    modulus x ∣ small t * a (x/2) ∨ modulus x ∣ small t := by
  by_cases hd : 2∣x
  · left
    apply Classical.byContradiction
    intro hn
    obtain ⟨r,y,hr,he,hh⟩ := missing_modulus hn
    by_cases ho : r=2
    · subst r
      rw [he,Nat.mul_div_cancel_left _ (by decide : 0<2)] at hh
      exact hh (Nat.dvd_mul_left ..)
    have hy := Nat.pos_of_mul_pos_left (by omega : 0<r*y)
    have hv := (small_dvd (Nat.le_of_lt (h r y hr ho he))).resolve_right (by omega)
    exact hh (Nat.dvd_trans hv (Nat.dvd_mul_right ..))
  right
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,y,hr,he,hh⟩ := missing_modulus hn
  have ho : r≠2 := by intro h;subst r;exact hd ⟨y,he⟩
  have hy := Nat.pos_of_mul_pos_left (by omega : 0<r*y)
  exact hh ((small_dvd (Nat.le_of_lt (h r y hr ho he))).resolve_right (by omega))

theorem thin.le (h : thin x t) (hx : 1<x) :
    modulus x ≤ small t * a (x/2) := by
  have hy := positive (by omega : 0<x/2)
  exact Nat.le_of_dvd (Nat.mul_pos (small_pos t) hy)
    (h.mod_bound hx |>.elim id (fun hd => Nat.dvd_trans hd (Nat.dvd_mul_right ..)))

end A211384Rounding
#print axioms A211384Rounding.small_pos
#print axioms A211384Rounding.small_dvd
#print axioms A211384Rounding.StrictBefore.thin
#print axioms A211384Rounding.thin.mod_bound
#print axioms A211384Rounding.thin.le
