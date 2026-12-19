import A211384Track22GridPair

/-!
# Product comparisons for the small middle primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem grid_pair_three (ht : 7≤t) :
    GridPair (2*2*3) (2*2*t) 12 (2*3*t) := by
  exact ⟨1,(t+2)/3,12,by decide,by omega,by decide,.inl (by decide),
    by decide,by rw [Nat.mul_comm _ 12];omega,Nat.le_refl _,
    by rw [Nat.mul_comm _ 12];omega⟩

theorem grid_pair_five (hr : 2≤r) (hs : r<5) (ht : 7≤t) (ho : ¬2∣t)
    (hp : ¬3∣t) (hq : ¬5∣t) (hi : t=7 → r=2) :
    ∃ w, GridPair (2*r*5) (2*r*t) w (r*5*t) ∧ w≤2*t := by
  by_cases hh : t=13
  · subst t
    rcases (by omega : r=2 ∨ r=3 ∨ r=4) with rfl|rfl|rfl
    · exact ⟨11,⟨2,5,11,by decide⟩,by decide⟩
    · exact ⟨16,⟨2,5,16,by decide⟩,by decide⟩
    · exact ⟨21,⟨2,5,21,by decide⟩,by decide⟩
  have he : t=7 ∨ t=11 ∨ 17≤t := by
    have h₁ : t≠9 := fun e=>by subst t;exact hp (by decide)
    have h₂ : t≠15 := fun e=>by subst t;exact hp (by decide)
    omega
  let v := 2*((t+2)/5)+1
  have hv : 0<v ∧ ¬2∣v ∧ 2*t≤5*v ∧ 2*v<t := by unfold v;rcases he with he|he|he <;> omega
  refine ⟨5*r,⟨2,v,5*r,by decide,hv.1,by omega,.inr hv.2.1,by omega,?_,Nat.le_refl _,?_⟩,
    by omega⟩
  · exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : 2*r*t=r*(2*t)))
      (Nat.le_trans (Nat.mul_le_mul_left _ hv.2.2.1) (Nat.le_of_eq (by ac_rfl)))
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl : 2*(v*(5*r))=r*5*(2*v)))
    (Nat.mul_lt_mul_of_pos_left hv.2.2.2 (by omega))

theorem grid_pair_seven (hr : 2≤r) (ht : 11≤t) (ho : ¬2∣t) :
    GridPair (2*r*7) (2*r*t) (5*r) (r*7*t) := by
  let v := (2*t+4)/5
  have hv : 0<v ∧ 2*t≤5*v ∧ 15*v<7*t := by
    unfold v
    rcases (by omega : t=11 ∨ 13≤t) with rfl|ht <;> omega
  refine ⟨3,v,5*r,by decide,hv.1,by omega,.inl (by decide),by omega,?_,Nat.le_refl _,?_⟩
  · exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : 2*r*t=r*(2*t)))
      (Nat.le_trans (Nat.mul_le_mul_left _ hv.2.1) (Nat.le_of_eq (by ac_rfl)))
  rw [show 3*(v*(5*r))=r*(15*v) by rw [show 15=3*5 by decide];ac_rfl,Nat.mul_assoc r 7]
  exact Nat.mul_lt_mul_of_pos_left hv.2.2 (by omega)

end A211384Rounding
#print axioms A211384Rounding.grid_pair_three
#print axioms A211384Rounding.grid_pair_five
#print axioms A211384Rounding.grid_pair_seven
