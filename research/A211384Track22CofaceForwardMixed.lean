import A211384Track22CofaceForwardShift

/-!
# Rounding the two multipliers independently at a doubled base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.forward_mixed (h : Prior n) (hn : w<n) (hi : 1< i)
    (hu : 0<u) (hv : 0<v) (ho : ¬2∣u ∨ ¬2∣v)
    (hl : p≤2*u) (hr : p≤2*v) (hg : 2*(u*v)*i≤w) :
    Q p i^2*a i≤Q 2 i*a w := by
  have hx := Nat.le_trans (Nat.mul_le_mul_right i hl)
    (Nat.le_of_eq (by ac_rfl : 2*u*i=u*(2*i)))
  have hy := Nat.le_trans (Nat.mul_le_mul_right i hr)
    (Nat.le_of_eq (by ac_rfl : 2*v*i=v*(2*i)))
  have ha := h.product hu hv (by omega : 1<2*i) ho
    (by rw [show u*(v*(2*i))=2*(u*v)*i by ac_rfl];omega)
  have ht := Nat.le_trans (Nat.mul_le_mul (term_mono hx) (term_mono hy))
    (Nat.le_trans ha (Nat.mul_le_mul_right _ (term_mono
      (by rw [show u*(v*(2*i))=2*(u*v)*i by ac_rfl];exact hg : u*(v*(2*i))≤w))))
  rw [←quot p i,←quot 2 i,←Nat.pow_two,Nat.mul_pow,Nat.pow_two (a i),←Nat.mul_assoc,
    Nat.mul_left_comm (a w),←Nat.mul_assoc] at ht
  exact Nat.le_of_mul_le_mul_right ht (positive (by omega))

theorem forward_coeff (hp : 5≤p) (hr : p+2≤r) :
    ∃ u v, 0<u ∧ 0<v ∧ (¬2∣u ∨ ¬2∣v) ∧ p≤2*u ∧ p≤2*v ∧
      4*(2*(u*v))≤3*(p*r) := by
  let u := (p+1)/2
  let v := u+1
  have hh : 2*u≤p+1 := by unfold u;omega
  have ht : 2*v≤p+3 := by unfold v;omega
  have hu := Nat.mul_le_mul hh ht
  have hw := Nat.mul_le_mul_left p hr
  have he := Nat.mul_le_mul_right p hp
  rw [Nat.mul_mul_mul_comm,Nat.add_mul p 1,Nat.mul_add p p 3,Nat.one_mul,
    Nat.mul_comm p 3] at hu
  rw [Nat.mul_add,Nat.mul_comm p 2] at hw
  exact ⟨u,v,by unfold u;omega,by unfold v;omega,by unfold v;omega,
    by unfold u;omega,by unfold v u;omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.forward_mixed
#print axioms A211384Rounding.forward_coeff
