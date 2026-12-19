import A211384Track22BendJoint

/-!
# The sharp cubic bound for two resets
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem charge_cubic (x y : Nat) :
    27*(x*x)*y≤4*(x+y)^3 := by
  have ha := four_times x (2*y)
  have hh := Nat.mul_le_mul_right (4*x+y) ha
  have expand (u v : Nat) : (u+v)^3 =
      u*u*u+3*(u*u*v)+3*(u*v*v)+v*v*v := by
    rw [Nat.pow_succ,Nat.pow_two]
    simp only [Nat.add_mul,Nat.mul_add]
    rw [show 3*(u*u*v)=u*u*v+u*u*v+u*u*v by omega,
      show 3*(u*v*v)=u*v*v+u*v*v+u*v*v by omega]
    ac_rfl
  rw [expand]
  simp only [Nat.add_mul,Nat.mul_add,←Nat.mul_assoc] at hh
  rw [show x*x*4*x=4*(x*x*x) by ac_rfl, show 2*y*x*4*x=8*(x*x*y) by
        rw [show 8=2*4 by decide]; ac_rfl,
      show x*2*y*4*x=8*(x*x*y) by rw [show 8=2*4 by decide];ac_rfl,
      show 2*y*2*y*4*x=16*(x*y*y) by rw [show 16=2*2*4 by decide];ac_rfl,
      show 2*y*x*y=2*(x*y*y) by ac_rfl,show x*2*y*y=2*(x*y*y) by ac_rfl,
      show 2*y*2*y*y=4*(y*y*y) by rw [show 4=2*2 by decide];ac_rfl,
      show 4*x*2*y*4*x=32*(x*x*y) by rw [show 32=4*2*4 by decide];ac_rfl,
      show 4*x*2*y*y=8*(x*y*y) by rw [show 8=4*2 by decide];ac_rfl] at hh
  rw [Nat.mul_assoc 27]
  omega

theorem Crossing.shared_jump (h : Crossing p q z)
    (hp : a (p*z)=modulus (p*z)) (hq : a (q*z)=modulus (q*z))
    (hs : share p q z b) :
    27*(b*b)<a z*a (z-1) := by
  have ht : T p q z<G p q z := Nat.lt_of_le_of_lt
    (Nat.div_mul_le_self ..) (by have := h.gpos;omega : G p q z-1<G p q z)
  have hh := charge_cubic (G p q z-T p q z) (T p q z)
  rw [Nat.sub_add_cancel (by omega),←Nat.pow_two,Nat.mul_assoc 27] at hh
  have hi := Nat.mul_lt_mul_of_pos_left (h.joint hp hq hs) (by decide : 0<27)
  rw [Nat.mul_left_comm 27,←Nat.mul_assoc 27
    ((G p q z-T p q z)^2*T p q z)] at hi
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ hh))

theorem Crossing.shared_twentyseven (h : Crossing p q z)
    (hs : share p q z (a (z-1)+2)) (hl : a z≤27*a (z-1)) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  apply h.one_side hs
  rintro ⟨hp,hq⟩
  have hh := Nat.mul_le_mul_right (a (z-1)) hl
  rw [Nat.mul_assoc] at hh
  exact Nat.not_le_of_lt (h.shared_jump hp hq hs)
    (Nat.le_trans hh (Nat.mul_le_mul_left _ (Nat.mul_self_le_mul_self (by omega))))

end A211384Rounding
#print axioms A211384Rounding.charge_cubic
#print axioms A211384Rounding.Crossing.shared_jump
#print axioms A211384Rounding.Crossing.shared_twentyseven
