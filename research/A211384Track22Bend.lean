import A211384Track22RectCost

/-!
# An endpoint inequality for the two greedy side bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def envelope (u v k d x : Nat) := (u+k*x)*(v+d*x)

theorem envelope_eq (u v k d x : Nat) :
    envelope u v k d x = u*v + (u*d+k*v)*x + k*d*x*x := by
  rw [envelope,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.add_mul]
  ac_rfl

theorem endpoint_lower (hx : b≤x) (hl : k*d*x*b≤u*v) :
    envelope u v k d x*b≤envelope u v k d b*x := by
  have hh := Nat.mul_le_mul_right (x-b) hl
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_right_comm _ b x] at hh
  have h₁ := Nat.mul_le_mul_left (u*v) hx
  have h₂ := Nat.mul_le_mul_left (k*d*x*b) hx
  rw [Nat.mul_right_comm _ b x] at h₂
  rw [envelope_eq,envelope_eq,Nat.add_mul,Nat.add_mul,Nat.add_mul _ (k*d*b*b),Nat.add_mul (u*v) _ x,
    Nat.mul_right_comm (u*d+k*v),Nat.mul_right_comm (k*d*b) b x,
    Nat.mul_right_comm (k*d) b x]
  omega

theorem endpoint_upper (hx : x≤b) (hl : u*v≤k*d*x*b) :
    envelope u v k d x*b≤envelope u v k d b*x := by
  have hh := Nat.mul_le_mul_right (b-x) hl
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_right_comm _ b x] at hh
  have h₁ := Nat.mul_le_mul_left (u*v) hx
  have h₂ := Nat.mul_le_mul_left (k*d*x*b) hx
  rw [Nat.mul_right_comm _ b x] at h₂
  rw [envelope_eq,envelope_eq,Nat.add_mul,Nat.add_mul,Nat.add_mul _ (k*d*b*b),
    Nat.add_mul (u*v) _ x,Nat.mul_right_comm (u*d+k*v),Nat.mul_right_comm (k*d*b) b x,
    Nat.mul_right_comm (k*d) b x]
  omega

theorem endpoint (hb : b≤x) (hc : x≤c) :
    envelope u v k d x*b≤envelope u v k d b*x ∨
    envelope u v k d x*c≤envelope u v k d c*x := by
  rcases Nat.le_total (k*d*x*b) (u*v) with hh|hh
  · exact Or.inl (endpoint_lower hb hh)
  exact Or.inr (endpoint_upper hc (Nat.le_trans hh (Nat.mul_le_mul_left _ (by omega))))

end A211384Rounding
#print axioms A211384Rounding.envelope_eq
#print axioms A211384Rounding.endpoint_lower
#print axioms A211384Rounding.endpoint_upper
#print axioms A211384Rounding.endpoint
