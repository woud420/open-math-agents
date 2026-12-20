import A211384Track22CofaceForwardPrice
import A211384Track22FiniteHalfRise
import A211384Track22OriginRungProduct

/-!
# A large modulus in the interval above the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.forward_large (h : Peak p q z) (hz : 3≤z)
    (ht : z<t) (hf : FitsBelow p q z t) :
    ∃ d, z<d ∧ d≤t ∧ slots p q z*a z<
      multiplier (p*q*z)*(a z+(t-z)*modulus d) := by
  obtain ⟨d,hd,hh⟩ := Finset.exists_max_image (Finset.Ioc z t) modulus
    ⟨t,Finset.mem_Ioc.mpr ⟨ht,le_rfl⟩⟩
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hd
  exact ⟨d,hl,hu,lt_of_lt_of_le (h.forward_price hz (by omega) hf)
    (Nat.mul_le_mul_left _ (face_window_fee (by omega) ht.le
      (fun i h₁ h₂=>hh i (Finset.mem_Ioc.mpr ⟨h₁,h₂⟩))))⟩

theorem forward_spike {J X Y M L D : Nat} (hy : 6≤Y) (hs : Y<2*(J+1))
    (ha : J*Y^2<M*X) (hh : J*X<M*(X+L*D))
    (hl : 2*M≤J) (he : 2*M^2*L≤d*Y) :
    Y^3<8*d*D := by
  have hx : J*X<2*M*L*D := by
    have h₁ := Nat.mul_le_mul_right X hl
    rw [Nat.mul_add,←Nat.mul_assoc M L] at hh
    rw [Nat.mul_assoc] at h₁
    rw [Nat.mul_assoc 2,Nat.mul_assoc 2]
    omega
  have hu : 0<J := by omega
  have hm : 0<M := Nat.pos_of_mul_pos_right (by omega : 0<M*X)
  have hv : J^2*Y^2<d*Y*D := by
    calc
      _ = J*(J*Y^2) := by ring
      _ < J*(M*X) := Nat.mul_lt_mul_of_pos_left ha hu
      _ = M*(J*X) := by ring
      _ < M*(2*M*L*D) := Nat.mul_lt_mul_of_pos_left hx hm
      _ = 2*M^2*L*D := by ring
      _ ≤ d*Y*D := Nat.mul_le_mul_right _ he
  apply Nat.lt_of_mul_lt_mul_right (a:=Y)
  have h₁ : Y^2≤8*J^2 := by
    have ht : 3≤J := by omega
    nlinarith [show Y≤2*J+1 by omega]
  calc
    _ = Y^2*Y^2 := by ring
    _ ≤ 8*J^2*Y^2 := Nat.mul_le_mul_right _ h₁
    _ = 8*(J^2*Y^2) := by ring
    _ < 8*(d*Y*D) := Nat.mul_lt_mul_of_pos_left hv (by decide)
    _ = _ := by ring

end A211384Rounding
#print axioms A211384Rounding.Peak.forward_large
#print axioms A211384Rounding.forward_spike
