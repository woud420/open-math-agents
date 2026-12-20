import A211384Track22FiniteReturnPayPair

/-!
# One-sided interpolation at a variable scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_interp (h : Peak p q z) (hp : 3≤p) (hz : 2*(p*p)≤z) :
    a z≤Q p (q*z)*a (z/(p-1)+1) := by
  let u := p-1
  let v := u*q+1
  let d := z/u+1
  have hu : 2≤u := by unfold u;omega
  have hq := h.pair.right.large
  have hv : v≤p*q := by
    rw [show p=u+1 by unfold u;omega,Nat.succ_mul]
    unfold v;omega
  have hh : p=u+1 := by unfold u;omega
  have hd : u*d≤z+u ∧ z≤u*d := by
    unfold d
    rw [Nat.mul_succ]
    have := Nat.div_add_mod z u
    have := Nat.mod_lt z (by omega : 0<u)
    omega
  have h₁ : 1<d := by
    have := Nat.le_mul_of_pos_left p (by omega : 0<p)
    have := Nat.div_pos (by omega : u≤z) (by omega)
    unfold d;omega
  have h₂ : p*q=v+(q-1) := by
    rw [hh,Nat.succ_mul]
    unfold v;omega
  have h₃ : v*u<(q-1)*z := by
    calc
      v*u < p*q*p := Nat.mul_lt_mul_of_le_of_lt hv (by omega)
        (Nat.mul_pos (by omega) (by omega))
      _ = q*(p*p) := by ac_rfl
      _ ≤ ((q-1)*2)*(p*p) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (q-1)*z := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ hz
  have h₄ : ¬2∣v := by
    have ho := odd_prime_not_even h.pair.left hp
    have het : 2∣u*q := Nat.dvd_mul_right_of_dvd (by omega : 2∣u) _
    unfold v;omega
  have hz₀ := Nat.le_mul_of_pos_left p (by omega : 0<p)
  apply h.before.interp_top h₁ (by omega : 0<u) (by unfold v;omega : 0<v)
    (.inr h₄) hd.2 _ _ (Nat.mul_pos (by omega) (by omega))
  · have := Nat.mul_le_mul_left q hd.2
    rw [←Nat.mul_assoc,Nat.mul_comm q u] at this
    exact le_trans this (Nat.mul_le_mul_right _ (by unfold v;omega))
  rw [Nat.mul_left_comm,h₂,Nat.add_mul v]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left v hd.1) (by rw [Nat.mul_add];omega : v*(z+u)<v*z+(q-1)*z)

end A211384Rounding
#print axioms A211384Rounding.Peak.return_interp
