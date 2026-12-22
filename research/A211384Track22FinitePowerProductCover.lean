import A211384Track22FinitePowerProductFixed

/-!
# A polynomial identity for the right neighbor

The prime jump gives (h+1)Z=(X+h)T+1.
Consequently h(h+1)²Z=(X−1)(βX+h(β−1)).
Reduce the latter product modulo W=X+δ=a(p+1).
-/

namespace A211384Rounding.PowerLoss

variable {X Z W T B h β δ J : ℕ}

theorem neighbor_poly (hx : 1 < X) (hb : 1 ≤ β)
    (ht : h*T+1=J) (hz : B+T=Z)
    (he : (h+1)*J+β=β*X+1)
    (hB : (X-1)*T+1=(h+1)*B) :
    h*(h+1)*((h+1)*Z) = (X-1)*(β*X+h*(β-1)) := by
  have h₁ : (h+1)*Z = (X+h)*T+1 := by
    rw [←hz,Nat.mul_add,←hB,Nat.sub_mul,Nat.one_mul,Nat.add_mul _ 1,Nat.one_mul,
      Nat.add_mul]
    have := Nat.le_mul_of_pos_left T (by omega : 0<X)
    omega
  have h₂ : h*(h+1)*T+h=β*(X-1) := by
    rw [←ht,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,←Nat.mul_assoc] at he
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have h₃ : (X+h)*(β*(X-1))+h*(h+1) =
      (X-1)*(β*X+h*(β-1))+(X+h)*h := by
    generalize ht₁ : X-1=x
    generalize ht₂ : β-1=b
    rw [show X=x+1 by omega,show β=b+1 by omega]
    ring
  rw [←h₂,Nat.mul_add (X+h)] at h₃
  rw [h₁,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (h*(h+1)) (X+h)]
  omega

theorem neighbor_remainder (hx : 1 < X) (hw : W=X+δ)
    (hd : W ∣ (X-1)*(β*X+h*(β-1))) :
    (δ+1)*(β*δ) ≡ (δ+1)*(h*(β-1)) [MOD W] := by
  have h₁ : W ∣ (δ+1)*(β*X+h*(β-1)) := by
    apply (Nat.dvd_add_iff_right hd).mpr
    rw [←Nat.add_mul,show X-1+(δ+1)=W by omega]
    exact Nat.dvd_mul_right ..
  have h₂ : W ∣ (δ+1)*(β*X+β*δ) := by
    rw [←Nat.mul_add,←hw]
    exact dvd_mul_of_dvd_right (Nat.dvd_mul_left ..) _
  rw [Nat.mul_add] at h₁ h₂
  exact Nat.ModEq.add_left_cancel' ((δ+1)*(β*X))
    (((Nat.modEq_zero_iff_dvd.mpr h₂).trans (Nat.modEq_zero_iff_dvd.mpr h₁).symm))

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.neighbor_poly
#print axioms A211384Rounding.PowerLoss.neighbor_remainder
