import A211384Track22FinitePowerProductCover

/-!
# The positive error term and the jump after p

The divisor W=X+δ exceeds J=hT+1. Since W | (X+h)T+1,
we must have δ>h. Hence the polynomial remainder is positive.
-/

namespace A211384Rounding.PowerLoss

variable {X Z W T B h β δ J : ℕ}

theorem neighbor_larger (hx : 1<X) (hw : W=X+δ) (hδ : 0<δ)
    (hj : J ≤ X) (ht : h*T+1=J) (hz : B+T=Z)
    (hB : (X-1)*T+1=(h+1)*B)
    (hd : W ∣ (h+1)*Z) : h < δ ∧ W ∣ (δ-h)*T-1 := by
  have h₁ : (h+1)*Z = (X+h)*T+1 := by
    rw [←hz,Nat.mul_add,←hB,Nat.sub_mul,Nat.one_mul,Nat.add_mul _ 1,Nat.one_mul,
      Nat.add_mul]
    have := Nat.le_mul_of_pos_left T (by omega : 0<X)
    omega
  rw [h₁,Nat.add_mul] at hd
  have h₂ := Nat.dvd_mul_right W T
  rw [hw,Nat.add_mul,←hw] at h₂
  constructor
  · by_contra! H
    have := Nat.mul_le_mul_right T H
    have h₄ := Nat.dvd_sub hd h₂
    have := Nat.le_of_dvd (by omega : 0<X*T+h*T+1-(X*T+δ*T)) h₄
    omega
  · have h₄ := Nat.dvd_sub h₂ hd
    rwa [Nat.sub_mul,show δ*T-h*T-1=X*T+δ*T-(X*T+h*T+1) by omega]

theorem neighbor_large_error (hx : 1<X) (hw : W=X+δ) (hb : 1 ≤ β)
    (hh : h < δ)
    (hd : W ∣ (X-1)*(β*X+h*(β-1))) :
    W ∣ (δ+1)*(β*δ-h*(β-1)) ∧ W ≤ (δ+1)*(β*δ-h*(β-1)) := by
  have hm := neighbor_remainder hx hw hd
  have h₁ : h*(β-1) < β*δ := by
    have := Nat.mul_lt_mul_of_pos_left hh hb
    have h₂ := Nat.mul_le_mul_left h (Nat.sub_le β 1)
    rw [Nat.mul_comm h β] at h₂
    omega
  have h₂ := Nat.mul_le_mul_left (δ+1) h₁.le
  have h₃ := (Nat.modEq_iff_dvd' h₂).mp hm.symm
  rw [←Nat.mul_sub] at h₃
  exact ⟨h₃,Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) h₃⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.neighbor_large_error
