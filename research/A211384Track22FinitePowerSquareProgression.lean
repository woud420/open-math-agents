import A211384Track22FinitePowerSquareRound

/-!
# The narrow interval around the middle product

In a progression s,t,p with step i and (i+1)²<t,
s(p−1) < t(t−1) < (s−1)(p+1). Both outside terms are
known. This locates the remainder of U(U+1) inside a
shorter interval of length 2a(s)-X-1.
-/

namespace A211384Rounding.PowerLoss

variable {p s t i X S T : ℕ}

theorem narrow_indices (hs : 1 < s) (hd : 1 < i)
    (ht : t = s+i) (hp : p = t+i) (hh : (i+1)^2 < t) :
    s*(p-1) < t*(t-1) ∧ t*(t-1) < (s-1)*(p+1) := by
  have h₀ : 0 < t := by omega
  have h₁ : (s-1)*(p+1)+(p+1) = s*p+s := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hs.le),
      Nat.mul_add,Nat.mul_one]
  have h₂ : t*(t-1)+t = t*t := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ h₀)]
  have h₃ : t*t = s*p+i^2 := by rw [hp,ht];ring
  have h₄ : s*(p-1)+s = s*p := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel
      (Nat.le_mul_of_pos_right _ (by omega : 0 < p))]
  have h₅ : i < i^2 := by
    rw [sq]
    exact lt_index hd (by omega)
  rw [show (i+1)^2 = i^2+2*i+1 by ring] at hh
  omega

theorem narrow_remainder (hp : p.Prime) (hx : (a p).Prime) (he : a (p^2) = a p^2)
    (hs : s.Prime) (ht : t.Prime) (hs₃ : 3 ≤ s)
    (hd : 1 < i) (ht' : t = s+i) (hp' : p = t+i) (hh : (i+1)^2 < t)
    (ha : a p+1 < 2*a s) :
    a p-a s < ((a p-a t)*(a p-a t+1))%a p ∧
    ((a p-a t)*(a p-a t+1))%a p < a s-1 := by
  have hl : s < t := by omega
  have hu : t < p := by omega
  obtain ⟨hj,hi⟩ := middle_indices hs.one_lt (by omega) ht' hp'
    ((Nat.pow_le_pow_left (Nat.le_succ i) 2).trans_lt hh)
  obtain ⟨hl',hu'⟩ := narrow_indices hs.one_lt hd ht' hp' hh
  obtain ⟨h₁,h₂⟩ := middle_bounds hx he hs ht hs₃ hl hu ha hi hj
  have h₃ := strict_index hl'
  have h₄ := strict_index hu'
  have h₅ := exact_middle hx he hs ht hs₃ hl hu ha hi
  rw [h₅,plateau_below hp hx he hs hs₃ (by omega) ha] at h₃
  rw [h₅,plateau_above hx he hs hs₃ (by omega) ha] at h₄
  have h₆ : a (s-1) = a s-1 := by rw [prime_step (prime_iff.mpr hs) hs₃];omega
  have h₇ : a (t-1) = a t-1 := by rw [prime_step (prime_iff.mpr ht) (by omega)];omega
  rw [h₆,h₇] at h₁
  rw [h₇] at h₂ h₃ h₄
  have ha' := prime_step (prime_iff.mpr hp) (by omega)
  have h₈ : a s*a p = a s*a (p-1)+a s := by rw [ha',Nat.mul_add,Nat.mul_one]
  have h₉ : a s*a p = a (s-1)*a p + a p := by
    rw [prime_step (prime_iff.mpr hs) hs₃,Nat.add_mul,Nat.one_mul]
  rw [Nat.mul_add,Nat.mul_one] at h₄
  have h₁₀ := (middle_floor (positive ht.pos) (strict_index hl) (strict_index hu) h₁ h₂).2.2
  rw [h₆] at h₄ h₉
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.narrow_remainder
