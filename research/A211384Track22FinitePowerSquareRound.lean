import A211384Track22FinitePowerSquareMiddle

/-!
# Exact second differences at the middle prime

Put U=X-a(t), V=a(t)-a(s). The second difference U−V is
the quotient of U(U+1) by X. In a short progression this
quotient is divisible by the common divisor from both sides of p.
-/

namespace A211384Rounding.PowerLoss

variable {p s t i j k U V X T S : ℕ}

theorem middle_floor (ht : 0 < T) (hl : S < T) (hu : T < X)
    (h₁ : (S-1)*X < T*(T-1)) (h₂ : T*(T-1) < S*X) :
    T-S ≤ X-T ∧ X-T-(T-S) = ((X-T)*(X-T+1))/X ∧
    S*X - T*(T-1) + ((X-T)*(X-T+1))%X = X := by
  have ht' : T*(T-1)+T=T*T := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ ht)]
  have hs : 0 < S := Nat.pos_of_mul_pos_right (by omega : 0 < S*X)
  have hs' : (S-1)*X + X=S*X := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hs)]
  let U := X-T
  let V := T-S
  have hu₁ : T+U=X := by unfold U;omega
  have hv₁ : S+V=T := by unfold V;omega
  have ht₁ : T*T + 2*(X*U) = X*X+U*U := by rw [← hu₁];ring
  have ht₂ : (S*X + V*X)+U*X = X*X := by rw [← Nat.add_mul,hv₁,← Nat.add_mul,hu₁]
  rw [Nat.mul_comm X U] at ht₁
  have he : T*(T-1) + U*X + X = S*X+V*X+U*(U+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hh : V ≤ U := by
    by_contra! hh
    have h₀ := Nat.mul_le_mul_right X (show U+1 ≤ V by omega)
    rw [Nat.succ_mul] at h₀
    omega
  have hm : (U-V)*X + (T*(T-1)-(S-1)*X) = U*(U+1) := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right X hh
    omega
  have hk := Nat.div_eq_of_lt_le (k:=U-V) (n:=X) (m:=U*(U+1))
    (by omega) (by rw [Nat.succ_mul];omega)
  refine ⟨hh,hk.symm,?_⟩
  have hw := Nat.mod_add_div (U*(U+1)) X
  rw [hk,Nat.mul_comm X] at hw
  change S*X - T*(T-1)+(U*(U+1))%X=X
  omega

theorem second_difference (hp : p.Prime) (hx : (a p).Prime) (he : a (p^2) = a p^2)
    (hs : s.Prime) (ht : t.Prime) (hs₃ : 3 ≤ s)
    (hd : 0 < i) (ht' : t = s+i) (hp' : p = t+i) (hh : i^2 < t)
    (ha : a p+1 < 2*a s) :
    a t-a s ≤ a p-a t ∧
    a p-a t-(a t-a s) = ((a p-a t)*(a p-a t+1))/a p ∧
    stride p ∣ ((a p-a t)*(a p-a t+1))/a p := by
  have hl : s < t := by omega
  have hu : t < p := by omega
  obtain ⟨hj,hi⟩ := middle_indices hs.one_lt hd ht' hp' hh
  obtain ⟨h₁,h₂⟩ := middle_bounds hx he hs ht hs₃ hl hu ha hi hj
  have hs' := prime_step (prime_iff.mpr hs) hs₃
  have ht'' := prime_step (prime_iff.mpr ht) (by omega)
  rw [show a (s-1)=a s-1 by omega,show a (t-1)=a t-1 by omega] at h₁
  rw [show a (t-1)=a t-1 by omega] at h₂
  have h₃ := strict_index hl
  have h₄ := strict_index hu
  obtain ⟨h₅,h₆,_⟩ := middle_floor (positive ht.pos) h₃ h₄ h₁ h₂
  have h₇ := stride_gap hp hx he hs hs₃ (by omega) ha
  have h₈ := stride_gap hp hx he ht (by omega) hu (by omega)
  refine ⟨h₅,h₆,?_⟩
  rw [← h₆,show a t-a s = a p-a s-(a p-a t) by omega]
  exact Nat.dvd_sub h₈ (Nat.dvd_sub h₇ h₈)

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.second_difference
