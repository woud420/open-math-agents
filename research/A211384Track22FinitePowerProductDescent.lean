import A211384Track22FinitePowerProductFloor

/-!
# The earlier quotient drop over a square root interval

Allow excess h with h²≤a(p) in the last multiplier. The
comparison Q_p(3)>Q_p(p²−1) survives throughout the interval.
-/

namespace A211384Rounding.PowerLoss

variable {p h : ℕ}

theorem cube_near (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h^2 ≤ a p)
    (hu : a (p^3) = a (p^3-1)+1)
    (hn : ¬Earlier (p^3)) : Q p (p^2-1) = a p := by
  have hx := above hp.one_lt
  have hz := power_index hp.one_lt (show 2 ≤ 2 by decide)
  have hc := power_coprime hp hu (show 2 ≤ 3 by decide)
  have hw := (unit_power_gap hp (by omega) hu (by decide : 1 ≤ 2)
    (by decide)).resolve_right (by decide)
  by_cases hh : h = 0
  · have he : a (p*p^2)=a p*a (p^2) := by rw [←quot,ht,hh,Nat.add_zero]
    exact (previous_exact hp (by omega) hz hc he hw).1
  let J := a (p^2)-a (p^2-1)
  have h₁ := strict_index (show p^2-1<p^2 by omega)
  have hj : a (p^2) = a (p^2-1)+J := by unfold J;omega
  have hl' := Nat.pow_le_pow_left hl 2
  have hg : 2 ≤ J := by
    by_contra! H
    apply hn
    refine ⟨p^2,Nat.pow_lt_pow_right hp.one_lt (by decide),by omega,
      Nat.Prime.not_prime_pow (by decide),by omega,by omega,?_⟩
    rw [←a_eq,←a_eq];omega
  have hm : J ≤ a p := by
    have h₂ := step_le (show 3 ≤ p*p^1 by rw [←pow_succ',show 1+1=2 by rfl];omega)
    rw [power_modulus (prime_iff.mpr hp),←pow_succ',show 1+1=2 by rfl,pow_one] at h₂
    omega
  obtain ⟨d,hd,h₂,h₃⟩ := power_left hp (by omega) (by decide : 2 ≤ 2) hu hj
  have h₄ := power_residue hp (by omega) hu hj
  rw [ht] at h₃ h₄
  have hA := single_chain hp (by omega) hu (show 1+1 ≤ 3 by decide)
  rw [pow_one,pow_one] at hA
  have hs' : h+1 < a p := by nlinarith [Nat.sub_add_cancel (show 1 ≤ h by omega)]
  have he : (h+1)*(h-1)<a p := by
    rw [Nat.mul_sub,Nat.add_mul,Nat.one_mul,Nat.mul_one,←sq]
    omega
  have h₅ := cube_excess_zero (by omega) hA hg hm hw hs' (by omega) he h₄ h₂ h₃
  omega

theorem three_cube_drop (hp : p.Prime) (hl : 7 ≤ p)
    (ht : Q p (p^2) = a p+h) (hs : h^2 ≤ a p)
    (hu : a (p^3) = a (p^3-1)+1)
    (hn : ¬Earlier (p^3)) :
    5*a p ≤ 4*Q p 3 ∧ Q p (p^2-1) = a p ∧
    ∃ r x, r.Prime ∧ r ≠ p ∧ 3 ∣ x ∧ 1 < x ∧ r*x ∣ p^2-1 ∧
      p*(r*x) ≤ p^3-p ∧ Q p (r*x) ≤ a p ∧ a p < Q p x ∧ Q r (p*x) < Q r x := by
  exact three_cube_chain hp hl (cube_near hp hl ht hs hu hn) hn

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.three_cube_drop
