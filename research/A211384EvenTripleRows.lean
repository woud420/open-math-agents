import A211384ShortAnyJump

/-!
# Restrictions from intervening multiples after exact recovery

The recovered value T at row h forces a strictly increasing chain
of multiples between T and 2T at rows h+1 through 2h-1. The divisor
at each intermediate row uses only proper divisors of m.
-/
namespace A211384EvenTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Prong A211384Short
set_option maxHeartbeats 2200000
set_option maxRecDepth 48000

variable {p q m k h i b T R j z : ℕ}


/-- Minimum divisibility requirement on the row quotient, from lower indices. -/
def row (m k : ℕ) := m.primeFactors.lcm (fun q => missing (a (k*(m/q))) (a m))

theorem row_dvd (hm : 0 < m) (hk : 0 < k) : row m k ∣ mult k m := by
  apply Finset.lcm_dvd
  intro q hq
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have hs := Nat.div_pos (Nat.le_of_dvd hm hd) hq.pos
  rw [←lift_iff (pos _ (Nat.mul_pos hk hs)),mul_comm (a m),←mult_eq k m]
  exact term_dvd (Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd hd))

theorem row_pos (hm : 0 < m) (hk : 0 < k) : 0 < row m k :=
  Nat.pos_of_dvd_of_pos (row_dvd hm hk) (hk.trans_le (mult_lower hm k))

/-- Least multiple of the row divisor strictly higher than the preceding level. -/
def next (m k z : ℕ) := (z / row m k + 1)*row m k

theorem next_le (hm : 0 < m) (hk : 0 < k) (hz : z < mult k m) :
    next m k z ≤ mult k m := by
  obtain ⟨t,ht⟩ := row_dvd hm hk
  rw [ht,mul_comm] at hz ⊢
  exact Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul (row_pos hm hk)).mpr hz)

theorem step (hm : 0 < m) (hi : i < k) (hz : z ≤ mult i m) :
    next m k (z+(k-i-1)) ≤ mult k m :=
  next_le hm (by omega) (by have := dilation_gap hm hi.le;omega)

/-- Iterate from a known level T on row h. -/
def floor (m h T : ℕ) : ℕ → ℕ
  | 0 => T
  | t+1 => next m (h+t+1) (floor m h T t)

theorem floor_le (hm : 0 < m) (ht : T ≤ mult h m) (j : ℕ) :
    floor m h T j ≤ mult (h+j) m := by
  induction j with
  | zero => exact ht
  | succ j ih =>
    exact next_le hm (by omega) (ih.trans_lt (by
      have := dilation_gap hm (show h+j ≤ h+j+1 by omega)
      omega))

theorem fit (hm : 0 < m) (hj : j < h) (ht : mult h m = T)
    (hv : mult 2 (h*m)=2) : floor m h T j+(h-j) ≤ 2*T := by
  have hl := floor_le hm ht.ge j
  have hd := dilation_gap hm (show h+j ≤ 2*h by omega)
  have hu : mult (2*h) m = 2*T := by
    apply Nat.eq_of_mul_eq_mul_right (pos m hm)
    rw [←mult_eq,mul_assoc,mult_eq 2 (h*m),hv,mult_eq h m,ht,mul_assoc]
  omega

theorem recovered_fit (hp : p.Prime) (hd : 3 ≤ p*m) (hj : j < p)
    (ha : a (p*m)=R*M (p*m)) (hv : mult 2 (p*m)=2) (i : ℕ) :
    let T := R*AnyJump.lowerTerms p m 2 2 R i
    floor m p T j+(p-j) ≤ 2*T := by
  have hm := Nat.pos_of_mul_pos_left (by omega : 0 < p*m)
  exact fit hm hj (AnyJump.jump_eq hp hd (by decide) ha hv i) hv

theorem row_descent (hp : p.Prime) (hd : 8 ≤ p*m) (hj : j < p)
    (hv : mult 2 (p*m)=2) (hw : 2 < mult 2 (p*m-1)) (i : ℕ)
    (hs : ∀ R, R=1 ∨ R=2 →
      let T := R*AnyJump.lowerTerms p m 2 2 R i
      T ≤ 2*p^2 ∨ 2*T < floor m p T j+(p-j)) : Earlier (2*(p*m)) := by
  by_contra he
  have hd' : 3 ≤ p*m := by omega
  have hr : ∃ R, (R=1 ∨ R=2) ∧ a (p*m)=R*M (p*m) := by
    rcases (drop_two hd hv hw).2.1 with ha|ha
    · exact ⟨1,.inl rfl,by simpa using ha⟩
    exact ⟨2,.inr rfl,ha⟩
  obtain ⟨R,hr,ha⟩ := hr
  rcases hs R hr with h|h
  · exact he (AnyJump.descent hp (by omega) (by decide : 0 < 2) ha hv hv h)
  exact h.not_ge (recovered_fit hp hd' hj ha hv i)

end A211384EvenTriple
#print axioms A211384EvenTriple.row_dvd
#print axioms A211384EvenTriple.floor_le
#print axioms A211384EvenTriple.recovered_fit
#print axioms A211384EvenTriple.row_descent
