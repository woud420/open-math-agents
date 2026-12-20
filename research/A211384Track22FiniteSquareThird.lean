import A211384Track22FiniteSquareTripling

/-!
# Every interior step in a scaled short interval loses quotient

For d≥3 and t in the interval after division by d,
Q_d(t) dominates Q₃(t). The tripling estimate bounds a(dt)
by Q_d(t) raised to a logarithmic power. This excludes a steady or
rising quotient whenever the width is small enough.
-/
namespace A211384Rounding

variable {x y n k i m p j b e w t d : Nat}

theorem Prior.third_size (h : Prior n) (ht : 10≤t) (hd : 3≤d)
    (hn : d*t<n) : a (d*t)<Q d t^(4*Nat.log 2 t+2) := by
  have h₁ := Nat.mul_le_mul_right t hd
  have h₂ := h.tripling_size ht (by omega)
  have h₃ := quotient_spacing (by omega : 0<t) (by decide : 0<3) hd
  have h₄ := quotient_spacing (by omega : 0<t) (by decide : 0<1) (by decide : 1≤3)
  have h₅ := q_pos (by decide : 0<1) (by omega : 0<t)
  have hk : 3≤Q d t := by omega
  have h₆ := Nat.lt_pow_succ_log_self (by decide : 1<2) t
  have h₇ := Nat.lt_of_lt_of_le h₆ (Nat.pow_le_pow_left (by omega : 2≤Q d t) _)
  have h₈ := Nat.pow_le_pow_left (by omega : Q 3 t≤Q d t) (3*Nat.log 2 t)
  have h₉ := Nat.lt_of_le_of_lt h₂
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left t h₈)
      (Nat.mul_lt_mul_of_pos_right h₇ (Nat.pow_pos (by omega : 0<Q d t))))
  rw [←Nat.pow_add] at h₉
  have h₁₀ := Nat.mul_lt_mul_of_pos_left h₉ (by omega : 0<Q d t)
  rw [quot,←Nat.pow_succ',show ((Nat.log 2 t).succ+3*Nat.log 2 t).succ=4*Nat.log 2 t+2 by omega] at h₁₀
  exact h₁₀

theorem Prior.third_strict (h : Prior n) (ht : 10≤t) (hd : 3≤d)
    (hn : d*t<n) (hb : a (d*t)≤a (d*(t-1))+w)
    (ha : w^(4*Nat.log 2 t+2)≤a (d*t)) :
    w<Q d t ∧ Q d t<Q d (t-1) ∧ a t≤Q d t*modulus t := by
  have hl : w<Q d t := by
    apply Nat.lt_of_not_ge
    intro hc
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_left hc _) ha)
      (h.third_size ht hd hn)
  have h₁ : Q d t<Q d (t-1) := by
    apply Nat.lt_of_not_ge
    intro hc
    have h₂ := Nat.mul_le_mul_right (a (t-1)) hc
    have h₃ := gap (by omega : t-1≤t)
    have h₄ := Nat.mul_le_mul_left (Q d t) (by omega : a (t-1)+1≤a t)
    rw [Nat.mul_add,Nat.mul_one] at h₄
    rw [quot] at h₂ h₄
    omega
  refine ⟨hl,h₁,?_⟩
  have h₂ := Nat.mul_le_mul_left d (by omega : t-1≤t)
  have h₃ := gap h₂
  have h₄ := Nat.mul_le_mul_right (a (t-1)) (by omega : Q d t+1≤Q d (t-1))
  have h₅ := Nat.mul_le_mul_left (Q d t) (step_le (by omega : 3≤t))
  rw [Nat.add_mul,Nat.one_mul,quot] at h₄
  rw [Nat.mul_add,quot] at h₅
  have h₆ := Nat.mul_lt_mul_of_pos_left (by omega : t-1<t) (by omega : 0<d)
  by_contra! h₇
  have := Nat.le_of_dvd (by omega : 0<a t-Q d t*modulus t)
    (Nat.dvd_sub (modulus_dvd (by omega : 3≤t)) (Nat.dvd_mul_left (modulus t) (Q d t)))
  have := step_le (by omega : 3≤t)
  omega

theorem prior_square_third (hp : 10≤p) (h : Prior (p*p))
    (hb : a (p*p)≤a (p*(p-1))+w) (hw : 3≤w)
    (ha : w^(8*(Nat.log 2 p+1)+3)≤a (p*p))
    (ht : 10≤t) (hd : 3≤d) (hl : p*(p-1)≤d*(t-1)) (hn : d*t<p*p) :
    w<Q d t ∧ Q d t<Q d (t-1) ∧ a t≤Q d t*modulus t := by
  have h₀ := Nat.le_mul_of_pos_left t (by omega : 0<d)
  have h₁ := Nat.lt_pow_succ_log_self (by decide : 1<2) p
  have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (by omega : 0<p)
  have h₃ := Nat.mul_lt_mul_of_pos_left h₁ (Nat.two_pow_pos (Nat.log 2 p).succ)
  have h₄ := Nat.lt_trans h₂ h₃
  rw [←Nat.pow_add] at h₄
  have h₅ := Nat.log_lt_of_lt_pow (by omega : t≠0) (Nat.lt_trans (by omega : t<p*p) h₄)
  have h₆ := Nat.pow_le_pow_right (by omega : 0<w)
    (by omega : (4*Nat.log 2 t+2)+1≤8*(Nat.log 2 p+1)+3)
  have h₇ := term_mono hl
  have h₈ := term_mono hn.le
  apply h.third_strict ht hd hn (by omega)
  have h₉ := Nat.le_pow (by omega : 0<4*Nat.log 2 t+2) (a:=w)
  have h₁₀ := Nat.mul_le_mul_right (w^(4*Nat.log 2 t+2)) (by omega : 2≤w)
  rw [Nat.pow_succ'] at h₆
  have h₁₁ := term_mono (Nat.mul_le_mul_left d (by omega : t-1≤t))
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.third_size
#print axioms A211384Rounding.Prior.third_strict
#print axioms A211384Rounding.prior_square_third
