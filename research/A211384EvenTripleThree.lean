import A211384EvenTripleBand
import A211384EdgeSemiReset

/-!
# The first occurrence of a doubling quotient below four

A quotient of three already forces a large jump if the previous
quotient is at least four. Below three, an existing drop to two
serves instead. Apply the quadratic tests to the index of the
earlier jump.
-/
namespace A211384EvenTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Prong A211384Short
set_option maxHeartbeats 2200000
set_option maxRecDepth 48000

variable {p q m k h i b T R j z : ℕ}


open A211384Edge A211384GreedyTable.Fifth
variable {t n N : ℕ}

theorem low_three (ht : 155≤t) (hv : mult 2 t ≤ 3) : 2500000 < t := by
  by_contra! h
  have hx := initial_forty ht h
  have hy := Nat.mul_le_mul_right (a t) hv
  rw [←mult_eq] at hy
  omega

theorem three_jump (ht : 155≤t) (hv : mult 2 t ≤ 3) (hw : 4 ≤ mult 2 (t-1)) :
    4*a (t-1) < 3*a t ∧ a t ≤ 3*M t ∧ a (2*t) ≤ 9*M t := by
  have h₀ := Nat.mul_le_mul_right (a (t-1)) hw
  have h₁ := Nat.mul_le_mul_right (a t) hv
  rw [←mult_eq] at h₀ h₁
  have h₂ := increasing (show 2*(t-1)<2*t by omega)
  have h₃ := greedy t (by omega)
  obtain ⟨r,hr⟩ := modulus_dvd (by omega : 3≤t)
  have h₄ : r < 4 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=M t)
    rw [←hr,mul_comm]
    omega
  have h₅ := Nat.mul_le_mul_left (M t) (show r ≤ 3 by omega)
  rw [←hr,mul_comm] at h₅
  omega

theorem three_quadratic (hp : p.Prime) (hm : 600 ≤ m)
    (hv : mult 2 (p*m) ≤ 3) (hw : 4 ≤ mult 2 (p*m-1))
    (he : ¬Earlier (2*(p*m))) :
    (2*p)^2 < 3*mult p m ∧ (2*p)^2*a m < 9*M (p*m) := by
  have hp' := hp.two_le
  have hg := Nat.mul_le_mul_right m hp'
  have hx := three_jump (by omega) hv hw
  have hy := even_square hm hp' (fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp))
    (by rw [mul_assoc]) he
  have hz := Nat.mul_lt_mul_of_pos_right hy (pos m (by omega))
  rw [←mult_eq,mul_assoc 2] at hz
  refine ⟨?_,hz.trans_le hx.2.2⟩
  have h₁ := Nat.mul_le_mul_right (a (p*m)) hv
  rw [←mult_eq, mult_eq p m,←mul_assoc 3] at h₁
  exact Nat.lt_of_mul_lt_mul_right (hz.trans_le h₁)

theorem three_no_power (ht : 155≤t) (hv : mult 2 t ≤ 3)
    (hw : 4 ≤ mult 2 (t-1)) (he : ¬Earlier (2*t))
    (hp : p.Prime) (k : ℕ) : t≠p^(k+2) := by
  intro h
  have ht' := low_three ht hv
  let m := p^(k+1)
  have heq : t=p*m := by rw [h,pow_succ']
  have hm : 600≤ m := by
    have hx : p≤ m := Nat.le_self_pow (by omega) _
    by_contra! hh
    have := Nat.mul_le_mul (hx.trans hh.le) hh.le
    omega
  rw [heq] at hv hw he
  have hx := (three_quadratic hp hm hv hw he).2
  have hy : M (p*m)≤a m := by
    rw [←heq,h]
    exact power_modulus hp (k+1)
  have hz := Nat.lt_of_mul_lt_mul_right (hx.trans_le (Nat.mul_le_mul_left 9 hy))
  have := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hp.two_le) 2
  omega

private theorem small_prime (hp : p.Prime) (hl : 3≤p) (hu : p≤37) : 9*a p≤(2*p)^2 := by
  rw [←table_eq p (by omega) (by omega)]
  exact (by decide +kernel : ∀ i : Fin 38, 3≤ i.val → i.val.Prime →
    9*table5 i.val≤(2*i.val)^2) ⟨p,by omega⟩ hl hp

theorem three_semi (hp : p.Prime) (hq : q.Prime) (hl : 3≤p)
    (ht : 155 ≤ p*q) (hv : mult 2 (p*q) ≤ 3) (hw : 4 ≤ mult 2 (p*q-1))
    (he : ¬Earlier (2*(p*q))) : 37 < p := by
  by_contra! hu
  have ht' := low_three ht hv
  have hh := Nat.mul_le_mul_right q hu
  have hx := (three_quadratic hp (by omega) hv hw he).2
  have hy := (semi_upper hp hq).trans (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))
  have hz := Nat.le_of_dvd (Nat.mul_pos (pos _ hp.pos) (pos _ hq.pos)) hy
  have hs := Nat.mul_le_mul_right (a q) (small_prime hp hl hu)
  rw [mul_assoc] at hs
  exact hx.not_ge ((Nat.mul_le_mul_left 9 hz).trans hs)

end A211384EvenTriple
#print axioms A211384EvenTriple.three_jump
#print axioms A211384EvenTriple.three_quadratic
#print axioms A211384EvenTriple.three_no_power
#print axioms A211384EvenTriple.three_semi
