import A211384OddTripleOverlap

/-!
# Additive form of the odd quotient inequalities
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

noncomputable def w (r x : ℕ) := Real.log (a (x*r) : ℝ)
noncomputable def price (p q r : ℕ) :=
  Real.log ((4*part p q r : ℕ) : ℝ) - Real.log (shared p q r : ℝ)

theorem logmul {b c : ℕ} (hb : 0<b) (hc : 0<c) :
    Real.log ((b*c:ℕ) : ℝ) = Real.log (b:ℝ) + Real.log (c:ℝ) := by
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]

theorem logmul_le {b c d e : ℕ} (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e)
    (h : b*c≤d*e) :
    Real.log (b:ℝ) + Real.log (c:ℝ) ≤ Real.log (d:ℝ) + Real.log (e:ℝ) := by
  rw [←logmul hb hc,←logmul hd he]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

theorem Row.gpos (h : Row p q r) : 0 < shared p q r :=
  Nat.gcd_pos_of_pos_left _ (h.hp.pos.trans_le (mult_lower h.hr.pos p))

theorem Row.cpos (h : Row p q r) : 0 < 4*part p q r :=
  Nat.mul_pos (show 0<4 by decide)
    (missing_pos ((a (p*r)).lcm (a (q*r))) (pos _ (Nat.mul_pos h.hp.pos h.hq.pos)))

theorem Row.wp (h : Row p q r) (hx : 0<x) : 0<a (x*r) := pos _ (Nat.mul_pos hx h.hr.pos)

theorem Row.bound (h : Row p q r) :
    w r (2*(p*q)) + w r 1 ≤ price p q r + w r p + w r q := by
  have h₀ := drop_bound h.hp h.hq h.hr h.hv h.hw
  rw [←mul_assoc 2] at h₀
  have ht := pos r h.hr.pos
  have hn := h.wp (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos h.hp.pos h.hq.pos))
  have hp' := h.wp h.hp.pos
  have hq' := h.wp h.hq.pos
  have hh := logmul_le h.gpos (Nat.mul_pos hn ht) h.cpos (Nat.mul_pos hp' hq') h₀
  rw [logmul hn ht,logmul hp' hq'] at hh
  unfold w price
  rw [one_mul]
  linarith

theorem Row.W (h : Row p q r) (x y : ℕ) (hx : 0<x) (hxy : x≤y) :
    w r x ≤ w r y := by
  unfold w
  apply Real.log_le_log
  · exact_mod_cast h.wp hx
  exact_mod_cast increasing.monotone (Nat.mul_le_mul_right r hxy)

theorem Row.S (h : Row p q r) (x y d : ℕ) (ho : ¬2∣x*y*d)
    (hc : x.Coprime y) (hl : x*y*d<2*(p*q)) :
    w r (x*d)+w r (y*d) ≤ w r (x*y*d)+w r d := by
  have ht : 0<x*y*d := Nat.pos_of_ne_zero (by intro hh;rw [hh] at ho;exact ho (dvd_zero _))
  have hd := Nat.pos_of_mul_pos_left ht
  have hx := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right ht)
  have hy := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right ht)
  have hh := odd_super h.he (dvd_mul_left r d)
    (h.hr.one_lt.trans_le (Nat.le_mul_of_pos_left _ hd)) hx hy
    (by rw [←mul_assoc];exact no_two ho h.or')
    (by rw [←mul_assoc 2,←mul_assoc (x*y)]; exact Nat.mul_lt_mul_of_pos_right hl h.hr.pos)
    (by intro t ht' hd₁ hd₂;exact ht'.not_dvd_one (hc ▸ Nat.dvd_gcd hd₁ hd₂ : t∣1))
  rw [←mul_assoc x,←mul_assoc y,←mul_assoc (x*y)] at hh
  exact logmul_le (h.wp (Nat.mul_pos hx hd)) (h.wp (Nat.mul_pos hy hd)) (h.wp ht) (h.wp hd) hh

theorem Row.extract (h : Row p q r) (hk : p≤k) (hk' : k≤q)
    (hh : w r (2*k+1) ≤ 2*price p q r + w r k) :
    Loss p q r := by
  refine ⟨k,hk,hk',?_⟩
  have hp := h.wp (h.hp.pos.trans_le hk)
  have hp' := h.wp (show 0<2*k+1 by omega)
  have hc := Nat.pow_pos h.cpos (n:=2)
  have hg := Nat.pow_pos h.gpos (n:=2)
  have h₀ := (Real.log_le_log_iff
    (by exact_mod_cast Nat.mul_pos hg hp' : (0:ℝ) < ((shared p q r^2*a ((2*k+1)*r) : ℕ) : ℝ))
    (by exact_mod_cast Nat.mul_pos hc hp : (0:ℝ) < (((4*part p q r)^2*a (k*r) : ℕ) : ℝ)))
  suffices h₁ : Real.log ((shared p q r^2*a ((2*k+1)*r) : ℕ) : ℝ) ≤
      Real.log (((4*part p q r)^2*a (k*r) : ℕ) : ℝ) by
    exact_mod_cast h₀.mp h₁
  rw [logmul hg hp',logmul hc hp,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  unfold w price at hh
  linarith

end A211384OddTriple
#print axioms A211384OddTriple.Row.S
#print axioms A211384OddTriple.Row.bound
#print axioms A211384OddTriple.Row.extract
