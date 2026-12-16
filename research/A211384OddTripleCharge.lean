import A211384OddTripleWeight

/-!
# Multiplicative loss in the triple cost identity
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}
theorem Row.gpos (h : Row p q r B) : 0 < shared p q r :=
  Nat.gcd_pos_of_pos_left _ (h.hp.pos.trans_le (mult_lower h.hr.pos p))

theorem Row.cpos (h : Row p q r B) : 0 < 4*part p q r :=
  Nat.mul_pos (show 0<4 by decide)
    (missing_pos ((a (p*r)).lcm (a (q*r))) (pos _ (Nat.mul_pos h.hp.pos h.hq.pos)))

theorem Row.wp (h : Row p q r B) (hx : 0<x) : 0<a (x*r) := pos _ (Nat.mul_pos hx h.hr.pos)

theorem Row.bound (h : Row p q r B) :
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

theorem Row.W (h : Row p q r B) (x y : ℕ) (hx : 0<x) (hxy : x≤y) :
    w r x ≤ w r y := by
  unfold w
  apply Real.log_le_log
  · exact_mod_cast h.wp hx
  exact_mod_cast increasing.monotone (Nat.mul_le_mul_right r hxy)


def allowance (q : ℕ) := max 7 (2*(Nat.log 3 (2*q)+if q<560 then 25 else 0))

def Cost (p q r B : ℕ) : Prop :=
  ∃ x y e L, r≤x ∧ x≤5*q*r ∧ (10*q+1)*x≤(5*q)*y ∧ y≤2*(p*q*r) ∧
    2≤e ∧ e≤4 ∧ L ≤ allowance q ∧
    shared p q r^e*a y ≤ (4*part p q r)^e*B^L*a x

theorem Row.pay (h : Row p q r B) (e L : ℕ)
    (hx : r≤x) (hx' : x≤5*q*r) (hy : (10*q+1)*x≤(5*q)*y)
    (hy' : y≤2*(p*q*r)) (hy₀ : 0<y) (he : 2≤e) (he' : e≤4)
    (hL : L ≤ allowance q)
    (hh : Real.log (a y : ℝ) ≤ (e:ℝ)*price p q r + (L:ℝ)*tax B + Real.log (a x : ℝ)) :
    Cost p q r B := by
  refine ⟨x,y,e,L,hx,hx',hy,hy',he,he',hL,?_⟩
  have hp := pos _ (h.hr.pos.trans_le hx)
  have hp' := pos _ hy₀
  have hc := Nat.pow_pos h.cpos (n:=e)
  have hg := Nat.pow_pos h.gpos (n:=e)
  have hb := Nat.pow_pos h.hb (n:=L)
  have h₀ := (Real.log_le_log_iff
    (by exact_mod_cast Nat.mul_pos hg hp' : (0:ℝ) < ((shared p q r^e*a y : ℕ) : ℝ))
    (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hc hb) hp :
      (0:ℝ) < (((4*part p q r)^e*B^L*a x : ℕ) : ℝ)))
  suffices h₁ : Real.log ((shared p q r^e*a y : ℕ) : ℝ) ≤
      Real.log (((4*part p q r)^e*B^L*a x : ℕ) : ℝ) by
    exact_mod_cast h₀.mp h₁
  rw [logmul hg hp',logmul (Nat.mul_pos hc hb) hp,logmul hc hb,
      Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,Real.log_pow]
  unfold price tax at hh
  linarith

theorem Row.collect (h : Row p q r B) (k e L : ℕ)
    (hk : p≤k) (hk' : k≤5*q) (hk'' : 2*k+1≤2*(p*q)) (he : 2≤e) (he' : e≤4)
    (hL : L ≤ allowance q)
    (hh : w r (2*k+1) ≤ (e:ℝ)*price p q r + (L:ℝ)*tax B + w r k) :
    Cost p q r B := by
  have h₁ := Nat.le_mul_of_pos_left r (h.hp.pos.trans_le hk)
  have h₂ := Nat.mul_le_mul_right r hk'
  have h₄ : (2*k+1)*r≤2*(p*q*r) := by
    rw [←mul_assoc 2]
    exact Nat.mul_le_mul_right _ hk''
  have h₅ : (10*q+1)*(k*r)≤(5*q)*((2*k+1)*r) := by
    rw [←mul_assoc,←mul_assoc (5*q)]
    exact Nat.mul_le_mul_right _ (by nlinarith only [hk',h.hq.pos])
  exact h.pay e L h₁ h₂ h₅ h₄ (Nat.mul_pos (by omega) h.hr.pos) he he' hL hh

theorem Row.T (h : Row p q r B) (he : ¬Repeated p q r B)
    (t d : ℕ) (ht : t=3 ∨ t=5 ∨ t=7) (hd : ¬2∣d) (hl : t*t*d<2*(p*q)) :
    w r (t*d)+w r (t*d) ≤ w r (t*t*d)+w r d+tax B := by
  have hz : 0<d := by omega
  have hm : mult t (d*r) ≤ B*mult t (t*(d*r)) := by
    by_contra! hh
    exact he ⟨t,d*r,ht,no_two hd h.or',Nat.le_mul_of_pos_left _ hz,
      .inl (dvd_mul_left ..),by
        rw [←mul_assoc t,←mul_assoc (t*t),←mul_assoc 2]
        exact Nat.mul_lt_mul_of_pos_right hl h.hr.pos,hh⟩
  unfold w
  rw [mul_assoc t d,mul_assoc (t*t),mul_assoc t]
  exact bound_log (by omega) (by omega) (Nat.mul_pos hz h.hr.pos) h.hb hm

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Row.T
#print axioms A211384OddTriple.Weighted.Row.collect
