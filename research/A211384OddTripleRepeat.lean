import A211384OddTripleMain

/-!
# Repeated odd scales and the growth loss after their exclusion
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {e z t : ℕ}

def Repeated (p q r : ℕ) : Prop :=
  ∃ t z, (t=3 ∨ t=5 ∨ t=7) ∧ ¬2∣z ∧ r≤z ∧ (r∣z ∨ (p=3 ∧ q=7 ∧ 7*r≤5*z ∧ 17*z≤24*r)) ∧
    t*(t*z)<2*(p*q*r) ∧ mult t (t*z) < mult t z

def ShortLoss (p q r : ℕ) : Prop :=
  ∃ x y e, r≤x ∧ x≤q*r ∧ (2*q+3)*x≤(q+1)*y ∧ y≤2*(p*q*r) ∧ 2≤e ∧ e≤4 ∧
    shared p q r^e*a y ≤ (4*part p q r)^e*a x

theorem Row.repeated_scale (h : Row p q r) (he : ¬Repeated p q r)
    (ht : t=3 ∨ t=5 ∨ t=7) (ho : ¬2∣z)
    (hz : r≤z) (hz' : r∣z ∨ (p=3 ∧ q=7 ∧ 7*r≤5*z ∧ 17*z≤24*r))
    (hl : t*(t*z)<2*(p*q*r)) :
    Real.log (a (t*z) : ℝ)+Real.log (a (t*z) : ℝ) ≤
      Real.log (a (t*(t*z)) : ℝ)+Real.log (a z : ℝ) := by
  have hh : mult t z ≤ mult t (t*z) :=
    le_of_not_gt fun hd => he ⟨t,z,ht,ho,hz,hz',hl,hd⟩
  have hu := h.hr.pos.trans_le hz
  have ht' : 0<t := by omega
  have hv := Nat.mul_pos ht' hu
  apply logmul_le (pos _ hv) (pos _ hv) (pos _ (Nat.mul_pos ht' hv)) (pos _ hu)
  have ha := Nat.mul_le_mul_right (a (t*z)) (Nat.mul_le_mul_right (a z) hh)
  rwa [←mult_eq t z,mul_right_comm (mult t (t*z)),←mult_eq t] at ha

theorem Row.T (h : Row p q r) (he : ¬Repeated p q r)
    (t d : ℕ) (ht : t=3 ∨ t=5 ∨ t=7) (hd : ¬2∣d) (hl : t*t*d<2*(p*q)) :
    w r (t*d)+w r (t*d) ≤ w r (t*t*d)+w r d := by
  have hh := h.repeated_scale he ht (no_two hd h.or')
    (Nat.le_mul_of_pos_left r (by omega : 0<d)) (.inl (dvd_mul_left ..))
    (by rw [←mul_assoc t,←mul_assoc (t*t),←mul_assoc 2]
        exact Nat.mul_lt_mul_of_pos_right hl h.hr.pos)
  unfold w
  rwa [mul_assoc t d,mul_assoc (t*t),mul_assoc t]

theorem Row.pay (h : Row p q r) (hx : r≤x) (hx' : x≤q*r)
    (hy : (2*q+3)*x≤(q+1)*y) (hy' : y≤2*(p*q*r)) (hy₀ : 0<y)
    (he : 2≤e) (he' : e≤4)
    (hh : Real.log (a y : ℝ) ≤ (e:ℝ)*price p q r + Real.log (a x : ℝ)) :
    ShortLoss p q r := by
  refine ⟨x,y,e,hx,hx',hy,hy',he,he',?_⟩
  have hp := pos _ (h.hr.pos.trans_le hx)
  have hp' := pos _ hy₀
  have hc := Nat.pow_pos h.cpos (n:=e)
  have hg := Nat.pow_pos h.gpos (n:=e)
  have h₀ := (Real.log_le_log_iff
    (by exact_mod_cast Nat.mul_pos hg hp' : (0:ℝ) < ((shared p q r^e*a y : ℕ) : ℝ))
    (by exact_mod_cast Nat.mul_pos hc hp : (0:ℝ) < (((4*part p q r)^e*a x : ℕ) : ℝ)))
  suffices h₁ : Real.log ((shared p q r^e*a y : ℕ) : ℝ) ≤
      Real.log (((4*part p q r)^e*a x : ℕ) : ℝ) by
    exact_mod_cast h₀.mp h₁
  rw [logmul hg hp',logmul hc hp,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
  unfold price at hh
  linarith

theorem plain (hp : p.Prime) (hq : q.Prime) (_hr : r.Prime)
    (hk : p≤k) (hk' : k≤q) :
    r≤k*r ∧ k*r≤q*r ∧ (2*q+1)*(k*r)≤q*((2*k+1)*r) ∧
    (2*k+1)*r≤2*(p*q*r) := by
  have hp' := hp.two_le
  have hq' := hq.two_le
  have hk₀ : 0<k := by omega
  refine ⟨Nat.le_mul_of_pos_left _ hk₀,Nat.mul_le_mul_right _ hk',?_,?_⟩
  · rw [←mul_assoc,←mul_assoc q]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  rw [←mul_assoc 2]
  exact Nat.mul_le_mul_right _ (by nlinarith)

theorem Row.collect (h : Row p q r) (k e : ℕ)
    (hk : p≤k) (hk' : k≤q) (he : 2≤e) (he' : e≤4)
    (hh : w r (2*k+1) ≤ (e:ℝ)*price p q r + w r k) :
    ShortLoss p q r := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := plain h.hp h.hq h.hr hk hk'
  have h₅ : (2*q+3)*(k*r)≤(q+1)*((2*k+1)*r) := by
    rw [←mul_assoc,←mul_assoc (q+1)]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  exact h.pay h₁ h₂ h₅ h₄ (Nat.mul_pos (by omega) h.hr.pos) he he' hh

end A211384OddTriple
#print axioms A211384OddTriple.Row.T
#print axioms A211384OddTriple.Row.collect
