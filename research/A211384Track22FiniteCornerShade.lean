import A211384Track22FiniteCornerRest
import A211384Track22FiniteSpanGridSurgeDescent

/-!
# Pay the two source bounds from the term immediately before the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.corner_shade (h : Prior n) (hp : IsPrime p)
    (hx : 1<x) (hs : SmallFour (p*x)) (hn : x≤n) (hw : 0<w) (hr : r∈x.primeFactors) (_ht : 0<t) :
    spanShade p x (tieThreshold p (t+w)) r^t≤a (x-1) := by
  rw [spanShade]
  split
  · rename_i hd
    have hi := span_slice_not_all hp hs hr hd
    apply Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega : 0<x/spanSlice (tieThreshold p (t+w)) r)))
    apply h.tie_repeat_fee hp.large hi _ (by omega : x-1<n)
    have hb : 1<tieThreshold p (t+w) := Nat.one_lt_pow (by omega) (by have := hp.large;omega)
    have hv := Nat.mul_le_mul_right (x/spanSlice (tieThreshold p (t+w)) r)
      (span_slice_bounds (Nat.mem_primeFactors.mp hr).1.one_lt hb).1
    rw [Nat.mul_div_cancel' hd] at hv
    have hu := Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega : 0<2*p+1) (by omega : t+1≤t+w))) hv
    rw [Nat.pow_succ',Nat.mul_assoc] at hu
    have hp' := hp.large
    have hc := Nat.mul_le_mul_right ((2*p+1)^t*(x/spanSlice (tieThreshold p (t+w)) r))
      (by omega : 2≤2*p+1)
    omega
  rw [Nat.one_pow]
  exact positive (by omega)

theorem Prior.corner_shadow (h : Prior n) (hp : IsPrime p)
    (hx : 1<x) (hs : SmallFour (p*x)) (hn : x≤n) (hw : 0<w) (ht : 0<t) :
    spanShadow p x (tieThreshold p (t+w))^t≤a (x-1)^tieTotal x := by
  rw [spanShadow,tieTotal,←Finset.prod_pow_eq_pow_sum,←Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro r hr
  rw [←Nat.pow_mul,Nat.mul_comm _ t,Nat.pow_mul]
  exact Nat.pow_le_pow_left (h.corner_shade hp hx hs hn hw hr ht) _

theorem Prior.corner_budget (h : Prior n) (hp : IsPrime p)
    (hx : 1<x) (hs : SmallFour (p*x)) (hn : x≤n) (k : Nat) (ht : 0<t) :
    spanBudget p x k (t+1)^t≤a (x-1) := by
  have hp' := hp.large
  have hh := h.corner_shadow hp hx hs hn (by positivity : 0<2*(k+1)) (by positivity : 0<2*(k+1)*t)
  rw [←Nat.mul_succ,Nat.pow_mul] at hh
  have h₁ := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pow_pos
    (span_shadow_pos (by omega : 0<p) (by omega : 0<x)
      (tieThreshold p (2*(k+1)*(t+1)))) (n:=2*(k+1)))
    (tie_root_charge (Nat.pow_pos (span_shadow_pos (by omega : 0<p)
      (by omega : 0<x) _)) (tieTotal x)).2) t
  have h₂ := Nat.le_trans h₁ hh
  rw [←Nat.pow_mul,Nat.mul_comm (tieTotal x),Nat.pow_mul] at h₂
  exact Nat.le_of_not_lt (fun he=>Nat.not_lt_of_ge h₂ (Nat.pow_lt_pow_left he (tie_total_pos hx).ne'))

end A211384Rounding
#print axioms A211384Rounding.Prior.corner_shade
#print axioms A211384Rounding.Prior.corner_shadow
#print axioms A211384Rounding.Prior.corner_budget
