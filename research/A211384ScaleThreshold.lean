import A211384ScaleRecord

/-!
# Descent with a fixed threshold

For any exceptional pair x,y put P=J(x)J(y)>1. Lowering a coordinate
by one lowers its multiplier by at least one, and reduces its term by
at most P. Lowering both coordinates gives a strict inequality at threshold P.
Among pairs below (x,y) with this strict inequality take one minimizing
the sum of its indices. At this smaller pair, both jumps exceed P.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 700000

variable {x y u v i j P : ℕ}

structure Below (x y P : ℕ) : Prop where
  left : 0<x
  right : 0<y
  small : P*a (x*y)<a x*a y

structure Threshold (x y P : ℕ) : Prop extends Below x y P where
  least : ∀ {u v : ℕ}, u≤x → v≤y → u+v<x+y → ¬Below u v P

theorem Below.symm (h : Below x y P) : Below y x P :=
  ⟨h.right,h.left,by rw [mul_comm y,mul_comm (a y)];exact h.small⟩

theorem Threshold.symm (h : Threshold x y P) : Threshold y x P := by
  refine ⟨h.toBelow.symm,fun {u v} hu hv h' hh => ?_⟩
  exact h.least hv hu (by omega) hh.symm

theorem Below.reduce (h : Below x y P) : ∃ u v, u≤x ∧ v≤y ∧ Threshold u v P := by
  classical
  have h₀ : ∃ n, ∃ u v, n=u+v ∧ u≤x ∧ v≤y ∧ Below u v P :=
    ⟨x+y,x,y,rfl,le_rfl,le_rfl,h⟩
  obtain ⟨u,v,h₁,hu,hv,h₂⟩ := Nat.find_spec h₀
  refine ⟨u,v,hu,hv,h₂,fun {s t} hs ht hst hh => ?_⟩
  exact Nat.find_min h₀ (hst.trans_eq h₁.symm) ⟨s,t,rfl,hs.trans hu,ht.trans hv,hh⟩

theorem Below.mult_bound (h : Below x y P) : P*mult x y<a x := by
  have h₀ := h.small
  rw [mult_eq,←mul_assoc] at h₀
  exact Nat.lt_of_mul_lt_mul_right h₀

theorem Below.lower (h : Below x y P) (hx : 2≤x) (hg : incrementAt x≤P) :
    Below (x-1) y P := by
  have h₀ := h.mult_bound
  have h₁ : mult (x-1) y<mult x y := mult_increasing h.right (by omega)
  have h₂ := Nat.mul_le_mul_left P h₁
  rw [Nat.mul_succ] at h₂
  unfold incrementAt at hg
  refine ⟨by omega,h.right,?_⟩
  rw [mult_eq,←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (pos _ h.right)

theorem LightPair.lower (h : LightPair x y) (hy : 1< incrementAt y) :
    Below (x-1) (y-1) (incrementAt x*incrementAt y) := by
  have hx := h.left
  have hy' := h.right
  have hx' : 0<x := by omega
  have h₆ := incrementAt_pos hx'
  have h₇ := Nat.le_mul_of_pos_left (incrementAt y) h₆
  have h₈ : incrementAt x< incrementAt x*incrementAt y := by
    simpa using Nat.mul_lt_mul_of_pos_left hy h₆
  have h₉ := h.small
  rw [mult_eq,←mul_assoc] at h₉
  have h₁₀ := Nat.le_of_mul_le_mul_right h₉ (pos _ (by omega))
  have h₁₁ : mult (x-1) y<mult x y := mult_increasing (by omega) (by omega)
  have h₁₂ := (Nat.mul_le_mul_left _ h₁₁).trans h₁₀
  rw [Nat.mul_succ] at h₁₂
  have hh : Below (x-1) y (incrementAt x*incrementAt y) := by
    refine ⟨by omega,by omega,?_⟩
    rw [mult_eq,←mul_assoc]
    unfold incrementAt at *
    exact Nat.mul_lt_mul_of_pos_right (by omega) (pos _ (by omega))
  exact (hh.symm.lower hy' h₇).symm

theorem LightPair.threshold (h : LightPair x y) :
    ∃ u v, u<x ∧ v<y ∧ Threshold u v (incrementAt x*incrementAt y) := by
  have h₀ := h.jump
  by_cases hy : 1< incrementAt y
  · obtain ⟨u,v,hu,hv,hh⟩ := (h.lower hy).reduce
    have hx := h.left
    have hy := h.right
    exact ⟨u,v,by omega,by omega,hh⟩
  have h₁ := incrementAt_pos (show 0<y by have := h.right;omega)
  rw [show incrementAt y=1 by omega,mul_one] at h₀
  obtain ⟨v,u,hv,hu,hh⟩ := (h.symm.lower h₀).reduce
  have hx := h.left
  have hy := h.right
  rw [mul_comm] at hh
  exact ⟨u,v,by omega,by omega,hh.symm⟩

theorem Below.two (h : Below x y P) (hp : 1≤P) : 2≤x := by
  have h₀ := h.left
  have h₁ := h.mult_bound
  have h₂ := (mult_lower h.right x).trans (Nat.le_mul_of_pos_left _ hp)
  by_contra! hh
  have h₃ : a x=1 := by rw [show x=1 by omega];decide
  omega

theorem Threshold.before (h : Threshold x y P) (hi : 0 < i) (hl : i<x) :
    a i≤P*mult i y := by
  by_contra! hh
  apply h.least hl.le le_rfl (by omega)
  refine ⟨hi,h.right,?_⟩
  rw [mult_eq,←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right hh (pos _ h.right)

theorem Threshold.deficit (h : Threshold x y P) (hp : 1≤P) :
    let A := a x-P*mult x y
    0<A ∧ A+P≤ incrementAt x := by
  intro A
  have hx := h.toBelow.two hp
  have h₀ := h.before (show 0<x-1 by omega) (by omega)
  have h₁ : mult (x-1) y<mult x y := mult_increasing h.right (by omega)
  have h₂ := Nat.mul_le_mul_left P h₁
  rw [Nat.mul_succ] at h₂
  have h₃ := h.mult_bound
  unfold A incrementAt
  omega

theorem Threshold.factor (h : Threshold x y P) (hp : 1≤P) :
    let C := (a x).gcd (a y)
    P<C ∧ a x+P*C≤ incrementAt x*C ∧ a y+P*C≤ incrementAt y*C := by
  intro C
  have hx := h.left
  have hy := h.right
  have h₀ : (a x).lcm (a y)∣a (x*y) := Nat.lcm_dvd
    (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..))
  have h₁ := Nat.dvd_sub (show (a x).lcm (a y)∣a x*a y by
    rw [←Nat.gcd_mul_lcm];exact dvd_mul_left ..) (dvd_mul_of_dvd_right h₀ P)
  have h₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt h.small) h₁
  have h₃ := Nat.mul_le_mul_left C h₂
  unfold C at h₃
  rw [Nat.gcd_mul_lcm] at h₃
  have h₄ := Nat.mul_le_mul_left P (Nat.le_of_dvd (pos _ (Nat.mul_pos hx hy)) h₀)
  have h₅ := h₄.trans_lt h.small
  rw [←Nat.gcd_mul_lcm (a x) (a y)] at h₅
  refine ⟨Nat.lt_of_mul_lt_mul_right h₅,?_,?_⟩
  · rw [mult_eq x y,←mul_assoc,←Nat.sub_mul,←mul_assoc] at h₃
    have h₆ := Nat.le_of_mul_le_mul_right h₃ (pos _ hy)
    have h₇ := Nat.mul_le_mul_right C (h.deficit hp).2
    rw [add_mul,mul_comm _ C] at h₇
    unfold C at *
    omega
  rw [mul_comm x y,mult_eq y x,←mul_assoc,mul_comm (a x) (a y),
    ←Nat.sub_mul,←mul_assoc] at h₃
  have h₆ := Nat.le_of_mul_le_mul_right h₃ (pos _ hx)
  have h₇ := Nat.mul_le_mul_right C (h.symm.deficit hp).2
  rw [add_mul,mul_comm _ C] at h₇
  unfold C at *
  omega

theorem Threshold.large (h : Threshold x y P) (hp : 1≤P) :
    P< incrementAt x ∧ P< incrementAt y := by
  obtain ⟨h₀,h₁⟩ := h.deficit hp
  obtain ⟨h₂,h₃⟩ := h.symm.deficit hp
  omega

theorem LightPair.smaller (h : LightPair x y) :
    let P := incrementAt x*incrementAt y
    ∃ u v, u<x ∧ v<y ∧ Threshold u v P ∧
      P< incrementAt u ∧ P< incrementAt v ∧
      P<(a u).gcd (a v) ∧
      a u+P*(a u).gcd (a v)≤ incrementAt u*(a u).gcd (a v) ∧
      a v+P*(a u).gcd (a v)≤ incrementAt v*(a u).gcd (a v) := by
  intro P
  obtain ⟨u,v,hu,hv,h₀⟩ := h.threshold
  have h₁ := h.jump.le
  exact ⟨u,v,hu,hv,h₀,(h₀.large h₁).1,(h₀.large h₁).2,h₀.factor h₁⟩

end A211384Global
#print axioms A211384Global.LightPair.smaller
#print axioms A211384Global.Threshold.factor
