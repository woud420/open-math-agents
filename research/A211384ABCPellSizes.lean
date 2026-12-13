import Mathlib.Tactic

/-!
# Uniform coefficient bounds for the half-index Pell equations
-/

namespace A211384ABC

set_option maxHeartbeats 1800000

theorem pell_slack {c P Q : ℤ} {m : ℕ} (hc : 2≤c) (hm : 3≤m)
    (hp : (100*c)^(100*m)<P) (hq : Q=c^(m-1)) :
    100*c<P ∧ 0<Q ∧ (100*c)^20*Q^10*(2*P)^3 ≤ P^4 := by
  have hc' : 0<c := by omega
  have h₀ : 100*c<P :=
    (le_self_pow₀ (by omega : 1≤100*c) (by omega : 100*m ≠ 0)).trans_lt hp
  have h₁ : 0<P := by omega
  have h₂ : 0<Q := by rw [hq]; positivity
  refine ⟨h₀,h₂,?_⟩
  have h₃ : (100*c)^20*Q^10*8 ≤ P := by
    calc
      _ ≤ (100*c)^20*((100*c)^(m-1))^10*(100*c) := by rw [hq]; gcongr <;> omega
      _ = (100*c)^(20+(m-1)*10+1) := by rw [← pow_mul,← pow_add,← pow_succ]
      _ ≤ (100*c)^(100*m) := pow_le_pow_right₀ (by omega) (by omega)
      _ ≤ P := hp.le
  calc
    _ = (100*c)^20*Q^10*8*P^3 := by ring
    _ ≤ P*P^3 := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by ring

theorem pell_sizes {c P Q A B d u v W : ℤ} {m : ℕ}
    (hc : 2≤c) (ha : 0<A) (hab : A<B) (hb : B≤4*c)
    (hd : 0<d) (hd' : d≤2) (hu : 0<u) (hv : 0<v) (huv : u*v=P+2*c)
    (hm : 3≤m) (hp : (100*c)^(100*m)<P) (hq : Q=c^(m-1))
    (hw : W=(A^2+B^2)*c+A*B*P) :
    0<P^2-4*c^2 ∧ P^2-4*c^2 ≤ P^4 ∧
    0<4*c*u*Q ∧ 4*c*u*Q ≤ P^4 ∧
    0<4*c*W*v*Q ∧ 4*c*W*v*Q ≤ P^4 ∧
    0<A*d*Q^2 ∧ A*d*Q^2 ≤ P^4 ∧ 0<W ∧ W ≤ P^2 ∧
    0<A*P+3*c*A-c*B ∧ A*P+3*c*A-c*B ≤ 2*P*A ∧
    B^2*v*Q^2*(A*P+3*c*A-c*B) ≤ P^4 ∧ 8*c ≤ P := by
  obtain ⟨h₀,hq₀,hs⟩ := pell_slack hc hm hp hq
  have hc₀ : 0<c := by omega
  have hb₀ : 0<B := by omega
  have hp₀ : 0<P := by omega
  have hu' : u ≤ 2*P := (le_mul_of_one_le_right hu.le (by omega : 1≤v)).trans (by omega)
  have hv' : v ≤ 2*P := (le_mul_of_one_le_left hv.le (by omega : 1≤u)).trans (by omega)
  have h₁ : (100*c)^2 ≤ P := (pow_le_pow_right₀
    (by omega : 1≤100*c) (by omega : 2≤100*m)).trans hp.le
  have h₂ : W ≤ P^2 := by
    have h₂₀ : A*B ≤ (4*c)^2 := by rw [sq]; gcongr; omega
    have h₂₁ : A^2+B^2 ≤ 2*(4*c)^2 := by nlinarith
    rw [hw]
    nlinarith only [mul_le_mul_of_nonneg_right h₂₀ hp₀.le,
      mul_le_mul_of_nonneg_right h₂₁ hc₀.le, mul_le_mul_of_nonneg_left h₀.le (sq_nonneg c),
      mul_le_mul_of_nonneg_right h₁ hp₀.le, mul_nonneg (sq_nonneg c) hp₀.le]
  have h₂' : 0<W := by rw [hw]; positivity
  have h₃ : 0<A*P+3*c*A-c*B := by
    have := le_mul_of_one_le_right hp₀.le (by omega : 1≤A)
    nlinarith
  have h₄ : A*P+3*c*A-c*B ≤ 2*P*A := by nlinarith
  have h₅ : 4*c ≤ (100*c)^20 :=
    (show 4*c ≤ 100*c by omega).trans (le_self_pow₀ (by omega) (by decide))
  have h₆ : Q ≤ Q^10 := le_self_pow₀ (by omega) (by decide)
  have h₇ : Q^2 ≤ Q^10 := pow_le_pow_right₀ (by omega) (by decide)
  have h₈ : P^2 ≤ (2*P)^2 := by gcongr; omega
  have h₉ : P^2-4*c^2 ≤ P^4 := (sub_le_self _ (by positivity)).trans
    (pow_le_pow_right₀ (by omega) (by decide))
  refine ⟨by nlinarith,h₉,by positivity,?_,by positivity,?_,by positivity,?_,h₂',h₂,h₃,h₄,?_,by omega⟩
  · apply le_trans _ hs
    rw [mul_right_comm (4*c)]
    have := hu'.trans (le_self_pow₀ (by omega : 1≤2*P) (by decide : 3≠0))
    gcongr
  · apply le_trans _ hs
    rw [show 4*c*W*v*Q=4*c*Q*(W*v) by ring,pow_succ (2*P)]
    exact mul_le_mul (mul_le_mul h₅ h₆ hq₀.le (by positivity))
      (mul_le_mul (h₂.trans h₈) hv' hv.le (by positivity)) (by positivity) (by positivity)
  · apply le_trans _ hs
    apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ (100*c)^20*Q^10)
      (one_le_pow₀ (by omega : 1 ≤ 2*P)))
    have h : A*d ≤ (100*c)^20 := by
      apply le_trans _ (le_self_pow₀ (by omega : 1≤100*c) (by decide : 20 ≠ 0))
      nlinarith
    exact mul_le_mul h h₇ (by positivity) (by positivity)
  have h₁₀ : B^2*A ≤ (100*c)^20 := by
    apply le_trans _ (pow_le_pow_right₀ (by omega : 1 ≤ 100*c) (by decide : 3 ≤ 20))
    rw [pow_succ (100*c) 2]
    gcongr <;> omega
  calc
    _ ≤ B^2*v*Q^2*(2*P*A) := mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = B^2*A*Q^2*(v*(2*P)) := by ring
    _ ≤ (100*c)^20*Q^10*((2*P)*(2*P)) :=
      mul_le_mul (mul_le_mul h₁₀ h₇ (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_right hv' (by positivity)) (by positivity) (by positivity)
    _ ≤ (100*c)^20*Q^10*(2*P)^3 := by
      rw [← sq]
      gcongr <;> omega
    _ ≤ P^4 := hs

end A211384ABC

#print axioms A211384ABC.pell_sizes
