import A211384Track22FiniteSquareFlatLimit

/-!
# Bounding the entire prefix from the last 48 doubling quotients

Given a uniform upper bound on Q₂ over any 48 consecutive indices,
use the last multiple of 24 in this block as the right endpoint for
SquareFlat. One further doubling covers the end of the original block.
This also applies before the final index in a prime-square interval.
-/
namespace A211384Rounding

variable {x y n k i m p j : Nat}

theorem Prior.last_doublings (h : Prior n) (hx : 96≤x) (hn : 2*x<n)
    (hk : 3≤k) (hb : ∀ i, x-47 ≤ i → i ≤ x → Q 2 i≤k) :
    a (2*x)≤k^(6*Nat.log 2 x+2)*x ∧
      ∀ d, 0<d → 4*d+46≤x → Q 2 d≤k^2 := by
  let t := x/24-1
  let e := t*24+24
  have ht : 3≤t := by unfold t;omega
  have he : e≤x ∧ x≤e+23 := by unfold e t;omega
  have hs : SquareFlat t 24 k := by
    refine ⟨by decide,hk,?_,?_⟩
    · intro p q z hp hz hl
      exact h p q z hp hz (by unfold e at he;omega)
    · intro i hi hj
      apply hb <;> unfold e at he <;> omega
  have h₁ := hs.total ht (Nat.le_refl e)
  have h₂ := Nat.mul_le_mul_right (a e) (hb e (by omega) (by omega))
  have h₃ := Nat.mul_le_mul_right (a x) (hb x (by omega) (by omega))
  rw [quot] at h₂ h₃
  have h₄ := Nat.le_trans (term_mono (by omega : x≤2*e)) h₂
  have h₅ := Nat.le_trans h₃ (Nat.mul_le_mul_left k
    (Nat.le_trans h₄ (Nat.mul_le_mul_left k h₁)))
  have h₆ := Nat.mul_le_mul he.1 (Nat.pow_le_pow_right (by omega : 0<k)
    (Nat.mul_le_mul_left 6 (Nat.log_mono_right (b:=2) he.1)))
  constructor
  · rw [Nat.pow_add,Nat.pow_two]
    exact Nat.le_trans h₅ (Nat.le_trans (Nat.mul_le_mul_left k
      (Nat.mul_le_mul_left k h₆)) (by apply Nat.le_of_eq;ac_rfl))
  intro d hd hi
  apply Nat.le_of_mul_le_mul_right _ (positive hd)
  rw [quot]
  exact hs.two ht hd (Nat.le_refl _) (by change 2*(2*d)≤e;omega)

theorem Prior.last_drop (h : Prior n) (hx : 96≤x) (hn : 2*x<n) (hk : 3≤k)
    (hl : Q 2 x≤k) (ha : k^(6*Nat.log 2 x+2)*x<a (2*x)) :
    ∃ i, x-47 < i ∧ i≤x ∧ Q 2 i≤k ∧ k<Q 2 (i-1) ∧ a i≤k*modulus i ∧
      a i<(k+1)*(a i-a (i-1)) := by
  have hw : ∃ i, x-47 ≤ i ∧ i ≤ x ∧ k<Q 2 i := by
    by_contra! hd
    exact Nat.not_lt_of_le (h.last_doublings hx hn hk hd).1 ha
  obtain ⟨i,hi,hj,hv⟩ := hw
  obtain ⟨d,hd,ht,h₁,h₂⟩ := first_low hv hj hl
  exact ⟨d,by omega,ht,h₂,h₁,step_small (by omega) h₂ h₁,low_step (by omega) h₂ h₁⟩

theorem Prior.last_factor (h : Prior n) (hx : 96≤x) (hn : 2*x<n) (hk : 3≤k)
    (hl : Q 2 x≤k) (ha : (y*k)^(6*Nat.log 2 x+2)*x<a (2*x)) (hy : 1<y) :
    ∃ i, x-47 < i ∧ i≤x ∧ a i≤k*y*modulus i ∧ y*a (x-47)<a x := by
  have h₁ := Nat.le_mul_of_pos_left k (by omega : 0<y)
  obtain ⟨i,hi,hj,_,h₂,h₃,_⟩ := h.last_drop hx hn (by omega : 3≤y*k) (by omega) ha
  have h₄ := Nat.mul_lt_mul_of_pos_right h₂ (positive (by omega : 0 < i-1))
  have h₅ := term_mono (Nat.mul_le_mul_left 2 (by omega : i-1≤x))
  have h₆ := Nat.mul_le_mul_right (a x) hl
  rw [quot] at h₄ h₆
  rw [Nat.mul_comm y] at h₃ h₄
  refine ⟨i,hi,hj,h₃,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=k)
  rw [←Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono (by omega : x-47 ≤ i-1)))
    (Nat.lt_of_lt_of_le h₄ (Nat.le_trans h₅ h₆))

end A211384Rounding
#print axioms A211384Rounding.Prior.last_doublings
#print axioms A211384Rounding.Prior.last_drop
#print axioms A211384Rounding.Prior.last_factor
