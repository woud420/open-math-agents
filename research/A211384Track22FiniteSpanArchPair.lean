import A211384Track22FiniteSpanArch

/-!
# Choose a short scale for a common multiple of the two divisors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem Prior.span_arch_pair (h : Prior n) (hd : 1<d) (hl : 24*d≤w)
    (hr : 3≤r) (hrs : 3*r<2*s) (hs : s≤2*r) (hn : 2*(s*w)<n)
    (hh : 4*r≤w)
    (ha : Q 2 (r*w)≤b) (hb : Q 2 (s*w)≤b)
    (hc : Q 2 w≤b) : Q 2 d^2≤b^3 := by
  let m := 4*r/3
  have hm : 3*m≤4*r ∧ 4*r≤3*m+2 ∧ 7*r≤6*m := by unfold m;omega
  have hw : 3*m≤w := by omega
  let u := (r*w+m-1)/m
  have h₀ : r*w≤m*u ∧ m*u<r*w+m := by
    have hi := Nat.div_mul_le_self (r*w+m-1) m
    rw [Nat.mul_comm _ m] at hi
    have hj := Nat.lt_mul_div_succ (r*w+m-1) (by omega : 0<m)
    rw [Nat.mul_add,Nat.mul_one] at hj
    unfold u
    omega
  have h₁ : 3*(r*w)+w≤2*(s*w) := by
    have ht := Nat.mul_le_mul_right w hrs
    rw [Nat.succ_mul,Nat.mul_assoc,Nat.mul_assoc] at ht
    exact ht
  have h₂ := Nat.mul_le_mul_left m (by omega : 48≤w)
  rw [Nat.mul_comm m 48] at h₂
  have h₃ := Nat.mul_le_mul_right w hm.1
  have h₄ := Nat.mul_le_mul_right w hm.2.2
  rw [Nat.mul_assoc,Nat.mul_assoc] at h₃ h₄
  have h₅ := Nat.mul_le_mul_left m hl
  rw [Nat.mul_left_comm] at h₅
  have h₇ : u+2*d≤w := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<m)
    rw [Nat.mul_add,Nat.mul_left_comm m 2]
    omega
  have h₈ : 2*w+4*d≤3*u := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<m)
    rw [Nat.mul_add,Nat.mul_left_comm m 2,Nat.mul_left_comm m 4,Nat.mul_left_comm m 3]
    omega
  have h₉ := Nat.mul_le_mul_right w hs
  rw [Nat.mul_assoc] at h₉
  have h₁₀ := Nat.mul_le_mul_right w hr
  have h₁₁ := Nat.mul_le_mul_right w (by omega : 3≤s)
  exact h.span_arch_bridge hd (by omega) h₉ hn (by omega) ha hb hc
    (by omega : 0<m) h₀.1 (by omega) h₇ h₈

end A211384Rounding
#print axioms A211384Rounding.Prior.span_arch_pair
