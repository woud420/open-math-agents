import A211384Track22HalvingBinary
import A211384Track22FiniteDoubling

/-!
# Uniform growth relative to the term at the two multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.return_reserve (h : Prior n) (hp : 1<p) (hq : 8≤q)
    (hz : 24*p≤z) (hn : q*z<n) (ha : b*a (8*p)≤Q 2 (p*q)) :
    b*a (p*q)≤Q q z := by
  let k := 2*(q/4)+1
  have hk : 0<k ∧ ¬2∣k ∧ q≤4*k ∧ 4*k≤3*q := by unfold k;omega
  have hi : k*(z+(8*p-1))≤q*z := by
    have ht := Nat.mul_le_mul hk.2.2.2 (show 3*(z+(8*p-1))≤4*z by omega)
    nlinarith
  obtain ⟨m,hm,h₁,h₂⟩ := ceil_mul (by omega : 0<8*p) (by omega : 0<z)
  have hv := Nat.le_trans (Nat.mul_le_mul_left k (show m*(8*p)≤z+(8*p-1) by omega)) hi
  have hh := h.row hk.1 hm (by omega : 1<8*p) (.inl hk.2.1) (Nat.lt_of_le_of_lt hv hn)
  have hl : b*a (p*q)≤Q k (8*p) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<8*p))
    rw [quot,Nat.mul_right_comm]
    have hd := Nat.mul_le_mul_right (a (p*q)) ha
    rw [quot] at hd
    exact Nat.le_trans hd (term_mono (by
      have := Nat.mul_le_mul_left p hk.2.2.1
      nlinarith))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [quot]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans hl hh) (term_mono h₁))
    (by rw [quot];exact term_mono hv)

/-- Any bounded first multiplier leaves an arbitrarily large reserve on the other side,
uniformly in the second multiplier. -/
theorem return_reserve_uniform (b c : Nat) :
    ∃ w, ∀ n p q z, Prior n → 1<p → p≤b → 1<q → w≤z → q*z<n →
      c*a (p*q)≤Q q z := by
  obtain ⟨u,hu⟩ := uniform_quotients (c*a (8*b))
  obtain ⟨v,hv⟩ := uniform_quotients (c*a (b*(u+8)))
  refine ⟨24*b+v,?_⟩
  intro n p q z h hp hb hq hz hn
  rcases Nat.le_total q (u+8) with hi|hi
  · have ht := Nat.mul_le_mul_right z hq
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (Nat.mul_le_mul hb hi)))
      (hv n q z h hq (by omega) (by omega)).le
  have hx := Nat.le_mul_of_pos_left q (by omega : 0<p)
  have ht := Nat.mul_le_mul_left q (show 2*p≤z by omega)
  rw [Nat.mul_left_comm,Nat.mul_comm q] at ht
  exact h.return_reserve hp (by omega) (by omega) hn
    (Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : 8*p≤8*b)))
      (hu n 2 (p*q) h (by decide) (by omega) (by omega)).le)

end A211384Rounding
#print axioms A211384Rounding.Prior.return_reserve
#print axioms A211384Rounding.return_reserve_uniform
