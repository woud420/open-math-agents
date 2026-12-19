import A211384Track22SpanForward

/-!
# The successor required by a low quotient in the last block
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def HardNext (z : Nat) :=
  2*(z-1)*a z<z*a (z+1) ∧ ¬IsPrime (z+1) ∧
    ∀ r t, IsPrime r → IsPrime t → z+1≠r*t

theorem Prior.hard_next (h : Prior n) (hz : 10≤z) (hn : z+1<n)
    (hh : 2*(z-1)*a z<z*a (z+1)) : HardNext z := by
  have hv : 9*a z<5*a (z+1) := by
    have h₁ := Nat.mul_le_mul_right (a z) (by omega : z*9≤5*(2*(z-1)))
    have h₂ := Nat.mul_lt_mul_of_pos_left hh (by decide : 0<5)
    rw [Nat.mul_assoc z,Nat.mul_assoc 5] at h₁
    rw [Nat.mul_left_comm 5 z] at h₂
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h₁ h₂)
  refine ⟨hh,fun hp=>?_,fun r t hr ht he=>?_⟩
  · have := prime_ratio hp (by omega)
    rw [Nat.add_sub_cancel] at this
    omega
  have ha := h.step_semi hr ht (by omega)
  rw [←he,Nat.add_sub_cancel] at ha
  omega

def NextBlock (p q z : Nat) :=
  ∀ i, q*(z-1)≤i → i<q*z → 2*(z-1)*Q p (q*z)<z*Q p i ∧
    2*T p q z*((z-1)*Q p z)<G p q z*(z*Q p i) ∧
    (p<z → 2*Q p (q*z)≤Q p i ∧ Q p z≤Q p i) ∧
    (Q p i≤Q p z → slots p q z=1 ∧ a (p*q*z)=modulus (p*q*z) ∧
      (p<z → G p q z=2*T p q z) ∧ (FitsBelow p q z (z+1) → HardNext z))

theorem Peak.next_block (h : Peak p q z) (hz : 10≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) : NextBlock p q z := by
  intro i hl hu
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have ht := h.crossing (by omega)
  have hx (ha : p<z) : a (p*q)≤a i := by
    have hh := Nat.mul_le_mul_left q (by omega : p≤z-1)
    rw [Nat.mul_comm q p] at hh
    exact term_mono (by omega)
  refine ⟨ht.block_twice hb hs hf hl hu,ht.block_scale hb hs hf hl hu,fun ha =>
    ⟨ht.half_all hb hs hf hl hu ha,(ht.block_order hb hs hf hl hu (hx ha)).1⟩,fun hi => ?_⟩
  have hj : slots p q z≤1 := Nat.le_of_not_lt fun hh=>
    Nat.not_lt_of_ge hi (ht.block_strict hb hs hf hl hu (by omega) hh)
  have hn := Nat.mul_le_mul_right z (Nat.mul_le_mul hp hq)
  exact ⟨(ht.step_top hj).1,(ht.step_top hj).2,fun ha=>
    ((ht.block_order hb hs hf hl hu (hx ha)).2 hi).1,fun hh=>h.before.hard_next hz
    (by omega) (h.forward_block (by omega) hb hs hf hl hu hi (by omega) hh)⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.hard_next
#print axioms A211384Rounding.Peak.next_block
