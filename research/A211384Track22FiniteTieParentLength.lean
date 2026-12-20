import A211384Track22FiniteTieParentScale

/-!
# The sequence has at most n times the cube root of n binary digits
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_parent_step (hx : 3≤x) :
    tieBits x≤max (tieBits (x-1)) (tieCostSum x)+1 := by
  let t := max (tieBits (x-1)) (tieCostSum x)
  have hh : a (x-1)<2^t := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (le_max_left ..))
  have ht : modulus x≤2^t := Nat.le_trans (tie_parent_modulus (by omega))
    (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  have he : a x<2^(t+1) := by rw [Nat.pow_succ];have := step_le hx;omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_le_of_lt (Nat.log2_self_le (positive (by omega : 0<x)).ne') he)

theorem tie_parent_bound (x : Nat) (hx : 0<x)
    (hi : ∀ i, i<x → 0< i → (tieBits i)^3≤ i^4) :
    (1000*tieCostSum x)^3≤987^3*x^4 := by
  apply tie_parent_contraction
  intro r hr
  obtain ⟨_,h₁,h₂⟩ := tie_parent_index hx hr
  apply Nat.le_trans (Nat.mul_le_mul_right _ (hi _ h₂ h₁))
  rw [←Nat.mul_pow]
  exact Nat.pow_le_pow_left (Nat.div_mul_le_self ..) _

theorem tie_parent_increase (hy : y^3≤x^4) : (y+1)^3≤(x+1)^4 := by
  have h₁ : y^2≤x^3 := by
    by_cases ht : x=0
    · simp [ht] at *;exact hy
    have hl := Nat.pow_le_pow_right (Nat.pos_of_ne_zero ht) (by decide : 4*2≤3*3)
    rw [Nat.pow_mul,Nat.pow_mul] at hl
    have hm := Nat.le_trans (Nat.pow_le_pow_left hy _) hl
    rw [←Nat.pow_mul,Nat.mul_comm 3 2,Nat.pow_mul] at hm
    exact Nat.le_of_not_lt (fun hg=>Nat.not_lt_of_ge hm (Nat.pow_lt_pow_left hg (by decide)))
  have h₂ : y≤x^2 := by
    by_cases ht : x=0
    · simp [ht] at *;exact hy
    have hl := Nat.pow_le_pow_right (Nat.pos_of_ne_zero ht) (by decide : 3≤2*2)
    rw [Nat.pow_mul] at hl
    exact Nat.le_of_not_lt (fun hg=>Nat.not_lt_of_ge (Nat.le_trans h₁ hl)
      (Nat.pow_lt_pow_left hg (by decide)))
  nlinarith

theorem tie_parent_increment (hy : (1000*y)^3≤987^3*x^4) (hx : 26≤x) :
    (y+1)^3≤x^4 := by
  have hh := Nat.mul_le_mul_left (13^3) (Nat.pow_le_pow_left hx 4)
  have ht := tie_cube_add hy (Nat.le_trans (by decide : 1000^3≤13^3*26^4) hh)
  rw [show 1000*y+1000=1000*(y+1) by ring,Nat.mul_pow] at ht
  exact Nat.le_of_mul_le_mul_left ht (by decide)

theorem tie_parent_universal (hx : 0<x) : (tieBits x)^3≤x^4 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hh : 26≤x
    · apply Nat.le_trans (Nat.pow_le_pow_left (tie_parent_step (by omega)) _)
      rcases le_total (tieBits (x-1)) (tieCostSum x) with he|he
      · rw [max_eq_right he]
        exact tie_parent_increment (tie_parent_bound x hx ih) hh
      rw [max_eq_left he]
      have ht := tie_parent_increase (ih (x-1) (by omega) (by omega))
      rwa [Nat.sub_add_cancel hx] at ht
    interval_cases x <;> decide +kernel

end A211384Rounding
#print axioms A211384Rounding.tie_parent_step
#print axioms A211384Rounding.tie_parent_bound
#print axioms A211384Rounding.tie_parent_increase
#print axioms A211384Rounding.tie_parent_increment
#print axioms A211384Rounding.tie_parent_universal
