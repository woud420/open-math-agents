import A211384Track22FourBoundSevenSmallFirst

/-!
# Compressing both quotients at the middle deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_seven_small_second (h : Prior n) (hx : 1<x) (hi : 1<i)
    (hw : 10000*x≤w) (hu : 10000*i≤w) (hy : 17*w≤y) (hn : 14*y<n)
    (ha : Q 2 x≤b) (hb : Q 2 w≤b) (hc : Q 2 (7*w)≤b)
    (hf : Q 2 y≤b) :
    Q 7 x*Q 2 i≤b^4*Q 2 ((y+1)/2) := by
  have h₀ := h.fb_seven_small_first hx hi hw hu (by omega) ha hb hc
  let v := (7*w+2)/3
  have hv : 7*w≤3*v ∧ 3*v≤7*w+2 := by unfold v;omega
  obtain ⟨k,hk,h₅,h₆⟩ := ceil_mul (by omega : 0<2*v) (by omega : 0<y)
  rw [Nat.mul_left_comm k 2] at h₅ h₆
  have h₇ : 3*(k*v)≤2*y := by
    by_cases hl : k≤4
    · have := Nat.mul_le_mul_right v hl
      omega
    have := Nat.mul_le_mul_right v (by omega : 5≤k)
    omega
  have h₈ := h.fo_compress (by omega : 1<v) (by decide : 0<3) hk (.inl (by decide))
    (by omega : (y+1)/2≤k*v) h₇ (by omega : y≤2*((y+1)/2)) (by omega) hf
  rw [Nat.pow_succ b 3,Nat.mul_assoc]
  exact Nat.le_trans h₀ (Nat.mul_le_mul_left _ h₈)

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_seven_small_second
