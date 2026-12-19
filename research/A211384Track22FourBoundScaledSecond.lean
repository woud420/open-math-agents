import A211384Track22FourBoundScaledFirst

/-!
# Reducing both quotients to one doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_small_second (h : Prior n) (hx : 1<x) (hi : 1<i)
    (hw : 10000*x≤w) (hu : 10000*i≤w) (hy : 29*w≤y)
    (hy' : y≤31*w ∨ 33*w≤y) (hz : 2*y+10≤z) (hn : 26*z<n)
    (ha : Q 2 x≤b) (hb : Q 2 w≤b) (hc : Q 2 (13*w)≤b)
    (hf : Q 2 y≤b) (hg : Q 2 z≤b) :
    Q 13 x*Q 2 i≤b^5*Q 2 ((z+1)/2) := by
  have h₀ := h.fb_small_first hx hi hw hu (by omega) ha hb hc
  let d := (13*w+4)/5
  let v := (y+2)/3
  have hd : 13*w≤5*d ∧ 5*d≤13*w+4 := by unfold d;omega
  have hv : y≤3*v ∧ 3*v≤y+2 := by unfold v;omega
  obtain ⟨j,hj,h₁,h₂⟩ := ceil_mul (by omega : 0<3*d) (by omega : 0<y)
  rw [Nat.mul_left_comm j 3] at h₁ h₂
  have h₃ : 5*(j*d)≤2*y := by
    by_cases hl : j≤4
    · have := Nat.mul_le_mul_right d hl
      omega
    by_cases hl' : j≤5
    · have := Nat.mul_le_mul_right d (by omega : 5≤j)
      have := Nat.mul_le_mul_right d hl'
      omega
    have := Nat.mul_le_mul_right d (by omega : 6≤j)
    omega
  have h₄ := h.fo_compress (by omega : 1<d) (by decide : 0<5) hj (.inl (by decide))
    (by omega : v≤j*d) h₃ hv.1 (by omega) hf
  obtain ⟨k,hk,h₅,h₆⟩ := ceil_mul (by omega : 0<2*v) (by omega : 0<z)
  rw [Nat.mul_left_comm k 2] at h₅ h₆
  have h₇ : 3*(k*v)≤2*z := by
    by_cases hl : k≤4
    · have := Nat.mul_le_mul_right v hl
      omega
    have := Nat.mul_le_mul_right v (by omega : 5≤k)
    omega
  have h₈ := h.fo_compress (by omega : 1<v) (by decide : 0<3) hk (.inl (by decide))
    (by omega : (z+1)/2≤k*v) h₇ (by omega : z≤2*((z+1)/2)) (by omega) hg
  rw [Nat.pow_succ b 4,Nat.pow_succ b 3,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans h₀ (Nat.mul_le_mul_left _ (Nat.le_trans h₄ (Nat.mul_le_mul_left _ h₈)))

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_small_second
