import A211384Track22OffsetLWideFour

/-!
# Compressing a pair of identical doubling quotients via the low third
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_wide_square (h : Prior n) (hy : 10000≤y)
    (hy' : 37*y≤p*y) (hpy : 12*(p*y)+100≤t) (hn : 2*t<n) (hu : Q 2 ((t-1)/3)≤b) (hj : Q 2 t≤b) :
    Q 2 (((p*y+1)/2))^2≤b^2*Q 2 ((t+1)/2) := by
  let u := ((p*y+1)/2)
  obtain ⟨k,hk,ho,h₁,h₂⟩ := odd_above (by unfold u;omega : 0<u)
    (by omega : 0<(t-1)/3+1)
  have hk' : 9≤k := by
    by_cases hi : k≤7
    · have := Nat.mul_le_mul_right u hi
      unfold u at *
      omega
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤k)
  have hi : ¬2∣i := by omega
  have h₃ := Nat.mul_le_mul_right u (by omega : 7≤ i)
  rw [Nat.add_mul] at h₁ h₂
  have h₄ := h.row (by decide : 0<2) hk (by unfold u;omega : 1<u) (.inr ho)
    (by rw [Nat.add_mul];omega)
  have h₅ := h.row (by decide : 0<2) (by omega : 0< i) (by unfold u;omega : 1<u) (.inr hi)
    (by omega)
  have h₆ := tri_overlap (by omega : 0< i*u) (Nat.le_refl _)
    (by omega : 2*(i*u)≤2*((t-1)/3)) (by rw [Nat.add_mul];omega : (t-1)/3≤(2+i)*u)
    (by rw [Nat.add_mul];omega : 2*((2+i)*u)≤3*(i*u)) hu
  have h₇ := h.fo_compress (by omega : 1< i*u) (by decide : 0<3) (by decide : 0<2)
    (.inl (by decide)) (by omega : (t+1)/2≤2*(i*u)) (by omega)
    (by omega : t≤2*((t+1)/2)) hn hj
  rw [Nat.pow_two,Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul h₄ h₅) (Nat.le_trans h₆ (Nat.mul_le_mul_left _ h₇))

end A211384Rounding
#print axioms A211384Rounding.Prior.off_wide_square
