import A211384Track22FiniteSquarePlateauGrowth
import A211384Track22FiniteSquareCeiling

/-!
# Trading a long chain of triplings against a shorter doubling budget
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

private theorem cap_repeat (hc : ∀ y, 1<y → y≤x → Q 2 y≤b)
    (hd : 1<d) (hx : 2^j*d≤2*x) : a (2^j*d)≤b^j*a d := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hx
    have h₁ := Nat.le_mul_of_pos_left d (Nat.pow_pos (by decide : 0<2) (n:=j))
    have h₂ := Nat.mul_le_mul_right (a (2^j*d)) (hc (2^j*d) (by omega) (by omega))
    rw [quot] at h₂
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans h₂ (Nat.mul_le_mul_left _ (ih (by omega)))

theorem Prior.grid_ridge (h : Prior n)
    (hc : ∀ y, 1<y → y≤x → Q 2 y≤b)
    (hs : 3^i≤2^j) (hr : b^j≤r^i) (hi : 0< i)
    (hn : 2*x<n) : 2*x<2^j*gridBox r := by
  apply Nat.lt_of_not_ge
  intro he
  have hu := Nat.le_mul_of_pos_left (gridBox r) (Nat.pow_pos (by decide : 0<2) (n:=j))
  obtain ⟨d,hd,hh,hv⟩ := h.grid_record (by omega : gridBox r<n)
  have h₀ := Nat.mul_le_mul_left (2^j) hh
  have h₁ := Nat.mul_le_mul_right d hs
  have h₂ := h.tri_repeat (by decide : 0<3) (by decide) hd (by decide : 0<1)
    (by rw [Nat.one_mul];omega : 3^i*(1*d)<n)
  rw [Nat.one_mul] at h₂
  have h₃ := cap_repeat hc hd (by omega : 2^j*d≤2*x)
  have h₄ := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt hr
    (Nat.pow_lt_pow_left hv (by omega : i≠0))) (positive (by omega : 0<d))
  exact Nat.not_le_of_lt h₄ (Nat.le_trans h₂ (Nat.le_trans (term_mono h₁) h₃))

theorem Prior.grid_ridge_five (h : Prior n)
    (hc : ∀ y, 1<y → y≤x → Q 2 y≤b) (hr : b^8≤r^5)
    (hn : 2*x<n) : x<128*gridBox r := by
  have := h.grid_ridge hc (by decide : 3^5≤2^8) hr (by decide) hn
  norm_num at this
  omega

theorem Prior.grid_boundary (h : Prior n) (hp : 3≤p)
    (hl : p*x≤n) (hx : 512*gridBox r≤x) (hr : b^8≤r^5) : b<Q p x := by
  apply Nat.lt_of_not_ge
  intro he
  have hh := Nat.mul_le_mul_right x hp
  have ht := gridBox_ge r
  apply Nat.not_lt_of_ge (show 128*gridBox r≤x/4 by omega)
  apply h.grid_ridge_five _ hr (by omega)
  intro d hd hu
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (by omega : 0<x)
  have hv := h.row (by decide : 0<2) hi hd (.inr ho) (by omega)
  apply Nat.le_trans hv
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos hi (by omega : 0<d)))
  have ha := Nat.mul_le_mul_right (a x) he
  rw [quot] at ha
  rw [quot]
  exact Nat.le_trans (term_mono (by omega))
    (Nat.le_trans ha (Nat.mul_le_mul_left b (term_mono h₁)))

end A211384Rounding
#print axioms A211384Rounding.Prior.grid_ridge
#print axioms A211384Rounding.Prior.grid_ridge_five
#print axioms A211384Rounding.Prior.grid_boundary
