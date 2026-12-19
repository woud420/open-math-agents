import A211384Track22InterpShiftStrong

/-!
# One of six nearby indices must carry three prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem shift_square_mod (hr : IsPrime r) (hl : 5≤r) : r*r%4=1 ∧ r*r%3=1 := by
  have ho := odd_prime_not_even hr (by omega)
  have ht : ¬3∣r := by intro he;have := hr.factors 3 he;omega
  constructor
  · rw [Nat.mul_mod]
    rcases (by omega : r%4=1 ∨ r%4=3) with h|h <;> rw [h] <;> decide
  rw [Nat.mul_mod]
  rcases (by omega : r%3=1 ∨ r%3=2) with h|h <;> rw [h] <;> decide

def ShiftSites (r : Nat) :=
  ShiftEarly (r*r-3) 3 ∨ ShiftEarly (r*r-2) 20 ∨ ShiftEarly (r*r-1) 100 ∨
    ShiftEarly (2*r-3) 20 ∨ ShiftEarly (2*r-2) 100 ∨ ShiftEarly (2*r-1) 7

theorem Prior.shift_sites (h : Prior n) (hr : IsPrime r)
    (hn : 2*(r*r)<n) (hh : 2*a (2*(r*r)-1)<a (2*(r*r))) : ShiftSites r := by
  obtain ⟨hl,_,ha⟩ := h.shift_strong hr hn hh
  have ho := odd_prime_not_even hr (by omega)
  have ht : ¬3∣r := by intro he;have := hr.factors 3 he;omega
  have hv := Nat.mul_le_mul_right r hl
  obtain ⟨h₁,h₂⟩ := shift_square_mod hr (by omega)
  apply Classical.byContradiction
  intro he
  have hs₁ := h.shift_even_rate (by omega : 115≤r*r-3) (by omega) (by omega)
    (fun hy=>he (.inl hy))
  have hs₂ := h.shift_fine_rate (by omega : 115≤r*r-2) (by omega) (by omega) (by omega)
    (fun hy=>he (.inr (.inl hy)))
  have hs₃ := shift_four_rate (by omega : 115≤r*r-1) (by omega)
    (fun hy=>he (.inr (.inr (.inl hy))))
  have hs₄ := square_control hr (by omega) (by decide : 0<58) hl
  have hs₅ := h.shift_fine_rate (by omega : 115≤2*r-3) (by omega) (by omega) (by omega)
    (fun hy=>he (.inr (.inr (.inr (.inl hy)))))
  have hs₆ := shift_four_rate (by omega : 115≤2*r-2) (by omega)
    (fun hy=>he (.inr (.inr (.inr (.inr (.inl hy))))))
  have hs₇ := h.shift_odd_rate (by omega : 115≤2*r-1) (by omega) (by omega)
    (fun hy=>he (.inr (.inr (.inr (.inr (.inr hy))))))
  rw [show r*r-3-1=r*r-4 by omega] at hs₁
  rw [show r*r-2-1=r*r-3 by omega] at hs₂
  rw [show r*r-1-1=r*r-2 by omega] at hs₃
  rw [show 2*r-3-1=2*r-4 by omega] at hs₅
  rw [show 2*r-2-1=2*r-3 by omega] at hs₆
  rw [show 2*r-1-1=2*r-2 by omega] at hs₇
  have hu : (3*20*100*58)*a (r*r)≤(4*21*101*59)*a (r*r-4) := by omega
  have hw : (20*100*7*7)*a (2*r)≤(21*101*8*8)*a (2*r-4) := by omega
  have hd := Nat.mul_le_mul hu hw
  rw [Nat.mul_mul_mul_comm (3*20*100*58),Nat.mul_mul_mul_comm (4*21*101*59)] at hd
  have hx := h.binary_left hr (by omega) hn hh
  rw [Nat.mul_assoc 2] at hx
  omega

end A211384Rounding
#print axioms A211384Rounding.shift_square_mod
#print axioms A211384Rounding.Prior.shift_sites
