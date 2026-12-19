import A211384Track22InterpShiftRates

/-!
# One of six indices has both a repeated or third factor and distinct prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.shift_square_end (h : Prior n) (hr : IsPrime r) (hl : 59≤r) (hn : 2*(r*r)<n) :
    144*a (r*r)≤145*a (r*r-1) := by
  have h₀ := Nat.mul_le_mul_right r hl
  have ha := Nat.mul_le_mul_right (a r) (h.shift_twelve (by omega : 29≤r) (by omega))
  have hb := Nat.mul_le_mul_right (a (2*r)) (h.shift_twelve (by omega : 29≤2*r) (by omega))
  rw [quot] at ha hb
  have hu := term_mono (by omega : 2*(2*r)≤r*r-1)
  have hv := power_margin hr hr.large (by simpa only [Nat.pow_one] using hr.power_cover r 1)
  omega

def MixedSites (r : Nat) : Prop :=
  ShiftMixed (r*r-3) 4 ∨ ShiftMixed (r*r-2) 20 ∨ ShiftMixed (r*r-1) 100 ∨
    ShiftMixed (2*r-3) 20 ∨ ShiftMixed (2*r-2) 11 ∨ ShiftMixed (2*r-1) 7

theorem Prior.shift_mixed (h : Prior n) (hr : IsPrime r)
    (hn : 2*(r*r)<n) (hh : 2*a (2*(r*r)-1)<a (2*(r*r))) : MixedSites r := by
  obtain ⟨hl,_,ha⟩ := h.shift_strong hr hn hh
  have ho := odd_prime_not_even hr (by omega)
  have ht : ¬3∣r := by intro he;have := hr.factors 3 he;omega
  have hv := Nat.mul_le_mul_right r hl
  obtain ⟨h₁,h₂⟩ := shift_square_mod hr (by omega)
  apply Classical.byContradiction
  intro he
  have hs₁ := h.shift_even_strong (by omega : 115≤r*r-3) (by omega) (by omega)
    (fun hy=>he (.inl hy))
  have hs₂ := h.shift_coprime_strong (by omega : 115≤r*r-2) (by omega) (by omega) (by omega)
    (fun hy=>he (.inr (.inl hy)))
  have hs₃ := shift_mixed_four (by omega : 115≤r*r-1) (by omega) (by omega)
    (fun hy=>he (.inr (.inr (.inl hy))))
  have hs₄ := h.shift_square_end hr hl hn
  have hs₅ := h.shift_coprime_strong (by omega : 115≤2*r-3) (by omega) (by omega) (by omega)
    (fun hy=>he (.inr (.inr (.inr (.inl hy)))))
  have hs₆ := h.shift_last_strong (by omega : 115≤2*r-2) (by omega) (by omega)
    (fun hy=>he (.inr (.inr (.inr (.inr (.inl hy))))))
  have hs₇ := h.shift_odd_strong (by omega : 115≤2*r-1) (by omega) (by omega)
    (fun hy=>he (.inr (.inr (.inr (.inr (.inr hy))))))
  rw [show r*r-3-1=r*r-4 by omega] at hs₁
  rw [show r*r-2-1=r*r-3 by omega] at hs₂
  rw [show r*r-1-1=r*r-2 by omega] at hs₃
  rw [show 2*r-3-1=2*r-4 by omega] at hs₅
  rw [show 2*r-2-1=2*r-3 by omega] at hs₆
  rw [show 2*r-1-1=2*r-2 by omega] at hs₇
  have hu : (4*20*100*144)*a (r*r)≤(5*21*101*145)*a (r*r-4) := by omega
  have hw : (20*11*7*7)*a (2*r)≤(21*12*8*8)*a (2*r-4) := by omega
  have hd := Nat.mul_le_mul hu hw
  rw [Nat.mul_mul_mul_comm (4*20*100*144),Nat.mul_mul_mul_comm (5*21*101*145)] at hd
  have hx := h.binary_left hr (by omega) hn hh
  rw [Nat.mul_assoc 2] at hx
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.shift_square_end
#print axioms A211384Rounding.Prior.shift_mixed
