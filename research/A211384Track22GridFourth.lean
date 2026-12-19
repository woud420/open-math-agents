import A211384Track22GridOdd

/-!
# Both rounded sides must double even for an exact half
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def Fourth (p q z : Nat) :=
  BothLarge p q z ∧ 4*(a (z-1)+2)<a z ∧
    slots p q z*(4*(a (z-1)+2))<multiplier (p*q*z)*a z

theorem Peak.grid_fourth (h : Peak 2 q z) (hz : 26≤z) (hg : OddRoom q z k)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hq : q≤23 ∨ Q 2 q*Q 2 (q/2)≤Q 2 z) : Fourth 2 q z := by
  have hp := h.pair.right.large
  have ho := h.pair.odd
  have hn := lt_index (by omega : 1<2*q) (by omega : 0<z)
  obtain ⟨_,_,hm⟩ := h.step_resets (by omega) (by omega) hs hf
  have hw : Q q z*a 2≤a (z-1) := by
    apply h.before.grid_odd_room h.pair.right (by omega) h.base hn hm hg (by decide) (by omega)
    rintro d ⟨r,hr,_,rfl⟩
    have hv := Nat.pos_of_mul_pos_left (by omega : 0<r*d)
    apply Nat.le_of_not_lt
    intro hl
    have hh := h.step_strict (by omega) (by omega) hs hf
    rw [show d=1 by omega,Nat.mul_one] at hh hz
    have := positive (by omega : 0<r-1)
    rw [prime_step hr (by omega)] at hh
    omega
  rw [show a 2=3 by decide,Nat.mul_comm _ 3] at hw
  have hd := hq.elim (h.pack_small_strict hz (by omega) hs hf)
    (h.pack_strict hz (by omega) hs hf)
  have hh := h.both_large hz hs hf hp (by omega) hd (h.halving_binary hz (by omega) hs hf).1
  have hc := h.crossing (by omega)
  have ht := hc.both_reserve hs hf hh
  exact ⟨hh,Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hc.slots_ge) ht),ht⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.grid_fourth
