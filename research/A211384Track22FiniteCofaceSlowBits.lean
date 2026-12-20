import A211384Track22FiniteCofaceSlowWeakCount

/-!
# Controlling both sides by the bit length of one earlier term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem slow_weak_bits (hw : 26≤w) (he : 3^i*a w<2^i*a (3*w)) :
    i<2*tieBits (3*w) := by
  have hh := Nat.le_mul_of_pos_right (3^i) (positive (by omega : 0<w))
  have ha := lt_of_le_of_lt hh he
  have hv : a (3*w)<2^tieBits (3*w) := Nat.lt_log2_self
  have ht := lt_trans ha (Nat.mul_lt_mul_of_pos_left hv (Nat.pow_pos (by decide : 0<2)))
  have hu := Nat.pow_lt_pow_left ht (by decide : 2≠0)
  rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul 2] at hu
  have hd := lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2^3≤3^2) _) hu
  rw [←Nat.pow_mul] at hd
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hd
  omega

theorem Peak.slow_no_slots (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2)) (hp : 60≤p) (hq : 60≤q)
    (hi : 0< i) (he : 4*i≤p) (hu : 16*i^2≤q) :
    i<2*tieBits (3*(z-1)) := by
  have hd := h.slow_half hz hs hf
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  rw [show w.succ-1=w by omega] at hd ⊢
  exact slow_weak_bits (by omega) (h.slow_weak_count hp hq (by omega) hd hi he hu)

end A211384Rounding
#print axioms A211384Rounding.slow_weak_bits
#print axioms A211384Rounding.Peak.slow_no_slots
