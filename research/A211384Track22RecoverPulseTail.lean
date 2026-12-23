import A211384Track22RecoverPulseCost

/-!
# No progression can sustain a fixed relative step at every late multiple
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem costly_lower (hi : 1 < i) (hb : 0 < b) (hd : 0 < d)
    (hh : ∀ p, d < p → costly i b p) (k : ℕ) :
    2^k ≤ a ((d+k*b)*i) := by
  induction k with
  | zero => simp only [pow_zero,zero_mul,add_zero];exact positive (Nat.mul_pos hd (by omega))
  | succ k ih =>
    rw [Nat.pow_succ',Nat.succ_mul k,←Nat.add_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans (costly_double hi hb
      (fun p hl _ => hh p (by omega)))

theorem room_power (hi : 1 < i) (b c d : ℕ) :
    ∃ t, (d+(c*i^t+1)*b)*i ≤ i^(2*t) := by
  let t := (d+(c+1)*b)*i
  have ht : (d+(c+1)*b)*i ≤ i^t := (Nat.lt_pow_self hi).le
  have hs := Nat.pow_pos (n:=t) (by omega : 0 < i)
  refine ⟨t,?_⟩
  rw [two_mul,Nat.pow_add]
  have hv := Nat.mul_le_mul_right (i^t) ht
  have hu := Nat.le_mul_of_pos_right ((d+b)*i) hs
  nlinarith only [hv,hu]

theorem small_relative (hi : 1 < i) (hb : 0 < b) (d : ℕ) :
    ∃ p, d < p ∧ ¬costly i b p := by
  by_contra! hh
  have hv : ∀ p, d+1 < p → costly i b p := fun p hp => hh p (by omega)
  obtain ⟨c,hc⟩ := bounded_after hi
    (fun p hp => costly_multiplier hi (by omega) (hv p hp))
  obtain ⟨t,ht⟩ := room_power hi b c (d+1)
  have hl := (costly_lower hi hb (by omega) hv (c*i^t+1)).trans
    ((term_mono ht).trans (hc t))
  rw [Nat.pow_succ] at hl
  have := Nat.pow_pos (n:=c*i^t) (by decide : 0 < 2)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.costly_lower
#print axioms A211384Rounding.LastFall.room_power
#print axioms A211384Rounding.LastFall.small_relative
