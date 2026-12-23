import A211384Track22RecoverPulseTail

/-!
# One sufficiently long interval of expensive recoveries forces an infinite tail
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem costly_block (hi : 1 < i) (hb : 0 < b) (hr : 0 < r)
    (hh : ∀ p, r < p → p ≤ r+b*c → costly i b p) :
    c*a (r*i) < a ((r+b*c)*i) := by
  have hv := costly_sum hi hh
  have hx := Nat.mul_pos hb (positive (Nat.mul_pos hr (by omega : 0 < i)))
  apply Nat.lt_of_mul_lt_mul_left (a:=b)
  rw [Nat.add_mul,Nat.mul_assoc b c] at hv
  omega

theorem next_surge (hi : 1 < i) (hb : 0 < b) (hr : (b*c+1)*i ≤ r)
    (hh : ∀ p, r < p → p ≤ r+b*c → costly i b p) :
    surge i c (r+b*c+1) := by
  have hp := Nat.mul_pos (by omega : 0 < b*c+1) (by omega : 0 < i)
  have hl : (r+b*c+1)*(i-1) ≤ r*i := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.add_assoc r,Nat.add_mul r]
    omega
  unfold surge
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono hl))
  exact (costly_block hi hb (by omega) hh).trans_le
    (term_mono (Nat.mul_le_mul_right i (by omega)))

theorem escape_block (hi : 1 < i) (hb : 0 < b) (hr : (b*c+1)*i ≤ r)
    (hh : ∀ p, r < p → surge i c p → costly i b p) :
    ∃ p, r < p ∧ p ≤ r+b*c ∧ ¬surge i c p := by
  by_contra! he
  have ht : ∀ s, ∀ p, r+s < p → p ≤ r+s+b*c → costly i b p := by
    intro s
    induction s with
    | zero =>
      intro p hl hu
      simp only [Nat.add_zero] at hl hu
      exact hh p hl (he p hl hu)
    | succ s ih =>
      intro p hl hu
      by_cases hv : p ≤ r+s+b*c
      · exact ih p (by omega) hv
      have hs := next_surge hi hb (by omega : (b*c+1)*i ≤ r+s) ih
      rw [show r+s+b*c+1=p by omega] at hs
      exact hh p (by omega) hs
  obtain ⟨p,hp,hn⟩ := small_relative hi hb r
  have hs := next_surge hi hb (by omega : (b*c+1)*i ≤ r+(p-r-b*c-1))
    (ht (p-r-b*c-1))
  by_cases hv : p ≤ r+b*c
  · exact hn (ht 0 p (by omega) (by omega))
  rw [show r+(p-r-b*c-1)+b*c+1=p by omega] at hs
  exact hn (hh p hp hs)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.costly_block
#print axioms A211384Rounding.LastFall.next_surge
#print axioms A211384Rounding.LastFall.escape_block
