import A211384Track22RecoverCostPrefix

/-!
# A large record at the half endpoint forces a third factor at the jump
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.simple_modulus (h : FirstTie n z x y) (hi : 1 < i) (hn : i < n)
    (ht : i ≤ 2*b) (hs : ¬ShiftTriple i) : modulus i ≤ 4*a b := by
  by_cases hh : PurePower i
  · obtain ⟨p,k,hp,hh⟩ := hh
    have hv := Nat.mul_le_mul_right (p^k) hp.two_le
    rw [hh,power_modulus (prime_iff.mpr hp)]
    have := term_mono (show p^k ≤ b by omega)
    omega
  obtain ⟨r,s,hr,hp,hl,he⟩ := (pair_or_triple hi hh).resolve_right hs
  exact (h.cost_semi hn hr hp hl he).trans (Nat.mul_le_mul_left _
    (term_mono (show i/2 ≤ b by omega)))

theorem FirstTie.cost_triple (h : FirstTie n z x y) (hi : ShortJump z (2*b) i)
    (ht : 4*b ≤ 3*z) (hq : 24*(2*b-z) ≤ Q 2 b) : ShiftTriple i := by
  by_contra hh
  have ha := h.after_two
  have hn := h.floor
  have hx := hi.left
  have hy := hi.right
  have hm := h.simple_modulus (by omega : 1 < i) (by omega) hy hh
  have hg := step_le (by omega : 3 ≤ i)
  have hv := hi.jump.trans_le (Nat.mul_le_mul_left _
    (by omega : a i-a (i-1) ≤ 4*a b))
  rw [←Nat.mul_assoc,Nat.mul_right_comm 6,show 6*4=24 by decide,←quot 2 b] at hv
  exact hv.not_ge (Nat.mul_le_mul_right _ hq)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.simple_modulus
#print axioms A211384Rounding.LastFall.FirstTie.cost_triple
