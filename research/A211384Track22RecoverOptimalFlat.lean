import A211384Track22RecoverOptimalExact

/-!
# A constant quotient forces the half index itself to reset
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.twin_flat (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (hs : 2*s=x+1)
    (hc : Q 2 s ≤ Q 2 (s+1)) (hl : 151 ≤ s) :
    22*(a (x-1)-a s) < a s ∧ 22*a (s-1) < a s ∧
      a s=modulus s ∧ a (x+1)=modulus (x+1) := by
  have ht := h.floor
  have hz := h.after_two
  have hx := h.left
  have hv := (h.twin_half hp hq hs hc).2.2
  have h₀ := (h.lower (by decide : 2 ≤ 2) (by decide : 2 < 50)
    (by omega : 3*50 ≤ s) (by omega))
  have h₁ := (h.lower (by decide : 2 ≤ 2) (by decide : 2 < 50)
    (by omega : 3*50 ≤ s-1) (by omega))
  have ha := binary_at_fifty
  have hi := gap (show s ≤ x-1 by omega)
  have hg := Nat.mul_le_mul_right (a (x-1)-a s) (by omega : 24 ≤ Q 2 s-1)
  have hn := Nat.mul_le_mul_right (a (s-1)) (by omega : 25 ≤ Q 2 (s-1))
  rw [quot,show 2*(s-1)=x-1 by omega] at hn
  have hm := multiplier_less (k:=1) (i:=s) (by omega) (by omega)
  have ho := multiplier_eq (by omega : 0 < s)
  have hu := positive (by omega : 0 < s)
  have he := Nat.mul_le_mul_right (a s) (show 25 ≤ Q 2 s by omega)
  rw [quot,hs] at he
  have hd := (h.twin_reset hp hq).2
  rcases (show multiplier s=0 ∨ multiplier s=1 by omega) with hh|hh
  · rw [hh,Nat.zero_mul] at ho;omega
  rw [hh,Nat.one_mul] at ho
  exact ⟨by omega,by omega,ho.symm,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.twin_flat
