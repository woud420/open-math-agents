import A211384Track22RecoverOptimalGap

/-!
# Even successors rule out a unit step by a residue modulo three
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem prime_odd_step (hp : x.Prime) (hx : 3 ≤ x) :
    a x=a (x-1)+1 ∧ 3 ∣ a (x-1) ∧ 3 ∣ a (x+1) ∧
    a x+2 ≤ a (x+1) := by
  have hi := orbit_even_pred (prime_iff.mpr hp) hx
  have ha := divides hi
  have hb := divides (show 2 ∣ x+1 by omega)
  rw [show a 2=3 by decide] at ha hb
  have hh := prime_step (prime_iff.mpr hp) hx
  have := increases x
  exact ⟨hh,ha,hb,by omega⟩

theorem BestTie.prime_spread (h : BestTie n z x y)
    (hp : x.Prime) (hq : y.Prime) (hl : x ≤ y) :
    2*a (x-1) ≤ a (y-1) ∧ x < y := by
  have hz := h.after_two
  have hx := h.left
  have hy := h.right
  have hx' : 2*z < x := by
    by_contra! hh
    have := (Nat.dvd_prime hp).mp (show 2 ∣ x from ⟨z,by omega⟩)
    omega
  obtain ⟨he,ha,_⟩ := prime_odd_step hp (by omega)
  obtain ⟨hf,hb,_,hi⟩ := prime_odd_step hq (by omega)
  have hh := (Nat.mul_le_mul_right _ (by omega : 2 ≤ a (y+1)-a y)).trans
    (h.narrow_ratio hx' hl he)
  have hr : 2*a (x-1) ≤ a (y-1) := by omega
  have := positive (by omega : 0 < x-1)
  exact ⟨hr,lt_of_le_of_ne hl (fun e => by rw [e] at hr this;omega)⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prime_odd_step
#print axioms A211384Rounding.LastFall.BestTie.prime_spread
