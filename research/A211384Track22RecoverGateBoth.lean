import A211384Track22RecoverGateEnd

/-!
# Intersecting both recovery estimates after every step
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def oneBound (n p i b : ℕ) : ℕ :=
  gate p i (min (nextBound n p i b) (b+riseCap n p i-fallSize p i))

def bothBounds (n p x b : ℕ) : ℕ → ℕ
  | 0 => b
  | w+1 => oneBound n p (x+w+1) (bothBounds n p x b w)

theorem oneBound_upper (hp : 1 < p) (hi : 4 ≤ i) (hb : Q p (i-1) ≤ b)
    (he : ¬Earlier n) :
    Q p i ≤ oneBound n p i b ∧ oneBound n p i b+fallSize p i ≤ b+riseCap n p i := by
  have hl := riseCap_balance hp (by omega : 3 ≤ i) he
  have hh := nextBound_le hp hi hb he
  constructor
  · exact gate_lower hp (by omega) (le_min hh (by omega))
  have hv := (gate_le p i (min (nextBound n p i b) (b+riseCap n p i-fallSize p i))).trans
    (min_le_right ..)
  unfold oneBound
  omega

theorem bothBounds_upper (hp : 1 < p) (hx : 3 ≤ x) (hb : Q p x ≤ b)
    (he : ¬Earlier n) (w : ℕ) :
    Q p (x+w) ≤ bothBounds n p x b w ∧
    bothBounds n p x b w + accumulated (fallSize p) x w ≤
      b + accumulated (riseCap n p) x w := by
  induction w with
  | zero => simpa only [bothBounds,accumulated,Finset.range_zero,Finset.sum_empty,
      Nat.add_zero,le_refl,and_true] using hb
  | succ w ih =>
    have hu := oneBound_upper hp (by omega : 4 ≤ x+w+1)
      (by rw [Nat.add_sub_cancel];exact ih.1 : Q p (x+w+1-1) ≤ bothBounds n p x b w) he
    rw [bothBounds,←Nat.add_assoc]
    unfold accumulated at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact ⟨hu.1,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.oneBound_upper
#print axioms A211384Rounding.LastFall.bothBounds_upper
