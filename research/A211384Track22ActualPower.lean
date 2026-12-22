import A211384Track22ActualLevel

/-!
# Counting disjoint sets of quotient levels
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

/-- Suffix maximum, capped at the initial quantity u. -/
def roof (p y u : ℕ) : ℕ → ℕ
  | 0 => min u (Q p y)
  | k+1 => max (roof p y u k) (min u (Q p (y-(k+1))))

theorem roof_le (p y u k : ℕ) : roof p y u k ≤ u := by
  induction k with
  | zero => exact min_le_left _ _
  | succ k ih => exact max_le ih (min_le_left _ _)

theorem roof_mono (p y u k : ℕ) : roof p y u k ≤ roof p y u (k+1) :=
  le_max_left ..

theorem roof_contains (hk : k ≤ y) (ht : y-k ≤ t) (hl : t ≤ y) :
    min u (Q p t) ≤ roof p y u k := by
  induction k with
  | zero =>
    obtain rfl : t=y := by omega
    exact Nat.le_refl _
  | succ k ih =>
    by_cases h : y-k ≤ t
    · exact (ih (by omega) h).trans (roof_mono ..)
    rw [show t=y-(k+1) by omega,roof]
    exact le_max_right ..

theorem roof_top (hk : k ≤ y) (ht : y-k ≤ t) (hl : t ≤ y) (hh : u ≤ Q p t) :
    roof p y u k = u := by
  have := roof_contains (p:=p) (u:=u) hk ht hl
  rw [min_eq_left hh] at this
  exact Nat.le_antisymm (roof_le ..) this

def change (p y u k : ℕ) := roof p y u (k+1)-roof p y u k

theorem change_eq (p y u k : ℕ) :
    roof p y u k + change p y u k = roof p y u (k+1) := by
  unfold change
  exact Nat.add_sub_of_le (roof_mono ..)

theorem change_spec (hk : k+1 < y) (hh : 0 < change p y u k) :
    Q p (y-k) ≤ roof p y u k ∧
    roof p y u (k+1) ≤ Q p (y-k-1) ∧
    Exit p y (roof p y u (k+1)) (y-k) := by
  have hl : roof p y u k < roof p y u (k+1) := by
    have h := change_eq p y u k
    omega
  have hu := roof_le p y u (k+1)
  have hv : roof p y u (k+1) ≤ Q p (y-k-1) := by
    rw [roof] at hl ⊢
    rw [Nat.sub_sub]
    omega
  have hf (t) (ht : y-k ≤ t) (hy : t ≤ y) : Q p t ≤ roof p y u k := by
    have := roof_contains (p:=p) (u:=u) (by omega : k ≤ y) ht hy
    omega
  exact ⟨hf _ (Nat.le_refl _) (by omega),hv,
    ⟨by omega,by omega,hv,fun t ht hy => Nat.lt_of_le_of_lt (hf t ht hy) hl⟩⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.roof_contains
#print axioms A211384Rounding.LastFall.roof_top
#print axioms A211384Rounding.LastFall.change_eq
#print axioms A211384Rounding.LastFall.change_spec
