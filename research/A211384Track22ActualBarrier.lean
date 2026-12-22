import A211384Track22ActualPower

/-!
# The exact cost of crossing several levels together
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def extra (n p y u k : ℕ) :=
  max (a p) (toll n p (y-k) (roof p y u (k+1)))

theorem change_cost (he : ¬ Earlier n) (hp : 1 < p) (hk : k+2 < y)
    (hh : 0 < change p y u k) :
    change p y u k * a (y-k) + extra n p y u k ≤
      roof p y u (k+1) * (a (y-k) - a (y-k-1)) := by
  obtain ⟨h₁,h₂,_⟩ := change_spec (by omega) hh
  have hi : 3 ≤ y-k := by omega
  have ha := cost (by omega : 0 < p) hi h₂ h₁
  have hb := (toll_upper he hp hi h₂).trans (Nat.mul_le_mul_right _ h₁)
  have hc := Nat.mul_le_mul_left (roof p y u (k+1)) (term_mono (Nat.sub_le (y-k) 1))
  have hd := congrArg (· * a (y-k)) (change_eq p y u k)
  rw [Nat.add_mul] at hd
  rw [Nat.mul_sub,extra]
  omega

/-- Upper bound using only the starting level and a single unscaled step. -/
def budget (p i u : ℕ) :=
  (u * (a i - a (i-1)) - a p) / a i

theorem change_bound (hp : 0 < p) (hk : k+2 < y) :
    change p y u k ≤ budget p (y-k) u := by
  by_cases hh : 0 < change p y u k
  · obtain ⟨h₁,h₂,_⟩ := change_spec (by omega) hh
    have ha := cost hp (by omega) h₂ h₁
    have hb := Nat.mul_le_mul_right (a (y-k) - a (y-k-1)) (roof_le p y u (k+1))
    rw [Nat.mul_sub (roof ..)] at hb
    have hd := congrArg (· * a (y-k)) (change_eq p y u k)
    rw [Nat.add_mul] at hd
    have hc := Nat.mul_le_mul_left (roof p y u (k+1)) (term_mono (Nat.sub_le (y-k) 1))
    apply (Nat.le_div_iff_mul_le (positive (by omega : 0 < y-k))).mpr
    omega
  omega

theorem budget_lt (hi : 1 < i) (hu : 0 < u) : budget p i u < u := by
  apply (Nat.div_lt_iff_lt_mul (positive (by omega : 0 < i))).mpr
  have ha := positive (by omega : 0 < i-1)
  have hb := positive (by omega : 0 < i)
  have hh := Nat.mul_lt_mul_of_pos_left (show a i-a (i-1) < a i by omega) hu
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.change_cost
#print axioms A211384Rounding.LastFall.change_bound
#print axioms A211384Rounding.LastFall.budget_lt
