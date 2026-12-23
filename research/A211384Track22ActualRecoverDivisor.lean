import A211384Track22ActualRecoverJoint

/-!
# An interval test using the cost of every downward step
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

def fallSize (p i : ℕ) : ℕ := Q p (i-1) - Q p i

theorem riseCap_balance (hp : 1 < p) (hi : 3 ≤ i) (he : ¬ Earlier n) :
    Q p i + fallSize p i ≤ Q p (i-1) + riseCap n p i := by
  have hh := riseCap_bound hp hi he
  unfold fallSize
  omega

def accumulated (f : ℕ → ℕ) (x w : ℕ) : ℕ :=
  ∑ k ∈ range w, f (x+k+1)

theorem interval_balance (hp : 1 < p) (hx : 2 ≤ x) (he : ¬ Earlier n) (w : ℕ) :
    Q p (x+w) + accumulated (fallSize p) x w ≤ Q p x + accumulated (riseCap n p) x w := by
  induction w with
  | zero => simp [accumulated]
  | succ w ih =>
    have hh := riseCap_balance hp (show 3 ≤ x+w+1 by omega) he
    rw [Nat.add_sub_cancel] at hh
    unfold accumulated at *
    rw [sum_range_succ,sum_range_succ,show x+w.succ=x+w+1 by omega]
    omega

theorem interval_force (hp : 1 < p) (hx : 2 ≤ x) (hu : b ≤ Q p (x+w))
    (hs : Q p x + accumulated (riseCap n p) x w <
      b + accumulated (fallSize p) x w) : Earlier n := by
  by_contra he
  have := interval_balance hp hx he w
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.riseCap_balance
#print axioms A211384Rounding.LastFall.interval_balance
#print axioms A211384Rounding.LastFall.interval_force
