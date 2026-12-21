import A211384Track22Grid
import A211384Track22Cut

/-!
# An exact reverse recurrence for a strict upper bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_reverse_step (hn : 3≤n) (b : Nat) :
    a n<b ↔ a (n-1)<roundTo (b-1) (modulus n) := by
  have h₀ := gap (by omega : n-1≤n)
  have h₁ : a n=afterGrid (a (n-1)) (modulus n) := by
    rw [afterGrid,roundTo,←Nat.succ_mul,←recurrence hn]
  have h₂ := (after_spec (u:=a (n-1)) (modulus_pos n)).2.2
    (roundTo (b-1) (modulus n)) (Nat.dvd_mul_left ..)
  rw [←h₁,round_ge (modulus_dvd hn)] at h₂
  omega

def orbitReverse (D : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, b => b
  | w+1, n, b => orbitReverse D w (n-1) (roundTo (b-1) (D n))

theorem orbit_reverse_iff {D : Nat → Nat} (hn : w+2≤n)
    (hd : ∀ j,n-w<j → j≤n → D j=modulus j) (b : Nat) :
    a n<b ↔ a (n-w)<orbitReverse D w n b := by
  induction w generalizing n b with
  | zero => exact Iff.rfl
  | succ w ih =>
    rw [orbit_reverse_step (by omega),orbitReverse,hd n (by omega) (by omega),
      show n-(w+1)=n-1-w by omega]
    exact ih (by omega) (fun j hj hl=>hd _ (by omega) (by omega)) _

end A211384Rounding
#print axioms A211384Rounding.orbit_reverse_step
#print axioms A211384Rounding.orbit_reverse_iff
