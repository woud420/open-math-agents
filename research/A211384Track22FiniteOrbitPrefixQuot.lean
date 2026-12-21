import A211384Track22FiniteOrbitPrefixSites
import A211384Track22FiniteReturnGreedyResult

/-!
# The binary starting quotient is determined by the known prefix
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitPrefixQuot (f : Nat → Nat) : Nat → Nat → Nat
  | j, 0 => f (2*j)/f j
  | j, w+1 => returnNextQuot f (j+w+1) (orbitPrefixQuot f j w)

theorem orbit_prefix_quot {f : Nat → Nat} (hj : 2≤j)
    (hf : ∀ d, 1≤d → d≤max (2*j) (j+w) → f d=a d) :
    orbitPrefixQuot f j w=Q 2 (j+w) := by
  induction w with
  | zero =>
    rw [orbitPrefixQuot,hf _ (by omega) (by omega),hf j (by omega) (by omega)]
    rfl
  | succ w ih =>
    rw [orbitPrefixQuot,ih (fun d hd hl=>hf _ hd (by omega))]
    exact return_next_quot (by omega) (fun d hd hl=>hf _ hd (by omega))

def orbitPrefixStart (f : Nat → Nat) (q z : Nat) :=
  let j := (q*z-1)/2
  orbitPrefixQuot f j (q*(z-1)-j)

theorem orbit_prefix_start {f : Nat → Nat} (hz : 26≤z) (hq : 1<q)
    (hf : ∀ d,1≤d → d<q*z → f d=a d) :
    orbitPrefixStart f q z=Q 2 (q*(z-1)) := by
  have hh := Nat.mul_le_mul_left q hz
  have he : q*(z-1)+q=q*z := by rw [Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (by omega)]
  unfold orbitPrefixStart
  dsimp only
  rw [orbit_prefix_quot (by omega) (fun d hd hl=>hf _ hd (by omega)),
    Nat.add_sub_of_le (by omega)]

end A211384Rounding
#print axioms A211384Rounding.orbit_prefix_quot
#print axioms A211384Rounding.orbit_prefix_start
