import A211384Track22FiniteReturnOddBound

/-!
# The actual greedy quotient update on the prefix
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The exact next quotient determined by the candidate previous quotient
and by terms already known at the lower indices. -/
def returnNextQuot (f : Nat → Nat) (j u : Nat) :=
  let o := afterGrid (u*f (j-1)) (returnOddMod f j)
  afterGrid o (returnPrefixPitch f j*f j)/f j

theorem return_next_quot {f : Nat → Nat} (hj : 3≤j)
    (hh : ∀ d, 1≤d → d≤j → f d=a d) :
    returnNextQuot f j (Q 2 (j-1))=Q 2 j := by
  unfold returnNextQuot
  rw [return_prefix_pitch (by omega) hh, return_odd_mod (by omega) hh,
    hh (j-1) (by omega) (by omega), hh j (by omega) (by omega),
    quot,pitch (by decide) (by omega)]
  have ht {n : Nat} (h : 3≤n) : afterGrid (a (n-1)) (modulus n)=a n := by
    rw [afterGrid,roundTo,←Nat.succ_mul,←recurrence h]
  dsimp
  rw [show 2*(j-1)=2*j-1-1 by omega,ht (by omega),ht (by omega)]
  rfl

/-- Only multiples of the preceding pitch that the exact greedy step sends
to a nondecreasing quotient within the cap can occur. -/
def returnGreedyCap (f : Nat → Nat) (j k : Nat) :=
  Nat.findGreatest (fun u=>returnPrefixPitch f (j-1)∣u ∧ u≤returnNextQuot f j u ∧
    returnNextQuot f j u≤k) (returnOddCap f j k)

theorem return_greedy_cap {f : Nat → Nat} (hj : 4≤j)
    (hh : ∀ d, 1≤d → d≤j → f d=a d)
    (hl : Q 2 (j-1)≤Q 2 j) (hu : Q 2 j≤k) :
    Q 2 (j-1)≤returnGreedyCap f j k := by
  apply Nat.le_findGreatest
  · simpa only [returnOddBack] using
      return_odd_bound (f:=f) (w:=1) (j:=j) (by omega) hh
        (fun i h₁ h₂=>by rw [show i=j-1 by omega,Nat.sub_add_cancel (by omega)];exact hl) hu
  rw [return_next_quot (by omega) hh,return_prefix_pitch (by omega)
    (show ∀d, 1≤d → d≤j-1 → f d=a d from fun d hd hv=>hh _ hd (by omega))]
  exact ⟨pitch_dvd (by decide) (by omega),hl,hu⟩

end A211384Rounding
#print axioms A211384Rounding.return_next_quot
#print axioms A211384Rounding.return_greedy_cap
