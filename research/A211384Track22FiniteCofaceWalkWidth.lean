import A211384Track22FiniteCofaceWalkPrivate

/-!
# An antichain of earlier multiplier witnesses or descent
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def WalkWidth (p q z : Nat) :=
  ∀ (l : Finset Nat) (u i b n s : Nat), ReflectFamily p q z u l →
    z≤2^n → 2*(2+i)≤p → 3*((2+i)*(2+i))≤u → s<l.card →
    6^(i+1)*((Nat.lcmUpto b)^n*a (z-1)^(l.card-1))≤a (z-1)^(i+1) →
    OriginWide q z b s

theorem WalkLarge.width (h : WalkLarge p q z) (hz : 27≤z) (hi : IsPrime q) :
    WalkWidth p q z := by
  intro l u i b n s hL hn hp hu hl he
  have hv := fun r (hr : r∈l)=>h.private_factor hz hi hL hr hn (Nat.lcmUpto_pos b) hp hu he
  choose! g hg using hv
  exact reflect_private_wide hL (by omega) (Nat.zero_lt_of_lt hi.large) hg hl

theorem Peak.walk_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : ¬WalkWidth p q z) (hq : ¬WalkWidth q p z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  rcases h.walk_either hz hs hf hh with h'|h'
  · exact hp (h'.width hz h.pair.right)
  exact hq (h'.width hz h.pair.left)

end A211384Rounding
#print axioms A211384Rounding.WalkLarge.width
#print axioms A211384Rounding.Peak.walk_descent
