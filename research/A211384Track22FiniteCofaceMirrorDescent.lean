import A211384Track22FiniteCofaceMirrorTrace

/-!
# Testing earlier gains after two prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem MirrorTrace.pair (h : MirrorTrace p z d l) (hp : IsPrime p)
    (hm : ¬OriginAnyCollision p z b) (hr : r∈l)
    (ha : c*mirrorAllowance b (p*p*z)^4≤tailWeight z r) (hc : 0<c) :
    ∃ s∈l,s≠r ∧ z=r*s*Nat.gcd (z/r) (z/s) ∧
      ¬riseNum p p (Nat.gcd (z/r) (z/s))∣c := by
  by_contra! hh
  have hl : mirrorLayer p z r l∣c := by
    apply Finset.lcm_dvd
    intro s hs
    obtain ⟨hne,hs'⟩ := Finset.mem_erase.mp hs
    exact hh s hs' hne (mirror_intersection hp (h.2.1 hr) (h.2.1 hs') hne.symm).2.2
  exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_right _
    (Nat.le_of_dvd hc hl)) ha) (h.smaller hp hm hr)

theorem Peak.mirror_descent (h : Peak p p z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hu : 16≤jointBits z) (hd : 0<d) (hd' : d≤z^tailGoal z)
    (hm : ¬OriginAnyCollision p z b)
    (ht : ∀ l,MirrorTrace p z d l → ∃ r∈l, ∃ c,0<c ∧
      c*mirrorAllowance b (p*p*z)^4≤tailWeight z r ∧
      ∀ s∈l,s≠r → z=r*s*Nat.gcd (z/r) (z/s) → riseNum p p (Nat.gcd (z/r) (z/s))∣c) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨l,hl⟩ := h.mirror_trace hz hs hf hh hc hu hd hd'
  obtain ⟨r,hr,c,hc',ha,hg⟩ := ht l hl
  obtain ⟨s,hs',hne,he,hv⟩ := hl.pair h.pair.left hm hr ha hc'
  exact hv (hg s hs' hne he)

end A211384Rounding
#print axioms A211384Rounding.MirrorTrace.pair
#print axioms A211384Rounding.Peak.mirror_descent
