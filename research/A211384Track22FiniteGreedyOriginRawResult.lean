import A211384Track22FiniteGreedyOriginRawRate

/-!
# Two or more incomparable private drops among actual large greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginRawDrop (p z b : Nat) (l : Finset Nat) (i u : Nat) :=
  u∈originPrivate (originRows p) l i ∧ 0<u ∧ u∣i ∧ u<z ∧ ¬p∣z/u ∧
    b<multiplier (p*u) ∧ multiplier (p*(p*u))<multiplier (p*u)

def OriginRawTrace (p z b d k : Nat) (l : Finset Nat) :=
  l⊆originCaps p z ∧ 2≤l.card ∧
    (∀ i∈l,∃ u,OriginRawDrop p z b l i u ∧
      originWeight z d k i*(∏ j∈originPrivate (originRows p) l i,originRawHigh b p j) <
        ∏ j∈originPrivate (originRows p) l i,originRawLow b p j) ∧
    (∀ i∈l,∀ j∈l,i≠j → ∀ u v,OriginRawDrop p z b l i u → OriginRawDrop p z b l j v → ¬u∣v)

theorem OriginRawSet.trace (h : OriginRawSet p z b d k l)
    (hp : IsPrime p) (hz : 0<z) (hd : 0<d) : OriginRawTrace p z b d k l := by
  refine ⟨h.1,h.2.1,?_,fun _ hi _ hj hne _ _ hu hv=>origin_raw_exclusive hp hz h.1 hi hj hne
    hu.1 (Finset.mem_sdiff.mp hv.1).1⟩
  intro i hi
  obtain ⟨⟨hi',hr⟩,he⟩ := (origin_caps_iff hz).mp (h.1 hi)
  have hv : 0<originWeight z d k i := Nat.mul_pos hd (Nat.pow_pos (Nat.zero_lt_of_lt hr.large))
  obtain ⟨u,hu,hl,_,hm⟩ := h.drop hi (c:=1) (by rw [Nat.one_pow];exact hv) (by decide)
  have hx := (Finset.mem_sdiff.mp hu).1
  have hw := ((origin_rows_iff hi'.1).mp hx).1
  have hh := ((origin_rows_iff hz).mp (origin_rows_child hz hi'.2.2 he hp hx)).2
  exact ⟨u,⟨hu,origin_rows_pos hx,hw,lt_of_le_of_lt (Nat.le_of_dvd hi'.1 hw) hi'.2.1,
    hh,hl,hm⟩,h.private_ratio hi⟩

theorem Peak.origin_raw_descent (h : Peak p p z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hb : 72≤jointBits z) (hp : p≤z) (hk : (2*z^k)^2≤a (z-1))
    (hm : originRawBill (p*p*z) (originRateCut z)^16≤a (z-1))
    (he : ∀ l,¬OriginRawTrace p z (originRateCut z) (originRate z) k l) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨l,hl⟩ := h.origin_raw_rate hz hn hs hf hh hb hp hk hm
  exact he l (hl.trace h.pair.left (Nat.zero_lt_of_lt h.base) (Nat.two_pow_pos _))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_raw_descent
#print axioms A211384Rounding.OriginRawSet.trace
