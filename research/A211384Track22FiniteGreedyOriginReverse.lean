import A211384Track22FiniteGreedyOriginRawResult

/-!
# Private product excess always yields a marked row of actual earlier losses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginPrivateLoss (p z b d k : Nat) (l : Finset Nat) :=
  ∀ i∈l,originWeight z d k i*(∏ j∈originPrivate (originRows p) l i,originRawHigh b p j) <
    ∏ j∈originPrivate (originRows p) l i,originRawLow b p j

def OriginSharedGain (p z b d k : Nat) (l : Finset Nat) :=
  ∀ i∈l,originWeight z d k i*(∏ j∈originOverlap (originRows p) l i,originRawLow b p j) <
    ∏ j∈originOverlap (originRows p) l i,originRawHigh b p j

theorem origin_raw_bigger {l : Finset Nat} {A B : Nat→Nat}
    (hh : (∏ j∈l,originRaw b (A j))<(∏ j∈l,originRaw b (B j))) :
    ∃ u∈l,b<multiplier (B u) ∧ multiplier (A u)<multiplier (B u) := by
  have hv : ∃ u∈l,originRaw b (A u)<originRaw b (B u) := by
    by_contra! he
    exact Nat.not_le_of_gt hh (Finset.prod_le_prod (fun _ _=>Nat.zero_le _) he)
  obtain ⟨u,hu,hh⟩ := hv
  have ht := origin_raw_pos b (A u)
  unfold originRaw at ht hh
  have hw : b<multiplier (B u) := by
    by_contra he
    rw [if_neg he] at hh
    omega
  refine ⟨u,hu,hw,?_⟩
  rw [if_pos hw] at hh
  by_cases he : b<multiplier (A u)
  · rwa [if_pos he] at hh
  omega

theorem OriginPrivateLoss.trace (h : OriginPrivateLoss p z b d k l)
    (hp : IsPrime p) (hz : 0<z) (hd : 0<d) (hl : l⊆originCaps p z) (hh : 2≤l.card) :
    OriginRawTrace p z b d k l := by
  refine ⟨hl,hh,?_,fun _ hi _ hj hne _ _ hu hv=>origin_raw_exclusive hp hz hl hi hj hne
    hu.1 (Finset.mem_sdiff.mp hv.1).1⟩
  intro i hi
  obtain ⟨⟨hi',hr⟩,he⟩ := (origin_caps_iff hz).mp (hl hi)
  have hv : 0<originWeight z d k i := Nat.mul_pos hd (Nat.pow_pos (Nat.zero_lt_of_lt hr.large))
  have hw := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hv) (h i hi)
  obtain ⟨u,hu,ha,hb⟩ := origin_raw_bigger (A:=fun u=>p*(p*u)) (B:=fun u=>p*u) hw
  have hx := (Finset.mem_sdiff.mp hu).1
  have ht := ((origin_rows_iff hi'.1).mp hx).1
  have hy := ((origin_rows_iff hz).mp (origin_rows_child hz hi'.2.2 he hp hx)).2
  exact ⟨u,⟨hu,origin_rows_pos hx,ht,lt_of_le_of_lt (Nat.le_of_dvd hi'.1 ht) hi'.2.1,
    hy,ha,hb⟩,h i hi⟩

end A211384Rounding
#print axioms A211384Rounding.OriginPrivateLoss.trace
