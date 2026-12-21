import A211384Track22FiniteGreedyOriginReverse

/-!
# All selected rows share a multiplier rising in the reverse direction with at least one other row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginRawRise (p z b : Nat) (l : Finset Nat) (i u : Nat) :=
  0<u ∧ u∣i ∧ u<z ∧ ¬p∣z/u ∧ b<multiplier (p*(p*u)) ∧
    multiplier (p*u)<multiplier (p*(p*u)) ∧ ∃ j∈l,j≠i ∧ u∣j

theorem OriginSharedGain.rise (h : OriginSharedGain p z b d k l)
    (hp : IsPrime p) (hz : 0<z) (hd : 0<d) (hl : l⊆originCaps p z) (hi : i∈l) :
    ∃ u,OriginRawRise p z b l i u := by
  obtain ⟨⟨hi',hr⟩,he⟩ := (origin_caps_iff hz).mp (hl hi)
  have hv : 0<originWeight z d k i := Nat.mul_pos hd (Nat.pow_pos (Nat.zero_lt_of_lt hr.large))
  have hw := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hv) (h i hi)
  obtain ⟨u,hu,ha,hb⟩ := origin_raw_bigger (B:=fun u=>p*(p*u)) (A:=fun u=>p*u) hw
  obtain ⟨hx,hu'⟩ := Finset.mem_inter.mp hu
  obtain ⟨j,hj,hj'⟩ := Finset.mem_biUnion.mp hu'
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  have ht := ((origin_rows_iff hi'.1).mp hx).1
  have hy := ((origin_rows_iff hz).mp (origin_rows_child hz hi'.2.2 he hp hx)).2
  exact ⟨u,origin_rows_pos hx,ht,lt_of_le_of_lt (Nat.le_of_dvd hi'.1 ht) hi'.2.1,
    hy,ha,hb,j,hj,hne,((origin_rows_iff ((origin_caps_iff hz).mp (hl hj)).1.1.1).mp hj').1⟩

theorem OriginSharedGain.width (h : OriginSharedGain p z b d k l)
    (hp : IsPrime p) (hz : 0<z) (hd : 0<d) (hl : l⊆originCaps p z) (hh : l.Nonempty) :
    2≤l.card := by
  obtain ⟨i,hi⟩ := hh
  obtain ⟨_,_,_,_,_,_,_,j,hj,hne,_⟩ := h.rise hp hz hd hl hi
  exact Finset.one_lt_card.mpr ⟨j,hj,i,hi,hne⟩

def OriginReverse (p z b d k : Nat) (l : Finset Nat) :=
  OriginRawTrace p z b d k l ∧ OriginSharedGain p z b d k l ∧
    ∀ i∈l,∃ u,OriginRawRise p z b l i u

end A211384Rounding
#print axioms A211384Rounding.OriginSharedGain.rise
#print axioms A211384Rounding.OriginSharedGain.width
