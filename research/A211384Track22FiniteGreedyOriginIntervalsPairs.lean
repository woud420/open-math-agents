import A211384Track22FiniteGreedyOriginIntervalsCost

/-!
# Designated incomparable pairs with the first index private to a specified deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originBandSlots (p q z : Nat) (l : Finset Nat) (i : Nat) :=
  ((p*i).divisors ×ˢ (p*q*z).properDivisors).filter
    (fun v=> (∀ j∈l,j≠i → ¬v.1∣p*j) ∧ ¬v.1∣v.2 ∧ ¬v.2∣v.1)

def originBandPairs (p q z : Nat) (l : Finset Nat) (i : Nat) :=
  originBandSlots p q z l i ∪ originBandSlots q p z l i

theorem origin_slots_pos (hpq : 0<p*q*z) (hi : 0< i) :
    ∀ v∈originBandSlots p q z l i,0<v.1 ∧ 0<v.2 := by
  intro v hv
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hv).1
  exact ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h₁).1 (Nat.mul_pos
    (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hpq)) hi),
    Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp h₂).1 hpq⟩

theorem origin_band_pairs (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : 0< i) :
    ∀ v∈originBandPairs p q z l i,0<v.1 ∧ 0<v.2 := by
  intro v hv
  rcases Finset.mem_union.mp hv with h|h
  · exact origin_slots_pos (Nat.mul_pos (Nat.mul_pos hp hq) hz) hi v h
  exact origin_slots_pos (Nat.mul_pos (Nat.mul_pos hq hp) hz) hi v h

theorem origin_band_enter (hp : 0<p) (hq : 0<q) (hz : 0<z) (hl : l⊆primeRows z)
    (hi : i∈l) (hu : u∣p*i) (he : ∀ j∈l,j≠i → ¬u∣p*j)
    (hv : v∣q*i ∨ ∃ j∈l,j≠i ∧ v∣p*q*j)
    (h₁ : ¬u∣v) (h₂ : ¬v∣u) : (u,v)∈originBandSlots p q z l i := by
  have hx := ((prime_rows_iff hz).mp (hl hi)).1
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨hu,(Nat.mul_pos hp hx.1).ne'⟩,Nat.mem_properDivisors.mpr ?_⟩,he,h₁,h₂⟩
  rcases hv with hv|⟨j,hj,_,hv⟩
  · exact ⟨Nat.dvd_trans hv (Nat.mul_dvd_mul (Nat.dvd_mul_left ..) hx.2.2),
      lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos hq hx.1) hv)
        (Nat.mul_lt_mul_of_le_of_lt (Nat.le_mul_of_pos_left _ hp) hx.2.1 (Nat.mul_pos hp hq))⟩
  have hy := ((prime_rows_iff hz).mp (hl hj)).1
  exact ⟨Nat.dvd_trans hv (Nat.mul_dvd_mul_left _ hy.2.2),
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hp hq) hy.1) hv)
      (Nat.mul_lt_mul_of_pos_left hy.2.1 (Nat.mul_pos hp hq))⟩

end A211384Rounding
#print axioms A211384Rounding.origin_band_enter
#print axioms A211384Rounding.origin_band_pairs
