import A211384Track22FiniteGreedyOriginOutsideRoute

/-!
# The meet at a fixed deletion comes only from incomparable multipliers on opposite sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {D : Nat→Nat}

def originOutsideBase (p z i : Nat) :=
  ((originCaps p z).erase i).biUnion (fun j=>(p*j).divisors \ (p*i).divisors)

def originOutsideTop (p i : Nat) := (p*p*i).divisors \ (p*i).divisors

def originOutsideCost (D : Nat→Nat) (p z i : Nat) :=
  ∏ u∈originOutsideBase p z i,∏ v∈originOutsideTop p i,Nat.gcd (D u) (D v)

theorem origin_outside_base (hp : 0<p) (hz : 0<z) (hi : i∈originCaps p z)
    (hu : u∈originOutsideBase p z i) :
    u∈(p*z).properDivisors ∧ ¬u∣p*i ∧ ∃ j∈originCaps p z,j≠i ∧ u∣p*j := by
  obtain ⟨j,hj,hh⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨he,hj⟩ := Finset.mem_erase.mp hj
  obtain ⟨hd,hm⟩ := Finset.mem_sdiff.mp hh
  have hd' := (Nat.mem_divisors.mp hd).1
  have hv := ((origin_caps_iff hz).mp hj).1.1
  exact ⟨Nat.mem_properDivisors.mpr ⟨Nat.dvd_trans hd' (Nat.mul_dvd_mul_left _ hv.2.2),
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos hp hv.1) hd') (Nat.mul_lt_mul_of_pos_left hv.2.1 hp)⟩,
    fun h=>hm (Nat.mem_divisors.mpr ⟨h,(Nat.mul_pos hp
      ((origin_caps_iff hz).mp hi).1.1.1).ne'⟩),j,hj,he,hd'⟩

theorem origin_outside_top (hp : IsPrime p) (hz : 0<z) (hi : i∈originCaps p z)
    (hv : v∈originOutsideTop p i) :
    v∈(p*p*z).properDivisors ∧ ¬v∣p*z ∧ v∣p*p*i := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have ht := Nat.mul_pos hp' hp'
  have hh := ((origin_caps_iff hz).mp hi).1.1
  obtain ⟨hd,he⟩ := Finset.mem_sdiff.mp hv
  have hd' := (Nat.mem_divisors.mp hd).1
  exact ⟨Nat.mem_properDivisors.mpr ⟨Nat.dvd_trans hd' (Nat.mul_dvd_mul_left _ hh.2.2),
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos ht hh.1) hd') (Nat.mul_lt_mul_of_pos_left hh.2.1 ht)⟩,
    fun h=>he (Nat.mem_divisors.mpr ⟨origin_edge_old hp hz hi hd' h,
      (Nat.mul_pos hp' hh.1).ne'⟩),hd'⟩

theorem origin_outside_pair (hp : IsPrime p) (hz : 0<z) (hi : i∈originCaps p z)
    (hu : u∈originOutsideBase p z i) (hv : v∈originOutsideTop p i) :
    ¬u∣v ∧ ¬v∣u := by
  have h₁ := origin_outside_base (Nat.zero_lt_of_lt hp.large) hz hi hu
  have h₂ := origin_outside_top hp hz hi hv
  have hd := (Nat.mem_properDivisors.mp h₁.1).1
  exact ⟨fun h=>h₁.2.1 (origin_edge_old hp hz hi (Nat.dvd_trans h h₂.2.2) hd),
    fun h=>h₂.2.1 (Nat.dvd_trans h hd)⟩

end A211384Rounding
#print axioms A211384Rounding.origin_outside_pair
#print axioms A211384Rounding.origin_outside_top
#print axioms A211384Rounding.origin_outside_base
