import A211384Track22FiniteGreedyOriginTollSupply

/-!
# Private valuation levels are the exact product of their first private suppliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originBlock (q i : Nat) := (q*i).divisors
def originBack (q : Nat) (l : Finset Nat) (i : Nat) := (l.erase i).lcm (originLeaf q)
def originTill (q : Nat) (l : Finset Nat) (i : Nat) := originPrivate (originBlock q) l i

theorem origin_till_iff (hq : 0<q) (hl : ∀ j∈l,0<j) (hi : i∈l) :
    u∈originTill q l i ↔ u∣q*i ∧ ∀ j∈l,j≠i → ¬u∣q*j := by
  simp only [originTill,originPrivate,originBlock,Finset.mem_sdiff,Nat.mem_divisors,
    Finset.mem_biUnion,Finset.mem_erase]
  constructor
  · exact fun h=>⟨h.1.1,fun j hj hn hu=>h.2 ⟨j,⟨hn,hj⟩,hu,(Nat.mul_pos hq (hl j hj)).ne'⟩⟩
  rintro ⟨h,he⟩
  refine ⟨⟨h,(Nat.mul_pos hq (hl i hi)).ne'⟩,?_⟩
  rintro ⟨j,⟨hn,hj⟩,hu,_⟩
  exact he j hj hn hu

theorem origin_till_miss (hq : 0<q) (hl : ∀ j∈l,0<j) (hi : i∈l)
    (hd : u∣q*i) (hn : u∉originTill q l i) : a u∣originBack q l i := by
  rw [origin_till_iff hq hl hi] at hn
  push Not at hn
  obtain ⟨j,hj,he,hu⟩ := hn hd
  exact Nat.dvd_trans (divides hu) (Finset.dvd_lcm
    (f:=originLeaf q) (Finset.mem_erase.mpr ⟨he,hj⟩))

def originTillShare (q : Nat) (l : Finset Nat) (i : Nat) :=
  originAssign (originTill q l i) (originAfter (originBack q l i))

theorem origin_till_total (hq : 0<q) (hl : ∀ j∈l,0<j) (hi : i∈l) :
    (∏ u∈originTill q l i,originTillShare q l i u)=originDelta (originLeaf q) l i := by
  have hx := Nat.mul_pos hq (hl i hi)
  have hu : ∀ u∈originTill q l i,0<u :=
    fun _ hv=>Nat.pos_of_dvd_of_pos ((origin_till_iff hq hl hi).mp hv).1 hx
  rw [originTillShare,origin_assign_all (D:=originAfter (originBack q l i)) (fun _ hv=>Nat.pos_of_dvd_of_pos
    (residual_dvd ..) (positive (hu _ hv)))]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro u hv
    exact corner_restrict (positive (hu _ hv)) (positive hx)
      (divides ((origin_till_iff hq hl hi).mp hv).1) (Nat.dvd_refl _)
  by_cases he : q*i∈originTill q l i
  · exact Finset.dvd_lcm he
  have hm := origin_till_miss hq hl hi (Nat.dvd_refl _) he
  exact Nat.dvd_trans ((residual_spec (positive hx)).mpr (by rw [Nat.one_mul];exact hm)) (one_dvd _)

end A211384Rounding
#print axioms A211384Rounding.origin_till_total
#print axioms A211384Rounding.origin_till_iff
