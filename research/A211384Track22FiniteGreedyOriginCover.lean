import A211384Track22FiniteGreedyOriginCheap

/-!
# Width of the remaining greedy increments after arbitrary cancellation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginIndependent (l : Finset Nat) :=
  ∀ i∈l,∀ j∈l,i≠j → ¬i∣j

def OriginThin (p z d b s : Nat) :=
  ∀ l, l⊆originActive p z d b → OriginIndependent l → l.card≤s

theorem origin_active_large (hp : 0<p) (hz : 0<z)
    (hi : i∈originActive p z d (Nat.lcmUpto b)) :
    CornerIndex z i ∧ b<multiplier (p*i) ∧ ¬a (p*i)∣a z := by
  have hi' := origin_active_row hz hi
  refine ⟨hi',?_,fun hd=>origin_active_no_cover hp hz hi (Nat.dvd_mul_right_of_dvd hd _)⟩
  exact Nat.lt_of_not_ge fun he=>(Finset.mem_filter.mp hi).2
    (Nat.dvd_trans (Nat.gcd_dvd_right ..) (tie_lcm_dvd
      (mul_pos_of_step (Nat.mul_pos hp hi'.1)) he))

theorem origin_thin (hp : 0<p) (hz : 0<z) (h : ¬OriginWide p z b s) (d : Nat) :
    OriginThin p z d (Nat.lcmUpto b) s := by
  intro l hl he
  exact Nat.le_of_not_lt (fun h₁=>h ⟨l,h₁,
    fun _ hi=>origin_active_large hp hz (hl hi),he⟩)

theorem origin_maxima_independent (l : Finset Nat) :
    OriginIndependent (originMaxima l) := by
  intro i hi j hj he hd
  exact he ((Finset.mem_filter.mp hi).2 j (Finset.mem_filter.mp hj).1 hd)

theorem OriginThin.deep (h : OriginThin p z d b s) (k : Nat) :
    (originMaxima (originDeep p z d b k)).card≤s :=
  h _ (fun _ hi=>(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
    (origin_maxima_independent _)

theorem origin_active_nonunit (hp : 0<p) (hz : 0<z) (ha : a p∣a z*d)
    (hi : i∈originActive p z d b) : 1< i := by
  have hi' := (origin_active_row hz hi).1
  by_contra! hv
  have he : i=1 := by omega
  apply origin_active_no_cover hp hz hi
  rwa [he,Nat.mul_one]

end A211384Rounding
#print axioms A211384Rounding.origin_active_large
#print axioms A211384Rounding.origin_thin
#print axioms A211384Rounding.OriginThin.deep
