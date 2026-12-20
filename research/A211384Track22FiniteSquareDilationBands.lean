import A211384Track22FiniteSquareDilationPrice

/-!
# Covering all charged increases by short intervals
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


def bandHeavy (N W d R : ℕ) :=
  (Icc 1 N).filter fun i=> 2*a i^R≤a (i+d)^R ∧ i+d≤W

theorem band_count (hd : 0<d) :
    #(bandHeavy N W d R)≤d*(R*Nat.log 2 (a W)+R) := by
  let s := fun b=>(bandHeavy N W d R).filter fun i=>i%d=b
  have ht (b) (_ : b∈range d) : #(s b)≤R*Nat.log 2 (a W)+R := by
    apply dilation_count (f:=fun i=>i) (g:=fun i=>i+d)
    · intro i hi
      obtain ⟨hi,_⟩ := mem_filter.mp hi
      obtain ⟨hi,hh,hk⟩ := mem_filter.mp hi
      exact ⟨(mem_Icc.mp hi).1,hk,hh⟩
    intro i hi j hj hh
    have ha := (mem_filter.mp hi).2
    have hb := (mem_filter.mp hj).2
    have hv := Nat.div_add_mod i d
    have hu := Nat.div_add_mod j d
    have h₁ : i/d<j/d := by
      apply Nat.lt_of_mul_lt_mul_left (a:=d)
      omega
    have h₂ := Nat.mul_le_mul_left d h₁
    rw [Nat.mul_succ] at h₂
    change i+d≤j
    omega
  have hh : bandHeavy N W d R⊆(range d).biUnion s :=
    fun i hi=>mem_biUnion.mpr ⟨i%d,mem_range.mpr (Nat.mod_lt _ hd),mem_filter.mpr ⟨hi,rfl⟩⟩
  exact Nat.le_trans (card_le_card hh) (by simpa only [card_range] using card_biUnion_le_card_mul (range d) s _ ht)

def scaledHeavy (N W k R : ℕ) :=
  (Icc 3 N).filter fun p=> 2*a (k*(p-1))^R≤a (k*p)^R ∧ k*p≤W

theorem scaled_count (hk : 0<k) :
    #(scaledHeavy N W k R)≤R*Nat.log 2 (a W)+R := by
  apply dilation_count (f:=fun p=>k*(p-1)) (g:=fun p=>k*p)
  · intro p hp
    obtain ⟨hp,hh,hk'⟩ := mem_filter.mp hp
    have := (mem_Icc.mp hp).1
    exact ⟨Nat.mul_pos hk (by omega),hk',hh⟩
  intro p _ q _ hh
  exact Nat.mul_le_mul_left k (by omega)

def scaledUnion (N W M R : ℕ) :=
  (Icc 1 (2*M)).biUnion fun k=>scaledHeavy N W k R

theorem scaled_union_count :
    #(scaledUnion N W M R)≤2*M*(R*Nat.log 2 (a W)+R) := by
  have := card_biUnion_le_card_mul (Icc 1 (2*M)) (fun k=>scaledHeavy N W k R)
    (R*Nat.log 2 (a W)+R) (fun k hk=>scaled_count (mem_Icc.mp hk).1)
  simpa only [scaledUnion,Nat.card_Icc,Nat.add_sub_cancel] using this

end A211384Rounding
#print axioms A211384Rounding.band_count
#print axioms A211384Rounding.scaled_union_count
