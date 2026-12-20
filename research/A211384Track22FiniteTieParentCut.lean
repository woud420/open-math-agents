import A211384Track22FiniteTieParentLength

/-!
# Contraction of all large scale costs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieParentCap (b w : Nat) :=
  ∀ i, 0< i → w≤ i → (b*tieBits i)^3≤100^3*i^4

def tieReduced (w i : Nat) := if w≤ i then tieBits i else 0

def tieParentSum (x w : Nat) :=
  ((tieCostList x).map (fun r=>tieReduced w (x/r))).sum

theorem TieParentCap.large (h : TieParentCap b w) (hb : 1000≤b) (hx : 0<x) :
    ((b+1)*tieParentSum x w)^3≤99^3*x^4 := by
  have ht := tie_parent_contraction (z:=x) (y:=100^3*x^4) (f:=fun r=>b*tieReduced w (x/r)) (by
    intro r hr
    obtain ⟨_,h₁,_⟩ := tie_parent_index hx hr
    rw [tieReduced]
    split
    · rename_i hh
      apply Nat.le_trans (Nat.mul_le_mul_right _ (h _ h₁ hh))
      rw [Nat.mul_assoc,←Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_mul_le_self ..) _)
    simp)
  have he : b*tieParentSum x w=((tieCostList x).map (fun r=>b*tieReduced w (x/r))).sum := by
    unfold tieParentSum
    generalize tieCostList x=l
    induction l with
    | nil => simp
    | cons r l ih => simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]
  rw [←he] at ht
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<(1000*1000)^3)
  rw [←Nat.mul_pow]
  have hv : 1000*1000*((b+1)*tieParentSum x w)≤1001*(1000*(b*tieParentSum x w)) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc 1000,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_trans (Nat.pow_le_pow_left hv 3)
  rw [Nat.mul_pow]
  exact Nat.le_trans (Nat.mul_le_mul_left _ ht) (by omega)

theorem tie_parent_card (hx : 0<x) : (tieCostList x).length≤x := by
  have hh : ∀ r∈tieCostList x, r∈Finset.range x ∨ r=x := by
    intro r hr
    obtain ⟨h₁,h₂,_⟩ := tie_parent_index hx hr
    have ht := Nat.le_of_not_lt (fun hh : x<r=>Nat.ne_of_gt h₂ (Nat.div_eq_of_lt hh))
    rw [Finset.mem_range]
    omega
  have hn : (tieCostList x).Nodup := (tie_parent_order x).imp Nat.ne_of_lt
  have hs : (tieCostList x).toFinset ⊆ Finset.Icc 1 x := by
    intro r hr
    have hr := List.mem_toFinset.mp hr
    have := (tie_parent_index hx hr).1
    have hh' := hh r hr
    rw [Finset.mem_range] at hh'
    rw [Finset.mem_Icc]
    omega
  have ht := Finset.card_le_card hs
  simpa [List.toFinset_card_of_nodup hn] using ht

end A211384Rounding
#print axioms A211384Rounding.TieParentCap.large
#print axioms A211384Rounding.tie_parent_card
