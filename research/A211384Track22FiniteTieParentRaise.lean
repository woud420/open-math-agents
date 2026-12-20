import A211384Track22FiniteTieParentSmall

/-!
# Absorbing the full nonlinear cost after increasing the coefficient by one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieParentCap.raise (h : TieParentCap b w) (hb : 100≤b) (hx : 0<x) :
    ((b+1)*tieParentSum x w)^3*1000^3≤99687^3*x^4 := by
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
  have hv : 1000*((b+1)*tieParentSum x w)*100≤101*(1000*(b*tieParentSum x w)) := by
    rw [←Nat.mul_assoc,Nat.mul_right_comm,←Nat.mul_assoc 1000,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hh := Nat.pow_le_pow_left hv 3
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow 101] at hh
  have hm := Nat.le_trans hh (Nat.mul_le_mul_left _ ht)
  rw [Nat.mul_comm _ (1000^3)]
  omega

end A211384Rounding
#print axioms A211384Rounding.TieParentCap.raise
