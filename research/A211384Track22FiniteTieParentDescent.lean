import A211384Track22FiniteTieParentLimit

/-!
# A square jump necessitates a more than doubled four thirds ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_parent_slow (hx : 3≤x) (he : a (x-1)^2<modulus x) :
    ∃ r∈tieCostList x, (2000*(a (x-1)).log2)^3<
      (987*tieBits (x/r))^3*r^4 := by
  by_contra! hh
  have ht := tie_parent_sum (z:=x) (f:=fun r=>987*tieBits (x/r)) hh
  have hl : ((tieCostList x).map (fun r=>987*tieBits (x/r))).sum=987*tieCostSum x := by
    unfold tieCostSum
    generalize tieCostList x=l
    induction l with
    | nil => simp
    | cons r l ih => simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]
  rw [hl] at ht
  have hm : tieCostSum x≤(a (x-1)).log2*2 := by omega
  have hv := Nat.le_trans (tie_parent_modulus (by omega : 0<x)) (Nat.pow_le_pow_right
    (by decide) hm)
  rw [Nat.pow_mul] at hv
  exact Nat.not_lt_of_ge (Nat.le_trans hv
    (Nat.pow_le_pow_left (Nat.log2_self_le (positive (by omega : 0<x-1)).ne') _)) he

theorem Peak.tie_parent_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (he : ∀ r∈tieCostList z, (987*tieBits (z/r))^3*r^4≤(2000*(a (z-1)).log2)^3) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨r,hr,ht⟩ := tie_parent_slow (by omega : 3≤z) (h.modulus_square_high hz hs hf hh)
  exact Nat.not_lt_of_ge (he r hr) ht

end A211384Rounding
#print axioms A211384Rounding.tie_parent_slow
#print axioms A211384Rounding.Peak.tie_parent_descent
