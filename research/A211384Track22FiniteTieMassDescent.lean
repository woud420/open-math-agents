import A211384Track22FiniteTieMassLimit

/-!
# A square jump requires a prior deletion with more than twice the scaled binary length
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_mass_order {s : Finset Nat} {f : Nat → Nat}
    (hs : ∀ r∈s, Nat.Prime r) (hf : ∀ r∈s, (f r)^2*r^3≤y^2) :
    100*∑ r∈s, f r≤98*y := by
  have hh := tie_mass_contraction hs hf
  rw [←Nat.mul_pow,show 10000=100*100 by decide,show 9800=100*98 by decide,
    Nat.mul_assoc,Nat.mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_of_not_lt (fun hg=>Nat.not_lt_of_ge hh (Nat.pow_lt_pow_left hg (by decide))))
    (by decide : 0<100)

theorem tie_mass_slow (hx : 3≤x) (he : a (x-1)^2<modulus x) :
    ∃ r∈x.primeFactors, (200*(a (x-1)).log2)^2<
      (98*tieBits (x/r))^2*r^3 := by
  by_contra! hh
  have ht := tie_mass_order (s:=x.primeFactors) (f:=fun r=>98*tieBits (x/r))
    (fun r hr=>(Nat.mem_primeFactors.mp hr).1) hh
  rw [←Finset.mul_sum] at ht
  have hm : tieSum x≤(a (x-1)).log2*2 := by unfold tieSum;omega
  have hv := Nat.le_trans (tie_mass_modulus (by omega : 0<x)) (Nat.pow_le_pow_right
    (by decide) hm)
  rw [Nat.pow_mul] at hv
  exact Nat.not_lt_of_ge (Nat.le_trans hv
    (Nat.pow_le_pow_left (Nat.log2_self_le (positive (by omega : 0<x-1)).ne') _)) he

theorem Peak.tie_mass_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (he : ∀ r∈z.primeFactors, (98*tieBits (z/r))^2*r^3≤(200*(a (z-1)).log2)^2) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨r,hr,ht⟩ := tie_mass_slow (by omega : 3≤z) (h.modulus_square_high hz hs hf hh)
  exact Nat.not_lt_of_ge (he r hr) ht

end A211384Rounding
#print axioms A211384Rounding.tie_mass_order
#print axioms A211384Rounding.tie_mass_slow
#print axioms A211384Rounding.Peak.tie_mass_descent
