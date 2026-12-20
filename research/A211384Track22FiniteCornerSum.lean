import A211384Track22FiniteCornerExact

/-!
# Paying for both moduli in increasing order of the index sum
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

abbrev CornerWeight := Nat × Nat → Nat

def cornerSum (z : Nat) (f : CornerWeight) (d : Nat) :=
  ∏ u∈(cornerPairs z).filter (fun u=>u.1+u.2≤d),f u

theorem corner_paid (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (f : CornerWeight)
    (hw : ∀ i j, CornerIndex z i → CornerIndex z j → cornerNew p q z i j∣f (i,j))
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hl : i+j≤d) :
    CornerCovered p q z i j (cornerSum z f d) := by
  induction d generalizing i j with
  | zero => have := hi.1;omega
  | succ d ih =>
    by_cases he : i+j≤d
    · apply (ih hi hj he).extend
      apply Finset.prod_dvd_prod_of_subset
      intro w hw
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hw).1,Nat.le_succ_of_le (Finset.mem_filter.mp hw).2⟩
    have h₁ := corner_cell hp hq hz hi hj (b:=cornerSum z f d)
      (fun u hu hl' hd=>ih (hi.down hu hl' hd) hj (by omega))
      (fun v hv hl' hd=>ih hi (hj.down hv hl' hd) (by omega))
    apply h₁.extend
    let l := (cornerPairs z).filter (fun u=>u.1+u.2≤d)
    have h₂ : (i,j)∉l := fun hv=>he (Finset.mem_filter.mp hv).2
    apply Nat.dvd_trans (Nat.mul_dvd_mul_right (hw i j hi hj) (cornerSum z f d))
    change f (i,j)*(∏ u∈l,f u) ∣ _
    rw [←Finset.prod_insert h₂]
    apply Finset.prod_dvd_prod_of_subset
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact Finset.mem_filter.mpr ⟨(corner_pairs_iff hz).mpr ⟨hi,hj⟩,hl⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
      Nat.le_succ_of_le (Finset.mem_filter.mp hw).2⟩

theorem corner_product (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (f : CornerWeight)
    (hw : ∀ i j, CornerIndex z i → CornerIndex z j → cornerNew p q z i j∣f (i,j)) :
    requirement p q z∣∏ u∈cornerPairs z,f u := by
  apply corner_finish hp hq hz ha hb
  intro i j hi hj
  apply (corner_paid hp hq hz f hw hi hj (Nat.le_refl _)).extend
  apply Finset.prod_dvd_prod_of_subset
  exact Finset.filter_subset _ _

end A211384Rounding
#print axioms A211384Rounding.corner_paid
#print axioms A211384Rounding.corner_product
