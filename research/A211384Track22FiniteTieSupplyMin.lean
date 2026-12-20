import A211384Track22FiniteTieSupplyGap

/-!
# Minimizing a deletion family with a numerical allowance for each omitted row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_supply_length (hx : 0<x) (ho : l.Pairwise (· > ·)) (hl : ∀ d∈l, Removed p x d) :
    l.length≤x.log2 := by
  let f := fun i=>x/i
  have hm : ∀ d∈l.toFinset, f d∈x.primeFactors ∧ x=f d*d := by
    intro d hd
    obtain ⟨r,hr,_,he⟩ := hl _ (List.mem_toFinset.mp hd)
    have hh : f d=r := by unfold f;rw [he,Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (by omega : 0<r*d))]
    rw [hh]
    exact ⟨Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,⟨d,he⟩,hx.ne'⟩,he⟩
  have hi : Set.InjOn f l.toFinset := by
    intro i h₁ j h₂ he
    have hv := (hm i h₁).2
    exact Nat.mul_left_cancel (Nat.pos_of_mul_pos_right (by omega : 0<f i*i))
      (by rw [←hv,he,←(hm j h₂).2])
  have ht := Finset.card_le_card (show l.toFinset.image f ⊆ x.primeFactors by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact (hm j hj).1)
  rw [Finset.card_image_of_injOn hi,List.toFinset_card_of_nodup
    (ho.imp (fun h=>Ne.symm (Nat.ne_of_lt h)))] at ht
  exact Nat.le_trans ht (tie_supply_card hx)

def TieSupplyMin (p x d b : Nat) (l : List Nat) :=
  l.Pairwise (· > ·) ∧ (∀ i∈l, Removed p x i) ∧
    modulus (p*x)≤b^(x.log2-l.length)*tieFund p d l

theorem tie_supply_cover (hp : IsPrime p) (hx : 0<x) (hd : a x∣d)
    (hl : ∀ i, i∈l ↔ Removed p x i) : modulus (p*x)∣tieFund p d l := by
  have hp' := hp.large
  have h₁ := tie_fund_base (b:=d) (by omega : 0<p) (fun i hi=>
    Nat.pos_of_dvd_of_pos ((hl i).mp hi).dvd hx)
  apply tie_fund_mod hp hx (Nat.dvd_trans hd h₁.1)
  intro i hi hh hv
  obtain ⟨r,j,hr,he,hij⟩ := prime_deletion hh hv
  by_cases ht : r=p
  · subst r
    exact Nat.dvd_trans (divides (by rw [he];exact Nat.mul_dvd_mul_left _ hij))
      (Nat.dvd_trans hd h₁.1)
  exact Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p hij)) (h₁.2 j ((hl j).mpr ⟨r,hr,ht,he⟩))

end A211384Rounding
#print axioms A211384Rounding.tie_supply_length
#print axioms A211384Rounding.tie_supply_cover
