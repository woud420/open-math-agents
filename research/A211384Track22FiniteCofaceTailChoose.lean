import A211384Track22CofaceTailProfit
import A211384Track22FiniteCofaceTailFamily

/-!
# A minimal pair of covers retaining complete prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e L E : Finset Nat} {D C W V : Nat → Nat}

def fullPart (x t : Nat) := t^x.factorization t

def cutSet (x : Nat) (D C : Nat → Nat) (l e : Finset Nat) :=
  x.primeFactors.filter (fun t=>fullPart x t∣l.lcm D ∧ fullPart x t∣e.lcm C)

def cutValue (x : Nat) (D C : Nat → Nat) (l e : Finset Nat) :=
  ∏ t∈cutSet x D C l e,fullPart x t

def cutCost (b : Nat) (W V : Nat → Nat) (l e : Finset Nat) :=
  b*((∏ i∈l,W i)*(∏ j∈e,V j))

def CutMin (x b : Nat) (D C W V : Nat → Nat) (l e : Finset Nat) :=
  cutCost b W V l e<cutValue x D C l e ∧ ∀ u⊆l, ∀ v⊆e,
    u.card+v.card<l.card+e.card → cutValue x D C u v≤cutCost b W V u v

theorem fullPart_dvd (ht : t∈x.primeFactors) : fullPart x t∣x :=
  ((Nat.mem_primeFactors.mp ht).1.pow_dvd_iff_le_factorization
    (Nat.mem_primeFactors.mp ht).2.2).mpr le_rfl

theorem cut_all (hx : 0<x) (hd : x∣L.lcm D) (hc : x∣E.lcm C) :
    cutValue x D C L E=x := by
  have he : cutSet x D C L E=x.primeFactors := Finset.filter_true_of_mem fun _ ht=>
    ⟨Nat.dvd_trans (fullPart_dvd ht) hd,Nat.dvd_trans (fullPart_dvd ht) hc⟩
  rw [cutValue,he]
  exact (Nat.prod_primeFactors_pow_factorization hx.ne').symm

theorem cut_min (hx : 0<x) (hd : x∣L.lcm D) (hc : x∣E.lcm C)
    (hh : cutCost b W V L E<x) :
    ∃ l⊆L, ∃ e⊆E,CutMin x b D C W V l e := by
  let P := fun n=>∃ l⊆L,∃ e⊆E,l.card+e.card=n ∧ cutCost b W V l e<cutValue x D C l e
  have hv : P (L.card+E.card) :=
    ⟨L,Finset.Subset.refl _,E,Finset.Subset.refl _,rfl,by rwa [cut_all hx hd hc]⟩
  obtain ⟨_,⟨l,hl,e,he,rfl,hw⟩,hm⟩ := least_of_exists (P:=P) ⟨_,hv⟩
  exact ⟨l,hl,e,he,hw,fun u hu v hv hi=>Nat.le_of_not_lt
    fun hn=>hm _ hi ⟨u,Finset.Subset.trans hu hl,v,Finset.Subset.trans hv he,rfl,hn⟩⟩

end A211384Rounding
#print axioms A211384Rounding.fullPart_dvd
#print axioms A211384Rounding.cut_all
#print axioms A211384Rounding.cut_min
