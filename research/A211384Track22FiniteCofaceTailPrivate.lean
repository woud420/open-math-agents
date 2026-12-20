import A211384Track22FiniteCofaceTailSelect

/-!
# A distinct primary witness at every indispensable deletion in either direction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e : Finset Nat}

def TailPair (p q z b d r t : Nat) (l e : Finset Nat) :=
  t∈(tailDebt p q z b d).primeFactors ∧ ∃ s∈e, ∃ i j,
    TailHit p q z b d t i r ∧ TailHit q p z b d t j s ∧
    (∀ v∈l,v≠r → ¬i∣z/v) ∧
    t^(b.factorization t+1)∣originJoint p q z d i j ∧
    (t^(b.factorization t+1)∣multiplier (p*q*z) ∨ t^(b.factorization t+1)∣lossDiv p q z) ∧
    (tailDebt p q z b d).factorization t+d.factorization t+3*b.factorization t≤
      (cornerRaw p q z i j).factorization t

def TailLines (p q z b d : Nat) (l e : Finset Nat) :=
  ∃ f : Nat → Nat, Set.InjOn f l ∧ ∀ r∈l,TailPair p q z b d r (f r) l e

theorem TailEssential.lines (h : TailEssential p q z b d l) (h' : TailCover q p z b d e)
    (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) (hb : 0<b) (hd : 0<d) :
    TailLines p q z b d l e := by
  have hq' := Nat.zero_lt_of_lt hq.large
  have hl : l⊆z.primeFactors.erase p := by
    intro i hi
    obtain ⟨hv,_,hu⟩ := Finset.mem_filter.mp (h.1.1 hi)
    exact Finset.mem_erase.mpr ⟨hu,hv⟩
  choose! f hf using h.2
  refine ⟨f,?_,?_⟩
  · intro r hr s hs he
    exact by_contra fun hn=>(hf r hr).2.different (hf s hs).2 hr hs hn he
  intro r hr
  obtain ⟨ht,hw⟩ := hf r hr
  obtain ⟨i,hi,hi',hu,hv,hh⟩ := hw.witness hp hq hz hb (tail_cost_pos hq' hb hd) hl hr
  have h₁ : TailHit p q z b d (f r) i r := ⟨hi,hi',hv,hh⟩
  obtain ⟨s,hs,j,h₂⟩ := h'.hit hq hp hz hb hd (t:=f r) (by rwa [tail_debt_swap q p])
  have h₃ := h₁.cell h₂ hp hq hz hb hd ht
  exact ⟨ht,s,hs,i,j,h₁,h₂,hu,h₃.1,h₃.2,h₁.grid h₂ hp hq hz hb hd ht⟩

end A211384Rounding
#print axioms A211384Rounding.TailEssential.lines
