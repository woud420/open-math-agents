import A211384Track22FiniteCofaceTailPrivate

/-!
# Paired supports for every prime and every indispensable deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TailFamily (p q z b d : Nat) :=
  ∃ l e, TailEssential p q z b d l ∧ TailEssential q p z b d e ∧
    TailLines p q z b d l e ∧ TailLines q p z b d e l ∧
    ∀ t∈(tailDebt p q z b d).primeFactors,
      ∃ r∈l, ∃ s∈e,∃ i j, TailHit p q z b d t i r ∧ TailHit q p z b d t j s ∧
        t^(b.factorization t+1)∣originJoint p q z d i j ∧
        (t^(b.factorization t+1)∣multiplier (p*q*z) ∨ t^(b.factorization t+1)∣lossDiv p q z) ∧
        (tailDebt p q z b d).factorization t+d.factorization t+3*b.factorization t≤
          (cornerRaw p q z i j).factorization t

theorem Peak.tail_family (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hb : 0<b) (hd : 0<d) : TailFamily p q z b d := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hz' : 0<z := by omega
  obtain ⟨_,ha,ha'⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨l,hl⟩ := tail_essential hp hq hz' ha b d
  obtain ⟨e,he⟩ := tail_essential hq hp hz' ha' b d
  refine ⟨l,e,hl,he,hl.lines he.1 hp hq hz' hb hd,he.lines hl.1 hq hp hz' hb hd,?_⟩
  intro t ht
  obtain ⟨r,hr,i,hi⟩ := hl.1.hit hp hq hz' hb hd ht
  obtain ⟨s,hs',j,hj⟩ := he.1.hit hq hp hz' hb hd (t:=t) (by rwa [tail_debt_swap q p])
  have hu := hi.cell hj hp hq hz' hb hd ht
  exact ⟨r,hr,s,hs',i,j,hi,hj,hu.1,hu.2,hi.grid hj hp hq hz' hb hd ht⟩

theorem Peak.tail_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hb : 0<b) (hd : 0<d)
    (ht : a (z-1)<(2*jointTagBill z b d*tailDebt p q z b d)^2 →
      ¬TailFamily p q z b d) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  exact ht (h.tail_debt_bound hz hh hc hb hd) (h.tail_family hz hs hf hb hd)

end A211384Rounding
#print axioms A211384Rounding.Peak.tail_family
#print axioms A211384Rounding.Peak.tail_descent
