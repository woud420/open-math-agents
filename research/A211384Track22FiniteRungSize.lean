import A211384Track22FiniteRungLeast

/-!
# A numerical bound on the first gap in the support of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem RungPanel.size (h : RungPanel x v t m) (hx : 0<x) :
    (v+1)^(m+1)≤x := by
  obtain ⟨l,hl,hm⟩ := h
  have hs : l⊆x.primeFactors := by
    intro i hi
    have hf := (hl.1 _ hi).1
    exact Nat.mem_primeFactors.mpr ⟨prime_iff.mp hf.prime,hf.dvd,hx.ne'⟩
  apply Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<v+1) hm)
  rw [←Finset.prod_const]
  refine Nat.le_trans (Finset.prod_le_prod' (s:=l) (g:=fun i=>i)
    (fun i hi=>(hl.1 _ hi).2)) ?_
  exact Nat.le_trans (Finset.prod_le_prod_of_subset_of_one_le' hs (fun i hi _=>
    (Nat.mem_primeFactors.mp hi).1.pos)) (Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd _))

theorem RungPanel.count (h : RungPanel x v t m) (hx : 0<x) :
    m<x.primeFactors.card := by
  obtain ⟨l,hl,hm⟩ := h
  exact Nat.lt_of_lt_of_le hm (Finset.card_le_card (fun i hi=>
    let hf := (hl.1 _ hi).1
    Nat.mem_primeFactors.mpr ⟨prime_iff.mp hf.prime,hf.dvd,hx.ne'⟩))

def rungCut (r k : Nat) := if r=2 then 2^k else r^(k-1)

theorem rung_exp_cut (hp : 1<r) (hk : 1<k) :
    r≤rungCut r k ∧ rungStretch r k≤r*rungCut r k := by
  obtain ⟨ha,hb,hc⟩ := rung_exp_range hp hk
  unfold rungCut
  split
  · subst r
    exact ⟨Nat.le_self_pow (by omega) _,hb⟩
  exact ⟨ha,hc (by assumption)⟩

end A211384Rounding
#print axioms A211384Rounding.RungPanel.size
#print axioms A211384Rounding.RungPanel.count
#print axioms A211384Rounding.rung_exp_cut
