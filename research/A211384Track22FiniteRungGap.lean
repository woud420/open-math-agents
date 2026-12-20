import A211384Track22FiniteRungSize

/-!
# A bound on the second distinct prime factor of a surviving base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def RungGap (r x k : Nat) :=
  ∀ s∈x.primeFactors,s=r ∨ rungCut r k<s

def RungThin (r x k : Nat) :=
  ScaleWidth r (rungFront r x (if r=2 then k else k-1)) 1

theorem Peak.rung_gap (h : Peak p q (r*x)) (hz : 27≤r*x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2)) (hf : (test p q (r*x)).fits (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (hp : IsPrime r) (hx : 1<x) (hk : 1<k) (hl : RungGap r x k) :
    RungPanel x (rungCut r k) (rungStretch r k) k ∧
      (3*multiplier (p*q*(r*x))≤a (Nat.sqrt x) →
        RungPanel x (rungCut r k) (rungStretch r k) (2*k)) :=
  h.rung_band_clear hz hs hf hh hp hx (by omega) (rung_exp_cut hp.large hk).1
    (rung_exp_cut hp.large hk).2 hl

theorem Peak.rung_thin (h : Peak p q (r*x)) (hz : 27≤r*x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2)) (hf : (test p q (r*x)).fits (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (hr : TieLeast r (r*x)) (hx : 1<x) (hk : 1<k) (hl : RungThin r x k)
    (hm : (3*multiplier (p*q*(r*x)))^2≤a (Nat.sqrt x)) :
    RungPanel x (rungCut r k) (rungStretch r k) k := by
  have ht := (rung_exp_cut hr.1.large hk).2
  have he : rungCut r k=r^(if r=2 then k else k-1) := by
    unfold rungCut
    split
    · subst r;rfl
    rfl
  rw [he] at ht ⊢
  apply h.rung_least_thin hz hs hf hh hr hx hk hm _ ht hl
  split <;> omega

theorem Peak.rung_gap_limit (h : Peak p q (r*x)) (hz : 27≤r*x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2)) (hf : (test p q (r*x)).fits (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (hp : IsPrime r) (hx : 1<x) (hk : 1<k)
    (he : x<(rungCut r k+1)^(k+1) ∨ x.primeFactors.card≤k ∨
      (3*multiplier (p*q*(r*x))≤a (Nat.sqrt x) ∧
        (x<(rungCut r k+1)^(2*k+1) ∨ x.primeFactors.card≤2*k))) :
    ∃ s∈x.primeFactors,s≠r ∧ s≤rungCut r k := by
  by_contra! hv
  have hu : RungGap r x k := fun s hs=>or_iff_not_imp_left.mpr (hv s hs)
  obtain ⟨ht,hl⟩ := h.rung_gap hz hs hf hh hp hx hk hu
  have hx' : 0<x := by omega
  rcases he with he|he|⟨hm,he|he⟩
  · exact Nat.not_lt_of_ge (ht.size hx') he
  · exact Nat.not_lt_of_ge he (ht.count hx')
  · exact Nat.not_lt_of_ge ((hl hm).size hx') he
  exact Nat.not_lt_of_ge he ((hl hm).count hx')

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_gap
#print axioms A211384Rounding.Peak.rung_thin
#print axioms A211384Rounding.Peak.rung_gap_limit
