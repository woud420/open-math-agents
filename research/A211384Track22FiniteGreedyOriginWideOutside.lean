import A211384Track22FiniteGreedyOriginWideCount

/-!
# A denominator charged to at least one prime outside any prescribed set
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_wide_outside (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hi : 0< i) (hw : 8*i≤z-1) (hp : 32*i^2≤p)
    (j : Nat) (S : Finset Nat) (ht : S⊆z.primeFactors)
    (f : Nat → Nat) (hu : ∀ r∈S,0<f r ∧ originShortTerm p z r≤a (f r*(z-1)))
    (he : (∏ r∈S,f r)*2^j*(p+3*i)≤p*p) (hj : S.card≤2*(i*j))
    (hb : 0<b) (hc : b*36^S.card≤∏ r∈S,a (z/r)) :
    ∃ r∈z.primeFactors,r≠p ∧ r∉S ∧ ¬cofaceFree p z (z/r)∣b := by
  by_contra! hn
  have ha := (h.step_resets (by omega) (by omega) hs hf).2.1
  have h₁ := origin_wide_cover h.pair.left (by omega) ha S hn
  exact Nat.not_lt_of_ge hj (h.origin_wide_count hz hs hf hh hi hw hp j S ht f hu he
    (le_trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd hb h₁)) hc))

theorem Peak.origin_wide_outside_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z)
    (hi : 0< i) (hw : 8*i≤z-1) (hp : 32*i^2≤p)
    (j : Nat) (S : Finset Nat) (ht : S⊆z.primeFactors)
    (f : Nat → Nat) (hu : ∀ r∈S,0<f r ∧ originShortTerm p z r≤a (f r*(z-1)))
    (he : (∏ r∈S,f r)*2^j*(p+3*i)≤p*p) (hj : S.card≤2*(i*j))
    (hb : 0<b) (hc : b*36^S.card≤∏ r∈S,a (z/r))
    (hl : ∀ r∈z.primeFactors,r≠p → r∉S → cofaceFree p z (z/r)∣b) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨r,hr,ha,hd,hv⟩ := h.origin_wide_outside hz hs hf hh hi hw hp j S ht f hu he hj hb hc
  exact hv (hl r hr ha hd)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_wide_outside
#print axioms A211384Rounding.Peak.origin_wide_outside_descent
