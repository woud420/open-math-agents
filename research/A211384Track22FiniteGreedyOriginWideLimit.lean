import A211384Track22FiniteGreedyOriginWideArithmetic

/-!
# A finite descent and a logarithmic restriction for repeated primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_wide_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z)
    (hi : 0< i) (hw : 8*i≤z-1) (hp : 32*i^2≤p)
    (he : originWideFactor p z*2^j*(p+3*i)≤p*p)
    (hl : z.primeFactors.card≤2*(i*j)+3) :
    FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.test_descent (by omega) hn fun hf=>Nat.not_lt_of_ge hl
    (h.origin_wide_arithmetic hz hs hf hh hi hw hp he)

theorem Peak.origin_wide_log (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hi : 0< i) (hw : 8*i≤z-1) (hp : 32*i^2≤p)
    (he : originWideFactor p z*2^j*2≤p) :
    2*(i*j)+3<z.primeFactors.card := by
  apply h.origin_wide_arithmetic hz hs hf hh hi hw hp
  have h₁ := Nat.le_self_pow (by decide : (2:Nat)≠0) i
  refine le_trans (Nat.mul_le_mul_left _
    (show p+3*i≤2*p by omega)) ?_
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ he

theorem Peak.origin_wide_far (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hi : 0< i) (hw : 8*i≤z-1) (hp : 32*i^2≤p)
    (he : ∀ r∈z.primeFactors,p≤r) :
    2*(i*(p.log2-1))+3<z.primeFactors.card := by
  have h₁ : originBelow p z=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hr,hr'⟩ := Finset.mem_filter.mp hr
    exact Nat.not_le_of_gt hr' (he _ hr)
  have h₂ := h.pair.left.large
  apply h.origin_wide_log hz hs hf hh hi hw hp
  rw [originWideFactor,h₁,Finset.prod_empty,Nat.one_mul,←Nat.pow_succ]
  have h₃ : 1≤p.log2 := (Nat.le_log2 (by omega : p≠0)).mpr (by omega)
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel h₃]
  exact (Nat.le_log2 (by omega : p≠0)).mp (Nat.le_refl _)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_wide_descent
#print axioms A211384Rounding.Peak.origin_wide_log
#print axioms A211384Rounding.Peak.origin_wide_far
