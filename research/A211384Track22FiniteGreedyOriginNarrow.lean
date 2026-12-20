import A211384Track22FiniteGreedyOriginScale

/-!
# A direct descent alternative in terms of the exceptional factor and the width of large greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginLargeTerm (p q z c b s : Nat) :=
  ∃ r∈z.primeFactors,r≠p ∧ r<(2*p+1)^(8*s) ∧
    a (z-1)<residual (spanRisePart p z r) (originExpenses p q z c)^(8*s) ∧
    ∃ i t u l, PrimeCut z i ∧ r=z/i ∧ OriginExclusive p q z (originExpenses p q z c) b i t u l

theorem Peak.origin_narrow (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hn : ¬Nat.Prime z) (hg : JointScale p q z r b) (hb : b≤originPrivateLimit z r)
    (hc : 0<c) (he : (2*c)^8≤a (z-1)) (s : Nat) :
    OriginWide p z b s ∨ OriginLargeTerm p q z c b s := by
  obtain ⟨m,hm,ht,ht'⟩ := origin_threshold (positive (by omega)) hc he
  obtain ⟨l,hl,_,f,g,_,hg',hf⟩ := h.origin_selected hz hs hf hh hn hg hb hc hm ht
  rcases lt_or_ge s l.card with h₁|h₁
  · exact .inl (origin_wide_of_exclusive (f:=f) (g:=g) (fun i hi=>(hf i hi).1) hg'
      (Nat.zero_lt_of_lt h.pair.left.large) h₁)
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨i,hi,hu⟩ := hl.factor_large h.pair.left.large (Nat.zero_lt_of_lt h.pair.right.large)
    hz' h₁
  have hv := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos hl.rate)) hu
  have hx := lt_of_lt_of_le ht' (Nat.pow_le_pow_left hv 8)
  rw [←Nat.pow_mul,Nat.mul_comm s 8] at hx
  have hi' := (prime_rows_iff hz').mp (hl.rows hi)
  have he := (hf i hi).1
  obtain ⟨hne,hb⟩ := he.prime_bound h hn hi' hx
  refine .inr ⟨z/i,hi'.joint.1,hne,hb,?_,i,f i,g i,l,hi',rfl,he⟩
  rw [spanRisePart,hi'.joint.2]
  exact hx

theorem origin_narrow_descent (r d : Nat) (hr : 0<r) :
    ∃ w, ∀ p q z c s, Peak p q z → w≤z → ¬Nat.Prime z →
      2*p+1≤2^r → 2*q+1≤2^r →
      (test p q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots p q z+1) →
      0<c → c≤z^d → ¬OriginWide p z (originPrivateLimit z r) s →
      ¬OriginLargeTerm p q z c (originPrivateLimit z r) s →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := slot_root_power 16 (d*8)
  obtain ⟨v,hv⟩ := origin_private_uniform r hr
  refine ⟨v+w+27,?_⟩
  intro p q z c s h hz hn hp hq hs hh hc ht ho he
  apply h.test_descent (by omega) hn
  intro hf
  have hb := hv p q z h.base (by omega) hp hq
  apply he
  have hu := hw _ z h.before (by omega) (Nat.le_mul_of_pos_left z
    (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large)))
  apply Or.resolve_left (h.origin_narrow (by omega) hs hf hh hn hb (Nat.le_refl _) hc _ s) ho
  apply le_trans _ (le_trans hu
    (term_mono (show Nat.sqrt z≤z-1 by have := Nat.sqrt_lt_self h.base;omega)))
  rw [Nat.mul_pow,←Nat.mul_assoc,Nat.pow_mul]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left ht _)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_narrow
#print axioms A211384Rounding.origin_narrow_descent
