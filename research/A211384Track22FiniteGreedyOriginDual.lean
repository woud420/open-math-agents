import A211384Track22FiniteGreedyOriginSecond

/-!
# The repeated-side descent test with two different prime directions per charged row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginDual (p z c m : Nat) :=
  ∃ l : Finset Nat,OriginFamily p p z (originCutoff z (originRateCut z)*c) (originRate z) m l ∧
  l.Nonempty ∧ ∃ f : Nat→Nat,Set.InjOn f ↑l ∧ ∀ i∈l,
    OriginLabel p p z (originRateCut z) c (originRate z) l i (f i) ∧
    originRate z<originRepeat p p z i l ∧
    ∃ s w,s≠f i ∧ Nat.sqrt (jointLog z/1000000)<s^w ∧ OriginCompensation p z i s w l

theorem OriginRateObstacle.dual (h : OriginRateObstacle p p z c m)
    (hp : 0<p) (hz : 1<z) (hb : 72≤jointBits z) : OriginDual p z c m := by
  obtain ⟨l,hl,hne,f,hf,he⟩ := h
  refine ⟨l,hl,hne,f,hf,?_⟩
  intro i hi
  have hz' := Nat.zero_lt_of_lt hz
  have h₁ := ((prime_rows_iff hz').mp (hl.rows hi)).1
  have h₂ := (origin_scale_limits hz hb).1
  have h₃ : originRateCut z≤jointLog z/1000000 :=
    Nat.div_le_div_left (Nat.le_mul_of_pos_right _ (by omega : 0<jointBits z)) (by decide)
  have h₄ : 0<Nat.sqrt (jointLog z/1000000) := Nat.sqrt_pos.mpr (by omega)
  refine ⟨he i hi,((he i hi).equal hp hz' h₁).1,hl.second hp hz' hi (he i hi) h₄ ?_⟩
  apply le_trans (tie_lcm_limit _)
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by decide : 0<100000)).mpr
  rw [Nat.mul_right_comm]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sqrt_le _)) (by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _)

theorem origin_dual_uniform (d : Nat) :
    ∃ w, ∀ p z c m, Peak p p z → w≤z → ¬Nat.Prime z →
      (test p p z).oneSided (a (z-1)+2) → a (z-1)<2*(slots p p z+1) →
      0<c → 0<m → c*m≤z^d → ¬OriginDual p z c m → FailedComposite p p z ∧ Earlier (p*p*z) := by
  obtain ⟨w,hw⟩ := origin_rate_uniform d
  obtain ⟨v,hv⟩ := joint_scale_uniform 1 1 (by decide) (by decide)
  refine ⟨v+w,?_⟩
  intro p z c m h hz hn hs hh hc hm he ho
  apply (hw p p z c m h (by omega) hn hs hh hc hm he).2
  intro hu
  exact ho (hu.dual (Nat.zero_lt_of_lt h.pair.left.large) h.base
    (hv 0 0 z (by omega) (by decide) (by decide)).1)

end A211384Rounding
#print axioms A211384Rounding.OriginRateObstacle.dual
#print axioms A211384Rounding.origin_dual_uniform
