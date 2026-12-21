import A211384Track22FiniteGreedyOriginWideManyDescent

/-!
# Extracting prime powers outside a prescribed positive integer
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L : Finset Nat}

def OriginGreedyCommon (n k q : Nat) :=
  ∃ T : Finset Nat,k<T.card ∧
    (∀ d∈T,0<d ∧ d<n ∧ d∣n ∧ q∣multiplier d) ∧
    (∀ d∈T,∀ e∈T,d∣e → d=e)

def OriginGreedyCeiling (n k c : Nat) :=
  ∀ t w,Nat.Prime t → 0<w → OriginGreedyCommon n k (t^w) → t^w∣c

theorem origin_many_above (hi : 0< i) (hl : i≤n) (ht : Nat.Prime t)
    (he : k+(n.log2+1)*c.factorization t<(a i).factorization t) :
    ∃ u,0<u ∧ u∣i ∧ k<(a u).factorization t ∧ t^(c.factorization t+1)∣multiplier u := by
  have h₁ : i.log2≤n.log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right hl
  obtain ⟨u,hu,hd,hh,hw⟩ := origin_row_source hi t k _
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) he)
  exact ⟨u,hu,hd,hh,(ht.pow_dvd_iff_le_factorization (mul_pos_of_step hu).ne').mpr hw⟩

theorem OriginManyRows.above (o : OriginManyRows p z i L) (h : Peak p p z)
    (hb : 0<c) (hr : r∈L) (ht : Nat.Prime t)
    (ha : (originManyCost L z r*c^((p*p*z).log2+1)).factorization t<
      (a r).factorization t) :
    ∃ d,OriginMinimal L (t^(c.factorization t+1)) d ∧ d∣r := by
  have hc := (origin_many_cost h.base L r).1
  rw [origin_value_mul hc (Nat.pow_pos (hb)),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at ha
  obtain ⟨h₁,h₂,h₃⟩ := o.row _ hr
  obtain ⟨d,hd,hd',he,hf⟩ := origin_many_above h₁ h₂.le ht ha
  apply origin_many_minimal (u:=d) _ hd'
  refine ⟨hd,?_,hf⟩
  intro x hx y hy w hw h₄ h₅ h₆
  by_contra! hn
  by_cases h₈ : r=x
  · subst x
    exact Nat.not_le_of_gt he (joint_value_dvd (A211384Rounding.positive hd) hc
      (o.charge hr hy hw hn.1 hn.2.1 hn.2.2 hd' h₅ h₆) t)
  by_cases h₉ : r=y
  · subst y
    exact Nat.not_le_of_gt he (joint_value_dvd (A211384Rounding.positive hd) hc
      (o.charge hr hx hw hn.1.symm hn.2.2 hn.2.1 hd' h₄ h₆) t)
  exact Nat.not_le_of_gt he (joint_value_dvd (A211384Rounding.positive hd) hc
    (o.charge hr hx hy h₈ h₉ hn.1 hd' h₄ h₅) t)

end A211384Rounding
#print axioms A211384Rounding.origin_many_above
#print axioms A211384Rounding.OriginManyRows.above
