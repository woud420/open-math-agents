import A211384Track22Cover

/-!
# Eliminating simultaneous resets for prime power bases
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem IsPrime.power_cover (hr : IsPrime r) (p k : Nat) : cover p r (r^k) := by
  intro d hd ht
  by_cases he : r∣d
  · exact Or.inr he
  have hh := (hr.coprime_of_not_dvd he).symm.pow_right k
  have h₁ := hh.dvd_of_dvd_mul_left (by rw [Nat.mul_one];exact ht : d∣r^k*1)
  have := Nat.eq_one_of_dvd_one h₁
  omega

theorem covered_reset (hp : IsPrime p) (hr : IsPrime r)
    (hx : 0<x) (hc : cover p r (r*x)) (he : a (p*(r*x))=modulus (p*(r*x))) :
    Q p (r*x)∣residual (Q p x) (Q r x) := by
  rw [reset_quotient he]
  exact pitch_cover hp (by have := hr.large;omega) hx hc

theorem Peak.exclude_pair (h : Peak p q (r*x)) (hr : IsPrime r) (hx : 1<x)
    (hp : Q p (r*x)∣residual (Q p x) (Q r x))
    (hq : Q q (r*x)∣residual (Q q x) (Q r x)) : False := by
  rcases h.pair.odd with h₁|h₂
  · exact (h.collapse hr (.inl h₁) hx hp).2.2 (Nat.dvd_trans hq (residual_dvd ..))
  exact (h.symm.collapse hr (.inl h₂) hx hq).2.2 (Nat.dvd_trans hp (residual_dvd ..))

theorem Peak.exclude_cover (h : Peak p q (r*x)) (hr : IsPrime r) (hx : 1<x)
    (hp : cover p r (r*x)) (hq : cover q r (r*x)) :
    ¬(a (p*(r*x))=modulus (p*(r*x)) ∧ a (q*(r*x))=modulus (q*(r*x))) := by
  rintro ⟨h₁,h₂⟩
  exact h.exclude_pair hr hx (covered_reset h.pair.left hr (by omega) hp h₁)
    (covered_reset h.pair.right hr (by omega) hq h₂)

theorem Peak.exclude_power (h : Peak p q (r^(k+2))) (hr : IsPrime r) :
    ¬(a (p*r^(k+2))=modulus (p*r^(k+2)) ∧ a (q*r^(k+2))=modulus (q*r^(k+2))) := by
  have hp := hr.power_cover p (k+2)
  have hq := hr.power_cover q (k+2)
  rw [Nat.pow_succ'] at hp hq h ⊢
  apply h.exclude_cover hr _ hp hq
  rw [Nat.pow_succ']
  have hh := hr.large
  exact Nat.lt_of_lt_of_le hh (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

theorem Peak.power_test (h : Peak p q (r^(k+2))) (hr : IsPrime r) :
    (∃ d, d ∣ a (r^(k+2)) ∧
      ¬(exactTest p q (r^(k+2))).fits (proposal a (r^(k+2)) d (r^(k+2)))) ↔
        a (r^(k+2))=a (r^(k+2)-1)+1 := by
  have hh := hr.large
  have hz : 3≤r^(k+2) := by
    rw [Nat.pow_succ']
    have ht : 1<r^(k+1) := by
      rw [Nat.pow_succ']
      exact Nat.lt_of_lt_of_le hh (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    have := Nat.mul_le_mul (by omega : 2≤r) (by omega : 2≤r^(k+1))
    omega
  rw [exact_base_iff h.pair.left.large h.pair.right.large hz]
  exact ⟨fun z => z.1,fun z => ⟨z,h.exclude_power hr⟩⟩

end A211384Rounding
#print axioms A211384Rounding.IsPrime.power_cover
#print axioms A211384Rounding.Peak.exclude_pair
#print axioms A211384Rounding.Peak.exclude_cover
#print axioms A211384Rounding.Peak.exclude_power
#print axioms A211384Rounding.Peak.power_test
