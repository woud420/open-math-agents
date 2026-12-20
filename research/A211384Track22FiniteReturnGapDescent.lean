import A211384Track22FiniteReturnGapCap

/-!
# A prime power after cancellation with a growing coefficient forces the quotient below the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_factor_divisor (hp : IsPrime p) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hd : s∣Q p z)
    (hu : 1<s) (ht : s.primeFactors.card≤1) :
    ∃ r∈z.primeFactors,r≠p ∧ s∣spanRisePart p z r := by
  obtain ⟨e,he,hv,hl⟩ := return_support hp hz ha hd
  have hm : e.card=1 := by
    by_contra hh
    rw [Finset.card_eq_zero.mp (by omega : e.card=0),Finset.prod_empty] at hl
    have := Nat.le_of_dvd (by decide : 0<1) hl
    omega
  obtain ⟨r,rfl⟩ := Finset.card_eq_one.mp hm
  have hh := Finset.mem_erase.mp (he (Finset.mem_singleton_self r))
  rw [Finset.prod_singleton] at hl
  exact ⟨r,hh.2,hh.1,hl⟩

theorem Peak.return_gap (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (ha : a (p*z)=modulus (p*z)) (hp : ReturnRough p z 1)
    (ht : (residual (Q p z) b).primeFactors.card≤1)
    (hd : 12≤dilationDepth z) (hb : returnRange z (c*b)≤z) (h₀ : 0<b) (he : c*b≤a (z-1)) (h₁ : 0<c) :
    c*Q p z≤a (z-1) := by
  by_contra! hl
  have hi := h.pair.left.large
  have hv := (residual_spec (v:=b) (q_pos (by omega : 0<p) (by omega : 0<z))).mp
    (Nat.dvd_refl _)
  have hu := Nat.pos_of_dvd_of_pos (residual_dvd (Q p z) b) (q_pos (by omega) (by omega))
  have hh := Nat.le_of_dvd (Nat.mul_pos hu (by omega : 0<b)) hv
  rw [Nat.mul_comm _ b] at hh
  have hs : 1<residual (Q p z) b := by
    by_contra! hh'
    rw [show residual (Q p z) b=1 by omega,Nat.mul_one] at hh
    have := Nat.mul_le_mul_left c hh
    omega
  obtain ⟨r,hr,hn,hv⟩ := return_factor_divisor h.pair.left (by omega) ha
    (residual_dvd _ _) hs ht
  have hw : 0<spanRisePart p z r := Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos (by omega : 0<p) (tie_mass_div hr).1))
  have hk := le_trans hh (Nat.mul_le_mul_left _ (Nat.le_of_dvd hw hv))
  have hq := Nat.mul_le_mul_left c hk
  rw [←Nat.mul_assoc] at hq
  have hi := hp r hr hn
  simp only [ne_eq,not_true_eq_false,and_false,if_false,Nat.pow_one] at hi
  exact Nat.not_lt_of_ge hb (h.return_ratio_cost hz hc (le_trans (Nat.le_mul_of_pos_left _ h₁) hq) hr hi (lt_of_lt_of_le hl hq) hd)

end A211384Rounding
#print axioms A211384Rounding.return_factor_divisor
#print axioms A211384Rounding.Peak.return_gap
