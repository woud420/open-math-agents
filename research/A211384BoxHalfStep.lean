import A211384BoxHalf

/-!
# The half-index estimate applied to unit steps
-/

namespace A211384BoxHalf
open Filter SuperGrowth A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 1000000

private theorem modulus_le {q : ℕ} (hq : q.Prime) :
    (2*q).properDivisors.lcm a ≤ 3*a q := by
  apply Nat.le_of_dvd (Nat.mul_pos (by decide) (pos q hq.pos))
  apply lcm_dvd_of_cofactors _ (by have := hq.pos; positivity)
  intro r hr
  rw [Nat.primeFactors_mul (by decide) hq.ne_zero,Nat.prime_two.primeFactors,
    hq.primeFactors] at hr
  simp only [Finset.mem_union,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl
  · rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact dvd_mul_left ..
  rw [Nat.mul_div_cancel _ hq.pos,show a 2 = 3 by decide]
  exact dvd_mul_right ..

theorem narrow {q p K L : ℕ} (hpq : p+1=2*q) (hq : q.Prime) (hq₀ : 3 ≤ q)
    (hp : p.Prime) (hK : a (p-1) = K * a (q-1)) (hL : a (p+1) = L*a q)
    (hk : K < a q) : K ≤ L ∧ L ≤ K+2 := by
  have h₁ := OMA.A211384.prime_increment q hq₀ hq
  have h₂ := OMA.A211384.prime_increment p (by omega) hp
  have h₃ : a (p-1)+K = K*a q := by rw [hK,h₁,mul_add,mul_one]
  have h₄ : a p < a (p+1) := increasing (Nat.lt_succ_self p)
  have h₅ : a (p+1) ≤ a p + 3*a q := by
    refine le_trans ?_ (Nat.add_le_add_left (modulus_le hq) (a p))
    rw [← hpq,recurrence (p+1) (by omega),Nat.add_sub_cancel,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  constructor
  · by_contra! h
    have := Nat.mul_le_mul_right (a q) (show L+1 ≤ K by omega)
    rw [add_mul,one_mul] at this
    omega
  by_contra! h
  have := Nat.mul_le_mul_right (a q) (show K+3 ≤ L by omega)
  rw [add_mul] at this
  have h₆ : 2 ≤ K := by
    have h₆ := increasing (show q-1<p-1 by omega)
    exact Nat.lt_of_mul_lt_mul_right (show 1*a (q-1) < K*a (q-1) by omega)
  omega

def Root (E F K L H : ℕ) : Prop :=
  ∃ d R : ℕ, 0 < d ∧ d ≤ 2 ∧ L=K+d ∧ E*R+K*(H+1)=H*K^2 ∧
    ((R=H*d^2 ∧ H ∣ K ∧ (L:ℤ) ∣ (H:ℤ)*d^2*F-d*(H+1)) ∨
      (R=H*d^2+d*(H+1) ∧ L ∣ R*F))

theorem restriction {q p K L H : ℕ} (hpq : p+1=2*q) (hq : q.Prime) (hq₀ : 3 ≤ q)
    (hp : p.Prime) (hK : a (p-1) = K * a (q-1)) (hL : a (p+1) = L*a q)
    (hH : 2 ≤ H) (hb : a (p^2-1) = a (p-1)*(a p*H+1)) :
    a q < 784*H^5 ∨ (a q)^2 < H^2*K^3 ∨ Root (a q) (a (q-1)) K L H := by
  have h₁ := OMA.A211384.prime_increment q hq₀ hq
  have h₂ : a p = K*a (q-1)+1 := by rw [OMA.A211384.prime_increment p (by omega) hp,hK]
  have h₃ : 2 ≤ K := by
    have h₆ := increasing (show q-1<p-1 by omega)
    exact Nat.lt_of_mul_lt_mul_right (show 1*a (q-1) < K*a (q-1) by omega)
  by_cases h : a q ≤ K
  · refine .inr (.inl ((Nat.pow_le_pow_left h 2).trans_lt ?_))
    have ht := Nat.pow_lt_pow_right (show 1 < K by omega) (by decide : 2 < 3)
    exact ht.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have hdiv : L*a q ∣ K*a (q-1)*(a p*H+1) := by
    rw [← hK,← hb,← hL]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  obtain ⟨R,hr,hR⟩ := A211384BoxHalf.first h₁ h₂ h₃ hH hdiv
  by_cases hsm : K ≤ 28*H^2
  · exact .inl (small hsm hR hr (by omega))
  obtain ⟨hl,hu⟩ := narrow hpq hq hq₀ hp hK hL (by omega)
  let d := L-K
  have hd : L = K+d := by unfold d; omega
  have hd' : d ≤ 2 := by omega
  have hm := polynomial h₁ h₂ hdiv hR hd
  by_cases hn : ((R:ℤ)-H*d^2)*(R-H*d^2-d*(H+1)) = 0
  · obtain ⟨h₄,h₅⟩ := roots h₁ hR hd hn hr
    exact .inr (.inr ⟨d,R,h₄,hd',hd,hR,h₅⟩)
  exact .inr (.inl (estimate (by omega) hH hR hd hd' hm hn))

theorem asymptotic (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q K L H : ℕ, p+1=2*q → q.Prime → p.Prime →
      a (p-1) = K * a (q-1) → a (p+1) = L*a q → 2 ≤ H → H ≤ p^D →
      a (p^2-1) = a (p-1)*(a p*H+1) →
      (a q)^2 < H^2*K^3 ∨ Root (a q) (a (q-1)) K L H := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (superpolynomial (1+2*D*5))
  filter_upwards [eventually_gt_atTop (2*N),eventually_gt_atTop 1568]
    with p hn hp' q K L H hpq hq hp hK hL hH hH' hb
  have h₁ := hN q (by omega)
  apply (restriction hpq hq (by omega) hp hK hL hH hb).resolve_left
  rw [pow_add,pow_one,pow_mul,pow_mul] at h₁
  have h₂ : p ≤ q^2 := by nlinarith
  exact not_lt_of_ge ((Nat.mul_le_mul (show 784 ≤ q by omega)
    (Nat.pow_le_pow_left (hH'.trans (Nat.pow_le_pow_left h₂ D)) 5)).trans h₁.le)

end A211384BoxHalf
