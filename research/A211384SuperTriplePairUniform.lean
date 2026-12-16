import A211384SuperTriplePairScales

/-!
# Uniform growth above a product of two prime rows
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace PairWindow

theorem large_middle (hb : 0<B) (C : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ p r, Nat.Prime p → 1<r →
      a (2*(p*q*r))*a r ≤ C*(a (p*r)*a (q*r)) → Failure (2*(p*q*r)) B := by
  obtain ⟨H,hH,hx⟩ := pick
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (above_two ((B^H*C*B)^2) 21 10 (by decide) (by decide))
  filter_upwards [scales,eventually_ge_atTop (10*T)] with q hq ht p r hp hr h
  by_contra he
  obtain ⟨u,v,hu,hv,hu₀,hv₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hq
  obtain ⟨x,hx⟩ := hx p hp
  have h₈ := picked hb hH hp hr hu hu₀ (by decide : Nat.Prime 7) (by decide) hx h₁ h₂ h he
  have h₉ := picked hb hH hp hr hv hv₀ (by decide : Nat.Prime 5) (by decide) hx h₃ h₄ h he
  have hx₁ := hx.1
  have h₀ : p*v ≤ x*u := by nlinarith [Nat.mul_le_mul_left p h₅,Nat.mul_le_mul_right u hx₁]
  have h₁₀ : 21*(p*u)≤10*(x*v) := by nlinarith [Nat.mul_le_mul hx₁ h₆]
  have h₁₁ := increasing.monotone (Nat.mul_le_mul_right r h₀)
  have h₁₂ : T≤p*u*r := (show T≤u by omega).trans ((Nat.le_mul_of_pos_left _ hp.pos).trans
    (Nat.le_mul_of_pos_right _ (by omega)))
  have h₁₃ := hT _ h₁₂ (x*v*r) (by rw [←mul_assoc 21 _ r,←mul_assoc 10 _ r];exact Nat.mul_le_mul_right _ h₁₀)
  rw [sq,mul_assoc] at h₁₃
  exact h₁₃.not_ge (h₉.trans (Nat.mul_le_mul_left _ (h₁₁.trans h₈)))

theorem uniform (hb : 0<B) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p q r, n=p*q*r → Nat.Prime p → Nat.Prime q → Nat.Prime r →
      p<q → Q 2 n=2 → 2<Q 2 (n-1) → a (2*n)*a r ≤ C*(a (p*r)*a (q*r)) →
        Failure (2*n) B := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (large_middle hb C)
  have hu : ∀ᶠ r : ℕ in atTop, ∀ p q : Fin (T+1), (p:ℕ).Prime → (q:ℕ).Prime →
      (p:ℕ)<q → r.Prime → Q 2 ((p:ℕ)*(q:ℕ)*r)=2 → 2<Q 2 ((p:ℕ)*(q:ℕ)*r-1) →
        Failure (2*((p:ℕ)*(q:ℕ)*r)) B := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun q => ?_
    by_cases hh : (p:ℕ).Prime ∧ (q:ℕ).Prime ∧ (p:ℕ)<q
    · filter_upwards [Seven.drop hh.1 hh.2.1 hh.2.2 hb,eventually_ge_atTop 4]
        with r h h₀ _ _ _ hr hv hw
      obtain ⟨x,y,d,hx,hy,_,hy',_,hd,hl,hf,_⟩ := h hr hv hw
      exact ⟨x,y,d,hx,hy,.inr (by omega),by omega,hl,hf⟩
    exact Eventually.of_forall fun _ hp hq ho => (hh ⟨hp,hq,ho⟩).elim
  obtain ⟨R,hR⟩ := eventually_atTop.mp hu
  filter_upwards [eventually_gt_atTop (T*T*R)] with n hn p q r hh hp hq hr ho hv hw h
  subst n
  by_cases ht : T≤q
  · exact hT q ht p r hp hr.one_lt h
  have hr₀ : R≤r := by
    by_contra! h'
    exact hn.not_ge (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h'.le)
  exact hR r hr₀ ⟨p,by omega⟩ ⟨q,by omega⟩ hp hq ho hr hv hw

end PairWindow

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.PairWindow.large_middle
#print axioms SuperGrowth.Triple.PairWindow.uniform
