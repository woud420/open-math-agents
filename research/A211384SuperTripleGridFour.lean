import A211384SuperTripleGridProfile

/-!
# Only four kinds of earlier comparisons at smooth bases are needed
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k D : ℕ}


def loss (D : ℕ) := a (25*D) ^ (4*D^4+2)

theorem loss_pos (hD : 0<D) : 0<loss D := Nat.pow_pos (apos (by positivity))

theorem loss_bound (D : ℕ) : 4*f (25*D) * D^4 + 2*f (25*D) ≤ L (loss D) := by
  unfold loss f L
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  exact le_of_eq (by ring)

theorem Profile.second (h : Profile N D) (hD : 0<D) (hx : Scale x)
    (hd : factors d) (ht : x*x*d<N) : Second x x d (loss D) := by
  have h₀ := hx.factors
  have h₁ := h.global_E hD h₀ h₀ hd (show factors 1 from ⟨0,0,by decide⟩)
    (by rwa [mul_one])
  have hf : f 1=0 := by rw [f,show a 1=1 by decide];simp [L]
  simp only [E,mul_one,hf] at h₁
  have h₂ := f_mono h₀.pos (show x≤25*D by have := hx.bounds;omega)
  have h₃ := f_nonneg (Nat.mul_pos h₀.pos h₀.pos)
  have h₄ := loss_bound D
  have h₅ := apos (Nat.mul_pos h₀.pos hd.pos)
  have h₆ := apos (Nat.mul_pos (Nat.mul_pos h₀.pos h₀.pos) hd.pos)
  have h₇ := apos hd.pos
  apply L_le (Nat.mul_pos h₅ h₅) (Nat.mul_pos (loss_pos hD) (Nat.mul_pos h₆ h₇))
  rw [L_mul h₅ h₅,L_mul (loss_pos hD) (Nat.mul_pos h₆ h₇),L_mul h₆ h₇]
  unfold f at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]

theorem Profile.tests (h : Profile N D) (hD : 0<D) (hp : 388*D≤p) :
    ¬Failure N p (loss D) := by
  rintro (⟨x,y,z,hx,hy,hz,_,_,_,ht,hf⟩|⟨x,d,hx,hd,_,ht,hf⟩|⟨x,d,hx,hd,hl,ht,hf⟩)
  · have h₀ := f_nonneg (by positivity : 0<25*D)
    exact hf (h.balanced hD hx hy hz ht (loss_pos hD) (by linarith only [h₀,loss_bound D]))
  · exact hf (h.second hD hx hd ht)
  · have h₁ := h 3 x x d (.inl rfl) hx hx hd (by omega) ht
    exact hf (h₁.trans (Nat.mul_le_mul_right _ (loss_pos hD)))

/-- For arbitrarily large initial cutoffs D and arbitrarily large required costs C,
there is a uniform lower bound on the smallest prime. -/
theorem four (C : ℕ) (hD : 0<D) (hg : 0<G) :
    ∀ᶠ p : ℕ in atTop, ∀ q r : ℕ, p≤q → p≤r → p.Prime → q.Prime → r.Prime →
      a (2*(p*q*r)) ≤ G*M (p*q*r) → C<cost p q r ∨
      ∃ u v w d, Scale u ∧ Scale v ∧ Scale w ∧ factors d ∧ D≤d ∧ u*v*w*d<2*(p*q*r) ∧
        ¬Third u v w d 1 := by
  filter_upwards [alternative C (loss_pos hD) hg,eventually_ge_atTop (388*D)] with
    p h hl q r hpq hpr hp hq hr ha
  by_cases hf : Profile (2*(p*q*r)) D
  · exact .inl ((h q r hpq hpr hp hq hr ha).resolve_right (hf.tests hD hl))
  unfold Profile at hf
  push Not at hf
  exact .inr hf

theorem four_drop (C : ℕ) (hD : 0<D) :
    ∀ᶠ p : ℕ in atTop, ∀ q r : ℕ, p≤q → p≤r → p.Prime → q.Prime → r.Prime →
      Q 2 (p*q*r)=2 → 2<Q 2 (p*q*r-1) → C<overlap p q r ∨
      ∃ u v w d, Scale u ∧ Scale v ∧ Scale w ∧ factors d ∧ D≤d ∧ u*v*w*d<2*(p*q*r) ∧
        ¬Third u v w d 1 := by
  filter_upwards [four C hD (by decide : 0<4)] with p h q r hpq hpr hp hq hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  have ha := two_m (by omega) hv hw
  exact (h q r hpq hpr hp hq hr ha).imp_left (fun he => he.trans_le (cost_le hp hq hr))

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.four
#print axioms SuperGrowth.Triple.Uniform.Grid.four_drop
