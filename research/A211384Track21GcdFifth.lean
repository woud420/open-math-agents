import A211384Track21GcdFourth

/-!
# The last two exceptional factors at l=2 are also impossible
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem aligned_every_strict (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (hu : d≤1250000) :
    mult r ((l+1)*d)< mult r (l*d) := by
  by_cases ho : l≠2 ∨ (r≠3 ∧ r≠5)
  · exact aligned_all_strict h f he hb hd hr ht hu ho
  push Not at ho
  obtain ⟨hl,hr'⟩ := ho
  by_contra! hh
  have hp := (aligned_square_far h f he (by omega)).2
  rw [hl,ht] at hp
  obtain ⟨ha,hb',_⟩ := (aligned_reduce h f he hb hd hr ht).resolve_left hh.not_gt
  have h₀ : 1165710≤3*d := by
    have := Nat.mul_le_mul_right d (show r≤5 by omega)
    omega
  have h₁ := span_eight h₀ (by omega) (show 8*(l*d)≤7*(3*d) by rw [hl];omega)
  rw [show 3*d=(l+1)*d by rw [hl],mult_eq l,mult_eq (l+1),ha,hb',←mul_assoc] at h₁
  have := Nat.le_of_mul_le_mul_right h₁ (pos _ (by omega))
  have := h.limits.2.1.trans (mult_lower (show 0<d by omega) l)
  omega

theorem aligned_flat_size (h : Aligned n p q l V)
    (f : Aligned.Grid l (q-p) V B) (he : ¬Decrease (l*(l+1)*(q-p)))
    (hb : 1<B) (hd : 1<d) (hr : 1<r) (ht : q-p=r*d)
    (h₀ : mult r (l*d)≤ mult r ((l+1)*d)) :
    1250000<d ∧ (l=2 ∨ (4∣l ∧ mult 4 ((r*l+1)*d)=mult 4 d)) := by
  refine ⟨lt_of_not_ge (fun hh => h₀.not_gt (aligned_every_strict h f he hb hd hr ht hh)),?_⟩
  rcases h.limits.2.1.eq_or_lt with hh|hh
  · exact .inl hh.symm
  obtain ⟨k,hk,hk'⟩ := aligned_pure h f he hb
  have hk₂ : 2≤k := by by_contra! hx;rw [show k=1 by omega] at hk';omega
  exact .inr ⟨by rw [hk'];exact pow_dvd_pow 2 hk₂,(aligned_flat_four h f he hb hd hr ht hh h₀).2⟩

end A211384Track20
#print axioms A211384Track20.aligned_every_strict
#print axioms A211384Track20.aligned_flat_size
