import A211384WideDouble

/-!
# A test for a short final window at a square

Any power upper envelope on the earlier logarithms forces a gap in the
permitted half-scale logarithms when the last p indices cost only a(p).
The same bound applies with an arbitrary upper bound on the width.
-/

noncomputable section
namespace A211384Wide
open Finset Filter Topology A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2000000

def half (p : ℕ) := p^2/2
def lower (p : ℕ) := half p - p/4
def window (p : ℕ) := a (p^2)-a (p*(p-1))

theorem bounds {p : ℕ} (hp : 100≤p) :
    2*p≤lower p ∧ lower p+p/4=half p ∧ half p≤(p/4)^4 ∧
    p*(p-1)≤2*lower p ∧ 2*half p≤p^2 := by
  have h₀ := Nat.mul_le_mul_left p hp
  have h₁ : p ≤ (p/4)^2 := by
    have h₂ : p≤5*(p/4) := by omega
    exact h₂.trans ((Nat.mul_le_mul_right _ (show 5≤p/4 by omega)).trans_eq (sq _).symm)
  unfold lower half
  rw [Nat.mul_sub,mul_one,show (p/4)^4=((p/4)^2)^2 by ring]
  have h₂ := Nat.pow_le_pow_left h₁ 2
  rw [sq p] at h₂ ⊢
  omega

theorem lower_large : Tendsto lower atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop 100] with p hp
  exact le_trans (Nat.le_mul_of_pos_left _ (by decide)) (bounds hp).1

theorem half_large : Tendsto half atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.sub_le ..) lower_large

theorem width_large : Tendsto (fun p : ℕ => p/4) atTop atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [eventually_ge_atTop (x*4)] with p hp
  exact (Nat.le_div_iff_mul_le (by decide)).mpr hp

theorem test {α ε C : ℝ} (ha : 0<α) (he : 0<ε) (hc : 0<C) :
    ∀ᶠ p : ℕ in atTop, envelope α C (p^2) →
      a (lower p) ≤ window p ∨ a (p^2) ≤ (a (half p)+1)*window p ∨
        2*L (lower p)<(1+ε)*L (p^2) := by
  filter_upwards [width_large.eventually (cost ha he hc),eventually_ge_atTop 100]
    with p h hp hC
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := bounds hp
  have h₅ := h 2 (lower p) (p^2) (p*(p-1)) (window p) (by decide) (by omega)
    (by omega) h₃ (by rw [h₁];exact h₄) (by unfold window;omega) hC
  rwa [h₁] at h₅

theorem short_gap {α ε C : ℝ} (ha : 0<α) (he : 0<ε) (hc : 0<C) :
    ∀ᶠ p : ℕ in atTop, envelope α C (p^2) → window p≤a p →
      L (p^2) ≤ L (half p)+L p+Real.log 2 ∨ 2*L (lower p)<(1+ε)*L (p^2) := by
  filter_upwards [test ha he hc,eventually_ge_atTop 100] with p hs hp hC hw
  obtain ⟨h₀,h₁,_⟩ := bounds hp
  have h₂ := SuperGrowth.increasing (show p<lower p by omega)
  apply Or.imp_left _ ((hs hC).resolve_left (by omega))
  intro h
  have hp₀ := pos p (by omega)
  have hh := pos (half p) (by omega)
  have h₃ : a (p^2)≤a (half p)*a p*2 := by
    apply h.trans
    exact (Nat.mul_le_mul (show a (half p)+1 ≤ 2*a (half p) by omega) hw).trans_eq (by ring)
  unfold L
  rw [←Real.log_mul (by positivity) (by positivity),←Real.log_mul (by positivity) (by norm_num)]
  exact Real.log_le_log (by exact_mod_cast pos (p^2) (by positivity)) (by exact_mod_cast h₃)

theorem L_atTop : Tendsto L atTop atTop := by
  have ht : Tendsto a atTop atTop := tendsto_atTop_mono (fun p => SuperGrowth.increasing.id_le p) tendsto_id
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)

theorem L_pos {n : ℕ} (hn : 1<n) : 0<L n :=
  Real.log_pos (by exact_mod_cast hn.trans_le (SuperGrowth.increasing.id_le n))

theorem forced_growth {α ε C δ : ℝ} (ha : 0<α) (he : 0<ε) (hc : 0<C) :
    ∀ᶠ p : ℕ in atTop, envelope α C (p^2) →
      (1+ε)*L (p^2) ≤ 2*L (lower p) →
      L (half p) ≤ (1-δ)*L (p^2) →
      δ*L (p^2) ≤ Real.log (window p:ℝ) + Real.log 2 := by
  filter_upwards [test ha he hc,eventually_ge_atTop 100] with p hs hp hC h₁ h₂
  obtain ⟨h₃,h₄,h₅,_⟩ := bounds hp
  have h₆ := SuperGrowth.increasing.monotone (show lower p≤half p by omega)
  have hl := pos (lower p) (by omega)
  have hu := pos (half p) (by omega)
  have hw : 0<window p := Nat.sub_pos_of_lt (SuperGrowth.increasing
    (by rw [sq];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)))
  have h₇ : a (p^2)≤a (half p)*window p*2 := by
    rcases hs hC with h|h|h
    · have h₈ : L (p^2)≤2*L (lower p) := by
        have := L_pos (show 1<p^2 by nlinarith)
        nlinarith
      have h₉ : a (p^2)≤a (lower p)^2 := by
        have hj := (Real.log_le_log_iff (show (0:ℝ)<a (p^2) by exact_mod_cast pos (p^2) (by positivity))
          (by positivity : (0:ℝ)<((a (lower p):ℝ)^2))).mp
        have ht : (a (p^2):ℝ)≤(a (lower p):ℝ)^2 := hj (by rw [Real.log_pow]; norm_num;exact h₈)
        exact_mod_cast ht
      rw [sq (a (lower p))] at h₉
      exact h₉.trans ((Nat.mul_le_mul h₆ h).trans (Nat.le_mul_of_pos_right _ (show 0<2 by decide)))
    · exact h.trans ((Nat.mul_le_mul_right _ (show a (half p)+1≤2*a (half p) by omega)).trans_eq
        (by ring))
    exact False.elim (h₁.not_gt h)
  have h₈ := Real.log_le_log (show (0:ℝ)<a (p^2) by exact_mod_cast pos (p^2) (by positivity))
    (by exact_mod_cast h₇ : (a (p^2):ℝ)≤a (half p)*(window p:ℝ)*2)
  rw [Real.log_mul (by positivity) (by norm_num),Real.log_mul (by positivity) (by positivity)] at h₈
  unfold L at *
  linarith only [h₂,h₈]

#print axioms short_gap
#print axioms forced_growth
end A211384Wide
