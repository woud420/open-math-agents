import A211384Jump17Sparse

/-!
# At most one exceptional multiplier in each short interval

For x=⌈n/p⌉ the loss at the original n is at least 2^17 at all but
one multiplier in every interval of ratio 3/2, if no earlier decrease
occurs. No factorization or primality assumption is required.
-/

namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
variable {N n p q x y k K : ℕ}

theorem many (hv : mult 2 n=2) (he : ¬Decrease (2*n))
    (hp : 5≤p) (hq : p<q) (hs : 2*q≤3*p) (hn : q^2≤n) (hl : 12000*p<n) :
    Stretched n p (block n p) (2^17) ∨ Stretched n q (block n q) (2^17) := by
  have hn₀ : 0<n := by omega
  obtain ⟨h₁,h₂⟩ := block_cut hn₀ (show 0<p by omega)
  obtain ⟨h₃,h₄⟩ := block_cut hn₀ (show 0<q by omega)
  obtain ⟨hx,hy⟩ := comparable hp hq hs hn
  have hf : 12000≤block n p-1 := by
    rw [mul_comm 12000] at hl
    have := Nat.lt_of_mul_lt_mul_left (hl.trans_le h₂)
    omega
  have hh : 2*(block n p-1)<2*n := by
    have := Nat.le_mul_of_pos_left (block n p-1) (show 0<p by omega)
    omega
  exact (two_stretches hv h₃ h₄ h₁ h₂ hx hy (by decide : 0<2^17)
    (le_trans (by decide) (A211384GrowthTriple.high_double he hf hh))).symm

theorem window (hv : mult 2 n=2) (he : ¬Decrease (2*n))
    (hp : 5≤p) (hs : 2*q≤3*p) (hn : q^2≤n) (hl : 12000*q<n) :
    ∃ r, ∀ s, p≤ s → s≤q → s≠r → Stretched n s (block n s) (2^17) := by
  by_cases h : ∃ r, p≤r ∧ r≤q ∧ ¬Stretched n r (block n r) (2^17)
  · obtain ⟨r,hr,hr',hh⟩ := h
    refine ⟨r, fun s hs₁ hs₂ hn₁ => ?_⟩
    rcases hn₁.lt_or_gt with hsr|hsr
    · exact (many hv he (by omega) hsr (by omega) ((Nat.pow_le_pow_left hr' 2).trans hn)
        (by omega)).resolve_right hh
    exact (many hv he (by omega) hsr (by omega) ((Nat.pow_le_pow_left hs₂ 2).trans hn)
      (by omega)).resolve_left hh
  exact ⟨0,fun s hs₁ hs₂ _ => Classical.byContradiction fun hh => h ⟨s,hs₁,hs₂,hh⟩⟩

theorem two_small (hn : 7≤n) (hv : mult 2 n=2) (he : ¬Decrease (2*n)) :
    Stretched n 5 (block n 5) (2^17) ∨ Stretched n 7 (block n 7) (2^17) := by
  have := low_double hn hv
  exact many hv he (by decide) (by decide) (by decide) (by omega) (by omega)

end A211384Jump17
#print axioms A211384Jump17.many
#print axioms A211384Jump17.window
#print axioms A211384Jump17.two_small
