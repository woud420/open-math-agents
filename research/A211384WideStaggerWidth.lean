import A211384WideStaggerBlock

/-!
# Half- and quarter-scale restrictions on the width

Choose four half-indices 2u−2 through 2u+1 with 2u−1=3v. Distinct
slopes cost a(v)a(u) times a small power loss. Equal positive slopes
force a(2u−2) into a square-root interval and give another comparison
one scale down at u.
-/

namespace A211384Wide
open A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 10000

private theorem pair_span {p i j k t Z I : ℕ} (hp : 100≤p)
    (hi : lower p≤ i) (hij : i<j) (hjk : j<k) (hkt : k<t) (ht : t≤half p)
    (h₁ : a j≤a i+Z) (h₂ : a t≤a k+I) (hI : I≤Z) :
    a i ≤ 4*Z*window p ∨ a (p^2) ≤ (a j+1)*window p ∨
      (a t≤a i+window p ∧ a i^2≤a (p^2)*window p ∧ a (p^2)≤(a i+1)^2*window p) ∨
      a i^3 ≤ 4*a (p^2)*Z*I*(a t-a i) := by
  obtain ⟨h₀,_,_,hl,hu⟩ := bounds hp
  obtain ⟨x,hx⟩ := term_dvd (dvd_mul_left i 2)
  obtain ⟨y,hy⟩ := term_dvd (dvd_mul_left j 2)
  obtain ⟨z,hz⟩ := term_dvd (dvd_mul_left k 2)
  obtain ⟨v,hv⟩ := term_dvd (dvd_mul_left t 2)
  have hv₀ : 0<v := Nat.pos_of_mul_pos_left
    (show 0<a t*v by rw [←hv];exact pos _ (by omega))
  have hw : 0<window p := Nat.sub_pos_of_lt (SuperGrowth.increasing
    (by rw [sq];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)))
  have h₃ := SuperGrowth.increasing.monotone (show p*(p-1)≤2*i by omega)
  have h₄ := SuperGrowth.increasing (show 2*i<2*j by omega)
  have h₅ := SuperGrowth.increasing.monotone (show 2*j≤2*k by omega)
  have h₆ := SuperGrowth.increasing.monotone (show 2*k≤2*t by omega)
  have h₇ := SuperGrowth.increasing.monotone (show 2*t≤p^2 by omega)
  rw [hx] at h₃ h₄
  rw [hy] at h₄ h₅
  rw [hz] at h₅ h₆
  rw [hv] at h₆ h₇
  rcases alternatives_pair (pos i (by omega)) (SuperGrowth.increasing hij)
    (SuperGrowth.increasing hjk) (SuperGrowth.increasing hkt) hv₀ hw
    (show a (p^2)≤a i*x+window p by unfold window;omega) h₄ h₅ h₆ h₇ h₁ h₂ hI
    with h|h|⟨hv,h,h₈⟩|h
  · exact .inl h
  · exact .inr (.inl h)
  · have h₉ := Nat.le_mul_of_pos_left (a t-a i) (show 0<x-y by omega)
    exact .inr (.inr (.inl ⟨by omega,h₈⟩))
  exact .inr (.inr (.inr h))

theorem stagger_width {p : ℕ} (hp : 2^1330≤p) :
    ∃ u v y : ℕ, 0<v ∧ 2*u=3*v+1 ∧ lower p≤2*u-2 ∧ 2*u+1≤half p ∧
      0<y ∧ y^1400<p^2799 ∧
      let x := a (2*u-2)
      let A := a (p^2)
      let W := window p
      x ≤ 4*(a v*a y^2800)*W ∨
      A ≤ (a (2*u-1)+1)*W ∨
      (a (2*u+1) ≤ x+W ∧ x^2≤A*W ∧ A≤(x+1)^2*W ∧ QuarterCost u (a y^2800) W) ∨
      x^3 ≤ 12*A*a v*a u*a y^8400 := by
  obtain ⟨u,v,y,hv,he,hl,hh,hy,hy',h₁,h₂,h₃,h₄⟩ := stagger_block hp
  refine ⟨u,v,y,hv,he,hl,hh,hy,hy',?_⟩
  have h₀ : 100≤p := by omega
  have hu : 3≤u := by have := (bounds h₀).1;omega
  have h₅ := Nat.le_mul_of_pos_left (a y^2800) (pos v hv)
  rcases pair_span h₀ hl (j:=2*u-1) (k:=2*u) (by omega) (by omega) (by omega) hh h₁ h₂ h₅
    with h|h|⟨hw,hx,ha⟩|h
  · exact .inl h
  · exact .inr (.inl h)
  · have hw' := SuperGrowth.increasing (show 2*u<2*u+1 by omega)
    exact .inr (.inr (.inl ⟨hw,hx,ha,inside hu (by omega) h₄⟩))
  exact .inr (.inr (.inr ((h.trans (Nat.mul_le_mul_left _ h₃)).trans_eq (by ring))))

#print axioms stagger_width
end A211384Wide
