import A211384WideTripleJump
import A211384WidePower

/-!
# Cubic alternative for the final interval

Apply the second-difference estimate at three simultaneous rough sites.
A width far below the lower half term forces a cubic inequality or
a narrow range for the logarithm of the square around twice the half.
-/

namespace A211384Wide
open A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 5000

private theorem simultaneous {p : ℕ} (hp : 2^1330≤p) :
    ∃ u y : ℕ, 0<u ∧ lower p≤6*u-2 ∧ 6*u+1≤half p ∧
      0<y ∧ y^1400<p^2799 ∧
      a (6*u-1) ≤ a (6*u-2)+a y^2800 ∧
      a (6*u+1) ≤ a (6*u)+a y^2800 ∧
      a (6*u+1)-a (6*u-2) ≤ 3*(a (3*u)/a u)*a (2*u)*a y^2800 := by
  obtain ⟨h₀,_,_,_,h₁⟩ := bounds (show 100≤p by omega)
  obtain ⟨u,hu,hl,hh,hr,hr₁,hr₂⟩ := rough_site hp
  obtain ⟨v,hv,hv',h₂⟩ := outer_jump hp (show 3≤6*u-1 by omega) (by omega) hr₁
  obtain ⟨w,hw,hw',h₃⟩ := outer_jump hp (show 3≤6*u+1 by omega) (by omega) hr₂
  obtain ⟨z,hz,hz',h₄⟩ := middle_jump hp hu (by omega) hr
  let y := max (max v w) z
  have hy : 0<y := by unfold y; omega
  have hy' : y^1400<p^2799 := by
    have h' : y=v ∨ y=w ∨ y=z := by unfold y; omega
    rcases h' with h|h|h
    · exact (congrArg (·^1400) h).trans_lt hv'
    · exact (congrArg (·^1400) h).trans_lt hw'
    exact (congrArg (·^1400) h).trans_lt hz'
  have hs (s : ℕ) (h : s≤y) : a s^2800≤a y^2800 :=
    Nat.pow_le_pow_left (SuperGrowth.increasing.monotone h) _
  have h₅ := h₂.trans (Nat.add_le_add_left (hs v (by unfold y;omega)) _)
  have h₆ := h₃.trans (Nat.add_le_add_left (hs w (by unfold y;omega)) _)
  have h₇ := h₄.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hs z (by unfold y;omega))) _)
  have h₈ : 0<(a (3*u)/a u)*a (2*u) :=
    Nat.mul_pos (Nat.div_pos (SuperGrowth.increasing.monotone (by omega)) (pos _ hu)) (pos _ (by omega))
  have h₉ := Nat.le_mul_of_pos_left (a y^2800) h₈
  rw [Nat.sub_sub,show (1:ℕ)+1=2 by rfl] at h₅
  rw [Nat.add_sub_cancel] at h₆
  refine ⟨u,y,hu,hl,hh,hy,hy',h₅,h₆,?_⟩
  rw [mul_assoc 3,mul_assoc 3]
  omega

private theorem multiple_terms {p i j k t Z : ℕ} (hp : 100≤p)
    (hi : lower p≤ i) (hij : i<j) (hjk : j<k) (hkt : k<t) (ht : t≤half p)
    (h₁ : a j≤a i+Z) (h₂ : a t≤a k+Z) :
    a (lower p) ≤ 4*Z*window p ∨ a (p^2) ≤ 2*window p*a (half p)^2 ∨
      a (lower p)^3 ≤ 4*a (p^2)*Z^2*(a t-a i) := by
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
  have h₄ := SuperGrowth.increasing.monotone (show 2*i≤2*j by omega)
  have h₅ := SuperGrowth.increasing.monotone (show 2*j≤2*k by omega)
  have h₆ := SuperGrowth.increasing.monotone (show 2*k≤2*t by omega)
  have h₇ := SuperGrowth.increasing.monotone (show 2*t≤p^2 by omega)
  rw [hx] at h₃ h₄
  rw [hy] at h₄ h₅
  rw [hz] at h₅ h₆
  rw [hv] at h₆ h₇
  have h₈ := SuperGrowth.increasing.monotone hi
  rcases curvature (pos i (by omega)) (SuperGrowth.increasing hij) (SuperGrowth.increasing hjk)
    (SuperGrowth.increasing hkt) hv₀ hw
    (show a (p^2)≤a i*x+window p by unfold window;omega) h₄ h₅ h₆ h₇ h₁ h₂ with h|h|h
  · exact Or.inl (h₈.trans h)
  · exact Or.inr (Or.inl (h.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (SuperGrowth.increasing.monotone ht) _))))
  exact Or.inr (Or.inr ((Nat.pow_le_pow_left h₈ _).trans h))

theorem curved_width {p : ℕ} (hp : 2^1330≤p) :
    ∃ u y : ℕ, 0<u ∧ lower p≤6*u-2 ∧ 6*u+1≤half p ∧
      0<y ∧ y^1400<p^2799 ∧
      (a (lower p) ≤ 4*a y^2800*window p ∨ a (p^2) ≤ 2*window p*a (half p)^2 ∨
        a (lower p)^3 * a u ≤ 12*a (p^2)*a y^8400*a (3*u)*a (2*u)) := by
  obtain ⟨u,y,hu,hl,hh,hy,hy',hv,hw,hz⟩ := simultaneous hp
  refine ⟨u,y,hu,hl,hh,hy,hy',?_⟩
  rcases multiple_terms (by omega : 100≤p) hl (j:=6*u-1) (k:=6*u) (by omega) (by omega) (by omega) hh hv hw
    with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  right; right
  have h₀ := h.trans (Nat.mul_le_mul_left _ hz)
  refine (Nat.mul_le_mul_right (a u) h₀).trans_eq ?_
  have h₁ := Nat.div_mul_cancel (term_dvd (dvd_mul_left u 3))
  calc
    _ = 12*a (p^2)*a y^8400*(a (3*u)/a u*a u)*a (2*u) := by ring
    _ = _ := by rw [h₁]

#print axioms curved_width
end A211384Wide
