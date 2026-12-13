import A211384WideTripleWidth
import A211384WideTangent

/-!
# The cubic alternative or two squares at nearby doubled indices

The square approximation involves only W and A. If its error
vanishes, two specific intermediate deficits must be squares
after multiplication by A.
-/

namespace A211384Wide
open A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 5000

def exactDeficits (p i j : ℕ) : Prop :=
  IsSquare (a (p^2)*(a (p^2) - a (2*i))) ∧ IsSquare (a (p^2)*(a (p^2) - a (2*j)))

def GrowthTest (p : ℕ) : Prop :=
  ∃ u y : ℕ, 0<u ∧ lower p≤6*u-2 ∧ 6*u+1≤half p ∧
    0<y ∧ y^1400<p^2799 ∧
    (a (lower p) ≤ 4*a y^2800*window p ∨
      a (p^2) ≤ (a (half p)+1)*window p ∨
      a (lower p)^3 * a u ≤ 12*a (p^2)*a y^8400*a (3*u)*a (2*u))

def ExactTest (p : ℕ) : Prop :=
  ∃ u : ℕ, 0<u ∧ lower p≤6*u-2 ∧ 6*u+1≤half p ∧ exactDeficits p (6*u-2) (6*u-1)

private theorem multiple_terms {p i j k t Z : ℕ} (hp : 100≤p)
    (hi : lower p≤ i) (hij : i<j) (hjk : j<k) (hkt : k<t) (ht : t≤half p)
    (h₁ : a j≤a i+Z) (h₂ : a t≤a k+Z) :
    a (lower p) ≤ 4*Z*window p ∨ a (p^2) ≤ (a (half p)+1)*window p ∨
      NearSquare (a (p^2)) (window p) ∨ exactDeficits p i j ∨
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
  have h₄ := SuperGrowth.increasing (show 2*i<2*j by omega)
  have h₅ := SuperGrowth.increasing.monotone (show 2*j≤2*k by omega)
  have h₆ := SuperGrowth.increasing.monotone (show 2*k≤2*t by omega)
  have h₇ := SuperGrowth.increasing.monotone (show 2*t≤p^2 by omega)
  rw [hx] at h₃ h₄
  rw [hy] at h₄ h₅
  rw [hz] at h₅ h₆
  rw [hv] at h₆ h₇
  have h₈ := SuperGrowth.increasing.monotone hi
  rcases tangent (pos i (by omega)) (SuperGrowth.increasing hij) (SuperGrowth.increasing hjk)
    (SuperGrowth.increasing hkt) hv₀ hw
    (show a (p^2)≤a i*x+window p by unfold window;omega) h₄ h₅ h₆ h₇ h₁ h₂ with h|h|h|h|h
  · exact Or.inl (h₈.trans h)
  · exact Or.inr (Or.inl (h.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ
      (SuperGrowth.increasing.monotone (by omega))))))
  · exact Or.inr (Or.inr (Or.inl h))
  · unfold exactDeficits
    rw [hx,hy]
    exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.pow_le_pow_left h₈ _).trans h))))

theorem twist_width {p : ℕ} (hp : 2^1330≤p) :
    GrowthTest p ∨ NearSquare (a (p^2)) (window p) ∨ ExactTest p := by
  obtain ⟨u,y,hu,hl,hh,hy,hy',hv,hw,hz⟩ := simultaneous hp
  rcases multiple_terms (by omega : 100≤p) hl (j:=6*u-1) (k:=6*u) (by omega)
    (by omega) (by omega) hh hv hw with h|h|h|h|h
  · exact .inl ⟨u,y,hu,hl,hh,hy,hy',.inl h⟩
  · exact .inl ⟨u,y,hu,hl,hh,hy,hy',.inr (.inl h)⟩
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,hu,hl,hh,h⟩)
  refine .inl ⟨u,y,hu,hl,hh,hy,hy',.inr (.inr ?_)⟩
  have h₀ := h.trans (Nat.mul_le_mul_left _ hz)
  refine (Nat.mul_le_mul_right (a u) h₀).trans_eq ?_
  have h₁ := Nat.div_mul_cancel (term_dvd (dvd_mul_left u 3))
  calc
    _ = 12*a (p^2)*a y^8400*(a (3*u)/a u*a u)*a (2*u) := by ring
    _ = _ := by rw [h₁]

#print axioms twist_width
end A211384Wide
