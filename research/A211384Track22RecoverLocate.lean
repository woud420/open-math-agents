import A211384Track22RecoverTwelve

/-!
# The unit step is fixed two positions after the prime start
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem clock_position (hy : 12 ∣ y) (hw : 2 ≤ w) (hu : w ≤ 4)
    (hg : a (y+(w+1)) ≤ a y+2*w) :
    a (y+2) = a y+3 ∧ a (y+3) = a y+4 ∧
    (3 ≤ w → a (y+4) = a y+6) := by
  have h₀ := clock_dvd hy clock_12
  have h₁ := clock_dvd (by omega : 2 ∣ y+2) clock_2
  have h₂ := clock_dvd (by omega : 3 ∣ y+3) clock_3
  have h₃ := clock_dvd (by omega : 4 ∣ y+4) clock_4
  have h₄ := gap (show y ≤ y+2 by omega)
  have h₅ := increases (y+2)
  have h₆ := increases (y+3)
  have h₇ := gap (show y+3 ≤ y+(w+1) by omega)
  rw [show y+2+1=y+3 by omega] at h₅
  rw [show y+3+1=y+4 by omega] at h₆
  refine ⟨by omega,by omega,?_⟩
  intro hw'
  have := gap (show y+4 ≤ y+(w+1) by omega)
  omega

theorem Miss.prime_position (h : Miss n p x w b) (hi : x.Prime) (hr : 2*r+1 = x)
    (hp : (r+1).Prime) (hx : 13 ≤ x) :
    a (x+1) = a (x-1)+3 ∧ a (x+2) = a (x+1)+1 ∧
    3 ∣ x+2 ∧ ¬(x+2).Prime ∧ (3 ≤ w → a (x+3) = a (x+1)+3) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.twelve hi hr hp hx
  have hh := clock_position h₃ h₁ h₂ (triple_gap h hi (by omega) rfl)
  rw [show x-1+2=x+1 by omega,show x-1+3=x+2 by omega,show x-1+4=x+3 by omega] at hh
  refine ⟨hh.1,by omega,by omega,?_,fun _ => by obtain ⟨_,_,he⟩ := hh;omega⟩
  intro he
  exact prime_exclude he (by decide : 1 < 3) (by omega) (by omega)

theorem Miss.prime_witness (h : Miss n p x w b) (hi : x.Prime) (hr : 2*r+1 = x)
    (hp : (r+1).Prime) (hx : 26 ≤ x) : Earlier (x+3) := by
  obtain ⟨_,ht,_,hc,_⟩ := h.prime_position hi hr hp (by omega)
  refine ⟨x+2,by omega,by omega,hc,by omega,by omega,?_⟩
  rw [←a_eq,←a_eq,show x+2-1=x+1 by omega]
  exact ht

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.clock_position
#print axioms A211384Rounding.LastFall.Miss.prime_position
#print axioms A211384Rounding.LastFall.Miss.prime_witness
