import A211384Track22LevelAlternative
import A211384Track22StepSix

/-!
# An odd minimum has at most one exceptional deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem OddFloor.level_split (h : OddFloor n b t u c y) (hp : Factor y p) (hl : u≤p) :
    (Level 2 y ∧ multiplier (2*y)=Nat.gcd (multiplier y) c) ∨
    ∃ x, y=p*x ∧ 1<x ∧ x<u ∧ Q 2 x<c ∧
      multiplier (2*y)=Nat.gcd c (Nat.gcd (a y/CoreMod p y) (Q p (2*x))) ∧
      multiplier (2*y)∣residual c (Q 2 x)*multiplier y ∧
      Nat.gcd c (multiplier y)∣residual (Q 2 x) c*multiplier (2*y) := by
  have hy := h.large
  have hh₀ := hp.prime.large
  by_cases he : Level 2 y
  · exact .inl ⟨he,by rw [he.greedy twoPrime (by omega),h.low]⟩
  right
  obtain ⟨x,hx⟩ := hp.dvd
  have hx' := Nat.pos_of_mul_pos_left (by omega : 0<p*x)
  have hx₁ : 1<x := by
    obtain ⟨r,s,_,_,hr,hs,_,_,_,hl',_⟩ := h.four
    have hd : ∀ k, Factor y k → k≠p → k∣x := fun k hk hn =>
      (hk.coprime hp hn).dvd_of_dvd_mul_left (by rw [←hx];exact hk.dvd)
    by_cases hr' : r=p
    · exact Nat.lt_of_lt_of_le hs.prime.large (Nat.le_of_dvd hx' (hd s hs (by omega)))
    exact Nat.lt_of_lt_of_le hr.prime.large (Nat.le_of_dvd hx' (hd r hr hr'))
  have ht : Q 2 x≠c := by
    intro hi
    apply he
    intro r d hr hh
    by_cases hpr : r=p
    · subst r
      rw [←Nat.mul_left_cancel (by omega : 0<p) (hx.symm.trans hh),hi,h.low]
    have hd := (hp.coprime (show Factor y r from ⟨hr,d,hh⟩) (by omega)).dvd_of_dvd_mul_left
      (show p∣r*d by rw [←hh];exact hp.dvd)
    exact h.level_on hl d hd (by rw [hh];exact Nat.dvd_mul_left ..)
  have hd : x∣y := by rw [hx];exact Nat.dvd_mul_left ..
  have hf : x<u := Nat.lt_of_not_ge fun hh=>ht (h.same hd hh)
  have hv := h.before.odd_divisor hx₁ h.odd hd h.early
  rw [h.low] at hv
  refine ⟨x,hx,hx₁,hf,by omega,?_⟩
  have hh := h.level_on hl
  have hm := h.low
  rw [hx] at hh hm ⊢
  rw [←hm]
  exact ⟨hh.greedy twoPrime hp.prime hx₁,hh.denominators twoPrime hp.prime hx₁⟩

theorem Peak.level_binary (h : Peak 2 q z) (ho : ¬2∣z)
    (hl : 23≤q ∨ (12≤q ∧ ¬IsPrime z)) : 7≤Q 2 z := by
  obtain ⟨y,hy,hi,hq,hc,_⟩ := h.level_prior (.inr ho)
  have ht : 23≤y := by
    rcases hl with hh|⟨hh,hh'⟩
    · omega
    have := hc hh'
    omega
  have := h.before.step_six ht (by rw [Nat.mul_assoc];omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.OddFloor.level_split
#print axioms A211384Rounding.Peak.level_binary
