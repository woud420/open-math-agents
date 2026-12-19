import A211384Track22MixedAway

/-!
# All low odd multiples of eleven have large greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.mixed_eleven_spacing (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → 11∣y → a y≤c*modulus y →
      OtherSpacing 11 22 y := by
  obtain ⟨i,hi⟩ := hg.mixed_eleven_big b c
  obtain ⟨j,hj⟩ := hg.mixed_spare b c
  obtain ⟨u,hu⟩ := hg.mixed_eleven_space b
  obtain ⟨v,hv⟩ := hg.triples.large_factor b (22*u+23)
  refine ⟨i+j+v,?_⟩
  intro n y h hy he hm
  have ha := hi n y h (by omega) he hm
  refine ⟨ha,?_⟩
  intro q r hq hr hq' hr' hl
  have hq₀ := ha q hq hq'
  apply Nat.le_of_not_lt
  intro ht
  have hs : ∃ s, Factor y s ∧ 22≤s ∧ s≠q ∧ s≠r ∧ u≤q*s := by
    by_cases hh : u≤q
    · obtain ⟨s,hs,h₁,h₂,h₃⟩ := hj n y h (by omega) hm 11 q r
      have := ha s hs h₁
      exact ⟨s,hs,this,h₂,h₃,Nat.le_trans hh (Nat.le_mul_of_pos_right _ (by omega))⟩
    obtain ⟨s,hs,hd,hh⟩ := hv n y h.before (by omega) h.low.2.1 h.odd h.low.2.2
    have := Nat.le_mul_of_pos_left s (by omega : 0<q)
    exact ⟨s,⟨hs,hd⟩,by omega,by omega,by omega,by omega⟩
  obtain ⟨s,hs,hs₀,hi,hj,hh⟩ := hs
  have h₀ : Factor y 11 := ⟨elevenPrime,he⟩
  have low (p) (hp : Factor y p) (h₁ : 11<p) (h₂ : s≠p) :
      Band n b (p*s) ∧ Band n b (11*(p*s)) := by
    by_cases hl : p<s
    · exact ⟨h.pair hp hs hl,h.triple h₀ hp hs h₁ hl⟩
    rw [Nat.mul_comm p s]
    exact ⟨h.pair hs hp (by omega),h.triple h₀ hs hp (by omega) (by omega)⟩
  obtain ⟨h₁,h₂⟩ := low q hq (by omega) hi
  obtain ⟨h₃,h₄⟩ := low r hr (by omega) hj
  have hn := h₄.2.1
  have hh' := hu n q r s h.before hq.prime hr.prime hs.prime (by omega) hl (by omega) hh
    (by omega) h₁.2.2 h₃.2.2 h₂.2.2 h₄.2.2
  rw [←Nat.mul_assoc] at hh'
  exact Nat.not_le_of_lt ht (Nat.le_of_mul_le_mul_right hh' (by omega))

theorem AboveTwo.mixed_eleven (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n y, OddBand n b y → w≤y → 11∣y → c*modulus y<a y := by
  obtain ⟨u,hu⟩ := hg.mixed_eleven_spacing b c
  obtain ⟨v,hv⟩ := (A211384Rounding.mixed_eleven b).size hg elevenPrime (by decide) c
  refine ⟨u+11*v,?_⟩
  intro n y h hy he
  apply Nat.lt_of_not_ge
  intro hm
  have hs := hu n y h (by omega) he hm
  obtain ⟨x,rfl⟩ := he
  have := hv n x h (hs.restrict (Nat.dvd_mul_left ..)) hm
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.mixed_eleven_spacing
#print axioms A211384Rounding.AboveTwo.mixed_eleven
