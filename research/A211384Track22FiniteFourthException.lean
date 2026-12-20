import A211384Track22FiniteFourthConditions
import A211384Track22FiniteSpanRiseFinal

/-!
# One individual prime deletion must exceed the coverage bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem root_front_bound (hp : 0<p)
    (he : ∀ r∈rungFront p z k,spanRisePart p z r≤b) :
    ∃ t, 0<t ∧ RungEarly p z k t ∧ t≤b^(rungFront p z k).card := by
  refine ⟨∏ r∈rungFront p z k,spanRisePart p z r,Finset.prod_pos ?_,?_,?_⟩
  · intro r hr
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (positive (Nat.mul_pos hp (tie_mass_div (Finset.mem_filter.mp hr).1).1))
  · intro r hr hv hn
    exact (residual_spec (positive (Nat.mul_pos hp (tie_mass_div hr).1))).mp
      (Finset.dvd_prod_of_mem (spanRisePart p z) (Finset.mem_filter.mpr ⟨hr,hv,hn⟩))
  rw [←Finset.prod_const]
  exact Finset.prod_le_prod' he

def RootShort (p q z k c d t : Nat) :=
  let g := z.primeFactors.card
  let m := multiplier (p*q*z)
  (p=q ∧ g≤2*k+3 ∧ 36*t≤a (Nat.sqrt z)) ∨
    (g≤3*k+3 ∧ 3*m*t≤a (Nat.sqrt z)) ∨
    (Q p z*a (z-1)<c*Q p (z-1) ∧ Q q z*a (z-1)<d*Q q (z-1) ∧
      g≤4*k+4 ∧ 3*m*(c*d)*t≤a (Nat.sqrt z))

theorem Peak.root_short (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 3≤p) (h₀ : RootShort p q z k c d t) (he : RungEarly p z k u)
    (hu : 0<u) (hw : u≤t) : False := by
  obtain ⟨h₁,h₂,h₃⟩ := h.root_conditions (b:=c) (c:=d) hz hs hf hh hp he hu
  rcases h₀ with ⟨hr,hg,hm⟩|⟨hg,hm⟩|⟨hl,hr,hg,hm⟩
  · exact Nat.not_lt_of_ge hg (h₁ hr (le_trans (Nat.mul_le_mul_left _ hw) hm))
  · exact Nat.not_lt_of_ge hg (h₂ (le_trans (Nat.mul_le_mul_left _ hw) hm))
  exact Nat.not_lt_of_ge hg (h₃ hl hr (le_trans (Nat.mul_le_mul_left _ hw) hm))

theorem Peak.root_exception (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 3≤p) (h₀ : RootShort p q z k c d (b^(rungFront p z k).card)) :
    ∃ r∈rungFront p z k,b<spanRisePart p z r := by
  by_contra! he
  obtain ⟨u,hu,hw,ht⟩ := root_front_bound (by omega : 0<p) he
  exact h.root_short hz hs hf hh hp h₀ hw hu ht

end A211384Rounding
#print axioms A211384Rounding.root_front_bound
#print axioms A211384Rounding.Peak.root_short
#print axioms A211384Rounding.Peak.root_exception
