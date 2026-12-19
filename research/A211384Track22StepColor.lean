import A211384Track22FourBoundOnePureBound

/-!
# Two prime occurrences in the second residue class
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem two_factor (hx : x%3=2) : ∃ q, Factor x q ∧ q%3=2 := by
  apply Classical.byContradiction
  intro he
  exact many_product (by omega : 0<x) (fun q hq hh=>he ⟨q,hq,hh⟩) hx

theorem second_factor (hy : y%3=1) (hp : Factor y p) (hr : p%3=2) :
    ∃ q, IsPrime q ∧ q%3=2 ∧ p*q∣y := by
  obtain ⟨d,hd⟩ := hp.dvd
  rw [hd,Nat.mul_mod,hr] at hy
  obtain ⟨q,hq,hq'⟩ := two_factor (by omega : d%3=2)
  exact ⟨q,hq.prime,hq',by rw [hd];exact Nat.mul_dvd_mul_left p hq.dvd⟩

theorem AboveTwo.second_distinct (hg : AboveTwo) (b : Nat) :
    ∃ u, ∀ n y p, OddBand n b y → y%3=1 → Factor y p → p%3=2 →
      u≤p → ∃ q, Factor y q ∧ q%3=2 ∧ q≠p := by
  obtain ⟨u,hu⟩ := hg.triples.square_sixtyfour b
  refine ⟨u,?_⟩
  intro n y p h hy hp hr hl
  obtain ⟨q,hq,he,hd⟩ := second_factor hy hp hr
  refine ⟨q,⟨hq,Nat.dvd_trans (Nat.dvd_mul_left ..) hd⟩,he,?_⟩
  intro hh
  subst q
  have := hu n y p h.before hl hp.prime h.odd (by rw [Nat.pow_two];exact hd)
    h.low.2.1 h.low.2.2
  omega

end A211384Rounding
#print axioms A211384Rounding.two_factor
#print axioms A211384Rounding.second_factor
#print axioms A211384Rounding.AboveTwo.second_distinct
