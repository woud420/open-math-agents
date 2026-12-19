import A211384Track22OddBand

/-!
# Four primes cannot have product one modulo fifteen across a long gap
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


variable {s l : Nat}


theorem AboveTwo.separation (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n x, OddBand n b x →
      ∀ p q r, Factor x p → Factor x q → Factor x r → t≤p → p<q →
        4≤r → p≠r → q≠r → 2*p<q := by
  obtain ⟨t,ht⟩ := hg.triples.isolated b
  refine ⟨t+4,?_⟩
  intro n x h p q r hp hq hr hs hl hu hm hi
  have h₁ := Nat.le_mul_of_pos_right p (by omega : 0<r)
  have h₂ := Nat.mul_le_mul_right r (show p+1≤q by omega)
  rw [Nat.add_mul,Nat.one_mul] at h₂
  have ha := h.part ((hp.coprime hr hm).mul_dvd_of_dvd_of_dvd hp.dvd hr.dvd)
    (by omega : 1<p*r)
  have hb := h.part ((hq.coprime hr hi).mul_dvd_of_dvd_of_dvd hq.dvd hr.dvd)
    (by omega : 1<q*r)
  exact Nat.lt_of_not_ge fun he => ht n _ _ h.before (by omega : t≤p*r) (by omega)
    (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ he) hb.2.1 ha.2.2 hb.2.2

def NoWide (x t : Nat) := ∀ p i j k l q r s, Factor x p → Factor x i → Factor x j →
  Factor x k → Factor x l → Factor x q → Factor x r → Factor x s →
  t≤p → 10*p≤i → 3*i≤j → 20*j≤k → 3*k≤l → 6*l≤q → q<r → r<s →
  (p*(q*(r*s)))%15≠1

theorem AboveTwo.no_wide (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n x, OddBand n b x → NoWide x t := by
  obtain ⟨v,hv⟩ := hg.triples.four_place b
  obtain ⟨u,hu⟩ := hg.forced_fifteen b
  refine ⟨v+u+16,?_⟩
  intro n x h p i j k l q r s hp hi hj hk hl hq hr hs ht h₁ h₂ h₃ h₄ h₅ h₆ h₇ he
  have hc := h.four hp hq hr hs (by omega) h₆ h₇
  have hx := Nat.mul_pos (by omega : 0<r) (by omega : 0<s)
  have hy := Nat.le_mul_of_pos_right p hx
  have hz := Nat.le_mul_of_pos_right p (Nat.mul_pos (by omega : 0<q) hx)
  have ha := hu n _ h.before (by omega) hc.2.1 hc.2.2 he
  have hh (a d c : Nat) (he : c*a≤d) : c*(a*(r*s))≤d*(r*s) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ he
  exact Nat.not_le_of_lt (hv n p q r s _ _ _ _ h.before hp.prime hq.prime hr.prime hs.prime
    (by omega) (by omega) (by omega) (by omega) (hh _ _ _ h₁) (hh _ _ _ h₂)
    (hh _ _ _ h₃) (hh _ _ _ h₄) (hh _ _ _ h₅)
    (h.triple hi hr hs (by omega) h₇).2.2 (h.triple hj hr hs (by omega) h₇).2.2
    (h.triple hk hr hs (by omega) h₇).2.2 (h.triple hl hr hs (by omega) h₇).2.2
    hc.2.1 hc.2.2) ha

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.separation
#print axioms A211384Rounding.AboveTwo.no_wide
