import A211384Track22FourMod

/-!
# Bounding four prime factors using intermediate low quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


variable {s l : Nat}

/-- The intermediate low centers need not divide the four-prime product. -/
theorem TripleGrowth.four_place (hg : TripleGrowth) (b : Nat) :
    ∃ t, ∀ n p q r s i j k l, Prior n → IsPrime p → IsPrime q → IsPrime r → IsPrime s →
      16≤p → t≤p*(r*s) → q≤r → r≤s →
      10*(p*(r*s))≤i → 3*i≤j → 20*j≤k → 3*k≤l → 6*l≤q*(r*s) →
      Q 2 i≤b → Q 2 j≤b → Q 2 k≤b → Q 2 l≤b →
      2*(p*(q*(r*s)))<n → Q 2 (p*(q*(r*s)))≤b →
      b*modulus (p*(q*(r*s)))<a (p*(q*(r*s))) := by
  obtain ⟨t,ht⟩ := hg.high (b^26)
  refine ⟨t+2,?_⟩
  intro n p q r s i j k l h hp hq hr hs he hx hl hi h₁ h₂ h₃ h₄ h₅ hu hv hw hy hn hc
  obtain ⟨d,hd⟩ := high_exists (by omega : 1<p*(r*s))
  have hh := Nat.le_mul_of_pos_left (q*(r*s)) (by omega : 0<p)
  have hm := h.four_centers hd.large (by have := hd.bound;omega : 10*d≤i) h₂ h₃ h₄
    (by omega) hu hv hw hy
  exact Nat.lt_of_not_ge fun hw => Nat.not_le_of_lt (ht _ _ (by omega) hd)
    (h.dyadic_gap he h₅ (by omega) hn hc hd.large hm (hd.four_upper hp hq hr hs hl hi hw))

theorem AboveTwo.forced_fifteen (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n y, Prior n → t≤y → 2*y<n → Q 2 y≤b → y%15=1 →
      a y≤b*modulus y := by
  obtain ⟨u,hu⟩ := hg.clash b 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨u+3,?_⟩
  intro n y h hy hn hc ht
  apply step_small (by omega) hc
  exact Nat.lt_of_not_ge fun hw => hu n y (y-1) (y-1) h (by omega) hn
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hw hw

theorem AboveTwo.fifteen_pair (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n y, Prior n → t≤y → 2*y<n → Q 2 y≤b → ¬ThreeDistinct y → y%15≠1 := by
  obtain ⟨u,hu⟩ := hg.forced_fifteen b
  obtain ⟨v,hv⟩ := hg.distinct b
  exact ⟨u+v,fun n y h hy hn hc hd he =>
    hd (hv n y h (by omega) hn hc (hu n y h (by omega) hn hc he))⟩

end A211384Rounding
#print axioms A211384Rounding.TripleGrowth.four_place
#print axioms A211384Rounding.AboveTwo.forced_fifteen
#print axioms A211384Rounding.AboveTwo.fifteen_pair
