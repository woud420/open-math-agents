import A211384Track22FourOddWide

/-!
# Low odd divisors supported on two bounded primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem FoSupported.extend (he : FoSupported p q r x)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) :
    FoSupported p q r (p*(q*(r*x))) := by
  intro s hs hd
  have hx := hs.large
  by_cases ha : s∣p
  · exact .inl ((hp.factors _ ha).resolve_left (by omega))
  by_cases hb : s∣q
  · exact .inr (.inl ((hq.factors _ hb).resolve_left (by omega)))
  by_cases hc : s∣r
  · exact .inr (.inr ((hr.factors _ hc).resolve_left (by omega)))
  exact he s hs ((hs.coprime_of_not_dvd hc).dvd_of_dvd_mul_left
    ((hs.coprime_of_not_dvd hb).dvd_of_dvd_mul_left
      ((hs.coprime_of_not_dvd ha).dvd_of_dvd_mul_left hd)))

theorem AboveTwo.fo_small_part (hg : AboveTwo) (b l : Nat) :
    ∃ w, ∀ n y p q r, Prior n → p<q → q<l → FoSupported p q r y →
      0<y → ¬2∣y → 2*y<n → Q 2 y≤b → ∀ x, x∣y → ¬r∣x → x<w := by
  obtain ⟨u,hu⟩ := hg.triples.large_factor b l
  refine ⟨u+2,?_⟩
  intro n y p q r h hi hj he hy ho hn hc x hd hh
  apply Nat.lt_of_not_ge
  intro hx
  have := Nat.le_of_dvd hy hd
  obtain ⟨s,hs,hs',ht⟩ := hu n x h (by omega) (by omega)
    (fun hl => ho (Nat.dvd_trans hl hd))
    (Nat.le_trans (h.odd_divisor (by omega) ho hd hn) hc)
  have ha := he s hs (Nat.dvd_trans hs' hd)
  have hb : s=r := by omega
  exact hh (hb ▸ hs')

end A211384Rounding
#print axioms A211384Rounding.FoSupported.extend
#print axioms A211384Rounding.AboveTwo.fo_small_part
