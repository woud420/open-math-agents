import A211384Track22FiniteSpanGridNarrowCut

/-!
# Control the odd part visible through a finite least common multiple
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i z B : Nat}

def spanLocalized (x B : Nat) :=
  Nat.gcd (x/2^(x.factorization 2)) (Nat.lcmUpto B)

theorem span_localized_dvd (x B : Nat) :
    spanLocalized x B∣x ∧ spanLocalized x B∣Nat.lcmUpto B :=
  ⟨Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.ordCompl_dvd ..),Nat.gcd_dvd_right ..⟩

theorem span_localized_odd (hx : 0<x) (B : Nat) :
    ¬2∣spanLocalized x B :=
  fun h=>Nat.not_dvd_ordCompl Nat.prime_two hx.ne' (Nat.dvd_trans h (Nat.gcd_dvd_left ..))

theorem span_localized_contains (hd : d∣x) (ho : ¬2∣d) (hl : d≤B) :
    d∣spanLocalized x B :=
  Nat.dvd_gcd (Nat.dvd_ordCompl_of_dvd_not_dvd hd ho)
    (tie_lcm_dvd (by omega) hl)

theorem span_localized_order (_hx : 0<x) (hb : 1<B)
    (hr : r∈(spanLocalized x B).primeFactors) :
    r^((spanLocalized x B).factorization r)≤B := by
  have hy := (span_localized_dvd x B).2
  have hp := (Nat.mem_primeFactors.mp hr).1
  have ht := Nat.lcmUpto_pos B
  have hm := Nat.factorization_le_iff_dvd
    (Nat.pos_of_dvd_of_pos hy ht).ne' ht.ne' |>.mpr hy r
  rw [Nat.factorization_lcmUpto B hp] at hm
  exact Nat.le_trans (Nat.pow_le_pow_right hp.pos hm) (Nat.pow_log_le_self r (by omega))

theorem Peak.span_localized (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*(B^spanGridDepth z)^4≤q)
    (hb : 1<B) (hx : x∣z) :
    spanLocalized x B≤B^spanGridDepth z := by
  have hx' := Nat.pos_of_dvd_of_pos hx (by omega : 0<z)
  have hy := (span_localized_dvd x B).1
  have ho := span_localized_odd hx' B
  have ht : 0<spanGridDepth z := by unfold spanGridDepth;omega
  have h₀ : (spanLocalized x B).primeFactors.card<spanGridDepth z := by
    apply h.span_grid_medium hz hs hf hh hd hq
      (Nat.le_trans hb (Nat.le_self_pow ht.ne' _)) _ (Nat.le_self_pow (by decide) _)
    intro r hr
    obtain ⟨hp,hh,hne⟩ := Nat.mem_primeFactors.mp hr
    have he : r≠2 := fun he=>ho (by rw [←he];exact hh)
    exact ⟨⟨prime_iff.mpr hp,Nat.dvd_trans hh (Nat.dvd_trans hy hx)⟩,
      by have := hp.two_le;omega,Nat.le_trans (Nat.le_self_pow
        (hp.factorization_pos_of_dvd hne hh).ne' _) (span_localized_order hx' hb hr)⟩
  have h₁ := Finset.prod_le_prod' (s:=(spanLocalized x B).primeFactors)
    (fun _ hr=>span_localized_order hx' hb hr)
  rw [← Nat.prod_primeFactors_pow_factorization (Nat.pos_of_dvd_of_pos hy hx').ne',
    Finset.prod_const] at h₁
  exact Nat.le_trans h₁ (Nat.pow_le_pow_right (by omega) h₀.le)

end A211384Rounding
#print axioms A211384Rounding.span_localized_contains
#print axioms A211384Rounding.Peak.span_localized
