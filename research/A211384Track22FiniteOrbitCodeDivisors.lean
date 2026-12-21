import A211384Track22FiniteOrbitCodeCapacity

/-!
# Divisor count obstruction to a passing test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_code_divisors (hz : 0<z) (hd : d∣z) (hl : 24*i*d≤q) :
    d.divisors.card≤(orbitCodeRange q z i).card := by
  refine Finset.card_le_card_of_injOn (fun v=>z/v) ?_ ?_
  · intro v hv
    obtain ⟨hv',hv₀⟩ := Nat.mem_divisors.mp hv
    have hv₁ := dvd_trans hv' hd
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd hv₁,hz.ne'⟩,?_⟩
    rw [Nat.div_div_self hv₁ hz.ne']
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hv₀) hv')) hl
  intro x hx y hy he
  exact (Nat.div_div_self (dvd_trans (Nat.mem_divisors.mp hx).1 hd) hz.ne').symm.trans
    ((congrArg (fun j=>z/j) he).trans
      (Nat.div_div_self (dvd_trans (Nat.mem_divisors.mp hy).1 hd) hz.ne'))

theorem Peak.orbit_code_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (ht : 0<t) (hb : t*Nat.lcmUpto b^(z.log2+2)≤a (z-1)^(i-2))
    (hd : d∣z) (hl : 24*i*d≤q) (he : orbitCodeBound q z t b<d.divisors.card) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>Nat.not_lt_of_ge
    (le_trans (orbit_code_divisors (by omega : 0<z) hd hl)
      (h.orbit_code_capacity hz hs hf hh hi hp hq hw ht hb)) he

end A211384Rounding
#print axioms A211384Rounding.orbit_code_divisors
#print axioms A211384Rounding.Peak.orbit_code_descent
