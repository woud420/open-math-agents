import A211384Track22FiniteGreedyOriginSeptBoost

/-!
# A strengthened bound for the exceptional prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_sept_price (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hk : 2^k*((p+1)*(z+1))≤p*p*z) (he : RungEarly p z j b) (hb : 0<b)
    (hj : z.primeFactors.card≤2*k*j+3) :
    a (Nat.sqrt z)^(z.primeFactors.card-2)<36^(z.primeFactors.card-2)*b^j := by
  have hv := h.pair.left.large
  have hw := h.pair.odd
  have hp : 3≤p := by omega
  have hu := step_base_size (by omega : 26≤z)
  have ha := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ha
  have hd := h.origin_sept_floor (by omega) hk (u:=2) ha
  have hc := h.root_paid hz hs hf hh hp he hb
  have hj₀ := h.root_equal hz hs hf hh (k:=0) (by
    intro r hr
    rw [Nat.pow_zero]
    exact (Nat.mem_primeFactors.mp hr).1.one_lt)
  exact Nat.lt_of_not_ge (fun hl=> Nat.not_lt_of_ge hj
    (origin_sept_boost hc (by omega) hb (by decide) (by omega) hd ha hl))

theorem Peak.origin_sept_count (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hk : 2^k*((p+1)*(z+1))≤p*p*z)
    (he : ∀ r∈z.primeFactors,r≠p → p^j<r) :
    2*k*j+3<z.primeFactors.card := by
  have hv := (h.high_slot (by omega) hs hf hh).1
  have hc : 36≤Nat.sqrt z := Nat.le_sqrt.mpr (by omega)
  have hi : RungEarly p z j 1 := by
    intro r hr hv hn
    exact False.elim (Nat.not_lt_of_ge hv (he _ hr hn))
  by_contra! hm
  have hb := h.origin_sept_price hz hs hf hh hk hi (by decide) hm
  rw [Nat.one_pow,Nat.mul_one] at hb
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_left
    (by have := above (by omega : 1<Nat.sqrt z);omega : 36≤a (Nat.sqrt z)) _) hb

theorem Peak.origin_sept_price_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (hk : 2^k*((p+1)*(z+1))≤p*p*z) (he : RungEarly p z j b)
    (hb : 0<b) (hj : z.primeFactors.card≤2*k*j+3)
    (hu : 36^(z.primeFactors.card-2)*b^j≤a (Nat.sqrt z)^(z.primeFactors.card-2)) :
    FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.test_descent (by omega) hn fun hf=>Nat.not_lt_of_ge hu
    (h.origin_sept_price hz hs hf hh hk he hb hj)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_sept_price
#print axioms A211384Rounding.Peak.origin_sept_count
#print axioms A211384Rounding.Peak.origin_sept_price_descent
