import A211384Track22FiniteGreedyOriginOctFinish

/-!
# Nine distinct primes at an equal ternary peak with base coprime to six
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_oct_nine (h : Peak 3 3 z) (hz : 27≤z)
    (hs : (test 3 3 z).oneSided (a (z-1)+2)) (hf : (test 3 3 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 3 3 z+1)) (ho : ¬2∣z) (ht : ¬3∣z) :
    9≤z.primeFactors.card := by
  by_contra! he
  obtain ⟨y,hy,o⟩ := h.origin_oct_last hz hs hf hh (by omega) ho ht
  obtain ⟨x,hx⟩ := (joint_orbit_factor o.fp).dvd
  have hx' := Nat.pos_of_mul_pos_left (show 0<13*x by omega)
  subst z
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hn := Nat.le_mul_of_pos_left (13*x) (by decide : 0<3*3)
  have hd := h.rung_fifth hz hs hf hh (by decide)
  exact Nat.not_lt_of_ge (h.before.origin_oct_finish hx' hn o rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,hy⟩ hm ha) hd

theorem Peak.origin_oct_descent (h : Peak 3 3 z) (hz : 27≤z)
    (hs : (test 3 3 z).oneSided (a (z-1)+2)) (hn : ¬Nat.Prime z)
    (hh : a (z-1)<2*(slots 3 3 z+1)) (ho : ¬2∣z) (ht : ¬3∣z)
    (hc : z.primeFactors.card≤8) : FailedComposite 3 3 z ∧ Earlier (3*3*z) :=
  h.test_descent (by omega) hn fun hf=>Nat.not_le_of_gt (h.origin_oct_nine hz hs hf hh ho ht) hc

theorem Peak.origin_oct_count_descent (h : Peak p p z)
    (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hn : ¬Nat.Prime z) (hh : a (z-1)<2*(slots p p z+1))
    (hk : 0<k) (ht : ∀ r∈z.primeFactors,p^k<r)
    (hd : z.primeFactors.card=d) (hi : (originOctBand z (p^(k+1))).card=i)
    (hc : d*(k*d+i)≤2*((k+1)*(k*d))+3*(k*d+i)) :
    FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.test_descent (by omega) hn fun hf=>Nat.not_le_of_gt
    (h.origin_oct_count hz hs hf hh hk ht hd hi) hc

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_oct_nine
#print axioms A211384Rounding.Peak.origin_oct_descent
#print axioms A211384Rounding.Peak.origin_oct_count_descent
