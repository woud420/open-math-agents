import A211384Track22FiniteGreedyOriginNineteenCover

/-!
# Any surviving repeated prime below eight-factor bases is at least twenty-three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_nineteen (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (he : ¬EightFactors z) :
    23≤p := by
  obtain ⟨q,r,s,t,u,v,w,o,hq,hp,_⟩ := h.origin_seven_away hz hs hf hh he
  have h₁ := o.hr
  have h₂ := o.hs
  have hr := origin_pack_ge13 (origin_pack_primes (joint_orbit_factor o.fr).prime (by omega)) (by omega)
  have hu := origin_pack_ge17 (origin_pack_primes (joint_orbit_factor o.fs).prime (by omega)) (by omega)
  have hv := (h.high_slot (by omega) hs hf hh).1
  have hb := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hb
  by_contra! hl
  have hp' : p=13 ∨ p=17 ∨ p=19 := by
    have := joint_orbit_primes h.pair.left (by omega)
    omega
  have hp₀ : p≤19 := by omega
  have ht := le_trans (h.origin_sept_lifted hz hs hf hh) (o.short_bound hp₀ hq)
  have hc : 36^3≤a z.sqrt^(z.primeFactors.card-2) := by
    have h₀ : 36≤z.sqrt := Nat.le_sqrt.mpr (by omega)
    have := above (by omega : 1<z.sqrt)
    rw [o.card]
    exact le_trans (Nat.pow_le_pow_right (by decide : 0<36) (by decide : 3≤7-2))
      (Nat.pow_le_pow_left (by omega) _)
  have hd := le_trans (Nat.mul_le_mul_left _ hc) ht
  rw [Nat.mul_comm (a (p*z))] at hd
  have hw := origin_short_at (by omega : 200≤z) o.fp (by omega : p+1≤2*q) hp₀
  have hm := origin_short_at (by omega : 200≤z) o.fr (by omega : p+1≤2*r) hp₀
  have hn := origin_short_at (by omega : 200≤z) o.fs (by omega : p+1≤2*s) hp₀
  apply Nat.not_lt_of_ge hd
  rcases hp' with rfl|rfl|rfl
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul hw (origin_short_last o.fr hr)) (origin_short_last o.fs (by omega))))
      (lt_of_eq_of_lt (by ring) (h.origin_thirteen_chain (by omega) hb))
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul hw hm) (origin_short_last o.fs hu)))
      (lt_of_eq_of_lt (by ring) (h.origin_seventeen_chain (by omega) hb))
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hw hm) hn))
    (lt_of_eq_of_lt (by ring) (h.origin_nineteen_chain (by omega) hb))

theorem Peak.origin_nineteen_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (hc : ¬EightFactors z) (hp : p<23) :
    FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.test_descent (by omega) hn fun hf=>Nat.not_le_of_gt hp
    (h.origin_nineteen hz hs hf hh hc)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_nineteen
#print axioms A211384Rounding.Peak.origin_nineteen_descent
