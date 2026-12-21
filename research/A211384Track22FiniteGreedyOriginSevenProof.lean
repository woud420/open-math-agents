import A211384Track22FiniteGreedyOriginSevenBalances

/-!
# Every packing certificate proves the cubic bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 900000 in
theorem OriginSept.packed (o : OriginSept z 7 r s t u v w)
    (h : Prior n) (hn : z≤n) (hu : u≤49) (hc : OriginPackSeven r s t u (Min.min v 59) (Min.min w 59)) :
    36*modulus z≤a (z-1)^3 := by
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := o.hw
  have hz := o.size.1
  have hp := joint_orbit_factor o.fp
  have hd {d : Nat} (hi : d∈z.primeFactors) (he : d≠7) : 7*d∣z :=
    (hp.coprime (joint_orbit_factor hi) he.symm).mul_dvd_of_dvd_of_dvd hp.dvd
      (joint_orbit_factor hi).dvd
  have hr := hd o.fr (by omega)
  have hs := hd o.fs (by omega)
  have ht := hd o.ft (by omega)
  have hu' := hd o.fu (by omega)
  have ha {i : Nat} (hi : 0< i) (hl : i≤49) : 0<originPackAt z (7*i) :=
    positive (lt_of_lt_of_le (by decide) (origin_pack_tiny hz (by omega) (by omega)))
  have hb := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (ha (i:=r) (by omega) (by omega))
    (ha (i:=s) (by omega) (by omega))) (ha (i:=t) (by omega) (by omega))) (ha (by omega) hu)
  apply Nat.le_of_mul_le_mul_right _ hb
  apply le_trans o.balance
  have h₇ : originPackAt z v≤originPackAt z (Min.min v 59) :=
    term_mono (Nat.div_le_div_left (by omega) (by omega))
  have h₈ : originPackAt z w≤originPackAt z (Min.min w 59) :=
    term_mono (Nat.div_le_div_left (by omega) (by omega))
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₇) h₈)
  have pair {i j d : Nat} (he : OriginPackPair i j d)
      (hi : 0< i) (hj : 0<j) (ha : i≤100) (hb : j≤100) (hd : 7*d∣z) :=
    h.origin_pack_pair hz hn hi hj ha hb hd he
  have triple {i d e : Nat} (he : OriginPackTriple i (Min.min v 59) (Min.min w 59) d e)
      (hi : 0< i) (ha : i≤100) (hd : 7*d∣z) (hh : 7*e∣z) (hk : 0<e) (hl : e≤49) :=
    h.origin_pack_triple hz hn hi (by omega) (by omega) ha (by omega) (by omega) hd hh hk hl he
  rw [show a (z-1)^3=a (z-1)*a (z-1)*a (z-1) by ring]
  rcases hc with ⟨hA,hB,hC⟩|⟨hA,hB,hC⟩|⟨hA,hB,hC⟩|⟨hA,hB,hC⟩
  all_goals
    have ha' := pair hA (by omega) (by omega) (by omega) (by omega) (by assumption)
    have hb' := pair hB (by omega) (by omega) (by omega) (by omega) (by assumption)
    have hc' := triple hC (by omega) (by omega) (by assumption) (by assumption) (by omega) (by omega)
    exact le_trans (le_of_eq (by ac_rfl)) (le_trans
      (Nat.mul_le_mul (Nat.mul_le_mul ha' hb') hc') (le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.OriginSept.packed
