import A211384Track22FiniteGreedyOriginOrbitSupply

/-!
# The alternative to a persistent lower loss is an incomparable pair of earlier greedy charges
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_orbit_strip (b : Nat) : OriginStrip (originPure b) b :=
  fun _ hi=>⟨residual_dvd ..,(residual_spec (mul_pos_of_step hi)).mp (Nat.dvd_refl _)⟩

theorem origin_orbit_clash {l : Finset Nat} (ht : IsPrime t) (hw : 0<w)
    (hl : ∀ i∈l,0< i) (hx : 0<x)
    (hd : x∣(∏ i∈l,originPure (t^(w-1)) i)*originOrbitSpan (t^(w-1)) z)
    (hh : originOrbitSlack z w < x.factorization t) :
    ∃ i∈l,t^w∣multiplier i := by
  have ht' := prime_iff.mp ht
  have hb := Nat.pow_pos (n:=w-1) ht'.pos
  have hp := Finset.prod_pos (s:=l) (fun _ hi=>origin_pure_pos (hl _ hi) (t^(w-1)))
  have hs : 0<originOrbitSpan (t^(w-1)) z := Nat.pow_pos hb
  have he := joint_value_dvd hx (Nat.mul_pos hp hs) hd t
  rw [origin_value_mul hp hs,originOrbitSpan,Nat.factorization_pow,Finsupp.smul_apply,
    smul_eq_mul,Nat.factorization_pow_self ht',show z.log2+1+2=z.log2+3 by omega] at he
  unfold originOrbitSlack at hh
  have hg := (ht'.dvd_iff_one_le_factorization hp.ne').mpr (by omega)
  by_contra! hn
  apply ht'.coprime_iff_not_dvd.mp _ hg
  apply Nat.coprime_prod_right_iff.mpr
  intro i hi
  apply ht'.coprime_iff_not_dvd.mpr
  rw [ht'.dvd_iff_one_le_factorization (origin_pure_pos (hl _ hi) _).ne',originPure,
    joint_value_residual (mul_pos_of_step (hl _ hi)) hb,Nat.factorization_pow_self ht']
  have h := hn i hi
  rw [ht'.pow_dvd_iff_le_factorization (mul_pos_of_step (hl _ hi)).ne'] at h
  omega

def OriginOrbitClash (p i j t w u v : Nat) :=
  u∈originOrbitBase p i j ∧ v∈originOutsideTop p i ∧ ¬u∣v ∧ ¬v∣u ∧
    t^w∣multiplier u ∧ t^w∣multiplier v

theorem OriginOrbitLift.clash (h : OriginOrbitLift p z i j t w) (hp : IsPrime p) (hz : 0<z)
    (ht : IsPrime t) (hw : 0<w) (hi : i∈originCaps p z) (hj : j∈originCaps p z)
    (hn : j≠i) :
    (∃ u,OriginOrbitRung p i j u t w) ∨ ∃ u v,OriginOrbitClash p i j t w u v := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hi' := ((origin_caps_iff hz).mp hi).1.1
  have hj' := ((origin_caps_iff hz).mp hj).1.1
  obtain ⟨hq,hl|hc⟩ := h
  · exact Or.inl (origin_orbit_rung hp hi'.1 hj' ht hw hq hl)
  right
  have hs := origin_orbit_strip (t^(w-1))
  obtain ⟨u,hu,hu'⟩ := origin_orbit_clash ht hw
    (fun _ hu=>Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_sdiff.mp hu).1).1
      (Nat.mul_pos hp' hj'.1)) (origin_orbit_quot_pos hp' hj'.1 i)
    (hs.orbit_quot hp hi'.1 hj') (by omega)
  obtain ⟨v,hv,hv'⟩ := origin_orbit_clash ht hw
    (fun _ hv=>Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_sdiff.mp hv).1).1
      (Nat.mul_pos (Nat.mul_pos hp' hp') hi'.1)) (q_pos hp' (Nat.mul_pos hp' hi'.1))
    (hs.orbit_top hp hi') hc
  have ha := origin_outside_pair hp hz hi (origin_orbit_base hn hj hu) hv
  exact ⟨u,v,hu,hv,ha.1,ha.2,hu',hv'⟩

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_strip
#print axioms A211384Rounding.origin_orbit_clash
#print axioms A211384Rounding.OriginOrbitLift.clash
