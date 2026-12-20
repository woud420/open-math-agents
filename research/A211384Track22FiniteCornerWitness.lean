import A211384Track22FiniteCornerPrimeCut

/-!
# One prime power across all third deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ThirdWitness (p q z b : Nat) :=
  ∃ i j t k, PrimeCut z i ∧ PrimeCut z j ∧ IsPrime t ∧ 0<k ∧ ¬t^k∣b ∧
    ∀ w, PrimeCut z w → t^k∣thirdDebt p q z i j w

theorem prime_cut_survives (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hi : 0< i) (hj : 0<j) (ht : IsPrime t)
    (hall : ∀ w, PrimeCut z w → t^k∣thirdDebt p q z i j w) :
    t^k∣cornerRaw p q z i j := by
  have hd := Nat.mul_pos (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi))
    (positive (Nat.mul_pos (Nat.zero_lt_of_lt hq.large) hj))
  obtain ⟨r,w,c,hr,hw,hw',hm,hc⟩ := rung_clean_modulus hp hq hz he ha hb ht
  apply (hc.pow_left k).dvd_of_dvd_mul_left
  apply Nat.dvd_trans (hall w (prime_cut_of_eq hr hw hw'))
  apply (residual_spec hd).mpr
  rw [Nat.mul_comm c, Nat.mul_assoc (cornerRaw ..), ←Nat.mul_assoc c,
    Nat.mul_comm c (a z),Nat.mul_assoc,←hm]
  exact (residual_spec hd).mp (Nat.dvd_refl _)

theorem prime_cut_witness (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hb' : 0<b) : (¬requirement p q z∣b) ↔ ThirdWitness p q z b := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  constructor
  · intro hn
    rw [corner_exact hp hq hz' ha hb] at hn
    by_contra! hw
    apply hn
    apply Finset.lcm_dvd
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := (corner_pairs_iff hz').mp hij
    obtain ⟨u,v,hu,hv,hd⟩ := prime_cut_raw hp' hq' hi hj
    apply Nat.dvd_trans hd
    by_contra! hbad
    have hpos : 0<cornerRaw p q z u v :=
      Nat.pos_of_dvd_of_pos (residual_dvd ..)
        (Nat.mul_pos (positive (Nat.mul_pos hp' hu.1.1)) (positive (Nat.mul_pos hq' hv.1.1)))
    obtain ⟨t,k,ht,hk,hc,hn'⟩ := corner_factor hpos hb' hbad
    exact hw ⟨u,v,t,k,hu,hv,ht,hk,hn',fun w hw' =>
      Nat.dvd_trans hc (Nat.dvd_trans (corner_raw_third hp' hq' hz' hu.1.1 hv.1.1)
        (corner_third_dvd hz' hw'.1))⟩
  · rintro ⟨i,j,t,k,hi,hj,ht,_,hn,hw⟩ hd
    exact hn (Nat.dvd_trans (prime_cut_survives hp hq hz he ha hb hi.1.1 hj.1.1 ht hw)
      (Nat.dvd_trans (corner_raw_need hp' hq' hz' hi.1 hj.1) hd))

end A211384Rounding
#print axioms A211384Rounding.prime_cut_survives
#print axioms A211384Rounding.prime_cut_witness
