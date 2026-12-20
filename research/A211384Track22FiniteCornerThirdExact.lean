import A211384Track22FiniteCornerThirdClean

/-!
# Exact common divisor criterion with only earlier terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem third_cut_exact (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hi : 0< i) (hj : 0<j) :
    thirdCut p q z i j=cornerRaw p q z i j := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  have hd := Nat.mul_pos (positive (Nat.mul_pos hp' hi)) (positive (Nat.mul_pos hq' hj))
  refine Nat.dvd_antisymm ?_ (corner_raw_third hp' hq' hz' hi hj)
  by_contra! hn
  have hs : 0<thirdCut p q z i j :=
    Nat.pos_of_dvd_of_pos (corner_third_dvd hz' (show CornerIndex z 1 from ⟨by decide,hz,one_dvd _⟩))
      (third_debt_pos hp' hq' hi hj)
  obtain ⟨t,ht,_,hu⟩ := missing_prime hs hn
  obtain ⟨r,w,c,_,_,hw,hm,hc⟩ := rung_clean_modulus hp hq hz he ha hb ht
  apply hu c hc
  apply Nat.dvd_trans (corner_third_dvd hz' hw)
  apply (residual_spec hd).mpr
  rw [Nat.mul_comm c, Nat.mul_assoc (cornerRaw ..), ←Nat.mul_assoc c,
    Nat.mul_comm c (a z),Nat.mul_assoc,←hm]
  exact (residual_spec hd).mp (Nat.dvd_refl _)

theorem third_cut_finishes (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    requirement p q z=(cornerPairs z).lcm (fun v=>thirdCut p q z v.1 v.2) := by
  have hz' := Nat.zero_lt_of_lt hz
  rw [corner_exact hp hq hz' ha hb]
  apply Nat.dvd_antisymm <;> apply Finset.lcm_mono_fun <;> rintro ⟨i,j⟩ hv <;>
    obtain ⟨hi,hj⟩ := (corner_pairs_iff hz').mp hv <;>
    simp only [third_cut_exact hp hq hz he ha hb hi.1 hj.1,dvd_refl]

end A211384Rounding
#print axioms A211384Rounding.third_cut_exact
#print axioms A211384Rounding.third_cut_finishes
