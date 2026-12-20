import A211384Track22FiniteCornerThirdDebt

/-!
# A prime deletion retains the full exponent at the top modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem rung_clean_modulus (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (ht : IsPrime t) :
    ∃ r w c, IsPrime r ∧ z=r*w ∧ CornerIndex z w ∧
      modulus (p*q*z)=c*a (p*q*w) ∧ Nat.Coprime t c := by
  by_contra! hn
  let M := modulus (p*q*z)
  have hh' : ∀ r w, IsPrime r → z=r*w → t*a (p*q*w)∣M := by
    intro r w hr hw
    have hv := Nat.pos_of_mul_pos_left (show 0<r*w by omega)
    have hl : w<z := by rw [hw];exact lt_index hr.large hv
    have hw' : CornerIndex z w := ⟨hv,hl,by rw [hw];exact Nat.dvd_mul_left ..⟩
    have hh := Nat.mul_pos (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large)
    have hd : a (p*q*w)∣M :=
      (part_spec _ _ _).mp (Nat.dvd_refl _) _ (Nat.mul_pos hh hv)
        (Nat.mul_lt_mul_of_pos_left hl hh) (Nat.mul_dvd_mul_left _ hw'.2.2)
    obtain ⟨c,hc⟩ := hd
    rw [Nat.mul_comm] at hc
    have hd : t∣c := by
      by_contra! he'
      exact hn r w c hr hw hw' hc (ht.coprime_of_not_dvd he')
    rw [hc]
    exact Nat.mul_dvd_mul_right hd _
  obtain ⟨r,hr,w,hw⟩ := prime_factor hz
  obtain ⟨c,hc⟩ := Nat.dvd_trans (Nat.dvd_mul_right ..) (hh' r w hr hw)
  have ht' := ht.large
  have hm : RungCover z (p*q) c := by
    intro s y hs hy
    apply Nat.dvd_of_mul_dvd_mul_left (by omega : 0<t)
    rw [←hc]
    exact hh' s y hs hy
  have hM : 0<M := modulus_pos _
  have hc' := Nat.pos_of_mul_pos_left (show 0<t*c by omega)
  have hl : M≤c := Nat.le_of_dvd hc' (hm.pair hp hq he ha hb)
  have := lt_index ht' hc'
  omega

end A211384Rounding
#print axioms A211384Rounding.rung_clean_modulus
