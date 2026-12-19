import A211384Track22FiniteEndThirdCover

/-!
# A gain at a double reset is inherited from smaller shifted indices
-/
namespace A211384Rounding

variable {q z r s t x y b c : Nat}

theorem end_pair_step (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x)
    (hc : ∀ t y, IsPrime t → t≠r → t≠s → x=t*y → H r s (q*y)∣b) :
    H r s (q*x)∣multiplier (q*(r*(s*x)))*multiplier (r*(s*x))*b := by
  have hq' := hq.large
  have hr' := hr.large
  have hs' := hs.large
  have hh := Nat.lt_of_lt_of_le hs' (Nat.le_mul_of_pos_right _ hx)
  have hz := lt_index hr' (by omega : 0<s*x)
  have hp := Nat.mul_pos (by omega : 0<q) hx
  apply Nat.dvd_of_mul_dvd_mul_right (pair_pos (by omega : 0<r) (by omega : 0<s) hp)
  rw [end_pair_mul hr' hs' hp,Nat.mul_left_comm s q,Nat.mul_left_comm r q,
    Nat.mul_assoc (_*_)]
  apply end_cover_dvd hq (by omega)
  intro t y ht he
  have ht' := ht.large
  by_cases hr₁ : t=r
  · subst t
    rw [←Nat.mul_left_cancel (by omega : 0<r) he,Nat.mul_left_comm q s]
    exact Nat.dvd_trans (Nat.dvd_lcm_right ..) (Nat.dvd_mul_left ..)
  by_cases hs₁ : t=s
  · subst t
    rw [Nat.mul_left_comm r s] at he
    rw [←Nat.mul_left_cancel (by omega : 0<s) he,Nat.mul_left_comm q r]
    exact Nat.dvd_trans (Nat.dvd_lcm_left ..) (Nat.dvd_mul_left ..)
  have hu : Nat.Coprime t r := ht.coprime_of_not_dvd fun hd =>
    hr₁ ((hr.factors _ hd).resolve_left (by omega))
  have hv : Nat.Coprime t s := ht.coprime_of_not_dvd fun hd =>
    hs₁ ((hs.factors _ hd).resolve_left (by omega))
  obtain ⟨d,hd⟩ := hv.dvd_of_dvd_mul_left (hu.dvd_of_dvd_mul_left
    (show t∣r*(s*x) from ⟨y,he⟩))
  have hd' := Nat.pos_of_mul_pos_left (show 0<t*d by omega)
  have hy : y=r*(s*d) := by
    apply Nat.mul_left_cancel (by omega : 0<t)
    rw [←he,hd,Nat.mul_left_comm t r,Nat.mul_left_comm t s]
  rw [hy,Nat.mul_left_comm q r,Nat.mul_left_comm q s,←end_pair_mul hr' hs'
    (Nat.mul_pos (by omega : 0<q) hd')]
  apply Nat.mul_dvd_mul (hc t d ht hr₁ hs₁ hd)
  unfold L
  rw [hd,Nat.mul_left_comm q t,Nat.mul_left_comm r t,Nat.mul_left_comm s t]
  exact Nat.lcm_dvd (Nat.dvd_trans (divides (Nat.dvd_mul_left ..)) (Nat.dvd_lcm_left ..))
    (Nat.dvd_trans (divides (Nat.dvd_mul_left ..)) (Nat.dvd_lcm_right ..))

theorem end_pair_inherit (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hz : a (r*(s*x))=modulus (r*(s*x)))
    (hm : a (q*(r*(s*x)))=modulus (q*(r*(s*x))))
    (hc : ∀ t y, IsPrime t → t≠r → t≠s → x=t*y → H r s (q*y)∣b) :
    H r s (q*x)∣b := by
  have hd := end_pair_step hq hr hs hx hc
  rwa [multiplier,multiplier,hm,hz,Nat.div_self (modulus_pos _),
    Nat.div_self (modulus_pos _),Nat.one_mul] at hd

theorem end_pair_missing (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hz : a (r*(s*x))=modulus (r*(s*x)))
    (hm : a (q*(r*(s*x)))=modulus (q*(r*(s*x)))) (hn : ¬H r s (q*x)∣b) :
    ∃ t y, IsPrime t ∧ t≠r ∧ t≠s ∧ x=t*y ∧ ¬H r s (q*y)∣b := by
  apply Classical.byContradiction
  intro he
  apply hn
  apply end_pair_inherit hq hr hs hx hz hm
  intro t y ht hi hj hv
  exact Classical.byContradiction fun hd => he ⟨t,y,ht,hi,hj,hv,hd⟩

end A211384Rounding
#print axioms A211384Rounding.end_pair_step
#print axioms A211384Rounding.end_pair_inherit
#print axioms A211384Rounding.end_pair_missing
