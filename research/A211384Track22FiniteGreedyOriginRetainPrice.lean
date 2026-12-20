import A211384Track22FiniteGreedyOriginRetain

/-!
# At a repeated prime the earlier upper quotient is supplied by the matching retained multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originRetained (p i : Nat) := ∏ j∈originRows p i,multiplier (p*p*j)

theorem origin_retained_pos (hp : 0<p) (i : Nat) : 0<originRetained p i :=
  Finset.prod_pos fun _ hu=>mul_pos_of_step
    (Nat.mul_pos (Nat.mul_pos hp hp) (origin_rows_pos hu))

theorem origin_retained_cover (hp : IsPrime p) (hi : 0< i) :
    a (p*p*i)∣originRetained p i*a (p*i) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have h₀ := Nat.mul_pos hp' hp'
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hv := Nat.mul_pos h₀ hi
    have h₁ := origin_rows_self hp.large hi
    unfold originRetained
    rw [←multiplier_eq hv,←Finset.mul_prod_erase _ _ h₁,Nat.mul_assoc (multiplier ..)]
    apply Nat.mul_dvd_mul_left
    apply (part_spec (p*p*i) (p*p*i) _).mpr
    intro u hu hl hd
    by_cases hh : u∣p*i
    · exact Nat.dvd_mul_left_of_dvd (divides hh) _
    obtain ⟨j,hj,rfl⟩ := origin_rows_split hp hi hd hh
    obtain ⟨hd',hn⟩ := (origin_rows_iff hi).mp hj
    have ht := Nat.lt_of_mul_lt_mul_left hl
    have hs : originRows p j ⊆ (originRows p i).erase i := by
      intro d h
      have hw := Nat.le_of_dvd (origin_rows_pos hj) ((origin_rows_iff (origin_rows_pos hj)).mp h).1
      exact Finset.mem_erase.mpr ⟨by omega,origin_rows_child hi hd' hn hp h⟩
    exact Nat.dvd_trans (ih j ht (origin_rows_pos hj)) (Nat.mul_dvd_mul
      (Finset.prod_dvd_prod_of_subset _ _ _ hs) (divides (Nat.mul_dvd_mul_left _ hd')))

theorem origin_retained_price (hp : IsPrime p) (hi : 0< i) :
    Q p (p*i)∣originRetained p i := by
  apply Nat.dvd_of_mul_dvd_mul_right (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi))
  rw [quot,←Nat.mul_assoc]
  exact origin_retained_cover hp hi

theorem Peak.origin_retained_lower (h : Peak p p z) (hi : CornerIndex z i)
    (hh : 1< i) :
    ∏ j∈originRows p i,faceDebit p p z j ≤ originRetained p i := by
  have hp := h.pair.left.large
  have hp' := Nat.zero_lt_of_lt hp
  have hz := Nat.zero_lt_of_lt h.base
  have hv : originRows p i⊆facePrefix z z := by
    intro j hj
    have hu := ((origin_rows_iff hi.1).mp hj).1
    have hw := lt_of_le_of_lt (Nat.le_of_dvd hi.1 hu) hi.2.1
    exact (face_mem hz).mpr ⟨⟨origin_rows_pos hj,hw,Nat.dvd_trans hu hi.2.2⟩,hw⟩
  have hx : ∀ j∈originRows p i,a (p*j)∣Q p i*a z := by
    intro j hj
    have hu := ((origin_rows_iff hi.1).mp hj).1
    apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p hu))
    rw [←quot]
    exact Nat.mul_dvd_mul_left _ (divides hi.2.2)
  have hu := (origin_face_prefix hp' hz (Nat.mul_pos (q_pos hp' hi.1) (positive hz))
    (Nat.dvd_mul_left ..) hx z p).2
  rw [Finset.inter_eq_right.mpr hv] at hu
  have hw := Nat.dvd_of_mul_dvd_mul_right (positive hz) hu
  exact le_trans (Nat.le_of_dvd (q_pos hp' hi.1) hw) (le_trans
    (h.before _ _ _ h.pair hh (Nat.mul_lt_mul_of_pos_left hi.2.1 (Nat.mul_pos hp' hp')))
    (Nat.le_of_dvd (origin_retained_pos hp' i) (origin_retained_price h.pair.left hi.1)))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_retained_lower
