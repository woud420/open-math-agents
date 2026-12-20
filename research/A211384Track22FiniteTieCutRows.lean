import A211384Track22FiniteTieCutDense

/-!
# Each independent contribution divides the two-deletion surplus at all other chosen rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_cut_surplus (hx : 0<x) (hi : i∈l) (hne : i≠d)
    (hr : 1<r) (he : x=r*i) :
    tieMargin (tieCost 2 q x) l d∣H 2 r i := by
  have hv := tie_cost_cross (q:=q) (by decide : 0<2) hx hi hne
  have hu : tieMargin (tieCost 2 q x) l d∣Q 2 x :=
    Nat.dvd_trans (residual_dvd ..) (Nat.dvd_trans (residual_dvd ..)
      (tie_share_dvd 2 q x).1)
  have hp := Nat.pos_of_mul_pos_left (by omega : 0<r*i)
  let y := tieMargin (tieCost 2 q x) l d
  have hy : 0<y := Nat.pos_of_dvd_of_pos hu (q_pos (by decide) hx)
  have hm : y∣a (2*x) := by
    rw [←quot]
    exact Nat.dvd_mul_right_of_dvd hu _
  have h₁ : a (2*i)∣a (2*x)/y := by
    apply Nat.dvd_of_mul_dvd_mul_left hy
    rw [Nat.mul_div_cancel' hm]
    have hh := Nat.mul_dvd_mul_right hv (a (2*i))
    rwa [Nat.div_mul_cancel (divides (Nat.mul_dvd_mul_left _
      (by rw [he];exact Nat.dvd_mul_left ..)))] at hh
  have h₂ : a x∣a (2*x)/y := by
    apply Nat.dvd_of_mul_dvd_mul_left hy
    rw [Nat.mul_div_cancel' hm]
    have hh := Nat.mul_dvd_mul_right hu (a x)
    rwa [quot] at hh
  have h₃ := Nat.mul_dvd_mul_left y (Nat.lcm_dvd h₁ h₂)
  rw [Nat.mul_div_cancel' hm,he] at h₃
  apply Nat.dvd_of_mul_dvd_mul_right (pair_pos (by decide : 0<2) (by omega : 0<r) hp)
  rw [end_pair_mul (by decide) hr hp]
  exact h₃

theorem tie_cut_row (hx : 0<x) (hq : 1<q) (hd : d∈l) (hr : 1<r)
    (he : x=r*d) (hh : TieCut x (tieShare 2 q x) k (tieCost 2 q x) l) :
    ∃ b, r^k<b ∧ b∣tieNet 2 q x d ∧ b∣deleted 2 r d ∧
      ∀ j∈l, j≠d → ∀ s, 1<s → x=s*j → b∣H 2 s j := by
  have hv := hh.excess hx (tie_cost_pos (by decide) hx) hd
  have ht := Nat.pos_of_mul_pos_left (by omega : 0<r*d)
  have hu : x/d=r := by rw [he,Nat.mul_div_cancel _ ht]
  rw [hu] at hv
  refine ⟨_,hv,?_,?_,fun j hj he' s hs hf=>tie_cut_surplus hx hj he' hs hf⟩
  · rw [he]
    exact tie_cost_gain (by decide) hq hr ht _
  rw [he]
  exact Nat.dvd_trans (residual_dvd ..) (tie_cost_delete (by decide) hq hr ht)

end A211384Rounding
#print axioms A211384Rounding.tie_cut_surplus
#print axioms A211384Rounding.tie_cut_row
