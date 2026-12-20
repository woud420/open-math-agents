import A211384Track22FiniteTieCut

/-!
# Large independent costs divide every opposite reverse quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_margin_cross (f : Nat → Nat) (hi : i∈l) (hne : i≠d) (hf : 0<f d) :
    tieMargin f l d∣residual (f d) (f i) := by
  have he : f i∣tieExcept f l d := (tie_join_dvd f).mp (Nat.dvd_refl _) _
    (List.mem_filter.mpr ⟨hi,by simp [hne]⟩)
  apply (residual_spec hf).mpr
  exact Nat.dvd_trans ((residual_spec hf).mp (Nat.dvd_refl _)) (Nat.mul_dvd_mul_left _ he)

theorem tie_margin_coprime (f : Nat → Nat) (hi : i∈l) (hd : d∈l) (hne : i≠d)
    (hf : 0<f d) (hg : 0<f i) :
    Nat.Coprime (tieMargin f l d) (tieMargin f l i) := by
  have hh : Nat.Coprime (residual (f d) (f i)) (residual (f i) (f d)) := by
    unfold residual
    rw [Nat.gcd_comm (f i)]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hf)
  exact coprime_sub (tie_margin_cross f hi hne hf)
    (coprime_sub (tie_margin_cross f hd hne.symm hg) hh.symm).symm

theorem tie_cost_pos (hp : 0<p) (hx : 0<x) : 0<tieCost p q x d :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (Nat.pos_of_dvd_of_pos (tie_share_dvd p q x).1 (q_pos hp hx))

theorem tie_cost_cross (hp : 0<p) (hx : 0<x) (hi : i∈l) (hne : i≠d) :
    tieMargin (tieCost p q x) l d∣a (p*x)/a (p*i) := by
  have hh := tie_margin_cross (tieCost p q x) hi hne (tie_cost_pos hp hx)
  have hv := Nat.pos_of_dvd_of_pos (tie_share_dvd p q x).1 (q_pos hp hx)
  apply Nat.dvd_trans hh
  apply (residual_spec (tie_cost_pos hp hx)).mpr
  rw [Nat.mul_comm _ (tieCost p q x i)]
  exact Nat.dvd_trans (residual_dvd ..) ((residual_spec hv).mp (Nat.dvd_refl _))

theorem tie_cost_gain (hp : 1<p) (hq : 1<q) (hr : 1<r) (hd : 0<d) (l : List Nat) :
    tieMargin (tieCost p q (r*d)) l d∣tieNet p q (r*d) d :=
  Nat.dvd_trans (residual_dvd ..) (tie_cost_net hp hq hr hd)

end A211384Rounding
#print axioms A211384Rounding.tie_margin_cross
#print axioms A211384Rounding.tie_margin_coprime
#print axioms A211384Rounding.tie_cost_pos
#print axioms A211384Rounding.tie_cost_cross
#print axioms A211384Rounding.tie_cost_gain
