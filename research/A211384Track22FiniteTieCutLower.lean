import A211384Track22FiniteTieCutRows

/-!
# The same independent contribution survives below each intersection of two deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem tie_cost_term (hp : 1<p) (hq : 1<q) (hx : 0<x) (hd : Removed p x d) :
    tieCost p q x d=residual (a (p*d)) (K p (q*x)*a x) := by
  obtain ⟨r,hr,_,rfl⟩ := hd
  have ht := Nat.pos_of_mul_pos_left hx
  rw [tie_cost_exact hp hq hr.large ht,
    ←residual_scale (q_pos (by omega : 0<p) ht) (positive ht),quot,
    Nat.mul_right_comm,quot,Nat.mul_comm (a (r*d))]

theorem tie_cost_below (hp : 1<p) (hq : 1<q) (hx : 0<x) (hi : i∈l) (hne : i≠d)
    (hd : Removed p x d) (he : Removed p x i) (hj : j∣d) (hj' : j∣i) :
    tieMargin (tieCost p q x) l d∣a (p*d)/a (p*j) := by
  have h₀ := Nat.pos_of_dvd_of_pos hd.dvd hx
  have h₁ := Nat.pos_of_dvd_of_pos he.dvd hx
  have h₂ := positive (Nat.mul_pos (by omega : 0<p) h₀)
  have h₃ := positive (Nat.mul_pos (by omega : 0<p) h₁)
  have ht := tie_margin_cross (tieCost p q x) hi hne (tie_cost_pos (by omega) hx)
  rw [tie_cost_term hp hq hx hd,tie_cost_term hp hq hx he] at ht
  apply Nat.dvd_trans ht
  have hv := Nat.pos_of_dvd_of_pos (residual_dvd (a (p*d)) (K p (q*x)*a x)) h₂
  apply (residual_spec hv).mpr
  apply (residual_spec h₂).mpr
  rw [Nat.mul_assoc (_/_)]
  have hh : a (p*j)∣residual (a (p*i)) (K p (q*x)*a x)*(K p (q*x)*a x) :=
    Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hj'))
      ((residual_spec h₃).mp (Nat.dvd_refl _))
  have hu := Nat.mul_dvd_mul_left (a (p*d)/a (p*j)) hh
  rwa [Nat.div_mul_cancel (divides (Nat.mul_dvd_mul_left _ hj))] at hu

theorem tie_cost_below_surplus (hp : 1<p) (hq : 1<q) (hx : 0<x)
    (hi : i∈l) (hne : i≠d) (hd : Removed p x d) (he : Removed p x i)
    (hs : 1<s) (hj : d=s*j) (hj' : j∣i) :
    tieMargin (tieCost p q x) l d∣H p s j := by
  have h₀ := Nat.pos_of_dvd_of_pos hd.dvd hx
  have h₁ := Nat.pos_of_mul_pos_left (by omega : 0<s*j)
  have h₂ : j∣d := by rw [hj];exact Nat.dvd_mul_left ..
  have ht := tie_cost_below (q:=q) hp hq hx hi hne hd he h₂ hj' (l:=l)
  have hv : tieMargin (tieCost p q x) l d∣Q p d := by
    obtain ⟨r,hr,_,rfl⟩ := hd
    exact Nat.dvd_trans (residual_dvd ..)
      (Nat.dvd_trans (tie_cost_delete hp hq hr.large h₀) (residual_dvd ..))
  let y := tieMargin (tieCost p q x) l d
  have hy : 0<y := Nat.pos_of_dvd_of_pos hv (q_pos (by omega) h₀)
  have hm : y∣a (p*d) := by rw [←quot];exact Nat.dvd_mul_right_of_dvd hv _
  have ha : a (p*j)∣a (p*d)/y := by
    apply Nat.dvd_of_mul_dvd_mul_left hy
    rw [Nat.mul_div_cancel' hm]
    have hh := Nat.mul_dvd_mul_right ht (a (p*j))
    rwa [Nat.div_mul_cancel (divides (Nat.mul_dvd_mul_left _ h₂))] at hh
  have hb : a d∣a (p*d)/y := by
    apply Nat.dvd_of_mul_dvd_mul_left hy
    rw [Nat.mul_div_cancel' hm]
    have hh := Nat.mul_dvd_mul_right hv (a d)
    rwa [quot] at hh
  have hc := Nat.mul_dvd_mul_left y (Nat.lcm_dvd ha hb)
  rw [Nat.mul_div_cancel' hm,hj] at hc
  apply Nat.dvd_of_mul_dvd_mul_right (pair_pos (by omega : 0<p) (by omega : 0<s) h₁)
  rw [end_pair_mul hp hs h₁]
  exact hc

end A211384Rounding
#print axioms A211384Rounding.tie_cost_term
#print axioms A211384Rounding.tie_cost_below
#print axioms A211384Rounding.tie_cost_below_surplus
