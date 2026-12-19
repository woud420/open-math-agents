import A211384Track22JointFixedPair

/-!
# The exceptional block at nineteen with ratios between six and nine and a half
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_nineteen (h : Prior n) (hx : 10000≤x) (hy : 38*x+100≤y)
    (hz : 6*y+100≤z) (hu : 2*z+100≤19*y) (ht : 38*z+100≤t) (hn : 38*t<n)
    (hc : Q 2 x≤b) (hc' : Q 2 (19*x)≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b)
    (hh : Q 2 (19*y)≤b) (hi : Q 2 (19*z)≤b) (hj : Q 2 t≤b) (hk : Q 2 (19*t)≤b) :
    Q 19 x^2*Q 19 y*Q 19 z≤b^23*Q 19 t := by
  have ha := h.fixed_first hx (by decide : 17≤19) (by decide) (by omega) (by omega : 6*y≤z)
    hu (by omega) hc hc' hf hg
  have hb := h.fixed_nineteen_pair (by omega) hz hu ht (by omega) hh hi hj
  have hc'' := Nat.pow_le_pow_left ha 2
  rw [Nat.mul_pow,←Nat.pow_mul] at hc''
  have hd := Nat.le_trans hc'' (Nat.mul_le_mul_left _ hb)
  rw [←Nat.mul_assoc,←Nat.pow_add] at hd
  have he := h.fixed_middle (by omega) (by decide : 13≤19) (by decide) hz hu
    (by omega : 2*(19*z)≤t) (by omega) hf hg hh hi hj
  have hj' := h.fixed_last (by omega) (by decide : 17≤19) (by decide)
    (by omega : 2*(19*z)+100≤t) (by omega) hg hi hj
  have hm := Nat.mul_le_mul hj' (Nat.mul_le_mul he hd)
  rw [Nat.mul_mul_mul_comm (b^5),Nat.mul_mul_mul_comm,←Nat.pow_add,←Nat.pow_add] at hm
  rw [Nat.pow_succ b 22,Nat.mul_assoc (b^22),Nat.mul_comm _ (Q 19 z),Nat.mul_comm _ (Q 19 y)]
  apply Nat.le_trans hm
  apply Nat.mul_le_mul_left
  have hz' : Q 2 ((t+1)/2)^2 * (Q 2 ((t+1)/2)*Q 3 ((t+2)/3))≤b*Q 19 t := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
    rw [Nat.mul_assoc b,quot]
    have h₀ := Nat.mul_le_mul_right (a (19*t)) hk
    rw [quot] at h₀
    apply Nat.le_trans _ h₀
    let d := (t+1)/2
    let v := (t+2)/3
    have hv : t≤3*v ∧ 3*v≤t+2 := by unfold v;omega
    have hs := h.row (by decide : 0<3) (by decide : 0<3) (by omega : 1<v)
      (.inl (by decide)) (by omega)
    have hs' := Nat.mul_le_mul hs (term_mono hv.1)
    rw [quot] at hs'
    have hr := h.repeat_odd (by unfold d;omega : 1<d) (by decide : 0<7) (by decide)
      (v:=2*(19*t)) (m:=3) (by change 8*_≤_;unfold d;omega) (by omega)
    have he' := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hs'
      (term_mono (by unfold d;omega : 3*(3*v)≤7*d)))) hr
    rw [Nat.pow_succ _ 2] at he'
    exact Nat.le_trans (Nat.le_of_eq (by
      change (Q 2 d^2 * (Q 2 d*Q 3 v))*a t=_
      ac_rfl)) he'
  exact hz'

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_nineteen
