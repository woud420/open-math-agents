import A211384Track22OriginFourthDiff

/-!
# A second fall unless the preceding quotient is an exact multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def FourthClose (P K U Y : Nat) :=
  2*K≤U ∧ K∣U ∧ P*Y<U*(Y+2) ∧ U*Y<P*(Y+4)

theorem Peak.fourth_close (h : Peak p q z) (hz : 27≤z)
    (hs : ridgeBound (a (p*z-1)) (a (q*z-1)) (K p z) (K q z)
      ((test p q z).first (a (z-1)+2)) (T p q z) ((test p q z).left))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    FourthClose (Q p (z-1)) (Q p z) ((test p q z).first (a (z-1)+2)) (a (z-1)) := by
  have hc := h.crossing (by omega)
  have hb : 0<a (z-1)+2 := by omega
  have hp := pitch_pos hc.hp (by omega : 0<z)
  have hy := step_base_size (by omega : 26≤z)
  obtain ⟨hl,hr,_⟩ := hc.ridge_reset hb (.inl hs) hf
  have hg : G p q z∣K p z := by rw [←reset_quotient hl];exact Nat.gcd_dvd_left ..
  let U := (test p q z).first (a (z-1)+2)
  have hu : 2*K p z≤U := by
    apply Nat.le_of_not_lt
    intro ht
    have := (h.step_first (by omega) (.inl hs) hf ht).1
    omega
  have ha : T p q z*(U*(a (q*z-1)+K q z*(a (z-1)+2)))<G p q z*previousRow p q z :=
    ridgeBound.height (g:=G p q z) (b:=a (z-1)+2) hs hu
  rw [reset_quotient hl]
  refine ⟨hu,Nat.dvd_trans (Nat.dvd_lcm_right ..) (Nat.dvd_mul_left ..),
    fourth_approx (by omega) hh ?_ ?_⟩
  · rw [quot]
    exact Nat.lt_of_le_of_lt (term_mono (prev_index hc.hp h.base)) (step_side_above hp hb hg)
  have hi := area_scale hc.gpos hc.available
    (Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left _ (h.row_area hz (.inl hs) hf)))
  have ht : Q q (z-1)*a (z-1)≤a (q*z-1)+K q z*(a (z-1)+2) := by
    rw [quot]
    exact Nat.le_trans (term_mono (prev_index hc.hq h.base)) (Nat.le_add_right ..)
  apply Nat.lt_of_mul_lt_mul_left (a:=Q q (z-1))
  change Q q (z-1)*(slots p q z*(U*a (z-1)))<_
  rw [Nat.mul_left_comm (Q q ..) (slots ..),Nat.mul_left_comm (Q q ..) U]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht))
    (Nat.lt_of_lt_of_eq hi (by ac_rfl))

theorem Peak.fourth_left (h : Peak p q z) (hz : 27≤z)
    (hs : ridgeBound (a (p*z-1)) (a (q*z-1)) (K p z) (K q z)
      ((test p q z).first (a (z-1)+2)) (T p q z) ((test p q z).left))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    Q q z*a (z-1)<6*Q q (z-1) ∧
      (Q p z∣Q p (z-1) ∨ Q p z*a (z-1)<4*residual (Q p z) (Q p (z-1))*Q p (z-1)) := by
  have hy := step_base_size (by omega : 26≤z)
  have hj : 2≤slots p q z := by omega
  have ht : FallsAt q z (slots p q z) :=
    (h.area_left hz hs hf hj).drop h.pair.left.large h.pair.right.large h.base
  obtain ⟨_,hd,hl,hu⟩ := h.fourth_close hz hs hf hh
  refine ⟨ht.high hh hj,?_⟩
  by_cases he : (test p q z).first (a (z-1)+2)=Q p (z-1)
  · exact .inl (by rwa [he] at hd)
  exact .inr (fourth_diff (q_pos (Nat.zero_lt_of_lt h.pair.left.large) (by omega)) hd hl hu he)

end A211384Rounding
#print axioms A211384Rounding.Peak.fourth_close
#print axioms A211384Rounding.Peak.fourth_left
