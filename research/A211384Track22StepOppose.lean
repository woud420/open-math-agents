import A211384Track22StepThird

/-!
# An exact double orders the two normalized previous quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem step_oppose_raw {T G U V : Nat} (ht : G≤2*T)
    (hh : T*(k*(2*y))<G*(U*V*w+x)) (he : x≤k*d)
    (hy : V*w≤y) (hg : 2*(U*w)+3*i≤k*(2*w))
    (hk : 2*k≤3*U) :
    i*V<U*d := by
  have hi := Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_right _ ht)
  rw [show T*(k*(2*y))=2*T*(k*y) by ac_rfl] at hi
  have ha := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k hy) (Nat.lt_of_mul_lt_mul_left hi)
  have hb := Nat.mul_le_mul_right V hg
  rw [Nat.add_mul,Nat.mul_assoc 3,Nat.mul_assoc 2,Nat.mul_right_comm U,
    show k*(2*w)*V=2*(k*(V*w)) by ac_rfl] at hb
  have hu := Nat.mul_le_mul_right d hk
  rw [Nat.mul_assoc,Nat.mul_assoc 3] at hu
  omega

theorem Peak.step_oppose (h : Peak p q z) (hz : 24≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hx : a z=2*a (z-1)) :
    a p*Q q (z-1)<Q p (z-1)*a q := by
  have hc := h.crossing (by omega)
  obtain ⟨hl,hr,_⟩ := h.ridge_slot (by omega) hb hs hf (Nat.le_of_eq hx)
  have ht := h.step_twice_left hz hb hs hf hl hr
  obtain ⟨he,_,hu,_⟩ := hc.ridge_reset hb hs hf
  have hh := (Test.oneSided_previous hs (pitch_pos hc.hp (by omega))
    (pitch_pos hc.hq (by omega)) hc.left_positive hb hf hc.valid).1
  simp only [test] at hh
  rw [←reset_quotient he] at hh
  apply step_oppose_raw hc.joint_half hh (h.ridge_origin (.inl (by omega)))
    (by rw [quot];exact term_mono (prev_index hc.hq (by omega)))
  · rw [←hx,quot,quot]
    exact step_third h.pair.left (by omega) (by omega) hx hu
  have hv := above (by omega : 1<z-1)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<2*a (z-1)-1)
  rw [Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 3]
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt ht))
    (by rw [←Nat.mul_assoc,←Nat.mul_assoc 3];exact Nat.mul_le_mul_right _ (by omega))

end A211384Rounding
#print axioms A211384Rounding.step_oppose_raw
#print axioms A211384Rounding.Peak.step_oppose
