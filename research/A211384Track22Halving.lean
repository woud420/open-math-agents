import A211384Track22InterpSide

/-!
# An exact halving if the preceding quotient does not rise above the base quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Crossing.previous_integral (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) (hl : p<z)
    (he : Q p z=G p q z*u) :
    2*T p q z*u≤Q p (z-1) := by
  have hz := h.hz
  have hh := h.row_gcd hb hs hf he
  rw [previousRow,Nat.mul_assoc (Q p (z-1)),quot q (z-1)] at hh
  have hq := h.hq
  have hv := term_mono (prev_index hq (by omega : 1<z))
  have ht : a (p*q)≤a (q*(z-1)) :=
    term_mono (by rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ (by omega))
  apply Nat.le_of_not_lt
  intro hi
  have hu := Nat.mul_le_mul (show Q p (z-1)+1 ≤ 2*T p q z*u by omega) hv
  rw [Nat.succ_mul] at hu
  omega

theorem Crossing.exact_half (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) (hl : p<z)
    (hp : Q p (z-1)≤Q p z) :
    Q p (z-1)=Q p z ∧ G p q z=2*T p q z ∧ slots p q z=1 ∧
    multiplier (p*q*z)=1 ∧ Q p z=2*Q p (q*z) ∧
    Q p z*interior q z<a (p*q) := by
  have hz := h.hz
  have hq := h.hq
  have hi := h.hp
  obtain ⟨u,he⟩ := show G p q z ∣ Q p z from Nat.gcd_dvd_left ..
  have hh := h.previous_integral hb hs hf hl he
  have hg := h.joint_half
  have ha := q_pos (by omega : 0<p) (by omega : 0<z)
  have hu := Nat.pos_of_mul_pos_left (by omega : 0<G p q z*u)
  have ht : 2*T p q z≤G p q z :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans hh (by omega)) hu
  have ht' : G p q z=2*T p q z := by omega
  rw [←ht',←he] at hh
  have hj : slots p q z≤1 := by
    apply Nat.le_of_not_lt
    intro hn
    have := h.step_slots (by omega)
    have := h.gpos
    omega
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
    (by omega : 0<z))
  have := h.slots_ge
  have hm' : multiplier (p*q*z)=1 := by omega
  have hj' : slots p q z=1 := by omega
  refine ⟨by omega,ht',hj',hm',?_,?_⟩
  · have h₁ := top_multiplier hi hq hz
    rw [hm',Nat.one_mul] at h₁
    have h₂ : G p q z=2*H p q z := by
      change G p q z=2*(slots p q z*C p q z) at ht'
      rwa [hj',Nat.one_mul,h₁] at ht'
    rw [←delete_quot hi hq (by omega),Nat.mul_left_comm,←h₂,G,deleted,residual_mul]
  have ht := h.row_gcd hb hs hf he
  rw [←ht',←he,previousRow, Nat.le_antisymm hp hh,Nat.mul_assoc,quot q (z-1)] at ht
  have := positive (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  rw [interior,Nat.mul_sub]
  omega

end A211384Rounding
#print axioms A211384Rounding.Crossing.previous_integral
#print axioms A211384Rounding.Crossing.exact_half
