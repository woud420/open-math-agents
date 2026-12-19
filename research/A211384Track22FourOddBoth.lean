import A211384Track22FourOddSpan

/-!
# Paying for a product of two quotients with the transferred factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem FoPlan.split (hf : FoPlan p k m) (hy : 1<y) (hb : Q 2 y≤b) :
    Q p y≤b*(Q (2^k) (2*y)*Q m (2^k*(2*y))) := by
  have hh := Nat.mul_le_mul_right y hf.span
  rw [Nat.mul_comm 2,Nat.mul_assoc,Nat.mul_assoc] at hh
  have hs := Nat.mul_le_mul_right (a y) hb
  rw [quot] at hs
  have hv := Nat.mul_le_mul_left (Q (2^k) (2*y)) hs
  rw [quot] at hv
  have hu := Nat.mul_le_mul_left (Q m (2^k*(2*y))) hv
  rw [quot] at hu
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
  rw [quot]
  exact Nat.le_trans (term_mono hh) (Nat.le_trans hu (Nat.le_of_eq (by ac_rfl)))

theorem Prior.fo_both (h : Prior n) (hf : FoPlan p k m) (he : HighAt (2*t/3) d)
    (hp : 7≤p) (hy : 1<y) (hz : 1<z) (hx : 1000000*(2^k*(2*z))≤w)
    (hi : 1<i) (hh : 1000000*i≤w) (hw : 3*w≤y) (hw' : Q 2 w≤b)
    (hg : t+10*(2^k*z)≤3*(p*y) ∨ 3*(p*y)+10*(2^k*z)≤t)
    (ht : 2*(p*y)+10*(2^k*z)≤t) (hn : 2*(p*t)<n)
    (ha : Q 2 z≤b) (hb : Q 2 y≤b) (hc : Q 2 (p*y)≤b) (hd : Q 2 t≤b) :
    Q p y*Q p z*Q 2 i≤b^(2*k+6)*(Q 2 d^(k+1)*Q m (2^k*(2*y))) := by
  have h₁ := Nat.mul_le_mul_right y hp
  have h₂ := Nat.le_mul_of_pos_left t (by omega : 0<p)
  have h₃ := Nat.le_mul_of_pos_left (2*z) (Nat.pow_pos (by decide : 0<2) (n:=k))
  have h₄ := h.fo_tiny hf.upper (by omega : 1<2^k*(2*z)) hx hi hh hw h₁
    (by omega) (by omega) hw' hb hc hd he
  have h₅ : Q (2^k) (2*z)*Q (2^k) (2*y)≤(b^2*Q 2 d)^k := by
    rcases hf.room with hk|hk
    · subst k
      rw [Nat.pow_zero,Q,Q,Nat.one_mul,Nat.one_mul,Nat.div_self (positive
        (by omega : 0<2*z)), Nat.div_self (positive (by omega : 0<2*y)),Nat.pow_zero]
      exact Nat.le_refl _
    have hs := Nat.mul_le_mul_right y (by omega : 8*2^k≤p)
    rw [Nat.mul_assoc] at hs
    rw [Nat.mul_left_comm _ 2] at hx
    exact h.fo_pair_dyadic he hz hy (by omega) ht hg hs (by omega) hc hd
  have h₆ := Nat.mul_le_mul (hf.split hy hb) (hf.split hz ha)
  have h₇ := Nat.mul_le_mul_left (b*b) (Nat.mul_le_mul (Nat.mul_le_mul h₅ h₄)
    (Nat.le_refl (Q m (2^k*(2*y)))))
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₆)
  apply Nat.le_trans _ (Nat.le_trans h₇ _)
  · exact Nat.le_of_eq (by ac_rfl)
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.pow_add,Nat.pow_succ (n:=Q 2 d),
    show 6=2+4 by decide,Nat.pow_add,Nat.pow_two b]
  exact Nat.le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.FoPlan.split
#print axioms A211384Rounding.Prior.fo_both
