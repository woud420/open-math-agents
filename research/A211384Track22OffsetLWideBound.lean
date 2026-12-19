import A211384Track22OffsetLWidePack

/-!
# The seven thirds estimate for 37 through 43
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_wide_bound (h : Prior n) (hp : 37≤p) (hp' : p≤43) (hz : 10000≤z)
    (ht : 2*(p*z)+100≤t) (hn : 2*(p*t)<n)
    (hg : Q 2 z≤b) (hi : Q 2 (p*z)≤b) (hj : Q 2 t≤b) (hk : Q 2 (p*t)≤b) :
    Q p z^7≤b^31*Q p t^3 := by
  have hs := Nat.mul_le_mul_right z hp
  have hr := Nat.mul_le_mul_right t hp
  have h₁ := h.off_wide_last hp hp' hz ht (by omega) hg hi hj (by omega : t≤2*((512*t+999)/1000)) (by omega)
  have h₂ := h.off_wide_last hp hp' hz ht (by omega) hg hi hj (by omega : t≤2*((518*t+999)/1000)) (by omega)
  have h₃ := h.off_wide_last hp hp' hz ht (by omega) hg hi hj (by omega : t≤2*((531*t+999)/1000)) (by omega)
  have h₄ := h.off_wide_last hp hp' hz ht (by omega) hg hi hj (by omega : t≤2*((t+1)/2)) (by omega)
  obtain ⟨ha,hb⟩ := h.off_wide_pack (by omega : 10000≤t) (by omega)
  have hc := Nat.mul_le_mul_right (a (p*t)) hk
  rw [quot] at hc
  have hd := Nat.le_trans (term_mono (by omega : 74*t≤2*(p*t))) hc
  have he := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_trans ha hd) 2) (Nat.le_trans hb hd)
  have hf := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃) 2) h₄
  rw [←Nat.pow_two,←Nat.pow_succ,←Nat.pow_mul,←Nat.pow_succ] at hf
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (positive (by omega : 0<t)) (n:=3))
  rw [Nat.mul_assoc (b^31),←Nat.mul_pow,quot]
  apply Nat.le_trans (Nat.mul_le_mul_right _ hf)
  have hh := Nat.mul_le_mul_left (b^28) he
  rw [←Nat.pow_succ,Nat.mul_pow b,←Nat.mul_assoc _ (b^_),←Nat.pow_add] at hh
  apply Nat.le_trans _ hh
  rw [show 28=4*3*2+4 by decide,Nat.pow_add,Nat.pow_mul,Nat.pow_mul,
    Nat.pow_succ (b^4) 2,Nat.pow_two (b^4),Nat.pow_succ (a t) 2]
  simp only [Nat.pow_succ (Q 3 _) 2,Nat.pow_two (Q 3 _),Nat.pow_two (a t),Nat.pow_two (_*_)]
  exact Nat.le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Prior.off_wide_bound
