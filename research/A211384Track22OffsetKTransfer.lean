import A211384Track22OffsetKDescend

/-!
# The greedy coefficient is bounded by the gcd at every divisor of the offset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem FirstWeak.offset_all (h : FirstWeak p q z) (hz : 3≤z)
    (hk : 1<k) (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(z*t)≤q)
    (hr : 1<r) (hd : r∣t) :
    a (k*z)<G k r z*(a t-a (k*z)) ∧ a t≤G k r z*modulus t := by
  obtain ⟨u,w,hu,hou,hw,how,hn,hv⟩ := h.before.prior.offset_witness hz hk ht hp hq h.weak
  have hb := Nat.lt_trans h.base (lt_index hk (by omega))
  have h₁ := offset_parity ht hou how
  have h₂ := Nat.dvd_trans hd (Nat.dvd_trans (Nat.dvd_mul_left t w) (Nat.dvd_mul_left _ u))
  obtain ⟨b,he⟩ := h₂
  have h₃ := Nat.mul_pos (by omega : 0<u) (Nat.mul_pos (by omega : 0<w) (by omega : 0<t))
  have h₄ := Nat.pos_of_mul_pos_left (by omega : 0<r*b)
  have h₅ : b*(r*z)=u*(w*(t*z)) := by
    rw [←Nat.mul_assoc w,←Nat.mul_assoc u,he]
    ac_rfl
  have hh : ¬2∣k ∨ ¬2∣b := h₁.imp_right
    (fun ho hg => ho (by rw [he];exact Nat.dvd_trans hg (Nat.dvd_mul_left ..)))
  have hh' : ¬2∣k ∨ ¬2∣r := h₁.imp_right
    (fun ho hg => ho (by rw [he];exact Nat.dvd_trans hg (Nat.dvd_mul_right ..)))
  rw [←h₅] at hn hv
  have hi := Nat.lt_trans h.base (lt_index hr (by omega))
  have ha := h.before.prior.row (by omega : 0<k) h₄ hi hh hn
  have hs := Nat.le_trans (h.before.offset_common hk hr hz hh'
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k (Nat.le_mul_of_pos_left _ h₄)) hn)) ha
  have h₆ := (A211384Rounding.offset_common_cost hz hk ht hs hv).1
  refine ⟨h₆, A211384Rounding.offset_coeff (by omega) ?_⟩
  rw [show t-1=k*z by omega]
  exact h₆

end A211384Rounding
#print axioms A211384Rounding.FirstWeak.offset_all
