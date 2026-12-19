import A211384Track22WeakBound

/-!
# A comparison with the row at sixteen times the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem compress_pair (hp : 32≤p) (hq : 32≤q) (_hz : 1<z) :
    ∃ u v, 0<u ∧ 0<v ∧ ¬2∣u ∧ p*z≤u*(16*z) ∧ q*z≤v*(16*z) ∧
      4*(u*(v*(16*z)))≤p*q*z := by
  obtain ⟨u,hu,ho,h₁,h₂⟩ := odd_above (by decide : 0<16) (by omega : 0<p)
  obtain ⟨v,hv,h₃,h₄⟩ := ceil_mul (by decide : 0<16) (by omega : 0<q)
  have hi := Nat.mul_le_mul_right z h₁
  have hj := Nat.mul_le_mul_right z h₃
  rw [Nat.mul_assoc] at hi hj
  refine ⟨u,v,hu,hv,ho,hi,hj,?_⟩
  have h₅ := Nat.mul_le_mul (by omega : 8*u≤p) (by omega : 8*v≤q)
  rw [Nat.mul_mul_mul_comm] at h₅
  apply Nat.le_trans _ (Nat.mul_le_mul_right z h₅)
  apply Nat.le_of_eq
  rw [show 8*8=4*16 by decide]
  ac_rfl

theorem Prior.compress (h : Prior (p*q*z)) (hp : 32≤p) (hq : 32≤q) (hz : 1<z)
    (hd : Q p (q*z)≤Q p z) :
    ∃ t, q*z≤t ∧ 3*t<p*q*z ∧ Q 3 t≤Q 16 z := by
  obtain ⟨u,v,hu,hv,ho,hl,hr,ht⟩ := compress_pair hp hq hz
  let t := u*(v*(16*z))
  have hm := Nat.le_mul_of_pos_left (v*(16*z)) hu
  have hh := Nat.le_mul_of_pos_left z (by omega : 0<q)
  have hi := h.product hu hv (by omega : 1<16*z) (.inl ho) (by omega)
  have hj := Nat.le_trans (Nat.mul_le_mul (term_mono hl) (term_mono hr)) hi
  have hk := Nat.mul_le_mul_right (a z)
    ((weak_value (by omega) (by omega)).mp hd)
  rw [value,Nat.mul_right_comm (Q p z),quot] at hk
  refine ⟨t,by unfold t;omega,by unfold t;omega,?_⟩
  have he := Nat.le_trans (Nat.mul_le_mul_right (a z)
    (term_mono (by unfold t;omega : 3*t≤p*q*z))) (Nat.le_trans hk hj)
  rw [←quot 3 t,←quot 16 z,Nat.mul_left_comm (a t),Nat.mul_assoc] at he
  exact Nat.le_of_mul_le_mul_right he
    (Nat.mul_pos (positive (by unfold t;omega : 0<t)) (positive (by omega)))

end A211384Rounding
#print axioms A211384Rounding.compress_pair
#print axioms A211384Rounding.Prior.compress
