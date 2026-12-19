import A211384Track22OffsetLRough

/-!
# A first decrease forces simultaneous doubling and tripling equalities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.offset_rough_flat (h : Prior (p*q*z)) (hz : 24≤z)
    (ht : 1<t) (hh : t<b^3) (hb : 2000*z≤b)
    (hr : ∀ r, IsPrime r → r∣t → b<r) (hd : 6*z∣t-1)
    (h₁ : 4*t*t≤p) (h₂ : 4*t*t*u≤q) (hu : 0<u) (ho : ¬2∣u)
    (hl : Q p (q*z)≤Q p z) :
    Q 2 (u*z)=Q 2 z ∧ Q 3 (u*z)=Q 3 z := by
  obtain ⟨m,he⟩ := hd
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<6*z*m)
  have hk : 1<6*m := by omega
  have ha : t=6*m*z+1 := by rw [Nat.mul_right_comm 6 m z];omega
  have hi := Nat.mul_le_mul_left (6*m) hz
  rw [Nat.mul_comm _ 24] at hi
  have hp : 6*(6*m)*t≤p :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 6*(6*m)≤4*t)) h₁
  have hq : 4*(6*m)*((u*z)*t)≤q := by
    rw [show 4*(6*m)*((u*z)*t)=4*(6*m*z)*t*u by ac_rfl]
    exact Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega : 6*m*z≤t)))) h₂
  have hn : t<p*q*z := by
    have hv := Nat.le_mul_of_pos_right (4*t) (by omega : 0<t)
    have hw := Nat.mul_pos (Nat.mul_pos (by omega : 0<4*t) (by omega : 0<t)) hu
    have hx := Nat.le_mul_of_pos_right p (by omega : 0<q)
    have hy := Nat.le_mul_of_pos_right (p*q) (by omega : 0<z)
    omega
  have hs := h.offset_rough_price hz ht hh hb hr hn
  rw [show t-1=6*m*z by omega] at hs
  have h₃ : Q 2 z≤Q 3 z := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
    rw [quot,quot]
    exact term_mono (by omega)
  exact ⟨h.offset_divisor_eq (by omega) hk hu ho
    (Nat.dvd_trans (by decide : 2∣6) (Nat.dvd_mul_right ..)) ha hp hq hl
    (Nat.le_trans (Nat.mul_le_mul_right _ h₃) hs),
    h.offset_divisor_eq (by omega) hk hu ho
    (Nat.dvd_trans (by decide : 3∣6) (Nat.dvd_mul_right ..)) ha hp hq hl hs⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.offset_rough_flat
