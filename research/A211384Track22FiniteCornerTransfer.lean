import A211384Track22OriginCornerMove
import A211384Track22FiniteCornerTallDescent

/-!
# A common factor in four denominators at one product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerLower (p q z b : Nat) :=
  CornerBound p q z b ∧ CornerBound q p z b ∧
    ∀ r i, 1<r → z=r*i → ∀ s w, 1<s → i=s*w → lossDiv r p (q*w)∣b

def cornerExcess (p q z b i j : Nat) :=
  residual (cornerRaw p q z i j) (b*b)

theorem corner_lift_pair (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hb : CornerLower p q z b)
    (hr : 1<r) (hs : 1<s) (he : z=r*(s*w)) (hd : i∣s*w) (ht : j∣r*w) :
    cornerExcess p q z b i j∣requirement p r (q*(s*w)) ∧
    cornerExcess p q z b i j∣requirement q s (p*(r*w)) ∧
    cornerExcess p q z b i j∣requirement r s (p*(q*w)) := by
  have hu := Nat.pos_of_dvd_of_pos (corner_raw_need hp hq hz hi hj) (requirement_pos hp hq hz)
  have hh : 0<r*(s*w) := by omega
  have hx := Nat.pos_of_mul_pos_left hh
  have hw := Nat.pos_of_mul_pos_left hx
  have hy := Nat.mul_pos (by omega : 0<r) hw
  have he' : z=s*(r*w) := by rw [he,Nat.mul_left_comm]
  have h₁ := hb.1 (s*w) ⟨hx,by rw [he];exact lt_index hr hx,by rw [he];exact Nat.dvd_mul_left ..⟩
  have h₂ := hb.2.1 (r*w) ⟨hy,by rw [he'];exact lt_index hs hy,by rw [he'];exact Nat.dvd_mul_left ..⟩
  have h₃ := hb.2.2 r _ hr he s _ hs rfl
  have h₄ := corner_row_move hq hp hj.1 hi.1 hz hi.2.2 he' ht
  rw [corner_link_swap] at h₄
  exact ⟨corner_take_two hu (corner_row_move hp hq hi.1 hj.1 hz hj.2.2 he hd)
      (Nat.dvd_trans h₁ (Nat.dvd_mul_left ..)),
    corner_take_two hu h₄ (Nat.dvd_trans h₂ (Nat.dvd_mul_left ..)),
    corner_take_two hu (corner_both_move hp hq hi.1 hj.1 hz he hd ht)
      (Nat.mul_dvd_mul h₁ h₃)⟩

end A211384Rounding
#print axioms A211384Rounding.corner_lift_pair
