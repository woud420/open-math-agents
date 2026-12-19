import A211384Track22OffsetLTelescope
import A211384Track22OffsetLPeakExp

/-!
# Polynomial upper bound for Q₃ at a large first decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option exponentiation.threshold 600001 in
theorem OffsetFlat.rough_bound (h : OffsetFlat z w) (hn : Prior n)
    (hz : 24≤z) (hm : 6*z≤v) (hb : 10000000000≤v)
    (hw : 576*(3*v^300000*z)^5≤w) (hl : w*z<n) : Q 3 z < 2*v^300000 := by
  obtain ⟨t,ht,hi,⟨m,he⟩,hr⟩ := OffsetSieve.rough (by omega : 1<6*z) hm hb
  have hv : t=6*m*z+1 := by rw [Nat.mul_right_comm 6 m z];omega
  have hx : 2000*z≤v^100000 := by
    have hy := Nat.mul_le_mul (by omega : 2000≤v) (by omega : z≤v)
    rw [←Nat.pow_two] at hy
    exact Nat.le_trans hy (Nat.pow_le_pow_right (by omega) (by decide))
  have ht' : t<v^300000 := by rw [←Nat.pow_mul] at ht;exact ht
  have hh := Nat.mul_le_mul_right z (Nat.mul_le_mul_left 3 ht'.le)
  have hu := Nat.le_mul_of_pos_right (3*t) (by omega : 0<z)
  have hj := Nat.pow_le_pow_right (by omega : 0<3*v^300000*z) (by decide : 1≤5)
  rw [Nat.pow_one] at hj
  have hh' := Nat.le_mul_of_pos_right w (by omega : 0<z)
  have hs := hn.offset_rough_price hz hi ht hx
    (fun r hr' => hr r (Nat.prime_def.mpr ⟨hr'.large,hr'.factors⟩)) (by omega)
  have ho : ¬2∣t := by rw [Nat.mul_assoc 6 m z] at hv;omega
  have := h.price_bound hn (by omega) hi ho hv hh hw hl hs
  omega

theorem Peak.offset_q3_upper (h : Peak p q z) (hz : 24≤z)
    (hm : 6*z≤v) (hb : 10000000000≤v)
    (hp : 4*v^600000≤p) (hq : 4*v^600000*(576*(3*v^300000*z)^5)≤q) :
    Q 3 z < 2*v^300000 := by
  obtain ⟨hu,hw⟩ := h.offset_rigid hz hm hb hp hq
  exact hu.rough_bound h.before hz hm hb (Nat.le_refl _) hw

end A211384Rounding
#print axioms A211384Rounding.OffsetFlat.rough_bound
#print axioms A211384Rounding.Peak.offset_q3_upper
