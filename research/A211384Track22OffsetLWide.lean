import A211384Track22OffsetLTail
import A211384Track22OffsetLPolyPrice

/-!
# Large first decreases force a full polynomial interval with constant quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option exponentiation.threshold 600001 in
theorem OffsetFlat.rough_tail (h : OffsetFlat z w) (hn : Prior n)
    (hz : 24≤z) (hm : 6*z≤v) (hb : 10000000000≤v)
    (hw : 576*b^5≤w) (hl : w*z<n) (hx : 2*v^300000*z≤x) (hu : x+2*z≤b) :
    Q 2 x=Q 2 z ∧ Q 3 x=Q 3 z := by
  obtain ⟨t,ht,hi,⟨m,he⟩,hr⟩ := OffsetSieve.rough (by omega : 1<6*z) hm hb
  have hv : t=6*m*z+1 := by rw [Nat.mul_right_comm 6 m z];omega
  have ha : 2000*z≤v^100000 := by
    have hy := Nat.mul_le_mul (by omega : 2000≤v) (by omega : z≤v)
    rw [←Nat.pow_two] at hy
    exact Nat.le_trans hy (Nat.pow_le_pow_right (by omega) (by decide))
  have ht' : t<v^300000 := by rw [←Nat.pow_mul] at ht;exact ht
  have hh := Nat.mul_le_mul_right z (by omega : 2*t+1≤2*v^300000)
  have hj := Nat.le_mul_of_pos_right (2*t+1) (by omega : 0<z)
  have hd := Nat.pow_le_pow_right (by omega : 0<b) (by decide : 1≤5)
  rw [Nat.pow_one] at hd
  have hh' := Nat.le_mul_of_pos_right w (by omega : 0<z)
  have hs := hn.offset_rough_price hz hi ht ha
    (fun r hr' => hr r (Nat.prime_def.mpr ⟨hr'.large,hr'.factors⟩)) (by omega)
  have ho : ¬2∣t := by rw [Nat.mul_assoc 6 m z] at hv;omega
  exact h.tail hn (by omega) hi ho hv (by omega) hu hw hl hs

theorem Peak.offset_tail (h : Peak p q z) (hz : 24≤z)
    (hm : 6*z≤v) (hb : 10000000000≤v)
    (hp : 4*v^600000≤p) (hq : 4*v^600000*(576*b^5)≤q)
    (hx : 2*v^300000*z≤x) (hu : x+2*z≤b) :
    Q 2 x=Q 2 z ∧ Q 3 x=Q 3 z := by
  obtain ⟨hf,hl⟩ := h.offset_rigid hz hm hb hp hq
  exact hf.rough_tail h.before hz hm hb (Nat.le_refl _) hl hx hu

end A211384Rounding
#print axioms A211384Rounding.OffsetFlat.rough_tail
#print axioms A211384Rounding.Peak.offset_tail
