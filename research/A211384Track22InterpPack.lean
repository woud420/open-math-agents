import A211384Track22HalvingLarge
import A211384Track22FivePlace
import A211384Track22SpanPrime

/-!
# Growth forced by consecutive multiples inside an interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem interior_window (hz : 1<z) (hm : 0<m) (hu : 0<u)
    (hl : q*(z-1)≤m*u) (hr : m*(u+k)≤q*z-1) :
    k*a m+(q-1-k*m)≤interior q z := by
  have hf := gap hl
  have hb := gap hr
  have hs := block_gain hm hu (Nat.le_add_right u k)
  rw [Nat.add_sub_cancel_left] at hs
  have ht : m*(u+k)=m*u+k*m := by rw [Nat.mul_add,Nat.mul_comm k]
  have he : q*z=q*(z-1)+q := by
    rw [←Nat.mul_succ,show (z-1).succ=z by omega]
  unfold interior
  omega

theorem interior_pack (hz : 1<z) (hm : 0<m) (hw : (k+1)*m≤q) :
    k*a m+(q-1-k*m)≤interior q z := by
  have hq := Nat.le_trans (Nat.le_mul_of_pos_left m (Nat.succ_pos k)) hw
  obtain ⟨u,hu,hl,hr⟩ := ceil_mul hm (Nat.mul_pos (by omega : 0<q)
    (by omega : 0<z-1))
  rw [Nat.mul_comm u] at hl hr
  refine interior_window hz hm hu hl ?_
  rw [Nat.mul_add,Nat.mul_comm m k]
  rw [Nat.succ_mul] at hw
  rw [Nat.mul_sub,Nat.mul_one] at hr
  have := Nat.le_mul_of_pos_right q (by omega : 0<z)
  omega

theorem interior_aligned (hz : 1<z) (hm : 0<m) (hd : m∣q*(z-1)) (hw : k*m<q) :
    k*a m+(q-1-k*m)≤interior q z := by
  obtain ⟨u,hu⟩ := hd
  have hf := Nat.mul_pos (by omega : 0<q) (by omega : 0<z-1)
  rw [hu] at hf
  refine interior_window hz hm (Nat.pos_of_mul_pos_left hf) (Nat.le_of_eq hu) ?_
  rw [Nat.mul_add,Nat.mul_comm m k,←hu,Nat.mul_sub,Nat.mul_one]
  have := Nat.le_mul_of_pos_right q (by omega : 0<z)
  omega

end A211384Rounding
#print axioms A211384Rounding.interior_window
#print axioms A211384Rounding.interior_pack
#print axioms A211384Rounding.interior_aligned
