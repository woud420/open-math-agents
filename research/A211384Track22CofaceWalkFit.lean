import A211384Track22CofaceForwardPrice
import A211384Track22OriginProject

/-!
# Fitting two rows through consecutive multiples of a common base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem coface_walk_fit (hp : 2*(c+1)≤p) (hc : 0<c) (hw : 0<w)
    (hq : 4*((c+1)*(c+1))*w≤y) :
    ∃ u v, 0<u ∧ 0<v ∧ (¬2∣u ∨ ¬2∣v) ∧
    p*(c*w)≤u*((c+1)*w) ∧ y≤v*((c+1)*w) ∧ u*(v*((c+1)*w))<p*y := by
  have ha := Nat.mul_pos (by omega : 0<p) hc
  have hb := Nat.mul_pos (by omega : 0<c+1) hw
  have hy := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide : 0<4)
    (Nat.mul_pos (by omega : 0<c+1) (by omega : 0<c+1))) hw) hq
  obtain ⟨u,hu,hl,hh⟩ := ceil_mul (by omega : 0<c+1) ha
  obtain ⟨v,hv,ho,hv₁,hv₂⟩ := offset_odd_ceil hy hb
  refine ⟨u,v,hu,hv,.inr ho,by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right w hl,hv₁,?_⟩
  have hs : 2*(u*(c+1))+p<2*(p*(c+1)) := by rw [Nat.mul_succ p];omega
  have hu' : u≤p := Nat.le_of_mul_le_mul_right (by omega : u*(c+1)≤p*(c+1)) (by omega)
  have hj := Nat.mul_lt_mul_of_pos_right hs hy
  rw [Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc 2] at hj
  have hi := Nat.mul_le_mul hu' hq
  have ht := Nat.mul_le_mul_left u hv₂
  rw [Nat.mul_add] at ht
  have he := Nat.mul_le_mul_left (2*(c+1)) ht
  rw [Nat.mul_add (2*(c+1)),show 2*(c+1)*(u*y)=2*(u*(c+1)*y) by ac_rfl,
    show 2*(c+1)*(u*(2*((c+1)*w)))=u*(4*((c+1)*(c+1))*w) by
      rw [show (4:Nat)=2*2 by decide];ac_rfl] at he
  apply Nat.lt_of_mul_lt_mul_left (a:=2*(c+1))
  rw [show 2*(c+1)*(p*y)=2*(p*(c+1)*y) by ac_rfl]
  omega

end A211384Rounding
#print axioms A211384Rounding.coface_walk_fit
