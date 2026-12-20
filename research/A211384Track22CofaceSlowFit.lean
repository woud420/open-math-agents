import A211384Track22CofaceSlowFactor

/-!
# Covering both sides with room for a doubling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem slow_fit (hp : 60≤p) (hq : 60≤q) (hw : 24≤w) :
    ∃ u v, 0<u ∧ 0<v ∧ ¬2∣u ∧
      p*w≤u*(3*w) ∧ q*(w+1)≤v*(3*w) ∧ 5*(u*(v*(3*w)))≤2*(p*q*(w+1)) := by
  have hx : 0<3*w := by omega
  obtain ⟨u,hu,ho,ha,hb⟩ := offset_odd_ceil (Nat.mul_pos
    (show 0<p by omega) (show 0<w by omega)) hx
  obtain ⟨v,hv,hc,hd⟩ := ceil_mul hx (Nat.mul_pos (show 0<q by omega)
    (show 0<w+1 by omega))
  refine ⟨u,v,hu,hv,ho,ha,hc,?_⟩
  have he := Nat.mul_le_mul_right w hp
  have hf := Nat.mul_le_mul_right (w+1) hq
  have hi : 10*(u*(3*w))≤11*(p*w) := by omega
  have hj : 20*(v*(3*w))≤21*(q*(w+1)) := by omega
  have hu' : 30*u≤11*p := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<w)
    rw [show 30=10*3 by decide,show 10*3*u*w=10*(u*(3*w)) by ac_rfl,Nat.mul_assoc 11]
    exact hi
  have ht := Nat.mul_le_mul hu' hj
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 11,←Nat.mul_assoc p] at ht
  omega

end A211384Rounding
#print axioms A211384Rounding.slow_fit
