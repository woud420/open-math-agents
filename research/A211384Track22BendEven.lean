import A211384Track22BendFail

/-!
# Simultaneous charges at an earlier proposed composite
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def roomBoth (p q z b : Nat) :=
  T p q z*(a (z-1)*a z)≤G p q z*(b*b) ∧
  G p q z*(b*b)*(burden p z b*a (q*(z-1))+a (p*(z-1))*burden q z b)≤
    (G p q z*(b*b)-T p q z*(a (z-1)*a z))*(a (p*(z-1))*a (q*(z-1)))

theorem Crossing.room_fail (h : Crossing p q z) (hb : 0<b) (hs : roomBoth p q z b) :
    ¬(test p q z).fits b := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have hv := positive (Nat.mul_pos (by omega : 0<q) (by omega : 0<z-1))
  have hh := share_cost hv hs.1 hs.2
  rw [burden_eq hp,burden_eq hq,←quot p (z-1),←quot q (z-1),
    Nat.mul_mul_mul_comm (Q p (z-1)),←Nat.mul_assoc _ (a (z-1))] at hh
  have hl := scaled_upper b (a (p*z-1)) (K p z) (G p q z)
  have hr := scaled_upper b (a (q*z-1)) (K q z) (G p q z)
  have he := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hl hr)) hh
  have ht := Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right
    (positive (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))) :
    Q p (z-1)*Q q (z-1)*a (z-1)<_+a (p*q)) h.gpos
  have hi := Nat.mul_lt_mul_of_pos_right ht
    (Nat.mul_pos (positive (by omega : 0<z-1)) (Nat.mul_pos hb hb))
  intro hf
  apply Nat.not_le_of_lt hi
  refine Nat.le_trans (Nat.mul_le_mul_right _ hf) ?_
  simp only [test]
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans he (Nat.le_of_eq ?_)) <;> ac_rfl

theorem Crossing.room_predecessor (h : Crossing p q z) (hz : 5≤z)
    (hs : roomBoth p q z (a (z-2)+3)) :
    ¬(test p q z).fits (proposal a (z-1) 1 z) ∧ a (z-1)=a (z-2)+1 := by
  have he : proposal a (z-1) 1 z=a (z-2)+3 := by
    unfold proposal next
    rw [Nat.sub_sub,show 1+1=2 by decide,Nat.mod_one]
    omega
  have hf := h.room_fail (by omega) hs
  rw [←he] at hf
  have hv := h.witness (by omega : 1<z-1) (by omega) (Nat.one_dvd _) hf
  rw [Nat.sub_sub] at hv
  exact ⟨hf,hv.2.1⟩

end A211384Rounding
#print axioms A211384Rounding.Crossing.room_fail
#print axioms A211384Rounding.Crossing.room_predecessor
