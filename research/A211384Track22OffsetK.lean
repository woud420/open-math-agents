import A211384Track22TriBound

/-!
# Fitting an earlier rectangle over the base kz+1
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_pair_size (hb : 1<b) (hp : 0<p) (hq : 0<q)
    (hx : 3*x≤p*(3*b+1)) (hy : 2*y≤q*(2*b+1)) :
    x*y<p*q*(b*(b+1)) := by
  have hl : (3*b+1)*(2*b+1)<6*(b*(b+1)) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,
      Nat.mul_mul_mul_comm, Nat.mul_add b b 1,Nat.mul_one,Nat.mul_add]
    omega
  have ho := Nat.mul_le_mul hx hy
  rw [Nat.mul_mul_mul_comm 3, Nat.mul_mul_mul_comm p] at ho
  have h₁ := Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos hp hq)
  have ho := Nat.lt_of_le_of_lt ho h₁
  rw [Nat.mul_left_comm (p*q) 6] at ho
  exact Nat.lt_of_mul_lt_mul_left ho

theorem offset_side (hu : u*t<p*z+2*t) (hp : 6*k*t≤p) :
    3*(k*(u*t))≤p*(3*(k*z)+1) := by
  have hh := Nat.mul_le_mul_left k (Nat.le_of_lt hu)
  rw [Nat.mul_add,Nat.mul_left_comm k p,Nat.mul_left_comm k 2] at hh
  rw [Nat.mul_assoc] at hp
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm p 3]
  omega

theorem offset_other (hw : w*t<q*z+2*t) (hq : 4*k*t≤q) :
    2*(k*(w*t))≤q*(2*(k*z)+1) := by
  have hh := Nat.mul_le_mul_left k (Nat.le_of_lt hw)
  rw [Nat.mul_add,Nat.mul_left_comm k q,Nat.mul_left_comm k 2] at hh
  rw [Nat.mul_assoc] at hq
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm q 2]
  omega

theorem offset_place (hz : 1<z) (hk : 1<k) (hd : 1<d) (ht : t=k*z+1)
    (hp : 6*k*t≤p) (hq : 4*k*(d*t)≤q) :
    ∃ u w, 0<u ∧ ¬2∣u ∧ 0<w ∧ ¬2∣w ∧ p*z≤u*t ∧ q*z≤w*(d*t) ∧
      k*(u*(w*(d*t)))<p*q*z := by
  have hb := Nat.lt_trans hz (lt_index hk (by omega : 0<z))
  have ht' := Nat.mul_pos (by omega : 0<d) (by omega : 0<t)
  have hp' := Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<6) (by omega : 0<k)) (by omega : 0<t)) hp
  have hq' := Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<4) (by omega : 0<k)) ht') hq
  obtain ⟨u,hu,ho,hl,hv⟩ := odd_above (by omega : 0<t) (Nat.mul_pos hp' (by omega : 0<z))
  obtain ⟨w,hw,hw',hr,hi⟩ := odd_above ht' (Nat.mul_pos hq' (by omega : 0<z))
  refine ⟨u,w,hu,ho,hw,hw',hl,hr,?_⟩
  have hh := offset_pair_size hb hp' hq' (offset_side hv hp) (offset_other hi hq)
  rw [←ht] at hh
  apply Nat.lt_of_mul_lt_mul_right (a:=k*t)
  have he : k*(u*(w*(d*t)))*(k*t)=k*(u*t)*(k*(w*(d*t))) := by ac_rfl
  have he' : p*q*z*(k*t)=p*q*(k*z*t) := by ac_rfl
  rw [he,he']
  exact hh

end A211384Rounding
#print axioms A211384Rounding.offset_pair_size
#print axioms A211384Rounding.offset_side
#print axioms A211384Rounding.offset_other
#print axioms A211384Rounding.offset_place
