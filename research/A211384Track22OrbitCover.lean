import A211384Track22OrbitCeil

/-!
# Choosing the least doubling exponent starting at the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_cover (ht : y≤2^t*w) :
    ∃ i, i≤t ∧ y≤2^i*w ∧ 2^i*w≤w+2*y := by
  induction t with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at ht
    exact ⟨0,Nat.le_refl _,by simp [ht],by simp⟩
  | succ t ih =>
    by_cases hh : y≤2^t*w
    · obtain ⟨i,hi,hu,he⟩ := ih hh
      exact ⟨i,by omega,hu,he⟩
    exact ⟨t+1,Nat.le_refl _,ht,by rw [Nat.pow_succ',Nat.mul_assoc];omega⟩

theorem Peak.orbit_cover (h : Peak p q (w+1)) (hp : 60≤p) (hq : 60≤q)
    (hw : 24≤w) (hd : Q p (w+1)*k<b*Q p w) (hk : 0<k)
    (hu : y≤q*(w+1)) (ht : y≤2^t*w) :
    a y*(k*a w)^t≤(b*a (3*w))^t*a w := by
  have he := Nat.le_mul_of_pos_left (w+1) (by omega : 0<q)
  have hn := Nat.mul_le_mul_right (q*(w+1)) hp
  rw [←Nat.mul_assoc p q] at hn
  obtain ⟨i,hi,hl,hh⟩ := A211384Rounding.orbit_cover ht
  have ha := h.orbit_ceil hp hq hw hd hk (by omega : 1<w) (by omega) hl
  have hb : k*a w≤b*a (3*w) := by
    have hu := h.slow_cap hp hq hw hk hd (by omega : 1<w) (by omega)
    rw [Nat.mul_comm k, Nat.mul_assoc] at hu
    exact Nat.le_trans (Nat.le_mul_of_pos_left _
      (q_pos (by decide : 0<2) (by omega : 0<w))) (Nat.le_of_lt hu)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.pow_add,Nat.pow_add,←Nat.mul_assoc, Nat.mul_right_comm _ ((b*a (3*w))^j)]
  exact Nat.mul_le_mul ha (Nat.pow_le_pow_left hb j)

end A211384Rounding
#print axioms A211384Rounding.orbit_cover
#print axioms A211384Rounding.Peak.orbit_cover
