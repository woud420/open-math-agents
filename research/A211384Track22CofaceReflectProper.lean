import A211384Track22CofaceReflectFit

/-!
# Comparing every possible proper divisor of the projected index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.reflect_proper (h : Peak p q (2*x)) (hx : 14≤x)
    (hp : 5≤p) (hq : 5≤q) (hd : 2*d≤q*x) :
    a d*a (2*x)≤a (q*x)*a (2*x-1) := by
  obtain ⟨u,v,t,hu,hv,ho,ht,he,ha,hb,hw⟩ :=
    reflect_fit hp hq hx (odd_prime_not_even h.pair.left (by omega))
      (odd_prime_not_even h.pair.right (by omega))
  have hn := Nat.mul_lt_mul_of_pos_left (lt_index (by decide : 1<2) (by omega : 0<x))
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  rw [Nat.mul_assoc p q x] at hn
  have hy := h.before.face_shift (i:=d) (Nat.succ_le_of_lt hn) hu hv (.inr ho) ht (by omega) hb
    (by omega : u*(v*t)<p*(q*x)+1)
  have hq' := Nat.mul_le_mul_right (a (q*x)) (h.joint_project (by decide) (.inl (by omega)) (by omega))
  rw [quot] at hq'
  rw [Nat.succ_sub_one,←quot p (2*x),Nat.mul_left_comm] at hy
  apply Nat.le_of_mul_le_mul_left _ (q_pos (by omega : 0<p) (by omega : 0<2*x))
  rw [←Nat.mul_assoc (Q ..) (a (q*x))]
  exact Nat.le_trans hy (Nat.mul_le_mul hq' (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Peak.reflect_proper
