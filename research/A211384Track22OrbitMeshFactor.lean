import A211384Track22OrbitMeshGreedy

/-!
# An odd multiplier with a prime or a power of two left over
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_mesh_strip (hx : 0 < x) :
    ∃ k w : Nat, 0 < w ∧ ¬2 ∣ w ∧ x = w*2^k := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases he : 2 ∣ x
    · obtain ⟨v,hv⟩ := he
      obtain ⟨k,w,hw,ho,ht⟩ := ih v (by omega) (by omega)
      refine ⟨k+1,w,hw,ho,?_⟩
      rw [hv,ht,Nat.pow_succ,← Nat.mul_assoc w, Nat.mul_comm 2]
    exact ⟨0,x,hx,he,by rw [Nat.pow_zero, Nat.mul_one]⟩

theorem orbit_mesh_factor (hx : 3 ≤ x) :
    ∃ p k w, IsPrime p ∧ 0 < w ∧ ¬2 ∣ w ∧ x = w*(p*p^k) := by
  obtain ⟨k,w,hw,ho,ht⟩ := orbit_mesh_strip (by omega : 0 < x)
  cases k with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at ht
    subst w
    obtain ⟨p,hp,v,hv⟩ := prime_factor (by omega : 1 < x)
    have hn := Nat.pos_of_mul_pos_left (by omega : 0 < p*v)
    have hl : ¬2 ∣ v := fun h => ho (Nat.dvd_trans h (by rw [hv];exact Nat.dvd_mul_left ..))
    exact ⟨p,0,v,hp,hn,hl,by rw [Nat.pow_zero,Nat.mul_one,Nat.mul_comm,hv]⟩
  | succ k =>
    exact ⟨2,k,w,twoPrime,hw,ho,by rw [ht,Nat.pow_succ,Nat.mul_comm (2^k)]⟩

theorem Prior.orbit_mesh_inherit (h : Prior n) (hx : 1 < x) (hw : 0 < w)
    (ho : ¬2 ∣ w) (hn : (w*x)*(w*x) < n) (hb : b*(a x*a x) < c*a (x*x)) :
    b*(a (w*x)*a (w*x)) < c*a ((w*x)*(w*x)) := by
  have ht := h.orbit_mesh_lift hx hw ho hn
  have hp := positive (Nat.mul_pos hw (by omega : 0 < x))
  have hs := Nat.mul_lt_mul_of_pos_right hb (Nat.mul_pos hp hp)
  rw [Nat.mul_assoc c] at hs
  have hh := Nat.lt_of_lt_of_le hs (Nat.mul_le_mul_left c ht)
  rw [Nat.mul_right_comm b,← Nat.mul_assoc c] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

end A211384Rounding
#print axioms A211384Rounding.orbit_mesh_factor
#print axioms A211384Rounding.Prior.orbit_mesh_inherit
