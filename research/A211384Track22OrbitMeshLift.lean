import A211384Track22OrbitMeshNeighbor

/-!
# Square ratios increase on multiplication by an odd integer
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_mesh_lift (h : Prior n) (hx : 1 < x) (hw : 0 < w)
    (ho : ¬2 ∣ w) (hn : (w*x)*(w*x) < n) :
    a (x*x)*(a (w*x)*a (w*x)) ≤ a ((w*x)*(w*x))*(a x*a x) := by
  have hh : ¬2 ∣ w*w := by
    have ha : w % 2 = 1 := by omega
    intro hd
    have ht := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.mul_mod,ha] at ht
    contradiction
  have he : x*(w*(w*x)) = (w*x)*(w*x) := by rw [Nat.mul_left_comm,← Nat.mul_assoc]
  have hv := Nat.le_mul_of_pos_left (w*(w*x)) (by omega : 0 < x)
  have ht := h.product hw hw hx (.inl ho) (by omega)
  have hs := h.product (by omega : 0 < x) (Nat.mul_pos hw hw) hx (.inr hh)
    (by rw [Nat.mul_assoc w,he];exact hn)
  rw [Nat.mul_assoc w, he] at hs
  apply Nat.le_trans (Nat.mul_le_mul_left _ ht)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc (a ((w*x)*(w*x)))]
  exact Nat.mul_le_mul_right _ hs

theorem Prior.orbit_mesh_twice (h : Prior n) (hw : 1 < w) (ho : ¬2 ∣ w)
    (hn : (2*w)*(2*w) < n) (hb : b ≤ Q 2 (2*w)) :
    b*(a (2*w)*a (2*w)) ≤ 3*a ((2*w)*(2*w)) := by
  have ht := h.product (by omega : 0 < 2*w) (by omega : 0 < w) (by decide : 1 < 2)
    (.inr ho) (by rw [Nat.mul_comm w];exact hn)
  rw [Nat.mul_comm w, Nat.mul_comm (2*w) 2, show a 2 = 3 by decide,Nat.mul_comm _ 3] at ht
  have hg := Nat.mul_le_mul_right (a (2*w)) hb
  rw [quot] at hg
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hg) ht

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_mesh_lift
#print axioms A211384Rounding.Prior.orbit_mesh_twice
