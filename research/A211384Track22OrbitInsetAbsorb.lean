import A211384Track22OrbitInsetForce

/-!
# A finite cap on a small prefix suffices to control the square ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_inset_absorb (h : Prior n) (hk : 2 ≤ k)
    (hx : orbitInsetCap k < x) (hn : x*(x-1) < n)
    (hu : ∀ v, x = 2*v → orbitInsetCap k < Q 2 v)
    (hb : ∀ v, k ≤ v → 2*v < n → 6*b < Q 2 v) :
    b*(a x*a x) < a (x*(x-1)) := by
  obtain ⟨i,w,hl,hw,ho,he,_,hr⟩ := orbit_inset_trigger hk hx hu
  subst x
  have hv := Nat.le_mul_of_pos_left i hw
  have ht := Nat.mul_le_mul hv (Nat.sub_le_sub_right hv 1)
  have hh := Nat.mul_le_mul_left i (show 2 ≤ i-1 by omega)
  rw [Nat.mul_comm i 2] at hh
  have hg := h.orbit_inset_raise (by omega : 3 ≤ i) (by omega) hr
    (b:=b) (fun v hi hx _ => hb v (by omega) (by omega))
  have hp := h.orbit_inset_extend (by omega : 1 < i) hw ho hn
    (b:=b) (c:=1) (by rw [Nat.one_mul];exact hg)
  rwa [Nat.one_mul] at hp

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_inset_absorb
