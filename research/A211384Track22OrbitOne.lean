import A211384Track22OrbitSpanPair

/-!
# Paying for one rounded side when the other side is fixed
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_one (h : Peak p q z) (ht : 1<t) (hu : 0<u)
    (ha : p*z≤u*t) (hc : 0<c) (hd : 1<d) (hp : c*u<p)
    (hq : 2*c*(u*t+d)≤(p-c*u)*(q*z)) :
    Q c d*a z<a t := by
  have hz := h.base
  have he := h.pair.right.large
  obtain ⟨v,hv,ho,h₁,h₂⟩ := odd_above (by omega : 0<t)
    (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  refine h.orbit_step ht hu hv (.inr ho) ha h₁ hc hd ?_
  have h₃ := Nat.mul_le_mul_left (c*u) (Nat.le_of_lt h₂)
  have h₄ := Nat.add_le_add h₃ (Nat.le_refl (c*(2*d)))
  rw [Nat.mul_add (c*u),Nat.add_assoc, Nat.mul_left_comm (c*u) 2 t,
    Nat.mul_left_comm c 2 d,Nat.mul_assoc c u t,←Nat.mul_add 2,←Nat.mul_add c,←Nat.mul_assoc 2 c (u*t+d)] at h₄
  have h₅ := Nat.le_trans h₄ (Nat.add_le_add_left hq (c*u*(q*z)))
  rw [←Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt hp)] at h₅
  rw [Nat.mul_add,←Nat.mul_assoc c u,Nat.mul_assoc p,Nat.mul_left_comm c 2 d]
  exact h₅

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_one
