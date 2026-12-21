import A211384Track22FiniteGreedyOriginWideBundlePrime

/-!
# An odd cubic scale covering every grouped intersection
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_bundle_scale (hp : 3375≤p) :
    ∃ u,15≤u ∧ ¬2∣u ∧ u^3≤p ∧ 3*p<u^4 := by
  let P := fun j : Nat=>¬2∣j ∧ j^3≤p
  let u := Nat.findGreatest P p
  have h₁ : P 15 := ⟨by decide,hp⟩
  have hu : P u := Nat.findGreatest_spec (by omega : 15≤p) h₁
  have h₂ : 15≤u := Nat.le_of_not_lt
    (fun h=>Nat.findGreatest_is_greatest h (by omega : 15≤p) h₁)
  refine ⟨u,h₂,hu.1,hu.2,?_⟩
  have h₃ : p<(u+2)^3 := by
    by_contra! h
    have h₄ := Nat.pow_le_pow_right (show 0<u+2 by omega) (show 1≤3 by omega)
    rw [Nat.pow_one] at h₄
    exact Nat.findGreatest_is_greatest (show u<u+2 by omega) (le_trans h₄ h)
      ⟨fun he=>hu.1 ((Nat.dvd_add_iff_left (Nat.dvd_refl 2)).mpr he),h⟩
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₃ (by decide : 0<3))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<8)
  have h₅ := Nat.pow_le_pow_left (show 2*(u+2)≤3*u by omega) 3
  rw [Nat.mul_pow,Nat.mul_pow] at h₅
  have h₆ := Nat.mul_le_mul_right (u^3) (show 81≤8*u by omega)
  rw [show 8*u^4=8*u*u^3 by ring]
  apply le_trans _ h₆
  exact le_trans (le_of_eq (by ring)) (le_trans (Nat.mul_le_mul_left 3 h₅) (le_of_eq (by ring)))

theorem origin_bundle_scaled (hr : p/3<r^2) (hu : 3*p<u^4) :
    p<u^2*r := by
  have h₁ : p<3*r^2 := by omega
  apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
  apply Nat.lt_of_mul_lt_mul_left (a:=3)
  rw [show 3*p^2=3*p*p by ring,Nat.mul_pow,
    show 3*((u^2)^2*r^2)=u^4*(3*r^2) by ring]
  exact Nat.mul_lt_mul_of_lt_of_lt hu h₁

end A211384Rounding
#print axioms A211384Rounding.origin_bundle_scale
#print axioms A211384Rounding.origin_bundle_scaled
