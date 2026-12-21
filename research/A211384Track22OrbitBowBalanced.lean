import A211384Track22OrbitBowModulus

/-!
# Both signs of every small multiple of the square scale give a restriction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_plus {X Y K F E T : Nat}
    (hx : X=Y+1) (hy : Y=K*F) (hd : b ∣ E)
    (hb : b ∣ X*T+1) (hm : b ∣ u*T+v) (hf : F < E)
    (hk : 1 < K) (hv : 0 < v) :
    b ∣ v*(K*(E-F)-1)+u ∧ b ≤ v*(K*(E-F)-1)+u := by
  have h₁ := Nat.dvd_mul_left_of_dvd hm X
  have h₂ := Nat.dvd_mul_left_of_dvd hb u
  rw [Nat.mul_add,Nat.mul_left_comm X u] at h₁
  rw [Nat.mul_succ] at h₂
  have h₃ := Nat.dvd_sub (Nat.dvd_add h₂ (Nat.dvd_mul_left_of_dvd hd (v*K))) h₁
  have h₄ := Nat.le_mul_of_pos_right K (Nat.sub_pos_of_lt hf)
  have h₅ := Nat.mul_le_mul_left K (Nat.le_of_lt hf)
  have h₆ := Nat.mul_le_mul_left v (by omega : 1 ≤ K*(E-F))
  rw [Nat.mul_one] at h₆
  have he : v*(K*(E-F)-1)+u=u*(X*T)+u+v*K*E-(u*(X*T)+X*v) := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub K,←Nat.mul_assoc, Nat.mul_sub v,←Nat.mul_assoc,←Nat.mul_assoc]
    rw [hx,hy,Nat.succ_mul (K*F),Nat.mul_comm (K*F) v,←Nat.mul_assoc v K]
    have ht := Nat.mul_le_mul_left v h₅
    rw [←Nat.mul_assoc,←Nat.mul_assoc] at ht
    rw [Nat.mul_sub K,Nat.mul_sub,←Nat.mul_assoc,←Nat.mul_assoc] at h₆
    omega
  have hs := Nat.mul_pos hv (by omega : 0 < K*(E-F)-1)
  have ht : b ∣ v*(K*(E-F)-1)+u := by rw [he];exact h₃
  exact ⟨ht,Nat.le_of_dvd (by omega) ht⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_plus
