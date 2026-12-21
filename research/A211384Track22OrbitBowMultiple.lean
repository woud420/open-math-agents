import A211384Track22OrbitBowBalanced

/-!
# A small positive residue gives a smaller counterexample or the exact earlier increment
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_multiple {X Y K F E T : Nat}
    (hx : X=Y+1) (hy : Y=K*F) (hd : b ∣ E)
    (hb : b ∣ X*T+1) (hm : u*T%b=v) (hf : F < E)
    (hk : 1 < K) :
    b ∣ v*(K*(E-F)-1)-u ∧ b ∣ u-v*(K*(E-F)-1) := by
  have h₁ := Nat.dvd_mul_left_of_dvd hb u
  have h₂ := Nat.mod_add_div (u*T) b
  rw [hm] at h₂
  rw [Nat.mul_succ,Nat.mul_left_comm u X,←h₂,Nat.mul_add] at h₁
  have h₃ := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right b (u*T/b)) X
  rw [Nat.add_right_comm] at h₁
  have h₄ := (Nat.dvd_add_iff_left h₃).mpr h₁
  have h₅ := Nat.dvd_mul_left_of_dvd hd (v*K)
  have h₆ := Nat.dvd_sub h₅ h₄
  have h₇ := Nat.dvd_sub h₄ h₅
  have h₈ := Nat.le_mul_of_pos_right K (Nat.sub_pos_of_lt hf)
  have h₉ := Nat.mul_le_mul_left v (by omega : 1 ≤ K*(E-F))
  have hh : v*K*E=X*v+v*(K*(E-F)-1) := by
    rw [hx,hy,Nat.succ_mul,Nat.mul_comm (K*F) v,←Nat.mul_assoc v K]
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_sub,←Nat.mul_assoc,←Nat.mul_assoc]
    rw [Nat.mul_one,Nat.mul_sub K,Nat.mul_sub,←Nat.mul_assoc,←Nat.mul_assoc] at h₉
    have := Nat.mul_le_mul_left (v*K) (Nat.le_of_lt hf)
    omega
  rw [hh,Nat.add_sub_add_left] at h₆ h₇
  exact ⟨h₆,h₇⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_multiple
