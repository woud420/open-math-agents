import A211384Track22FinitePowerCubeBridge

/-!
# Two exact equations at the third cyclotomic polynomial

For the cofactor b at Φ=p²+p+1, write a(Φ)=XZ+D.
The unit step forces bD+1=Xt, bZ+t=CS.
-/

namespace A211384Rounding.PowerLoss

variable {X C S Z u g D t b p v : ℕ}

theorem cube_balance
    (he : X*(C*S)=b*(X*Z+D)+1) :
    ∃ t, 0 < t ∧ b*D+1 = X*t ∧ b*Z+t = C*S := by
  have h : X*(b*Z)+(b*D+1) = X*(C*S) := by rw [he];ring
  have hl : b*Z < C*S := Nat.lt_of_mul_lt_mul_left
    (show X*(b*Z) < X*(C*S) by omega)
  refine ⟨C*S-b*Z,by omega,?_,Nat.add_sub_of_le hl.le⟩
  rw [Nat.mul_sub];omega

theorem cube_terms (hp : 1 < p) (ha : a (p^3) = a p*(C*S))
    (hu : a (p^3) = a (p^3-1)+1) (hz : a (p*(p+1)) = a p*Z)
    (hd : a (cyclo p) = a (p*(p+1)) + D) :
    ∃ b t, 0 < b ∧ 0 < t ∧ b*D+1 = a p*t ∧ b*Z+t = C*S ∧
      a (p^3-1) = b * a (cyclo p) := by
  obtain ⟨b,hb⟩ := divides (cyclo_div p)
  rw [Nat.mul_comm _ b] at hb
  have hi := positive (Nat.sub_pos_of_lt (one_lt_pow₀ hp (by decide : 3 ≠ 0)))
  have hb₀ := Nat.pos_of_mul_pos_right (hb ▸ hi : 0 < b*a (cyclo p))
  obtain ⟨t,ht,ht₁,ht₂⟩ := cube_balance (C:=C) (S:=S) (b:=b) (Z:=Z) (X:=a p) (D:=D) (by rw [←ha,hu,hb,hd,hz])
  exact ⟨b,t,hb₀,ht,ht₁,ht₂,hb⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_terms
