import A211384Track22OrbitBowDivisor

/-!
# A quotient difference of least residue one forces a growing complementary multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_cofactor {X P L U : Nat} (hx : 1 < X) (hy : X < P)
    (hs : L*X=U*P+1) (hv : X-1 ∣ U*P)
    (hh : L-U ≤ U/X*(P-X)+1) :
    ∃ m t, 0 < m ∧ 0 < t ∧ X-1=m*(P-X) ∧
      U/X*(P-X+1)+m=t*(X-1) ∧ m*(P-X-1) ≤ U/X*(P-X+1) := by
  obtain ⟨_,_,he,hf⟩ := orbit_bow_skip hx hy hs hh
  let m := U%X
  let k := U/X
  have h₀ : U=k*X+m := by
    unfold m k
    rw [Nat.add_comm,Nat.mul_comm,Nat.mod_add_div]
  change m*(P-X)=X-1 at hf
  have h₁ := Nat.pos_of_mul_pos_right (by omega : 0 < m*(P-X))
  have h₂ := Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left U (Nat.le_of_lt hy)) (by omega : U*P < L*X))
  have h₃ : X-1 ∣ L-1 := by
    have ht := Nat.dvd_sub hv (Nat.dvd_mul_left (X-1) L)
    rw [Nat.mul_sub,Nat.mul_one] at ht
    have := Nat.le_mul_of_pos_right L (by omega : 0 < X)
    rwa [show U*P-(L*X-L)=L-1 by omega] at ht
  have h₄ := Nat.dvd_sub h₃ (Nat.dvd_mul_left (X-1) k)
  rw [Nat.mul_sub,Nat.mul_one] at h₄
  change L-U=k*(P-X)+1 at he
  have h₅ : L-1-(k*X-k)=k*(P-X+1)+m := by
    have := Nat.le_mul_of_pos_right k (by omega : 0 < X)
    rw [Nat.mul_succ]
    have hl : L=k*X+m+(k*(P-X)+1) := by rw [←h₀,←he,Nat.add_sub_of_le (Nat.le_of_lt h₂)]
    rw [hl]
    exact (show ∀ u v w z : Nat, u ≤ v → v+w+(z+1)-1-(v-u)=z+u+w by
      intro u v w z hv'
      omega) k (k*X) m (k*(P-X)) this
  rw [h₅] at h₄
  obtain ⟨t,ht⟩ := h₄
  rw [Nat.mul_comm (X-1)] at ht
  have h₆ := Nat.pos_of_mul_pos_right (by omega : 0 < t*(X-1))
  have h₇ := Nat.le_mul_of_pos_left (X-1) h₆
  refine ⟨m,t,h₁,h₆,hf.symm,ht,?_⟩
  change m*(P-X-1) ≤ k*(P-X+1)
  rw [Nat.mul_sub m (P-X),Nat.mul_one]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_cofactor
