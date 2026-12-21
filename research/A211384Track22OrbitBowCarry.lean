import A211384Track22OrbitBowCofactor

/-!
# Removing a whole number of neighboring products commutes with reduction at the half-index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_carry {X P L U H T K E F g : Nat}
    (ht₀ : 0 < T) (hk : 0 < K) (hf : F < E) (hg : E=F+g)
    (hx : X=K*F+1) (hp : P=K*E)
    (hl : L=K*F*T+1) (hm : U=U/X*X+m)
    (hu : L-U=U/X*(P-X)+H) (hh : 0 < H) (hr : m+H=r*K+1)
    (hs : m < X) (hv : H ≤ P-X) :
    F*T=U/X*E+r ∧ r<E ∧ (T-U/X)*E=g*T+r ∧ U/X<T := by
  let k := U/X
  have hP : X < P := by omega
  have h₀ := Nat.mul_le_mul_left k (Nat.le_of_lt hP)
  change L-U=k*(P-X)+H at hu
  change U=k*X+m at hm
  rw [Nat.mul_sub] at hu
  have h₁ : F*T=k*E+r := by
    apply Nat.eq_of_mul_eq_mul_left hk
    rw [Nat.mul_add,Nat.mul_left_comm K k,←Nat.mul_assoc K F,Nat.mul_comm K r,←hp]
    omega
  have h₂ : r < E := Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_comm E];omega : r*K < E*K)
  have h₃ : k ≤ T := by
    have ht := Nat.mul_le_mul_right T (Nat.le_of_lt hf)
    rw [Nat.mul_comm E T] at ht
    exact Nat.le_of_mul_le_mul_right (by omega : k*E ≤ T*E) (by omega)
  have h₄ : (T-k)*E=g*T+r := by
    have ht := Nat.mul_le_mul_right E h₃
    have hd : T*E=F*T+g*T := by rw [hg,Nat.mul_comm,Nat.add_mul]
    rw [Nat.sub_mul];omega
  refine ⟨h₁,h₂,h₄,?_⟩
  change k < T
  apply Nat.lt_of_not_ge
  intro h₅
  rw [show T-k=0 by omega,Nat.zero_mul] at h₄
  have := Nat.le_mul_of_pos_left T (by omega : 0 < g)
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_carry
