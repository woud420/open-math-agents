import A211384Track22FiniteGreedyOriginSeptChain

/-!
# An exceptional deletion can use a full interval of length twice the previous index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_sept_merge {Y X U P N V T : Nat}
    (hy : 0<Y) (hu : X≤U)
    (hn : N*X<P^2) (hh : P^2≤V*T) (hb : T^4*V≤N^2*Y^3)
    (hv : U*V≤N*Y) (hx : Y^3<36*X) :
    U*Y^6<36^3*P := by
  have hc : P^8*U^3≤N^5*Y^6 := by
    calc
      P^8*U^3 = (P^2)^4*U^3 := by ring
      _ ≤ (V*T)^4*U^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)
      _ = (T^4*V)*(U*V)^3 := by ring
      _ ≤ N^2*Y^3*(N*Y)^3 := Nat.mul_le_mul hb (Nat.pow_le_pow_left hv _)
      _ = N^5*Y^6 := by ring
  have hd : U^3*X^5<P^2*Y^6 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=P^8)
    calc
      P^8*(U^3*X^5) = P^8*U^3*X^5 := by ac_rfl
      _ ≤ N^5*Y^6*X^5 := Nat.mul_le_mul_right _ hc
      _ = (N*X)^5*Y^6 := by ring
      _ < (P^2)^5*Y^6 := Nat.mul_lt_mul_of_pos_right
        (Nat.pow_lt_pow_left hn (by decide)) (Nat.pow_pos hy)
      _ = P^8*(P^2*Y^6) := by ring
  have he : U^2*Y^18<36^6*(P^2*Y^6) := by
    calc
      U^2*Y^18 = U^2*(Y^3)^6 := by ring
      _ ≤ U^2*(36*X)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx.le _)
      _ = 36^6*(U^2*X*X^5) := by ring
      _ ≤ 36^6*(U^3*X^5) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (by rw [Nat.pow_succ U 2];exact Nat.mul_le_mul_left _ hu))
      _ < 36^6*(P^2*Y^6) := Nat.mul_lt_mul_of_pos_left hd (by decide)
  apply (Nat.pow_lt_pow_iff_left (by decide : (2:Nat)≠0)).mp
  apply Nat.lt_of_mul_lt_mul_right (a:=Y^6)
  exact lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq he (by ring))

end A211384Rounding
#print axioms A211384Rounding.origin_sept_merge
