import A211384Track22FourOddCost

/-!
# Placing three endpoint quotients and a power of the doubling maximum
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

set_option exponentiation.threshold 2048

theorem fo_room (hy : 2^(m+1004)≤p) : 2^m*(4*(2*foWidth*(2*foWidth*(2*foWidth*t))))≤p*t := by
  rw [←Nat.mul_assoc (2*foWidth) (2*foWidth) t,←Nat.mul_assoc (2*foWidth) _ t,←Nat.mul_assoc 4,←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.le_trans _ hy
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_left _ (by decide)

theorem Prior.fo_endpoint_move (h : Prior n) (hx : 1<x) (hy : x≤y)
    (hn : 2*foWidth*y<n) :
    Q foWidth x*a y≤a (2*foWidth*y) := by
  apply h.tri_move (by decide) (by decide) hx (by omega) _ hn
  rw [Nat.mul_comm 2,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem Prior.fo_insert (h : Prior n) (hx : 1<x) (hx' : x≤t) (hy : 1<y)
    (hy' : y≤t) (hz : 1<z) (hz' : z≤t) (hd : HighAt t d)
    (hp : 2^(m+1004)≤p) (hn : 2*(p*t)<n) :
    Q 2 d^m*(Q foWidth x*(Q foWidth y*Q foWidth z))≤Q p t := by
  have hh := fo_room (t:=t) hp
  have hl := Nat.le_mul_of_pos_left (4*(2*foWidth*(2*foWidth*(2*foWidth*t))))
    (Nat.pow_pos (by decide : 0<2) (n:=m))
  have h₁ := Nat.le_mul_of_pos_left t (by decide : 0<2*foWidth)
  have h₂ := Nat.le_mul_of_pos_left (2*foWidth*t) (by decide : 0<2*foWidth)
  have h₃ := Nat.le_mul_of_pos_left (2*foWidth*(2*foWidth*t)) (by decide : 0<2*foWidth)
  have h₄ := hd.bound
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  rw [Nat.mul_assoc,Nat.mul_assoc (Q foWidth x),Nat.mul_assoc (Q foWidth y),quot p t]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (h.fo_endpoint_move hz hz' (by omega)))))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (h.fo_endpoint_move hy (by omega) (by omega))))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (h.fo_endpoint_move hx (by omega) (by omega)))
  exact h.fo_pack hd.large (by omega) (by omega) hh (by omega)

end A211384Rounding
#print axioms A211384Rounding.fo_room
#print axioms A211384Rounding.Prior.fo_endpoint_move
#print axioms A211384Rounding.Prior.fo_insert
