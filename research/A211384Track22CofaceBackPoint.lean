import A211384Track22CofaceOffset

/-!
# Reaching the last p minus two places at a deletion by two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def backBase (p x : Nat) := (p*x-1)/(p-2)
def backPoint (p x : Nat) := (p-2)*backBase p x

theorem back_room (hp : 5≤p) (hx : 1<x) :
    x≤backBase p x ∧ backBase p x<2*x ∧
    backPoint p x<p*x ∧ p*x≤backPoint p x+(p-2) := by
  have hs : 0<p-2 := by omega
  have h₁ := Nat.mul_le_mul_right x (show 5≤p by omega)
  have h₂ := Nat.mul_div_le (p*x-1) (p-2)
  have h₃ := Nat.lt_mul_div_succ (p*x-1) hs
  rw [Nat.mul_succ] at h₃
  unfold backPoint backBase
  refine ⟨?_,?_,by omega,by omega⟩
  · apply (Nat.le_div_iff_mul_le hs).mpr
    rw [Nat.mul_comm,Nat.sub_mul]
    omega
  apply (Nat.div_lt_iff_lt_mul hs).mpr
  rw [Nat.mul_comm (2*x),Nat.mul_left_comm,Nat.sub_mul]
  omega

theorem Prior.tall_back (h : Prior n) (hp : IsPrime p) (hl : 5≤p) (hx : 1<x)
    (hn : p*(2*x)≤n) (ha : TallJump p (2*x)) :
    a (2*x-1)*a (backPoint p x)<7*K p (2*x)*a (backBase p x) ∧
    a (backPoint p x)<7*K p (2*x) := by
  have ho := odd_prime_not_even hp (by omega)
  obtain ⟨hd,hd',hu,_⟩ := back_room hl hx
  have hv : (p-2)*(2*backBase p x)<p*(2*x) := by
    rw [Nat.mul_left_comm,Nat.mul_left_comm p]
    exact Nat.mul_lt_mul_of_pos_left hu (by decide)
  have hh : ¬2∣p-2 ∨ ¬2∣2 := .inl (by omega)
  exact ⟨h.tall_offset hp (by omega) hn ha (by omega) (by omega) (by decide) hh (by omega) hv,
    h.tall_offset_small hp (by omega) hn ha (by omega) hd' (by omega) (by decide) hh (by omega) hv⟩

end A211384Rounding
#print axioms A211384Rounding.back_room
#print axioms A211384Rounding.Prior.tall_back
