import A211384Track22FiniteCofaceReflectValue
import A211384Track22FiniteCornerRiseRetain

/-!
# Locating a full prime power in a single multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem reflect_pool_extract (hp : 0<p) (ht : IsPrime t) (hk : 0<k)
    (hd : t^k∣reflectPool p x) :
    ∃ i, 0< i ∧ i∣x ∧ t^k∣originPiece p (a x) i := by
  obtain ⟨i,hi,hv⟩ := rise_attain_power (l:=x.divisors) (originPiece p (a x))
    (fun _ hi=>origin_piece_pos hp (Nat.pos_of_mem_divisors hi) _) ht hk hd
  exact ⟨i,Nat.pos_of_mem_divisors hi,(Nat.mem_divisors.mp hi).1,hv⟩

end A211384Rounding
#print axioms A211384Rounding.reflect_pool_extract
