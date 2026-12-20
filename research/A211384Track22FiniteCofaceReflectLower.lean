import A211384Track22FiniteCofaceReflectCost

/-!
# Common factors from strictly smaller indices on both sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def reflectLower (q x : Nat) := x.properDivisors.lcm (originPiece q (a x))

theorem reflect_lower_pos (hp : 0<p) : 0<reflectLower p x := by
  apply Nat.pos_of_ne_zero
  rw [reflectLower,Finset.lcm_ne_zero_iff]
  exact fun i hi=>(origin_piece_pos hp (Nat.pos_of_mem_properDivisors hi) _).ne'

theorem reflect_pitch (hp : IsPrime p) (hx : 0<x) (hn : x≤2^n) :
    K p x∣reflectLower p x^n := by
  apply Nat.dvd_of_mul_dvd_mul_right (positive hx)
  rw [pitch hp.large hx]
  exact origin_chain_mod hp hx hn (Nat.dvd_refl _) fun i hi hl hd=>
    Finset.dvd_lcm (f:=originPiece p (a x)) ((corner_row_iff hx).mpr ⟨hi,hl,hd⟩)

theorem reflect_lower_div (hp : IsPrime p) (hx : 0<x) : reflectLower p x∣Q p x := by
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨hi,_,hd⟩ := (corner_row_iff hx).mp hi
  apply Nat.dvd_trans (Nat.gcd_dvd_left ..)
  rw [residual_spec (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi)),quot]
  exact divides (Nat.mul_dvd_mul_left _ hd)

end A211384Rounding
#print axioms A211384Rounding.reflect_lower_pos
#print axioms A211384Rounding.reflect_pitch
#print axioms A211384Rounding.reflect_lower_div
