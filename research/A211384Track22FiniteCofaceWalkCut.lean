import A211384Track22CofaceWalkLarge
import A211384Track22FiniteCofaceReflectWidth

/-!
# Charging the exceptional factor after removing specified overlaps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem WalkLarge.cut {l : Finset Nat} (h : WalkLarge p q z) (hz : 0<z)
    (hi : IsPrime q) (hr : 1<r) (hd : r∣z)
    (hn : z/r<2^n) (hb : 0<b)
    (hl : ∀ j∈l,0<j ∧ q*Nat.gcd (z/r) j<z)
    (hp : 2*(2+i)≤p) (hq : 4*((2+i)*(2+i))*r≤q)
    (he : 6^(i+1)*(b^n*a (z-1)^l.card)≤a (z-1)^(i+1)) :
    ReflectOutside q z r b l := by
  let f := Nat.gcd (z/r)
  have hm : ∀ j∈l.image f,0<j ∧ q*j<z := by
    intro j hj
    obtain ⟨d,hd',rfl⟩ := Finset.mem_image.mp hj
    exact ⟨Nat.gcd_pos_of_pos_right _ (hl d hd').1,(hl d hd').2⟩
  have ha := Finset.card_image_le (f:=f) (s:=l)
  have hv : 0<a (z-1) := positive (by have := Nat.le_of_dvd hz hd;omega)
  have hu := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt he (h r i hr hd hp hq))
  have hw := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv ha)) hu
  obtain ⟨j,hj,hv,hg,ht⟩ := reflect_cut hi
    (Nat.div_pos (Nat.le_of_dvd hz hd) (by omega)) (Nat.div_dvd_of_dvd hd) hn hb hm hw
  exact ⟨j,hj,hv,fun d hd' hjd=>hg (f d) (Finset.mem_image_of_mem f hd')
    (Nat.dvd_gcd hv hjd),ht⟩

end A211384Rounding
#print axioms A211384Rounding.WalkLarge.cut
