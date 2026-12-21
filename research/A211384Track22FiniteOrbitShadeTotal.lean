import A211384Track22FiniteOrbitShadeSplit

/-!
# A weighted bound using every repetition that fits below the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_shade_total (h : Peak p q z)
    (he : z=d*y) (hy : 1<y) (hc : ¬Nat.Prime y)
    (ho : ¬2∣q) (hk : 0<k)
    (hv : ScaleWidth (q^k) (orbitShadeBase y (orbitShadeFar q z y k)) (j+1)) :
    orbitPrivateRest q z y^k*a (Nat.sqrt y)^j≤
      a (z-1)^((orbitShadeNear q z y k).card*k+(j+1)) := by
  have hz := h.base
  have hz' := Nat.zero_lt_of_lt hz
  have hq := h.pair.right.large
  have hp := h.pair.left.large
  have hq' := Nat.zero_lt_of_lt hq
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt hp) hq')
  have hd : y∣z := ⟨d,he.trans (Nat.mul_comm ..)⟩
  have hs : orbitShadeFar q z y k⊆y.primeFactors := by
    intro r hr
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  have h₀ := h.before.orbit_shade_pack hq ho hz hn hd hy hc hs hk
    (fun _ hr=>(Finset.mem_filter.mp hr).2) hv
  rw [orbit_shade_split hq' hz' y k,Nat.mul_pow,Nat.mul_assoc,Nat.pow_add,Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (orbit_shade_near hq' y k) _) h₀

theorem orbit_shade_pay {M B A Y : Nat} (hy : 1<Y) (_hk : 0<k)
    (hm : M^k≤A) (hb : B^k*A≤Y^j) (hl : j+k<(i-2)*k) :
    M*B*Y<Y^(i-2) := by
  by_contra! hn
  apply Nat.not_lt_of_ge (Nat.pow_le_pow_left hn k)
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul]
  have ht := le_trans (Nat.mul_le_mul_left (B^k) hm) hb
  rw [Nat.mul_comm (B^k)] at ht
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ ht)
    (by rw [←Nat.pow_add];exact Nat.pow_lt_pow_right hy hl)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_shade_total
#print axioms A211384Rounding.orbit_shade_pay
