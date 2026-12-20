import A211384Track22FiniteSquareChargeDrop

/-!
# Distinct drops use distinct subdivisions of the quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def meshTag (z d k i p : Nat) :=
  stationaryBits (meshCharge z d) (Q (k/i) (i*(p-1)))

theorem Peak.mesh_unique (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q)
    (ht : StationaryFail q z k i p) (hu : StationaryFail q z k i r) (hp : p<r)
    (hi : i≤d) : meshTag z d k i p≠meshTag z d k i r := by
  have hd := h.mesh_cost hz hb hs hf hq ht hi
  have hh := (h.pack_stationary_drop hz hb hs hf hq hu).1
  obtain ⟨_,hl,hx,_,_,hd',_⟩ := ht
  obtain ⟨_,_,_,hy,_⟩ := hu
  have hm := h.pair.right.large
  have hk : 0<k := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos
    (by omega : 0<q) (by omega)) hx)
  have hi' := Nat.pos_of_dvd_of_pos hd' hk
  have hv : Q (k/i) (i*(r-1))≤Q (k/i) (i*p) := by
    apply h.pack_reverse hz hb hs hf he
    · rw [←Nat.mul_assoc,Nat.div_mul_cancel hd']
      exact Nat.le_trans hx (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    · rw [←Nat.mul_assoc,Nat.div_mul_cancel hd']
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le ..)) hy
    · exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_trans (by omega : 2*q≤r-1) (Nat.le_mul_of_pos_left _ hi')
  exact stationary_bits_ne (by omega : 0<Q (k/i) (i*(r-1)))
    (Nat.le_trans hv (Nat.le_trans hd (Nat.mul_le_mul_left _
      (Nat.sub_le_sub_left hv _))))

theorem Peak.mesh_bound (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^7≤q) (ht : StationaryFail q z k i p) :
    meshTag z d k i p∈Finset.range (Nat.log 2 (Q z q)+1) ×ˢ Finset.range (2*meshCharge z d) := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa only [Nat.pow_one] using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  have hp : 0<packCeiling z := Nat.lt_of_lt_of_le (q_pos (by decide) (by decide))
    (h.pack_ceiling hz hb hs hf (by decide : 1<2) (by omega))
  exact stationary_bits_lt (Nat.pow_pos hp)
    (Nat.le_of_lt (h.pack_stationary_drop hz hb hs hf hq ht).2)

end A211384Rounding
#print axioms A211384Rounding.Peak.mesh_unique
#print axioms A211384Rounding.Peak.mesh_bound
