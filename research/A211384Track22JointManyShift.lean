import A211384Track22JointManyClip

/-!
# Transporting charges across an unbroken interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H f g : Nat} {l : List Nat}

theorem ManyCharge.shift (h : ManyCharge A H x y f g) (hy : 0<y)
    (he : x*w=y*z) : ManyCharge A H z w f g := by
  obtain ⟨l,hl,hh,hv⟩ := h
  refine ⟨l,hl,hh,Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n:=manyScale) hy)⟩
  have hh' := Nat.mul_le_mul_right (w^manyScale) hv
  rw [←Nat.mul_pow,he,Nat.mul_comm y,Nat.mul_pow] at hh'
  exact Nat.le_trans hh' (Nat.le_of_eq (by ac_rfl))

theorem ManyGap.clip_eq (ht : ManyGap p l x y) (hs : ManyGap 1 l x y)
    (hx : 0<x) (hy : x≤y) (hp : 0<p) :
    manyClip p l x*a y^(manyCount p l y-manyCount 1 l y)*manyClip 1 l y =
    manyClip 1 l x*a x^(manyCount p l y-manyCount 1 l y)*manyClip p l y := by
  let i := manyCount p l y
  let j := manyCount 1 l y
  have he : i-j+j=i := Nat.sub_add_cancel (many_count_le hp)
  have hv := Nat.mul_pos (Nat.pow_pos (n:=j) (positive (Nat.lt_of_lt_of_le hx hy)))
    (Nat.pow_pos (n:=j) (positive hx))
  apply Nat.eq_of_mul_eq_mul_right hv
  calc
    _ = manyClip p l x*a y^i*(manyClip 1 l y*a x^j) := by
      rw [←he,Nat.pow_add]; ac_rfl
    _ = manyClip p l y*a x^i*(manyClip 1 l x*a y^j) := by
      rw [←ht.ratio hy,hs.ratio hy]
    _ = _ := by
      rw [←he,Nat.pow_add]; ac_rfl

theorem ManyCharge.move (h : ManyCharge A H (manyClip p l x) (manyClip 1 l x) f g)
    (ht : ManyGap p l x y) (hs : ManyGap 1 l x y)
    (hx : 0<x) (hy : x≤y) (hp : 0<p) (hl : ∀ i∈l, 0<i)
    (hc : ManyCharge A H (a y^(manyCount p l y-manyCount 1 l y))
      (a x^(manyCount p l y-manyCount 1 l y)) i j) :
    ManyCharge A H (manyClip p l y) (manyClip 1 l y) (f+i) (g+j) :=
  (h.combine hc).shift (Nat.mul_pos (many_clip_pos hx Nat.zero_lt_one hl)
    (Nat.pow_pos (positive hx))) (ht.clip_eq hs hx hy hp)

end A211384Rounding
#print axioms A211384Rounding.ManyCharge.shift
#print axioms A211384Rounding.ManyGap.clip_eq
#print axioms A211384Rounding.ManyCharge.move
