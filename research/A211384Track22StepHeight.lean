import A211384Track22StepFirst

/-!
# Keeping the contribution of the other side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem step_side_above {g : Nat} (hk : 0<k) (hb : 0<b) (hg : g∣k) :
    x<side x k g b*b := by
  let u := side x k g b
  have he : k∣u := Nat.dvd_trans (Nat.dvd_lcm_right ..) (Nat.dvd_mul_left ..)
  have hd := Nat.dvd_add he (Nat.dvd_refl k)
  apply Nat.lt_of_not_ge
  intro hl
  have ha := (side_keeps hb hk hd (Nat.dvd_trans hg hd)).mpr (by rwa [Nat.add_sub_cancel])
  unfold u at *
  omega

theorem ridgeBound.height {g T L : Nat} (h : ridgeBound x y k d (side x k g b) T L)
    (hu : 2*k≤side x k g b) :
    T*(side x k g b*(y+d*b))<L := by
  have ha := scaled_upper b x k g
  have hh := Nat.mul_le_mul_right d (show (side x k g b-k)*b≤x by rw [Nat.sub_mul];omega)
  rw [Nat.mul_right_comm,Nat.mul_assoc] at hh
  apply Nat.lt_of_mul_lt_mul_right (a:=side x k g b-k)
  rw [Nat.mul_assoc T,Nat.mul_assoc (side ..),Nat.mul_comm _ (side x k g b-k),Nat.mul_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.add_le_add_left hh _))) (h.2.1 hu)

theorem step_height_cost {T G U V : Nat} (hv : y<d*v*b) (hk : k≤u)
    (hw : 2*m≤w) (hw₀ : 0<w) (hu : U*w≤u*(w+2))
    (hy : V*w≤y) (hx : x*m≤k*y) (hm : 0<m) (hvp : 0<v)
    (ht : T*(u*(y+d*b))<G*(U*V*w+x)) :
    T*(v+1)*m<G*(m+2)*v := by
  have he := step_upper hw hw₀ hu hy (Nat.le_trans hx (Nat.mul_le_mul_right _ hk))
  have hh := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ht hm)
    (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ he)
  have hi : (v+1)*y≤v*(y+d*b) := by
    rw [Nat.succ_mul,Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm v d]
    exact Nat.add_le_add_left (Nat.le_of_lt hv) _
  apply Nat.lt_of_mul_lt_mul_right (a:=u*y)
  refine Nat.lt_of_le_of_lt ?_ (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hh hvp)
    (Nat.le_of_eq (by ac_rfl)))
  rw [show T*(v+1)*m*(u*y)=m*(T*(u*((v+1)*y))) by ac_rfl]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi)))
    (Nat.le_of_eq (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.step_side_above
#print axioms A211384Rounding.ridgeBound.height
#print axioms A211384Rounding.step_height_cost
