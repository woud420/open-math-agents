import A211384Track22FiniteCofaceSubprod

/-!
# A single divisibility test for any rectangle of greedy origins
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def faceRectangle (p q z b : Nat) (s t : Finset Nat) :=
  ∏ i∈faceSelected z z s, ∏ j∈faceSelected z z t, faceCell p q z (faceLimit p q z b) i j

theorem face_rectangle_bound (hp : 1<p) (hq : 1<q) (hz : 0<z) (hb : 0<b)
    (hu : 0<u) (hv : 0<v) (s t : Finset Nat)
    (hs : ∀ i∈s, CornerIndex z i → cofaceFree p z i∣u)
    (ht : ∀ j∈t, CornerIndex z j → cofaceFree q z j∣v) :
    faceRectangle p q z b s t ∣ residual (u*v) (faceLimit p q z b) := by
  have hp' := Nat.zero_lt_of_lt hp
  have hq' := Nat.zero_lt_of_lt hq
  have hc := face_limit_pos hp hq' hz hb
  have hd : Q p z∣faceLimit p q z b := by
    rw [face_limit_symm hp hq hz,faceLimit]
    exact Nat.dvd_mul_left ..
  rw [coface_factor hv hu]
  apply Nat.dvd_trans _ (Nat.dvd_mul_left ..)
  apply Nat.dvd_trans _ (face_piece_restrict hp' hz
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hc) hu s hs z)
  unfold faceRectangle
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  have hx := ((face_mem hz).mp (Finset.mem_inter.mp hi).1).1
  rw [←face_use_piece hp' hz hc hx.1]
  exact face_cell_restrict hp' hq' hz hc hx hd t ht z

end A211384Rounding
#print axioms A211384Rounding.face_rectangle_bound
