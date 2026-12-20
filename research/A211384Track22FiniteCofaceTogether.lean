import A211384Track22FiniteCofaceRecover

/-!
# All pairs below a common multiple must share its denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_rectangle_raw (hp : 1<p) (hq : 1<q) (hz : 0<z) (hb : 0<b)
    (hx : x∣z) (hy : y∣z) (s t : Finset Nat)
    (hs : ∀ i∈s, i∣x) (ht : ∀ j∈t, j∣y) :
    faceRectangle p q z b s t ∣ residual (cornerRaw p q z x y) b := by
  have hp' := Nat.zero_lt_of_lt hp
  have hq' := Nat.zero_lt_of_lt hq
  have hu := Nat.pos_of_dvd_of_pos hx hz
  have hv := Nat.pos_of_dvd_of_pos hy hz
  apply Nat.dvd_trans _ (face_limit_raw hp hq hz hb hx hy)
  exact face_rectangle_bound hp hq hz hb
    (coface_free_pos (z:=z) hp' hu) (coface_free_pos (z:=z) hq' hv) s t
    (fun i hi hi' => corner_restrict (positive (Nat.mul_pos hp' hi'.1))
      (positive (Nat.mul_pos hp' hu)) (divides (Nat.mul_dvd_mul_left p (hs i hi))) (Nat.dvd_refl _))
    (fun j hj hj' => corner_restrict (positive (Nat.mul_pos hq' hj'.1))
      (positive (Nat.mul_pos hq' hv)) (divides (Nat.mul_dvd_mul_left q (ht j hj))) (Nat.dvd_refl _))

theorem face_together (hp : 1<p) (hq : 1<q) (hz : 0<z) (hb : 0<b)
    (hx : x∣z) (hl : x<z) (s t : Finset Nat)
    (hs : ∀ i∈s, i∣x) (ht : ∀ j∈t, j∣x) :
    faceRectangle p q z b s t ∣ residual (lossDiv p q x) b := by
  have hp' := Nat.zero_lt_of_lt hp
  have hq' := Nat.zero_lt_of_lt hq
  have hu := Nat.pos_of_dvd_of_pos hx hz
  apply Nat.dvd_trans (face_rectangle_raw hp hq hz hb hx hx s t hs ht)
  have hv := Nat.mul_pos (positive (Nat.mul_pos hp' hu)) (positive (Nat.mul_pos hq' hu))
  rw [loss_terms hp' hq' hu]
  apply share_cancel hv hv
  rw [←loss_terms hp' hq' hu]
  exact corner_earlier hp' hq' hu hu hu hl hx (Nat.dvd_refl _) (Nat.dvd_refl _)

end A211384Rounding
#print axioms A211384Rounding.face_rectangle_raw
#print axioms A211384Rounding.face_together
