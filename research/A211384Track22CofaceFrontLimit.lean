import A211384Track22CofaceFront

/-!
# The spike must occur among at most p minus three earlier steps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tall_inner (h : Prior n) (hp : IsPrime p) (hl : 5≤p) (hx : 1<x)
    (hn : p*(2*x)≤n) (ha : TallJump p (2*x)) (hm : 2≤multiplier (p*x))
    (hb : 14*K p (2*x)+2*((p-3)*b)≤a (p*x)) :
    ∃ d, backPoint p x<d ∧ d<p*x ∧ b<modulus d := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨hd,_,hi,hu⟩ := back_room hl hx
  have ht : 2≤backPoint p x := Nat.le_trans (by omega : 2≤backBase p x)
    (Nat.le_mul_of_pos_left _ (by omega : 0<p-2))
  have hh := face_window_fee ht (by omega : backPoint p x≤p*x-1) (b:=b) (fun d hd he=>
    Nat.le_of_not_gt fun hf=>hno ⟨d,hd,by omega,hf⟩)
  have he := Nat.mul_le_mul_right b (by omega : p*x-1-backPoint p x≤p-3)
  have hs := back_smooth (by omega) hm
  have hv := (h.tall_back hp hl hx hn ha).2
  omega

theorem Prior.tall_front_limit (h : Prior n) (hp : IsPrime p) (hx : 1<x)
    (hn : p*(2*x)≤n) (ha : TallJump p (2*x)) (hm : 2≤multiplier (p*x))
    (hu : 0<u) (ho : ¬2∣u) (hl : u<p) (hh : p≤2*u) (hd : u∣p*x-1) :
    a (p*x)<14*K p (2*x) := by
  have he := h.tall_front hp hx hn ha hu ho hl hh hd
  have ht := Nat.mul_le_mul_right x hp.large
  have := back_smooth (by omega) hm
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.tall_inner
#print axioms A211384Rounding.Prior.tall_front_limit
