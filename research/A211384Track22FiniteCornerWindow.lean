import A211384Track22FiniteCornerTwo
import A211384Track22FiniteLaneBinary

/-!
# An earlier modulus with four distinct prime factors in every corner
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.corner_four (h : Prior n) (hy : 6≤y) (hn : 420*y<n)
    (hd : 231*y<d) (he : d≤420*y)
    (hu : a (231*y)*a (165*y)*a (105*y)<8*d*modulus d) : SmallFour d := by
  by_contra ho
  by_cases ht : ThreeDistinct d
  · obtain ⟨p,q,r,x,hp,hq,hr,hl,hk,hx,hc,rfl⟩ :=
      three_without_four (by omega) ht ho
    exact Nat.not_lt_of_ge (h.corner_triple hp hq hr hl hk hx hc hn hy hd he) hu
  rcases one_or_two (by omega : 1<d) with ⟨p,x,hp,hx,rfl,hc⟩|⟨p,q,x,hp,hq,hl,hx,rfl⟩
  · have hh := Nat.mul_le_mul_right x hp.large
    have ha := above (by omega : 1<165*y)
    have hb := above (by omega : 1<105*y)
    have hw := Nat.mul_le_mul (by omega : 165*y≤a (165*y)) (by omega : 21≤a (105*y))
    rw [Nat.mul_comm _ 21] at hw
    rw [←pitch hp.large hx,modulus_repeated hp hx hc,Nat.one_mul,Nat.mul_comm (8*_)] at hu
    rw [Nat.mul_assoc] at hu
    exact Nat.not_lt_of_ge (Nat.mul_le_mul (term_mono (by omega)) (by omega)) hu
  exact Nat.not_lt_of_ge (corner_two hp hq hl hx ht hy he) hu

theorem Prior.corner_window (h : Prior n) (hy : 0<y) (hn : 420*y<n)
    (hu : a (231*y)*a (165*y)*a (105*y)<8*a (420*y)) :
    ∃ d, 231*y<d ∧ d≤420*y ∧ SmallFour d ∧
      a (231*y)*a (165*y)*a (105*y)<8*d*modulus d := by
  have hi := corner_size hy hu
  suffices ∃ d, 231*y<d ∧ d≤420*y ∧ a (231*y)*a (165*y)*a (105*y)<8*d*modulus d by
    obtain ⟨d,hd,he,hv⟩ := this
    exact ⟨d,hd,he,h.corner_four hi hn hd he hv,hv⟩
  by_contra hh
  let c := a (231*y)*a (165*y)*a (105*y)
  have ht := small_linear (by omega : 2≤231*y) (by omega : 231*y≤420*y)
    (b:=8*(231*y)) (c:=c) fun d hd he=>Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (Nat.le_of_lt hd)))
      (Nat.le_of_not_lt fun hv=>hh ⟨d,hd,he,hv⟩)
  have hb := above (by omega : 1<165*y)
  have ha := Nat.le_trans (by omega : 48≤a (165*y))
    (Nat.le_mul_of_pos_right _ (positive (by omega : 0<105*y)))
  have hw := Nat.mul_le_mul_left (a (231*y)) ha
  rw [Nat.mul_comm _ 48,←Nat.mul_assoc (a (231*y))] at hw
  have hv := Nat.mul_lt_mul_of_pos_left hu hy
  have hs := Nat.mul_le_mul_left y hw
  rw [Nat.mul_left_comm y 48] at hs
  rw [Nat.mul_left_comm y 8] at hv
  unfold c at ht
  rw [show 420*y-231*y=189*y by omega, Nat.mul_assoc 189,
    ←Nat.mul_assoc 8, Nat.mul_assoc (8*231),Nat.mul_assoc (8*231)] at ht
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.corner_four
#print axioms A211384Rounding.Prior.corner_window
