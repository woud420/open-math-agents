import A211384Track22FiniteTieFarPair

/-!
# A three-prime obstruction independent of the cofactor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_fifteen_three (h : Prior n) (ht : 600≤t) (hx : 0<x)
    (hn : 5*(t*x)<n) (hl : 5*(t*x)<d) (hd : d≤6*(t*x))
    (hu : a (3*(t*x))*a (5*(t*x))<Q 2 (15*x)*d*modulus d) : ThreeDistinct d := by
  apply Classical.byContradiction
  intro hc
  have hv := Nat.mul_le_mul ht hx
  rcases one_or_two (by omega : 1<d) with ⟨p,y,hp,hy,rfl,ho⟩|⟨p,q,y,hp,hq,hi,hy,rfl⟩
  · have hh := h.tie_fifteen_far ht hx hn (by decide : 0<1) (by omega : 6≤p*y) (by omega)
    have ha := positive (by decide : 0<1)
    have h₁ := Nat.le_trans (Nat.mul_le_mul
      (by omega : Q 2 (15*x)≤3*Q 2 (15*x)) (Nat.le_mul_of_pos_right _ ha)) hh
    have h₂ := Nat.mul_le_mul_right y hp.large
    rw [←pitch hp.large hy,modulus_repeated hp hy ho,Nat.one_mul] at hu
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul h₁
      (term_mono (by omega : y≤3*(t*x)))) (Nat.le_of_eq (Nat.mul_comm ..))) hu
  exact Nat.not_lt_of_ge (h.tie_fifteen_two ht hx hn hp hq hi hy hc hl hd) hu

theorem Prior.tie_fifteen_interval (h : Prior n) (ht : 600≤t) (hx : 0<x)
    (hc : OddSupport 3 5 t x) (hn : 15*(t*x)<n)
    (hm : a (2*(15*(t*x)))=modulus (2*(15*(t*x))))
    (hu : a (15*(t*x)-1)<2*Q 2 (15*(t*x))) :
    ∃ d, 5*(t*x)<d ∧ d≤6*(t*x) ∧ ThreeDistinct d ∧
      a (3*(t*x))*a (5*(t*x))<Q 2 (15*x)*d*modulus d := by
  have hv := Nat.mul_le_mul ht hx
  have ha := h.span_fifteen (by omega : 11≤t) hx (by omega) (by omega)
  have hb := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 6≤30*(t*x)))
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm ..)) ha)
  obtain ⟨d,hd,hj,he⟩ := lane_modulus (by omega) (by omega) hb (by omega)
    (lane_fifteen (by omega) hx hc hm hu)
  exact ⟨d,hd,hj,h.tie_fifteen_three ht hx (by omega) hd hj he,he⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_fifteen_three
#print axioms A211384Rounding.Prior.tie_fifteen_interval
