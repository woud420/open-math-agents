import A211384Track22FourBoundOneOmniRound

/-!
# Charging a terminal bad center at the three possible rates
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem Prior.omni_piece {D : Nat} (h : Prior n) (hx : 10000≤x) (hp : 17≤p)
    (ht : 2*(p*x)+100≤t) (hn : 2*(p*t)<n) (hk : 2≤k)
    (hc : Q 2 x≤b) (hf : Q 2 (p*x)≤b) (hh : Q 2 t≤b) (hg : Q 2 (p*t)≤b)
    (hy : 5<y) (hy' : y≤5^(k-2+1)*(2*x)) (hz : 25*(y+4)≤10*(p*x))
    (ha : a (p*x)≤b*D*a y)
    (hu : Q 2 ((t+1)/2)^(2*k)*D*a t≤a (2*(p*t))) :
    halfQ t^(k+1)*Q p x≤b^(2*k+1)*Q p t := by
  have h₁ := Nat.mul_le_mul_right t hp
  have h₂ := h.off_five_steps (by omega : 1<2*x) hy (by omega) (by omega) hf hh hz hy'
  have h₃ := Nat.mul_le_mul_right (a x) hc
  rw [quot] at h₃
  have h₄ := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans h₂
    (Nat.mul_le_mul_left _ h₃)))
  have h₅ : Q p x≤b^(2*k)*(Q 2 ((t+1)/2)^(k-2+1)*D) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
    rw [quot]
    apply Nat.le_trans h₄
    rw [Nat.mul_pow,←Nat.pow_mul,show 2*k=2*(k-2+1)+2 by omega,Nat.pow_add b,Nat.pow_two]
    exact Nat.le_of_eq (by ac_rfl)
  have h₆ := Nat.mul_le_mul_right (a (p*t)) hg
  rw [quot] at h₆
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₅))
  unfold halfQ
  rw [Nat.mul_left_comm,←Nat.mul_assoc (Q 2 _ ^ _),←Nat.pow_add,
    show k+1+(k-2+1)=2*k by omega,Nat.mul_assoc,Nat.pow_succ,
    Nat.mul_assoc _ (Q p t) (a t),quot,Nat.mul_assoc _ b]
  exact Nat.mul_le_mul_left _ (Nat.le_trans hu h₆)

theorem Prior.omni_pack_three (h : Prior n) (hk : 2*4^k<p) (ht : 10000≤t) (hp : p≤t)
    (hn : 2*(p*t)<n) :
    Q 2 ((t+1)/2)^(2*k)*Q 3 ((t+2)/3)*a t≤a (2*(p*t)) := by
  have h₁ := Nat.mul_le_mul_right t (show 2*4^k+1≤p from hk)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h₁
  have h₂ := Nat.mul_le_mul_left (4^k) (by omega : 8*((t+1)/2)≤4*t+4)
  rw [Nat.mul_add,Nat.mul_left_comm _ 4 t] at h₂
  have := Nat.mul_le_mul_right t (show 2≤p from Nat.le_trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<4) (n:=k))) (by omega))
  have h₃ := h.row (by decide : 0<3) (by decide : 0<3)
    (by omega : 1<(t+2)/3) (.inl (by decide)) (by omega)
  have h₄ := Nat.mul_le_mul_right (a (3*((t+2)/3))) h₃
  rw [quot] at h₄
  have ha := h.repeat_odd (by omega : 1<(t+1)/2) (by decide : 0<7) (by decide)
    (m:=2*k) (v:=2*(p*t)) (by rw [Nat.pow_mul];change 4^k*(8*_)≤_;omega) hn
  rw [Nat.mul_assoc]
  apply Nat.le_trans _ ha
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : t≤3*((t+2)/3))))
    (Nat.le_trans h₄ (term_mono (by omega)))

theorem Prior.omni_pack_five (h : Prior n) (hk : 3*4^k<p) (ht : 10000≤t) (hp : p≤t)
    (hn : 2*(p*t)<n) :
    Q 2 ((t+1)/2)^(2*k)*Q 5 ((t+4)/5)*a t≤a (2*(p*t)) := by
  have h₁ := Nat.mul_le_mul_right t (show 3*4^k+1≤p from hk)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h₁
  have h₂ := Nat.mul_le_mul_left (4^k) (by omega : 12*((t+1)/2)≤6*t+6)
  rw [Nat.mul_add,Nat.mul_left_comm _ 6 t] at h₂
  have := Nat.mul_le_mul_right t (show 3≤p from Nat.le_trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<4) (n:=k))) (by omega))
  have h₃ := h.row (by decide : 0<5) (by decide : 0<5)
    (by omega : 1<(t+4)/5) (.inl (by decide)) (by omega)
  have h₄ := Nat.mul_le_mul_right (a (5*((t+4)/5))) h₃
  rw [quot] at h₄
  have ha := h.repeat_odd (by omega : 1<(t+1)/2) (by decide : 0<11) (by decide)
    (m:=2*k) (v:=2*(p*t)) (by rw [Nat.pow_mul];change 4^k*(12*_)≤_;omega) hn
  rw [Nat.mul_assoc]
  apply Nat.le_trans _ ha
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : t≤5*((t+4)/5))))
    (Nat.le_trans h₄ (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.omni_piece
#print axioms A211384Rounding.Prior.omni_pack_three
#print axioms A211384Rounding.Prior.omni_pack_five
