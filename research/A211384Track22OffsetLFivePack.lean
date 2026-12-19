import A211384Track22OffsetLFiveTail

/-!
# Disjoint placements above the larger base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_five_pack {D : Nat} (h : Prior n) (hk : r*4^k≤p) (ht : 10000≤t)
    (hn : 2*(p*t)<n) (hi : 0<i) (ho : ¬2∣i)
    (hh : (i+1)*((t+1)/2)≤w) (hh' : 4*w≤2*r*t)
    (hs : D*a t≤a (i*((t+1)/2))) :
    (Q 2 ((t+1)/2))^(2*(k+1))*D*a t≤a (2*(p*t)) := by
  let d := (t+1)/2
  have h₁ := Nat.mul_le_mul_right t hk
  rw [Nat.mul_comm r,Nat.mul_assoc] at h₁
  rw [Nat.mul_assoc] at hh'
  have h₂ := Nat.mul_le_mul_left (4^k) (Nat.le_trans (Nat.mul_le_mul_left 4 hh) hh')
  rw [Nat.mul_left_comm (4^k) 2,←Nat.mul_assoc,←Nat.pow_succ] at h₂
  have ha := h.repeat_odd (by unfold d;omega : 1<d) hi ho (m:=2*(k+1))
    (v:=2*(p*t)) (by rw [Nat.pow_mul];change 4^(k+1)*((i+1)*d)≤_;exact Nat.le_trans h₂ (Nat.le_trans (Nat.mul_le_mul_left 2 h₁) (Nat.le_add_right ..))) hn
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hs) ha

theorem Prior.off_five_pack_three (h : Prior n) (hk : 17*4^k≤p) (ht : 10000≤t)
    (hn : 2*(p*t)<n) :
    (Q 2 ((t+1)/2))^(2*(k+1))*Q 2 ((t+1)/2)^2*a t≤a (2*(p*t)) := by
  rw [←Nat.pow_add,show 2*(k+1)+2=2*(k+2) by omega,Nat.pow_mul]
  have h₁ := Nat.mul_le_mul_right t hk
  rw [Nat.mul_comm 17,Nat.mul_assoc,Nat.mul_left_comm] at h₁
  have h₂ := Nat.mul_le_mul_left (4^k) (by omega : 16*((3+1)*((t+1)/2))≤34*t)
  rw [Nat.mul_left_comm (4^k) 34,←Nat.mul_assoc] at h₂
  have ha := h.repeat_odd (by omega : 1<(t+1)/2) (by decide : 0<3) (by decide)
    (m:=2*(k+2)) (v:=2*(p*t)) (by
      rw [Nat.pow_mul];change 4^(k+2)*_≤_;rw [Nat.pow_add];change 4^k*16*_≤_;omega) hn
  rw [←Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : t≤3*((t+1)/2)))) ha

theorem Prior.off_five_pack_five (h : Prior n) (hk : 21*4^k≤p) (ht : 10000≤t)
    (hn : 2*(p*t)<n) :
    Q 2 ((t+1)/2)^(2*(k+1))*Q 3 ((t+2)/3)^2*a t≤a (2*(p*t)) := by
  have h₁ := Nat.le_mul_of_pos_right 21 (Nat.pow_pos (by decide : 0<4) (n:=k))
  have h₂ := Nat.mul_le_mul_right t (by omega : 21≤p)
  apply h.off_five_pack hk ht hn (by decide : 0<19) (by decide)
    (Nat.le_refl _) (by omega)
  have ha := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<(t+2)/3)
    (by decide : 0<3) (m:=2) (by change 9*_ < n;omega)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : t≤3*((t+2)/3))))
  exact Nat.le_trans ha (term_mono (by change 9*_≤_;omega))

theorem Prior.off_five_pack_seven (h : Prior n) (hk : 53*4^k≤p) (ht : 10000≤t)
    (hn : 2*(p*t)<n) :
    Q 2 ((t+1)/2)^(2*(k+1))*Q 5 ((t+4)/5)^2*a t≤a (2*(p*t)) := by
  have h₁ := Nat.le_mul_of_pos_right 53 (Nat.pow_pos (by decide : 0<4) (n:=k))
  have h₂ := Nat.mul_le_mul_right t (by omega : 53≤p)
  apply h.off_five_pack hk ht hn (by decide : 0<51) (by decide)
    (Nat.le_refl _) (by omega)
  have ha := h.tri_repeat (by decide : 0<5) (by decide) (by omega : 1<(t+4)/5)
    (by decide : 0<5) (m:=2) (by change 25*_ < n;omega)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : t≤5*((t+4)/5))))
  exact Nat.le_trans ha (term_mono (by change 25*_≤_;omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.off_five_pack
#print axioms A211384Rounding.Prior.off_five_pack_three
#print axioms A211384Rounding.Prior.off_five_pack_five
#print axioms A211384Rounding.Prior.off_five_pack_seven
