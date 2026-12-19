import A211384Track22OffsetLFivePack
import A211384Track22MixedStretch

/-!
# Squaring any prime quotient above thirteen across a ratio twice its multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_five_piece {D : Nat} (h : Prior n) (hx : 10000≤x) (hp : 17≤p)
    (ht : 2*(p*x)+100≤t) (hn : 2*(p*t)<n)
    (hc : Q 2 x≤b) (hf : Q 2 (p*x)≤b) (hh : Q 2 t≤b) (hg : Q 2 (p*t)≤b)
    (hy : 5<y) (hy' : y≤5^(k+1)*(2*x)) (hz : 25*(y+4)≤10*(p*x))
    (ha : a (p*x)≤b*D*a y)
    (hu : Q 2 ((t+1)/2)^(2*(k+1))*D^2*a t≤a (2*(p*t))) :
    Q p x^2≤b^((2*(k+1)+2)*2+1)*Q p t := by
  have h₁ := Nat.mul_le_mul_right t hp
  have h₂ := h.off_five_steps (by omega : 1<2*x) hy (by omega) (by omega) hf hh hz hy'
  have h₃ := Nat.mul_le_mul_right (a x) hc
  rw [quot] at h₃
  have h₄ := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans h₂
    (Nat.mul_le_mul_left _ h₃)))
  have h₅ : Q p x≤b^(2*(k+1)+2)*(Q 2 ((t+1)/2)^(k+1)*D) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
    rw [quot]
    apply Nat.le_trans h₄
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.pow_add b,Nat.pow_two]
    exact Nat.le_of_eq (by ac_rfl)
  have h₆ := Nat.pow_le_pow_left h₅ 2
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm (k+1) 2] at h₆
  have h₇ := Nat.mul_le_mul_right (a (p*t)) hg
  rw [quot] at h₇
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₆)
  rw [Nat.mul_assoc,Nat.pow_succ b,Nat.mul_assoc _ (Q p t) (a t),quot,Nat.mul_assoc _ b]
  exact Nat.mul_le_mul_left _ (Nat.le_trans hu h₇)

theorem Prior.off_five_square (h : Prior n) (hp : 17≤p) (hl : OffFivePlan p k m)
    (hx : 10000≤x) (ht : 2*(p*x)+100≤t) (hn : 2*(p*t)<n)
    (hc : Q 2 x≤b) (hf : Q 2 (p*x)≤b) (hh : Q 2 t≤b) (hg : Q 2 (p*t)≤b) :
    Q p x^2≤b^((2*(k+1)+2)*2+1)*Q p t := by
  have h₁ := Nat.mul_le_mul_right t hp
  have h₂ := Nat.mul_le_mul_right x hp
  have h₃ := Nat.mul_le_mul_right x hl.span
  rw [Nat.mul_assoc _ (5^k) x] at h₃
  have h₄ : 5^(k+1)*(2*x)=10*(5^k*x) := by
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (5^k) 2,←Nat.mul_assoc]
  rcases hl.mode with rfl|rfl|rfl
  · obtain ⟨y,hy,hy',ha⟩ := h.off_five_three (by omega) ht (by omega) hh
    exact h.off_five_piece hx hp ht hn hc hf hh hg hy (by rw [h₄];omega) (by omega)
      ha (h.off_five_pack_three hl.room (by omega) hn)
  · obtain ⟨hm,hu⟩ := hl.five rfl
    have hv := Nat.mul_le_mul_right x (by omega : 5*p+1≤240*5^k)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc] at hv
    obtain ⟨y,hy,hy',hz,ha⟩ := h.off_five_five (by omega) ht
      (by rw [h₄];omega : 5*(p*x)+100≤24*(5^(k+1)*(2*x))) (by omega) hh
    exact h.off_five_piece hx hp ht hn hc hf hh hg hy hy' hz ha
      (h.off_five_pack_five hm (by omega) hn)
  obtain ⟨y,hy,hy',ha⟩ := h.off_five_seven (by omega) ht (by omega) hh
  exact h.off_five_piece hx hp ht hn hc hf hh hg hy (by rw [h₄];omega) (by omega)
    ha (h.off_five_pack_seven (hl.seven rfl) (by omega) hn)

theorem mixed_large_square (hp : IsPrime p) (hi : 17≤p) (b : Nat) :
    ∃ u, OddSquare p (2*p+1) b 10000 u := by
  obtain ⟨k,m,hl⟩ := off_five_plan hp hi
  refine ⟨b^((2*(k+1)+2)*2+1),?_⟩
  intro n d y hy hd ht hv
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hv
  exact hy.before.off_five_square hi hl ht (by omega) hy.low.2.1
    (hd.cancel (by omega)).2.2 hd.low.2.2 (hy.cancel (by omega)).2.2 hy.low.2.2

end A211384Rounding
#print axioms A211384Rounding.Prior.off_five_piece
#print axioms A211384Rounding.Prior.off_five_square
#print axioms A211384Rounding.mixed_large_square
