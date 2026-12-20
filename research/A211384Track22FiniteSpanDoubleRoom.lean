import A211384Track22FiniteSpanDoublePair

/-!
# Combining a pair and paying for its unused denominator
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def spanRoom (p : Nat) := if p<11 then 1 else 2

theorem Prior.span_double_room (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (ht : IsPrime t) (hl : 3≤p)
    (hi : p<r) (hj : r<t) (ht' : p+6≤t) (hk : 11≤t)
    (hf : p=5 → 13≤t) (hg : p=7 → 17≤t)
    (hx : 0<x) (hd : d=p*(r*(t*x))) (hn : d≤n) :
    Q p (2*(t*x))*Q p (2*(r*x))*a (2*(r*x)) ≤
      a (d-1)*Q (spanRoom p) (2*(t*x)) := by
  have ho := odd_prime_not_even hr (by omega)
  have hu := odd_prime_not_even hp hl
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by decide : 0<2)
    (Nat.mul_pos (by omega : 0<t) hx)))
  rw [Nat.mul_assoc (Q ..),quot,Nat.mul_right_comm (Q ..),quot,
    Nat.mul_assoc (a (d-1)),quot,Nat.mul_left_comm p 2,Nat.mul_left_comm p 2]
  unfold spanRoom
  split
  · next hb =>
    obtain ⟨ha,hb'⟩ := span_double_narrow hp hr ht hl hb hi ht' hk hf hg
    exact h.span_double_pair hl hx hi hj ho (by omega : 0<p) hu (Nat.le_refl _) hb'
      (by rw [Nat.mul_one]) (by rwa [Nat.one_mul]) hd hn
  next hb =>
    obtain ⟨k,hk₁,hk₂,hk₃,hk₄,hk₅,hk₆⟩ := span_double_wide (by omega : 11≤p)
      hi (by omega : p+4≤t)
    exact h.span_double_pair hl hx hi hj ho hk₁ hk₂ hk₃ hk₅ (by rw [Nat.mul_comm];exact hk₄)
      (Nat.mul_le_mul_left _ hk₆) hd hn

theorem Prior.span_double_remains (h : Prior n)
    (hl : 3≤p) (hr : ¬2∣r) (hi : p<r) (hj : r<s)
    (hx : 0<x) (hd : d=p*(r*(s*x))) (hn : d≤n) :
    Q (spanRoom p) (2*(s*x))*Q (spanRoom p) (2*(r*x))*a (2*(r*(s*x)))≤a (d-1) := by
  have hz := Nat.mul_pos (by omega : 0<r) hx
  have hy := Nat.mul_pos (by omega : 0<s) hx
  have hw := Nat.mul_pos (by omega : 0<r) hy
  have hv := Nat.mul_le_mul_right (r*(s*x)) hl
  rw [←hd] at hv
  unfold spanRoom
  split
  · have ha : ∀ t, 0<t → Q 1 t=1 := by
      intro t ht
      rw [Q,Nat.one_mul,Nat.div_self (positive ht)]
    rw [ha _ (by omega),ha _ (by omega),Nat.one_mul]
    exact term_mono (by omega)
  next hb =>
    have h₁ := Nat.mul_le_mul_right (r*(s*x)) (by omega : 11≤p)
    rw [←hd] at h₁
    have h₂ := Nat.mul_le_mul_right (r*x) (by omega : 4<3*s)
    rw [Nat.mul_assoc 3,Nat.mul_left_comm s r] at h₂
    have h₃ := h.scale twoPrime (by omega : 1<2*(s*x)) (by omega : 0<r)
      (.inr hr) (by rw [Nat.mul_left_comm r 2];omega)
    have h₄ := h.scale twoPrime (by omega : 1<2*(r*x)) (by omega : 0<2*s+1)
      (.inr (by omega)) (by
        rw [Nat.mul_left_comm (2*s+1) 2,Nat.add_mul,Nat.one_mul,
          Nat.mul_assoc 2,Nat.mul_left_comm s r];omega)
    rw [Nat.mul_left_comm r 2] at h₃
    rw [Nat.mul_left_comm (2*s+1) 2,Nat.add_mul,Nat.one_mul,
      Nat.mul_assoc 2,Nat.mul_left_comm s r] at h₄
    rw [Nat.mul_comm (Q ..),Nat.mul_assoc]
    have h₅ := Nat.mul_le_mul_right (a (2*(r*(s*x)))) h₃
    rw [quot] at h₅
    have h₆ := Nat.mul_le_mul h₄ (Nat.le_trans h₅ (term_mono
      (by omega : 2*(2*(r*(s*x)))≤2*(2*(r*(s*x))+r*x))))
    rw [quot] at h₆
    exact Nat.le_trans h₆ (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_double_room
#print axioms A211384Rounding.Prior.span_double_remains
