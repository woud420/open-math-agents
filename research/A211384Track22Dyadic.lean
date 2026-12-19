import A211384Track22TwoCenters

/-!
# A lower and upper bound by iterating doubling quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Prior.repeat_odd (h : Prior n) (hd : 1<d)
    (hi : 0<i) (ho : ¬2∣i)
    (hv : 2^m*((i+1)*d)≤v+d) (hn : v<n) :
    Q 2 d^m*a (i*d)≤a v := by
  induction m generalizing i with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at hv ⊢
    rw [Nat.add_mul,Nat.one_mul] at hv
    exact term_mono (by omega)
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at hv
    have he : 2*((i+1)*d)=(2*i+1+1)*d := by rw [←Nat.mul_assoc];congr 1
    rw [he] at hv
    have hh := Nat.le_mul_of_pos_left ((2*i+1+1)*d) (Nat.pow_pos (by decide : 0<2) (n:=m))
    have hm := Nat.mul_le_mul_right d (show 2*i+1≤2*i+1+1 by omega)
    have ht : 2*(i*d)+d=(2*i+1)*d := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    have hw : 2*(i*d)<n := by
      rw [Nat.add_mul (2*i+1) 1,Nat.one_mul] at hh hv
      omega
    have hc := Nat.mul_le_mul_right (a (i*d)) (h.scale twoPrime hd hi (.inr ho) hw)
    rw [quot] at hc
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hc (term_mono
      (by omega : 2*(i*d)≤(2*i+1)*d)))) (ih (by omega) (by omega) hv)

theorem Prior.disjoint (h : Prior n) (hd : 1<d) (hx : 3*d≤x) (hp : 2^m≤p)
    (hn : 2*(p*x)<n) (hc : Q 2 (p*x)≤b) : Q 2 d^m≤b*Q p x := by
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) (by omega : 0<x)
  have hi' : (i+1)*d≤2*x := by rw [Nat.add_mul,Nat.one_mul];omega
  have hv := Nat.mul_le_mul hp hi'
  rw [Nat.mul_left_comm p 2] at hv
  have ha := h.repeat_odd hd hi ho
    (Nat.le_trans hv (Nat.le_add_right ..)) hn
  have hb := Nat.mul_le_mul_right (a (p*x)) hc
  rw [quot] at hb
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [Nat.mul_assoc,quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₁)) (Nat.le_trans ha hb)

theorem dyadic_bound (hf : ∀ d, 1<d → d≤t → Q 2 d≤b)
    (hx : 1<x) (ht : 2^m*x≤t) (hp : p≤2^(m+1)) :
    Q p x≤b^(m+1) := by
  have hp' := Nat.mul_le_mul_right x hp
  clear hp
  have hh : a (2^(m+1)*x)≤b^(m+1)*a x := by
    clear hp'
    induction m with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul] at ht
      rw [Nat.pow_one,Nat.pow_one,←quot 2 x]
      exact Nat.mul_le_mul_right _ (hf x hx ht)
    | succ m ih =>
      have hs := Nat.mul_le_mul_right x (Nat.pow_le_pow_of_le (by decide : 1<2)
        (by omega : m≤m+1))
      have hi := ih (by omega)
      have hm := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0<2) (n:=m+1))
      have he := Nat.mul_le_mul_right (a (2^(m+1)*x)) (hf _ (by omega) ht)
      rw [quot,←Nat.mul_assoc,←Nat.pow_succ'] at he
      rw [Nat.pow_succ' (m:=b),Nat.mul_assoc]
      exact Nat.le_trans he (Nat.mul_le_mul_left _ hi)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot]
  exact Nat.le_trans (term_mono hp') hh

end A211384Rounding
#print axioms A211384Rounding.Prior.repeat_odd
#print axioms A211384Rounding.Prior.disjoint
#print axioms A211384Rounding.dyadic_bound
