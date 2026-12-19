import A211384Track22FourBoundOneSoloBound

/-!
# Paying adjacent quotients through the two intervening low indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem Prior.junction_three (h : Prior n)
    (hx : 10000≤x) (hy : 2*x+100≤y) (hz : y≤6*x) (hh : 2*y+100≤z)
    (ht : 2*z+100≤t) (hv : t≤6*z) (hn : 2*t<n)
    (ha : Q 2 x≤b) (hb : Q 2 y≤b) (hc : Q 2 z≤b) (hd : Q 2 t≤b)
    (hk : z≤6*5^(k+1)*y) :
    a z*a t≤b^(4*k+13)*halfQ t^(2*k+7)*(a x*a y) := by
  obtain ⟨u,_,hu,he⟩ := h.off_five_three (by omega : 10000≤y)
    (by omega : 2*y+100≤t) hn hd
  have h₁ := Nat.mul_le_mul_right (a x) ha
  rw [quot] at h₁
  have h₂ : a y≤b^2*halfQ t*a x := by
    apply Nat.le_trans he
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (term_mono (by omega : u≤2*x)) h₁))
    unfold halfQ
    rw [Nat.pow_two]
    exact Nat.le_of_eq (by ac_rfl)
  have h₃ := h.single_half (by omega : 10000≤y) (by omega) ht hn hb hc hd hk
  have h₄ := h.single_cube (by omega : 10000≤z) ht hn hc hd (k:=1) (by omega)
  have h₅ := Nat.le_trans h₃ (Nat.mul_le_mul_left _ h₂)
  have h₆ := Nat.le_trans h₄ (Nat.mul_le_mul_left _ h₃)
  apply Nat.le_trans (Nat.mul_le_mul h₅ h₆)
  unfold halfQ
  rw [←Nat.mul_assoc _ _ (a x),←Nat.mul_assoc _ _ (a y),Nat.mul_mul_mul_comm _ (a x),
    Nat.mul_mul_mul_comm (b^_) (Q 2 _ ^ _),Nat.mul_mul_mul_comm (b^(1+2)),
    Nat.mul_mul_mul_comm (b^_ * b^_),←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,
    ←Nat.pow_succ,←Nat.pow_add,←Nat.pow_add,show 4*k+13=(2*(k+1)+2)+2+((1+2)+(2*(k+1)+2)) by omega,
      show 2*k+7=(k+2)+1+((1+1)+(k+2)) by omega]
  exact Nat.le_refl _

theorem Prior.junction_exception (h : Prior n) (_hp : IsPrime p) (_hr : p%3=1)
    (he : (109≤p ∧ p≤127) ∨ (973≤p ∧ p≤1023)) (hx : 10000≤x)
    (hy : 2*x+100≤y) (hz : y≤6*x) (hn : 2*(p*y)<n)
    (hc : Q 2 x≤b) (hf : Q 2 (p*x)≤b) (hg : Q 2 y≤b) (hh : Q 2 (p*y)≤b) :
    Q p x*Q p y≤b^(8*p.log2)*halfQ (p*y)^(2*p.log2-(if p≤127 then 3 else 5)) := by
  have h₀ := Nat.mul_le_mul_right x (by omega : 109≤p)
  have h₁ := Nat.mul_le_mul_left p hy
  rw [Nat.mul_add,Nat.mul_left_comm p 2,Nat.mul_comm p 100] at h₁
  have h₂ := Nat.mul_le_mul_left p hz
  rw [Nat.mul_left_comm] at h₂
  have h₃ := Nat.lt_log2_self (n:=p)
  have h₄ := Nat.log2_self_le (by omega : p≠0)
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega : 0<x)) hc
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<x)) (positive (by omega : 0<y)))
  rw [Nat.mul_mul_mul_comm (Q p x),quot,quot]
  rcases he with he|he
  · have h₅ : p.log2=6 := by
      by_cases h : p.log2<6
      · have := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : p.log2+1≤6)
        omega
      by_cases h : 6<p.log2
      · have := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : 7≤p.log2)
        omega
      omega
    have := Nat.mul_le_mul_right x he.2
    rw [h₅,if_pos he.2]
    apply Nat.le_trans (h.junction_three hx hy hz (by omega : 2*y+100≤p*x) (by omega)
      h₂ hn hc hg hf hh (k:=1) (by omega))
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by decide)))
  have h₅ : p.log2=9 := by
    by_cases h : p.log2<9
    · have := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : p.log2+1≤9)
      omega
    by_cases h : 9<p.log2
    · have := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : 10≤p.log2)
      omega
    omega
  have := Nat.mul_le_mul_right x he.2
  rw [h₅,if_neg (by omega : ¬p≤127)]
  apply Nat.le_trans (h.junction_three hx hy hz (by omega : 2*y+100≤p*x) (by omega)
    h₂ hn hc hg hf hh (k:=2) (by omega))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right hb (by decide))
    (Nat.pow_le_pow_right (show 0<halfQ (p*y) from q_pos (by decide) (by omega)) (by decide)))

end A211384Rounding
#print axioms A211384Rounding.Prior.junction_three
#print axioms A211384Rounding.Prior.junction_exception
