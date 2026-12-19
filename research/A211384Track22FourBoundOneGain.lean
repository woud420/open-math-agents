import A211384Track22FourBoundOneBridge

/-!
# A third deletion pays for the preceding pair when their ratio is large
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem single_log (hy : 10000≤y) (hz : 8193*y≤z) (hp : z≤p*y) :
    ∃ i, 13≤i ∧ i≤p ∧ 2^i*(y+1)≤z ∧ z≤2^(i+1)*(y+1) := by
  have hm : 8192*(y+1)≤z := by omega
  let u := z/(y+1)
  have hu : 8192≤u := (Nat.le_div_iff_mul_le (by omega)).mpr hm
  have hh : u≤p := by
    have := Nat.div_mul_le_self z (y+1)
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<y+1)
    exact Nat.le_trans this (Nat.le_trans hp (Nat.mul_le_mul_left _ (by omega)))
  have hd : u<2^(u.log2+1) := Nat.lt_log2_self
  refine ⟨u.log2,?_,?_,?_,?_⟩
  · apply Nat.le_of_not_lt
    intro h
    have := Nat.pow_le_pow_of_le (by decide : 1<2) (show u.log2+1≤13 by omega)
    omega
  · have := Nat.lt_two_pow_self (n:=u.log2)
    have := Nat.log2_self_le (by omega : u≠0)
    omega
  · exact (Nat.le_div_iff_mul_le (by omega)).mp (Nat.log2_self_le (by omega : u≠0))
  exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).mp hd)

theorem Prior.single_gain (h : Prior n) (hx : 10000≤x) (hp : 1<p)
    (h₁ : 2*(p*x)+100≤y) (h₂ : 8193*y≤z)
    (h₃ : 2*z+100≤p*y) (h₄ : p*(y*y)≤z*z)
    (hn : 2*(p*z)<n)
    (hc : Q 2 x≤b) (hf : Q 2 (p*x)≤b) (hh : Q 2 y≤b) (hg : Q 2 z≤b)
    (hb : Q 2 (p*y)≤b) (hv : Q 2 (p*z)≤b) :
    Q 2 ((y+1)/2)*(Q p x*Q p y)≤b^(6*p+10)*Q p z := by
  have hm := Nat.le_mul_of_pos_left x (by omega : 0<p)
  have hu := Nat.le_mul_of_pos_left z (by omega : 0<p)
  have ha := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega : 0<x)) hc
  obtain ⟨i,hi,hu',hl,he⟩ := single_log (by omega) h₂ (by omega : z≤p*y)
  obtain ⟨hs,hs'⟩ := single_bounds (by omega) hi he h₄
  have hw := h.single_first hx hp h₁ (by omega) (by omega) hc hf hh hg hs'
    (by rw [show i-3+3=i by omega];exact hl)
  have hr := Nat.mul_le_mul_left p hl
  rw [Nat.mul_left_comm, Nat.mul_add, Nat.mul_one] at hr
  have ht := Nat.mul_le_mul (Nat.pow_le_pow_of_le (by decide : 1<2)
    (by omega : 2*(i/2-2+2)≤i)) (by omega : p*y+1≤p*y+p)
  have hm' := Nat.mul_le_mul_left p (by omega : y≤z)
  have hs'' := h.single_bridge (by omega) (by omega : y≤z) h₃ (by omega) hn hh hg hb hv hs
    (Nat.le_trans ht hr)
  apply Nat.le_trans (single_cancel (by omega) (by omega) hw hs'')
  rw [←Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha (by omega))

end A211384Rounding
#print axioms A211384Rounding.single_log
#print axioms A211384Rounding.Prior.single_gain
