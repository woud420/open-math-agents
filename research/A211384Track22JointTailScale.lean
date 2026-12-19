import A211384Track22JointTailReset

/-!
# Controlling the close cases on the scale of a single large doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.tail_near (h : Prior n) (hd : 1<d) (hg : b^4<Q 2 d)
    (hc : Q 2 x≤b) (hh : Q 2 y≤b) (hn : 2*y<n) (hl : 20*d≤x)
    (hu : y≤2*x) : y<x+4 := by
  apply Nat.lt_of_not_ge
  intro he
  obtain ⟨v,hv,hi,ht⟩ := h.spacing (by omega) he hu hn hc hh
  have hs := h.tail_witness (by decide : 3≤3) (by omega : 0<v) (by omega) hd (by omega)
  rw [show 4=2+2 by decide,Nat.pow_add,Nat.pow_two] at hg
  omega

theorem tail_predecessor (hx : 3≤x) (hc : Q 2 x≤b) (hh : a x≤2*a (x-1)) :
    Q 2 (x-1)≤2*b := by
  have ht := Nat.mul_le_mul_right (a x) hc
  rw [quot] at ht
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x-1))
  rw [quot,Nat.mul_comm 2 b,Nat.mul_assoc]
  exact Nat.le_trans (term_mono (by omega : 2*(x-1)≤2*x))
    (Nat.le_trans ht (Nat.mul_le_mul_left _ hh))

theorem Prior.tail_three_near (h : Prior n) (hd : 1<d) (hg : b^4<Q 2 d)
    (hb : 3≤b) (hx : IsPrime x) (hy : IsPrime y) (hs : 20*d≤x) (hl : x<y) (hu : y<6*x)
    (hc : Q 2 x≤b) (hh : Q 2 y≤b) (hc' : Q 2 (3*x)≤b) (hh' : Q 2 (3*y)≤b)
    (hn : 2*(3*y)<n) : Q 3 x*Q 3 x≤b^7*Q 3 y := by
  have ho := odd_prime_not_even hx (by omega)
  have ho' := odd_prime_not_even hy (by omega)
  have hv : 2*x<y := Nat.lt_of_not_ge fun hu' => by
    have := h.tail_near hd hg hc' hh' hn (by omega) (by omega)
    omega
  have hj := h.tail_near hd hg hc' hh (by omega) (by omega) (by omega)
  have hk := h.tail_near hd hg hh hc' (by omega) (by omega) (by omega)
  have he : y≠3*x := by
    intro he
    have := hy.factors 3 ⟨x,he⟩
    omega
  have he' : y=3*x-2 ∨ y=3*x+2 := by omega
  have hs' := Nat.le_mul_of_pos_left b (by omega : 0<b)
  have ha : ∀t, two_windows x t y → a (3*x)≤b*b*a t → Q 3 x*Q 3 x≤b^7*Q 3 y := by
    intro t hw ht
    obtain ⟨u,v,k,m,hu,hv,hk,hm,ho,ho',hl,hl',hy,hy',ha,ha',ha''⟩ := hw
    have aux (j w : Nat) (hj : 0<j) (ho : ¬2∣j) (hw : 1<w)
        (hl : w≤2*x) (hy : t≤2*w) (hn : 2*(j*w)<n) : Q 3 x≤b^3*Q 2 (j*w) := by
      have h₁ := h.scale twoPrime hw hj (.inr ho) hn
      have h₂ := Nat.mul_le_mul_right (a x) hc
      rw [quot] at h₂
      have h₃ := Nat.mul_le_mul_left (Q 2 w) (Nat.le_trans (term_mono hl) h₂)
      rw [quot] at h₃
      apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
      rw [quot]
      apply Nat.le_trans ht
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (term_mono hy) h₃))
      rw [Nat.pow_succ,Nat.pow_two]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ h₁))
    have ht' := Nat.mul_le_mul (aux _ _ hk ho hu hl hy (by omega))
      (aux _ _ hm ho' hv hl' hy' (by omega))
    rw [Nat.mul_mul_mul_comm] at ht'
    have hh' := Nat.le_trans ht' (Nat.mul_le_mul_left _ (two_intervals (by omega) ha ha' ha'' hh'))
    rw [←Nat.mul_assoc (b^3*b^3),←Nat.pow_add,←Nat.pow_succ] at hh'
    exact hh'
  rcases he' with he|he
  · have hi := Nat.mul_le_mul_right (a y) hh
    rw [quot] at hi
    have hp := prime_ratio hy (by omega)
    have ht := Nat.le_trans (term_mono (by omega : 3*x≤2*y)) hi
    apply ha (3*x-3) (by rw [he];exact windows_below (by omega) hx)
    rw [Nat.mul_assoc]
    apply Nat.le_trans ht
    apply Nat.mul_le_mul_left
    rw [show 3*x-3=y-1 by omega]
    have := Nat.mul_le_mul_right (a (y-1)) hb
    omega
  apply ha (3*x-1) (by rw [he];exact windows_above (by omega) ho)
  exact Nat.le_trans (h.joint_semi threePrime hx (by omega))
    (Nat.mul_le_mul_right _ (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_near
#print axioms A211384Rounding.tail_predecessor
#print axioms A211384Rounding.Prior.tail_three_near
