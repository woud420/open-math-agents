import A211384Track22FiniteTieForceScale

/-!
# Paying small deletion quotients on successive disjoint intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_push (h : Prior n) (hp : 1<p) (hi : 1< i)
    (hy : i≤y) (hn : 3*p*y<n) : Q p i*a y≤a (3*p*y) := by
  obtain ⟨d,hd,ho,hl,hu⟩ := odd_above (by omega : 0< i) (by omega : 0<y)
  have ht := Nat.mul_le_mul_left p (by omega : d*i≤3*y)
  rw [Nat.mul_left_comm p 3,←Nat.mul_assoc 3] at ht
  have he := h.row (by omega : 0<p) hd hi (.inr ho) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul he (term_mono hl))
    (by rw [quot];exact term_mono ht)

theorem tie_shift_cut (hp : 1<p) (hj : 0<j) (hm : (2*p+1)^8*j<x) :
    ∃ y, j≤y ∧ x≤(2*p+1)^8*y ∧ 3*p*(3*p*y)≤x := by
  let C := (2*p+1)^8
  have h₁ : 0<C := Nat.pow_pos (by omega)
  let y := x/C+1
  have h₂ := greedy_above (x:=x) h₁
  rw [Nat.mul_comm] at h₂
  have h₃ : C*y≤2*x := by
    have hh := Nat.le_mul_of_pos_right C hj
    have hv := Nat.mul_div_le x C
    rw [show C*y=C*(x/C)+C by unfold y;rw [Nat.mul_succ]]
    change C*j<x at hm
    omega
  have h₄ : 2*(3*p*(3*p))≤C := by
    have h₅ := Nat.pow_le_pow_left (by omega : 2*p≤2*p+1) 2
    have h₆ := Nat.pow_le_pow_left (by omega : 2≤2*p+1) 6
    have h₇ := Nat.mul_le_mul h₅ h₆
    rw [←Nat.pow_add] at h₇
    apply Nat.le_trans _ h₇
    ring_nf
    omega
  refine ⟨y,Nat.le_of_not_lt (fun he=>Nat.not_lt_of_ge (Nat.mul_le_mul_left C he.le)
    (Nat.lt_trans hm h₂)),h₂.le,?_⟩
  have hh := Nat.mul_le_mul_right y h₄
  rw [Nat.mul_assoc 2,Nat.mul_assoc (3*p)] at hh
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_push
#print axioms A211384Rounding.tie_shift_cut
