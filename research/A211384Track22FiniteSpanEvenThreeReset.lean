import A211384Track22FiniteSpanEvenThreeReduce

/-!
# The term at the half index is not a reset
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_three_priced {b z : Nat} (hx : 0<x) (hz : 0<z) (hv : 0<v) (hb : 0<b)
    (j : Nat) (hc : a (420*x)*a j∣a z*spanThreeCover x v b) :
    a (420*x)*(a j*a (28*x)*a (20*x)*a (140*v)) ≤
    a z*(a (140*x)*a (84*x)*a (60*x)*a (420*v))*b := by
  have hh := Nat.le_of_dvd (by
    unfold spanThreeCover
    repeat' first | apply Nat.mul_pos | apply q_pos | apply positive | omega) hc
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (a (28*x)*a (20*x)*a (140*v)) hh) ?_)
  rw [show 84*x=3*(28*x) by omega,show 60*x=3*(20*x) by omega,show 420*v=3*(140*v) by omega,
    ←quot 3 (28*x),←quot 3 (20*x),←quot 3 (140*v)]
  unfold spanThreeCover
  exact Nat.le_of_eq (by ac_rfl)

theorem SpanThreeRest.third {b j : Nat} (h : SpanThreeRest x v b)
    (he : a (210*x)=modulus (210*x)) (hf : a (420*x)=modulus (420*x))
    (hg : a (105*x)=modulus (105*x))
    (ho : ∀ y, 105*x=2*y → y=3*j) :
    a (420*x)*a j∣a (3*j)*spanThreeCover x v b := by
  have hh := h.first (c:=Q 3 j) he hf (by
    rw [hg]
    apply (part_spec ..).mpr
    intro i _ hi hd
    obtain ⟨p,y,hp,hp',hy⟩ := prime_deletion hi hd
    apply Nat.dvd_trans (divides hy)
    by_cases hv : p=2
    · subst p
      have hl : j∣140*x := ⟨8,by have := ho y hp';omega⟩
      rw [ho y hp',←quot 3 j]
      apply Nat.mul_dvd_mul_left
      unfold spanThreeCover
      exact Nat.dvd_trans (divides hl) (Nat.dvd_trans (Nat.dvd_mul_right ..)
        (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_trans (Nat.dvd_mul_right ..)
        (Nat.dvd_mul_right ..))))
    exact Nat.dvd_trans (divides (Nat.dvd_mul_left y 4))
      (Nat.dvd_trans (h.dvd hp hv hp') (Nat.dvd_mul_left ..)))
  rw [←quot 3 j,Nat.mul_right_comm]
  exact Nat.mul_dvd_mul_right hh _

theorem Prior.span_three_nonreset {b : Nat} (h : Prior n) (hx : 11*v≤x) (hv : 0<v)
    (hb : 0<b) (h₀ : 8*b≤a (140*v)) (hn : 210*x≤n) (hc : SpanThreeRest x v b)
    (he : a (210*x)=modulus (210*x)) (hf : a (420*x)=modulus (420*x))
    (hh : a (210*x-1)^3<8*a (420*x)) :
    a (105*x)≠modulus (105*x) := by
  intro hg
  let j := 35*x/2
  have hj : 0<j := by unfold j;omega
  have h₁ := span_three_priced (by omega : 0<x) (by omega : 0<3*j) hv hb j (hc.third he hf hg (j:=j)
    (by intro y hy;unfold j;omega))
  have h₂ := h.product (by decide : 0<3) (by decide : 0<2)
    (by omega : 1<28*x) (.inl (by decide)) (by omega)
  have h₃ := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 60*x≤3*(28*x)))
    (term_mono (by unfold j;omega : 3*j≤2*(28*x)))) (Nat.le_trans h₂
      (Nat.mul_le_mul_right _ (term_mono (by omega : 3*(2*(28*x))≤210*x-1))))
  have h₄ := Nat.mul_le_mul (term_mono (by omega : 140*x≤210*x-1))
    (Nat.mul_le_mul (h.span_three_pair hx hv hn) h₃)
  have h₅ := Nat.le_mul_of_pos_left (a (140*v)) (positive hj)
  apply Nat.not_lt_of_ge _ hh
  rw [Nat.pow_succ,Nat.pow_two]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos hb
    (positive (by omega : 0<28*x))) (positive (by omega : 0<20*x)))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (a (420*x)*a (28*x)*a (20*x)) (Nat.le_trans h₀ h₅))
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₁
        (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
          (Nat.mul_le_mul_right b h₄) (Nat.le_of_eq (by ac_rfl)))))))

end A211384Rounding
#print axioms A211384Rounding.SpanThreeRest.third
#print axioms A211384Rounding.Prior.span_three_nonreset
