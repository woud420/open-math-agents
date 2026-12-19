import A211384Track22OffsetLSevenUpper

/-!
# One quintuple, two triples, and two doublings inside the ratio 122
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_seven_pack (h : Prior n) (ht : 10000≤t) (hn : 122*t<n)
    (hj : Q 2 t≤b) :
    Q 2 ((t+1)/2)^2*Q 5 ((t+4)/5)*Q 3 ((t+2)/3)^2*a t≤b*a (122*t) := by
  let d := (t+1)/2
  let u := (t+2)/3
  let v := (t+4)/5
  let w := 182*t/100
  have hd : t≤2*d ∧ 2*d≤t+1 := by unfold d;omega
  have hu : t≤3*u ∧ 3*u≤t+2 := by unfold u;omega
  have hv : t≤5*v ∧ 5*v≤t+4 := by unfold v;omega
  have hw : 182*t≤100*w+99 ∧ 100*w≤182*t := by unfold w;omega
  have ha := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<u)
    (by decide : 0<3) (m:=2) (by change 9*(3*u)<n;omega)
  have hb := h.row (by decide : 0<5) (by decide : 0<5) (by omega : 1<v)
    (.inl (by decide)) (by omega)
  have hc := Nat.mul_le_mul hb (term_mono hv.1)
  rw [quot] at hc
  have he := h.product (by decide : 0<3) (by decide : 0<5)
    (by omega : 1<w) (.inl (by decide)) (by omega)
  have hf := Nat.le_trans (Nat.mul_le_mul (Nat.le_trans hc
    (term_mono (by omega : 5*(5*v)≤3*w))) (Nat.le_trans
      (Nat.mul_le_mul_left _ (term_mono hu.1)) (Nat.le_trans ha
        (term_mono (by change 9*(3*u)≤5*w;omega))))) he
  have h₁ := Nat.mul_le_mul_right (a t) hj
  rw [quot] at h₁
  have h₂ : Q 5 v*Q 3 u^2*a t≤b*a (55*d) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
    rw [Nat.mul_assoc (Q 5 v*_),Nat.mul_mul_mul_comm]
    apply Nat.le_trans hf
    rw [Nat.mul_comm b,Nat.mul_assoc]
    exact Nat.mul_le_mul (term_mono (by omega)) (Nat.le_trans (term_mono (by omega)) h₁)
  have h₃ := h.repeat_odd (by omega : 1<d) (by decide : 0<55) (by decide) (m:=2)
    (by change 4*(56*d)≤122*t+d;omega) hn
  rw [Nat.mul_assoc (Q 2 _^2),Nat.mul_assoc (Q 2 _^2)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₂)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ h₃

end A211384Rounding
#print axioms A211384Rounding.Prior.off_seven_pack
