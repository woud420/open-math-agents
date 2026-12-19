import A211384Track22OffsetLWideLast

/-!
# Compressing three distinct doubling indices into the ratio seventy four
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_wide_pack (h : Prior n) (ht : 10000≤t) (hn : 74*t<n) :
    Q 2 ((512*t+999)/1000)*Q 2 ((518*t+999)/1000)*Q 2 ((531*t+999)/1000)*
      Q 3 ((t+2)/3)^2*a t≤a (74*t) ∧
    Q 2 ((t+1)/2)*Q 3 ((t+2)/3)^3*a t≤a (74*t) := by
  let d := (t+1)/2
  let u := (t+2)/3
  let v := (531*t+999)/1000
  let w := (518*t+999)/1000
  let x := (512*t+999)/1000
  have hd : t≤2*d ∧ 2*d≤t+1 := by unfold d;omega
  have hu : t≤3*u ∧ 3*u≤t+2 := by unfold u;omega
  have hv : 531*t≤1000*v ∧ 1000*v≤531*t+999 := by unfold v;omega
  have hw : 518*t≤1000*w ∧ 1000*w≤518*t+999 := by unfold w;omega
  have hx : 512*t≤1000*x ∧ 1000*x≤512*t+999 := by unfold x;omega
  have ha := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<u)
    (by decide : 0<3) (m:=2) (by change 9*(3*u)<n;omega)
  have hb := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<u)
    (by decide : 0<3) (m:=3) (by change 27*(3*u)<n;omega)
  have he := h.repeat_odd (by omega : 1<d) (by decide : 0<55) (by decide) (m:=1)
    (by change 2*(56*d)≤74*t+d;omega) hn
  rw [Nat.pow_one] at he
  have hc := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hu.1))
    (Nat.le_trans ha (term_mono (by change 9*(3*u)≤17*v;omega)))
  have hi := h.row (by decide : 0<2) (by decide : 0<17) (by omega : 1<v)
    (.inr (by decide)) (by omega)
  have hj := h.row (by decide : 0<2) (by decide : 0<35) (by omega : 1<w)
    (.inr (by decide)) (by omega)
  have hk := h.row (by decide : 0<2) (by decide : 0<71) (by omega : 1<x)
    (.inr (by decide)) (by omega)
  have h₁ := Nat.mul_le_mul hi hc
  rw [quot] at h₁
  have h₂ := Nat.mul_le_mul hj (Nat.le_trans h₁ (term_mono (by omega : 2*(17*v)≤35*w)))
  rw [quot] at h₂
  have h₃ := Nat.mul_le_mul hk (Nat.le_trans h₂ (term_mono (by omega : 2*(35*w)≤71*x)))
  rw [quot] at h₃
  simp only [Nat.mul_assoc]
  exact ⟨Nat.le_trans h₃ (term_mono (by omega)), Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hu.1))
      (Nat.le_trans hb (term_mono (by change 27*(3*u)≤55*d;omega))))) he⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.off_wide_pack
