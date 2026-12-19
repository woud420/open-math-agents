import A211384Track22OffsetLNineStart

/-!
# Fitting the two terminal quotients and two cubic quotients into ratio thirty eight
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_nine_last (h : Prior n) (hz : 10000≤z) (ht : 114*z≤t) (hn : 2*t<n)
    (hc : Q 2 z≤b) (hi : Q 2 (19*z)≤b) (hj : Q 2 t≤b) :
    Q 19 z≤b^4*(Q 2 ((t+1)/2)*Q 2 ((53*t+99)/100)) := by
  let y := (19*z+2)/3
  have hy : 19*z≤3*y ∧ 3*y≤19*z+2 := by unfold y;omega
  obtain ⟨k,hk,h₁,h₂⟩ := ceil_mul (by omega : 0<100*y) (by omega : 0<53*t)
  rw [Nat.mul_left_comm k 100] at h₁ h₂
  have ha := h.fo_compress (by omega : 1<y) (by decide : 0<3) hk (.inl (by decide))
    (by omega : (53*t+99)/100≤k*y) (by omega) (by omega : t≤2*((53*t+99)/100)) hn hj
  have hb := h.off_five_steps (by omega : 1<2*z) (by omega : 5<y)
    (by omega : 2*(19*z)≤t) hn hi hj
    (by omega) (by change y≤5*(2*z);omega : y≤5^(0+1)*(2*z))
  rw [Nat.pow_one] at hb
  have he := Nat.mul_le_mul_right (a z) hc
  rw [quot] at he
  have hh := Nat.mul_le_mul ha (Nat.le_trans hb (Nat.mul_le_mul_left _ he))
  rw [quot] at hh
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [quot]
  apply Nat.le_trans (term_mono hy.1)
  apply Nat.le_trans hh
  rw [show 4=(2+2:Nat) by decide,Nat.pow_add,Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

theorem Prior.off_nine_pack (h : Prior n) (ht : 10000≤t) (hn : 38*t<n)
    (hk : Q 2 (19*t)≤b) :
    (Q 2 ((t+1)/2)*Q 2 ((53*t+99)/100)) * (Q 3 ((t+2)/3)*Q 3 ((t+2)/3))≤
      b*Q 19 t := by
  let d := (t+1)/2
  let u := (53*t+99)/100
  let v := (t+2)/3
  have hd : t≤2*d ∧ 2*d≤t+1 := by unfold d;omega
  have hu : 53*t≤100*u ∧ 100*u≤53*t+99 := by unfold u;omega
  have hv : t≤3*v ∧ 3*v≤t+2 := by unfold v;omega
  have ha := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<v)
    (by decide : 0<3) (m:=2) (by change 9*(3*v)<n;omega)
  rw [Nat.pow_two (Q _ _)] at ha
  have hb := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hv.1)) ha
  have hc := h.row (by decide : 0<2) (by decide : 0<17) (by omega : 1<u)
    (.inr (by decide)) (by omega)
  have hh := Nat.mul_le_mul hc (Nat.le_trans hb (term_mono (by change 9*(3*v)≤17*u;omega)))
  rw [quot] at hh
  have he := h.row (by decide : 0<2) (by decide : 0<37) (by omega : 1<d)
    (.inr (by decide)) (by omega)
  have hi := Nat.mul_le_mul he (Nat.le_trans hh (term_mono (by omega : 2*(17*u)≤37*d)))
  rw [quot] at hi
  have hj := Nat.mul_le_mul_right (a (19*t)) hk
  rw [quot] at hj
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  rw [Nat.mul_assoc b,quot,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans hi (Nat.le_trans (term_mono (by omega)) hj)

end A211384Rounding
#print axioms A211384Rounding.Prior.off_nine_last
#print axioms A211384Rounding.Prior.off_nine_pack
