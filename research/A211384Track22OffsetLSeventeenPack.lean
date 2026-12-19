import A211384Track22OffsetLSeventeenHigh

/-!
# Four disjoint copies in the seventeenfold row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_seventeen_pack (h : Prior n) (ht : 10000≤t) (hn : 34*t<n)
    (hk : Q 2 (17*t)≤b) :
    (Q 2 ((t+1)/2)*Q 2 ((t+1)/2))*(Q 2 ((t+1)/2)*Q 3 ((t+2)/3))≤b*Q 17 t := by
  let d := (t+1)/2
  let v := (t+2)/3
  have hd : t≤2*d ∧ 2*d≤t+1 := by unfold d;omega
  have hv : t≤3*v ∧ 3*v≤t+2 := by unfold v;omega
  have ha := h.row (by decide : 0<3) (by decide : 0<3) (by omega : 1<v) (.inl (by decide))
    (by omega)
  have hb := Nat.mul_le_mul ha (term_mono hv.1)
  rw [quot] at hb
  have hc := h.repeat_odd (by omega : 1<d) (by decide : 0<7) (by decide) (v:=34*t)
    (m:=3) (by change 8*_≤_;omega) hn
  have hh := Nat.mul_le_mul_right (a (17*t)) hk
  rw [quot,←Nat.mul_assoc 2 17] at hh
  have he := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hb
    (term_mono (by omega : 3*(3*v)≤7*d)))) hc
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  rw [Nat.mul_assoc _ (Q 17 t),quot]
  rw [Nat.pow_succ _ 2,Nat.pow_two] at he
  apply Nat.le_trans (Nat.le_of_eq (by change (Q 2 d*Q 2 d)*(Q 2 d*Q 3 v)*a t=_;ac_rfl))
    (Nat.le_trans he hh)

theorem Prior.off_seventeen_payment (h : Prior n) (hx : 10000≤x) (hi : 1<i)
    (hy : 6*x≤y) (hz : 6*y+100≤z) (hu : 2*z+100≤17*y)
    (hv : 1000*i≤z) (ht : 6000*z≤t) (hn : 34*t<n)
    (hc : Q 2 x≤b) (he : Q 2 y≤b) (hf : Q 2 z≤b) (hg : Q 2 (17*y)≤b)
    (hh : Q 2 (17*z)≤b) (hj : Q 2 t≤b) (hk : Q 2 (17*t)≤b) :
    Q 17 z*(Q 17 y*(Q 17 x*Q 2 i))≤b^14*Q 17 t := by
  have h₁ := h.off_seventeen_first (by omega) hi hy (by omega : 6*y≤z) (by omega)
    hv (by omega : 1000*z≤t) (by omega) hc hf hg hh hj
  have h₂ := h.off_seventeen_middle (by omega) hz hu (by omega : 1000*z≤t) (by omega)
    he hf hg hh hj
  have h₃ := h.off_seventeen_last (by omega) ht (by omega) hf hj
  have h₄ := h.off_seventeen_pack (by omega) hn hk
  have h₅ := Nat.mul_le_mul h₃ (Nat.mul_le_mul h₂ h₁)
  rw [Nat.mul_mul_mul_comm (b^5),Nat.mul_mul_mul_comm (b^3),←Nat.pow_add,←Nat.pow_add] at h₅
  rw [Nat.pow_succ b 13,Nat.mul_assoc]
  exact Nat.le_trans h₅ (Nat.mul_le_mul_left _ h₄)

theorem Prior.off_seventeen_cost (h : Prior n) (hx : 10000≤x) (hi : 1<i)
    (hy : 6*x≤y) (hz : 6*y+100≤z) (hu : 2*z+100≤17*y)
    (hv : 1000*i≤z) (ht : 6000*z≤t) (hn : 34*t<n)
    (hc : Q 2 x≤b) (he : Q 2 y≤b) (hf : Q 2 z≤b) (hg : Q 2 (17*y)≤b)
    (hh : Q 2 (17*z)≤b) (hj : Q 2 t≤b) (hk : Q 2 (17*t)≤b)
    (hm : Q 17 t≤b*(Q 17 z*(Q 17 y*Q 17 x))) :
    Q 2 i≤b^15 := by
  have ha := h.off_seventeen_payment hx hi hy hz hu hv ht hn hc he hf hg hh hj hk
  have hb := Nat.mul_le_mul_right (Q 2 i) hm
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (Q 17 t)] at hb
  apply Nat.le_of_mul_le_mul_right _ (q_pos (by decide : 0<17) (by omega : 0<t))
  rw [Nat.pow_succ' (n:=14),Nat.mul_assoc]
  exact Nat.le_trans hb (Nat.mul_le_mul_left _ ha)

end A211384Rounding
#print axioms A211384Rounding.Prior.off_seventeen_pack
#print axioms A211384Rounding.Prior.off_seventeen_payment
#print axioms A211384Rounding.Prior.off_seventeen_cost
