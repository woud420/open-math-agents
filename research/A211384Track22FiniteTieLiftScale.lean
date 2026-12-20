import A211384Track22FiniteTieLift

/-!
# Combining polynomial charges with as many earlier quotients as there are deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_lift_repeat (h : Prior n) (hb : 0<b) (ho : ¬2∣b)
    (hm : 1<m) (hc : 0<c) (hl : b^t*(c*m)<n) :
    Q b m^t*a (c*m)≤a (b^t*(c*m)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [@Nat.pow_succ' b t,Nat.mul_assoc b] at hl
    have hh := Nat.le_mul_of_pos_left (b^t*(c*m)) hb
    have hs := h.row hb (Nat.mul_pos (Nat.pow_pos hb (n:=t)) hc)
      hm (.inl ho) (by rwa [Nat.mul_assoc])
    rw [Nat.mul_assoc] at hs
    rw [Nat.pow_succ',@Nat.pow_succ' b t,Nat.mul_assoc b,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul hs (ih (by omega))) (Nat.le_of_eq (quot ..))

theorem tie_lift_interval (hx : 0<x) :
    ∃ w, 0<w ∧ w^12≤x ∧ x≤(2*w)^12 := by
  obtain ⟨j,hj,hj'⟩ := least_of_exists (P:=fun i=>x< i^12)
    ⟨x+1,Nat.lt_of_lt_of_le (by omega : x<x+1)
      (Nat.le_self_pow (by decide : (12:Nat)≠0) _)⟩
  have h₁ : 1<j := by
    by_contra! hv
    have := Nat.pow_le_pow_left hv 12
    rw [Nat.one_pow] at this
    omega
  refine ⟨j-1,by omega,Nat.le_of_not_lt (hj' _ (by omega)),?_⟩
  exact Nat.le_trans (Nat.le_of_lt hj) (Nat.pow_le_pow_left (by omega) _)

theorem tie_lift_growth (k : Nat) :
    ∃ u, ∀ n x w b t m v y, Prior n → u≤w → w^12≤x → x≤(2*w)^12 →
      0<b → ¬2∣b → 1<m → m≤w → b^t≤w → 0<y → x*y^3≤(2*v)^3 → v<n →
      3*x^k*(Q b m)^t*a y≤a v := by
  obtain ⟨u,hu⟩ := ratio_cube (3*2^(12*k)) (12*k)
  refine ⟨u+8,?_⟩
  intro n x w b t m v y h hw h₁ h₂ hb ho hm hm' ht hy he hn
  let c := y/m+1
  have hc : 0<c := Nat.succ_pos _
  have hv : y≤c*m := Nat.le_of_lt (greedy_above (x:=y) (by omega : 0<m))
  have hh : c*m≤2*w*y := by
    have h₃ := Nat.div_mul_le_self y m
    have h₄ := Nat.le_mul_of_pos_right w hy
    have h₅ := Nat.le_mul_of_pos_left y (by omega : 0<w)
    unfold c
    rw [Nat.succ_mul,Nat.mul_assoc]
    omega
  have h₆ := Nat.mul_le_mul ht hh
  have h₇ : w*(b^t*(c*m))^3≤(2*v)^3 := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₆ _))
    rw [show w*(w*(2*w*y))^3=8*w^7*y^3 by ring]
    apply Nat.le_trans _ he
    apply Nat.mul_le_mul_right
    apply Nat.le_trans _ h₁
    rw [show w^12=w^5*w^7 by ring]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 8≤2^5)
      (Nat.pow_le_pow_left (by omega) _))
  have h₈ : b^t*(c*m)≤v := by
    by_contra! hj
    have hw' : 8≤w := by omega
    have hs := Nat.pow_lt_pow_left hj (by decide : 3≠0)
    rw [Nat.mul_pow 2 v] at h₇
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ hw') h₇)
      (Nat.mul_lt_mul_of_pos_left hs (by decide : 0<8))
  have h₉ := h.tie_lift_repeat hb ho hm hc (by omega : b^t*(c*m)<n)
  have hs := hu n w v _ h (Nat.mul_pos (Nat.pow_pos hb) (Nat.mul_pos hc (by omega)))
    (by omega) h₇ hn
  have ha := Nat.pow_le_pow_left h₂ k
  rw [←Nat.pow_mul,Nat.mul_pow] at ha
  rw [Nat.mul_assoc (3*x^k)]
  apply Nat.le_trans _ hs
  rw [Nat.mul_assoc 3 (2^(12*k))]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha)
    (Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hv)) h₉)

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_lift_repeat
#print axioms A211384Rounding.tie_lift_interval
#print axioms A211384Rounding.tie_lift_growth
