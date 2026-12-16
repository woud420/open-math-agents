import A211384Jump17
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y k C : ℕ}

/-- One unit of this loss is a strict relative comparison, since both
denominators are positive. The two triples have at most one even entry each. -/
def EarlierRatio (p q r C : ℕ) : Prop :=
  ∃ k x y z, (k=2 ∨ k=3) ∧ Window p q r k x y z ∧ k*p*r<p*q*r ∧
    y≤2*r ∧ RatioLoss p q r k x y z C

theorem relative (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp₀ : 3≤p)
    (h : p<q) (h' : q<r) (h₀ : p≠3 ∨ q≠7)
    (hv : mult 2 (p*q*r)=2) (hc : 48*C^2≤ mult 2 (3*r/2)) :
    EarlierRatio p q r C := by
  have hr₀ := large_r hp hq hr h h' hv
  have hk (k : ℕ) (hk : k≤3) : k*p*r<p*q*r := by
    apply Nat.mul_lt_mul_of_pos_right _ hr.pos
    rw [mul_comm k]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
  obtain ⟨x,y,z,hw,hy⟩ := two_shift hp hq hp₀ h hr₀
  obtain ⟨u,v,w,hw',hw₀⟩ := three_shift hp hq hp₀ h hr₀ h₀
  by_contra hno
  have h₁ := sharpen_row hp.pos hq.pos hr.pos (by decide) hw hv
    (C:=C) (fun hh => hno ⟨2,x,y,z,.inl rfl,hw,hk 2 (by decide),by omega,hh⟩)
  have h₂ := sharpen_row hp.pos hq.pos hr.pos (by decide) hw' hv
    (C:=C) (fun hh => hno ⟨3,u,v,w,.inr rfl,hw',hk 3 (by decide),hw₀,hh⟩)
  rw [show a 2=3 by decide] at h₁
  rw [show a 3=4 by decide] at h₂
  have h₃ := h₁.trans_le (Nat.mul_le_mul_left _ (increasing.monotone (show y≤3*r/2 by omega)))
  have h₄ := h₂.trans_le (Nat.mul_le_mul_left _ ((increasing.monotone hw₀).trans h₃.le))
  have h₅ := Nat.mul_le_mul_right (a (3*r/2)) hc
  rw [←mult_eq] at h₅
  exact h₄.not_ge ((show _ = 48*C^2 * a (3*r/2) by ring).trans_le
    (h₅.trans (increasing.monotone (show 2*(3*r/2)≤3*r by omega))))

theorem ratio_or_decrease (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp₀ : 3≤p)
    (h : p<q) (h' : q<r) (hv : mult 2 (p*q*r)=2) :
    Decrease (2*(p*q*r)) ∨ EarlierRatio p q r (if 8000≤r then 37837 else
      if 334≤r then 3 else 1) := by
  by_cases he : Decrease (2*(p*q*r))
  · exact .inl he
  right
  have h₀ : p≠3 ∨ q≠7 := by
    by_contra! h₀
    exact he (family hp hq hr h hv (.inr (.inl ⟨h₀.1,by omega⟩)))
  apply relative hp hq hr hp₀ h h' h₀ hv
  have hr₀ := large_r hp hq hr h h' hv
  have hl : 2*(3*r/2)<2*(p*q*r) := by
    have := Nat.mul_le_mul_right r (Nat.mul_le_mul hp.two_le hq.two_le)
    omega
  split
  · exact le_trans (by decide) (high_double he (by omega) hl)
  split
  · exact le_trans (by decide) (double_floor (small he) (by omega) hl)
  have hh := middle_seed (d:=3*r/2) (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (pos _ (by omega : 0<3*r/2))
  rw [←mult_eq]
  exact (Nat.mul_le_mul_right _ (show 48*1^2≤96 by decide)).trans hh.le

/-- When the new ratio is at least one, the new comparison is strict.
Otherwise the preceding term violates the global lower bound of one. -/
def Smaller (p q r x y z C : ℕ) : Prop :=
  C * amount x y z * pairs p q r < amount p q r * pairs x y z

theorem split_loss (h : RatioLoss p q r k x y z C) :
    ¬Balanced x y z ∨ Smaller p q r k p r C := by
  by_cases hb : Balanced x y z
  · right
    unfold RatioLoss at h
    apply Nat.lt_of_mul_lt_mul_right (a:=pairs x y z)
    calc
      _ = C * (amount k p r * pairs x y z) * pairs p q r := by ring
      _ ≤ C * (amount k p r * amount x y z) * pairs p q r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb))
      _ < amount p q r * (pairs k p r * pairs x y z) := h
      _ = _ := by ring
  exact .inl hb

end A211384Jump17
#print axioms A211384Jump17.relative
#print axioms A211384Jump17.ratio_or_decrease
#print axioms A211384Jump17.split_loss
