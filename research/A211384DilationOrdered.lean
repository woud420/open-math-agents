import A211384DilationBudget

/-!
# A sharp integer test using only the terms through the larger index
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {i x y z P w q r : ℕ}

def afterMult (w q : ℕ) := (w/q+1)*q

theorem afterMult_le (hw : w<r) (hr : q∣r) : afterMult w q≤r := by
  have hq := Nat.pos_of_dvd_of_pos hr (show 0<r by omega)
  obtain ⟨k,hk⟩ := hr
  rw [hk,mul_comm] at hw ⊢
  exact Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul hq).mpr hw)

def columnStep (j z P : ℕ) := missing (a j) (a z)*P

theorem columnStep_dvd (hi : 0 < i) (z P : ℕ) : columnStep i z P∣mult i z*P := by
  apply Nat.mul_dvd_mul_right
  apply (lift_iff (pos _ hi)).mp
  rw [mul_comm,←mult_eq]
  exact term_dvd (dvd_mul_right ..)

def rowFloor (i x P : ℕ) :=
  let A := afterMult (a (i-1)-1) (columnStep (i-1) x P)
  let V := afterMult A (columnStep i (x-1) P)
  afterMult V (columnStep i x P)

theorem FirstRow.ordered (h : FirstRow i x P) : rowFloor i x P<a i := by
  have hi := h.base
  have hx := h.small
  have hp := h.level
  have h₀ := h.prior (i-1) (by omega) (by omega)
  have h₁ := pos _ (by omega : 0 < i-1)
  have h₂ := Nat.mul_lt_mul_of_pos_right (predecessor_order (by omega : 2 ≤ i) hx.le)
    (show 0<P by omega)
  have h₃ := Nat.mul_lt_mul_of_pos_right h.increases (show 0<P by omega)
  refine (afterMult_le ?_ (columnStep_dvd (by omega) _ _)).trans_lt h.low
  refine (afterMult_le ?_ (columnStep_dvd (by omega) _ _)).trans_lt h₃
  exact (afterMult_le (by omega) (columnStep_dvd (by omega) _ _)).trans_lt h₂

def RowObstruction (i x P : ℕ) : Prop :=
  let A := a i
  let B := A/M i
  let D := remainder i x P
  let J := incrementAt i
  let R := overlap i x x P
  let S := overlap i x (x-1) P
  rowFloor i x P<A ∧ B<R ∧ B<S ∧
    P+D*P<J ∧ A≤(J-P-D*P)*R ∧ A≤(J-P)*S ∧
    A*A.gcd P*D≤(J-P-D*P)*(J-P) ∧
    ∃ d e, 2≤d ∧ 2≤e ∧ d∣i ∧ e∣i ∧ 2*d ≤ i ∧ 2*e ≤ i ∧
      ¬(a d).gcd (a x)∣P ∧ ¬(a e).gcd (a (x-1))∣P ∧
      1<(a d/M d).gcd (a x/common x) ∧ 1<(a e/M e).gcd (a (x-1)/common x)

private theorem nontrivial {A B q : ℕ} (ha : 0<A) (hq : q.Prime)
    (h₀ : q∣A) (h₁ : q∣B) : 1<A.gcd B :=
  hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha) (Nat.dvd_gcd h₀ h₁))

theorem FirstRow.obstruction (h : FirstRow i x P) : RowObstruction i x P := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h.budget
  obtain ⟨d,e,p,q,hd,he,hp,hq,_,hpd,hqe,hpx,hqx,_⟩ := h.twin
  have h₄ : ∀ k, 2≤k → 0<a k/M k := by
    intro k hk
    have ha := pos _ (by omega : 0<k)
    exact Nat.div_pos (Nat.le_of_dvd ha (all_mod_dvd k)) (all_mod_pos (by omega))
  exact ⟨h.ordered,(h.overlap_floor (.inl rfl)).2.2,(h.overlap_floor (.inr rfl)).2.2,
    h₀,h₁,h₂,h₃,d,e,hd.base,he.base,hd.divides,he.divides,hd.half,he.half,
    hd.missing_factor,he.missing_factor,nontrivial (h₄ _ hd.base) hp hpd hpx,
    nontrivial (h₄ _ he.base) hq hqe hqx⟩

theorem LightPair.obstruction (h : LightPair x y) (ho : y≤x) :
    ∃ i, 3 ≤ i ∧ i<y ∧ RowObstruction i x (incrementAt x*incrementAt y) := by
  obtain ⟨i,hi,hr⟩ := h.first_row ho
  exact ⟨i,hr.base,hi,hr.obstruction⟩

end A211384Global
#print axioms A211384Global.FirstRow.ordered
#print axioms A211384Global.LightPair.obstruction
