import A211384SuperTripleGridStrict

/-!
# The exact geometric progression exception
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k D : ℕ}


variable {w X Y Z i j : ℕ}


/-- Pure tripling quotients eventually form a geometric progression. -/
def Rigid : Prop := ∃ i c : ℕ, 1<c ∧ ∀ j, i≤j → Q 3 (3^(j+1)) = c * Q 3 (3^j)

theorem rational_step {g : ℕ → ℕ} (hg : 0<g i) (he : ∀ j, i≤j → g (j+1)*g i=g (i+1)*g j) :
    ∃ c : ℕ, ∀ j, i≤j → g (j+1)=c*g j := by
  let d := (g i).gcd (g (i+1))
  let u := g i/d
  let v := g (i+1)/d
  have hd : 0<d := Nat.gcd_pos_of_pos_left _ hg
  have hu : u*d=g i := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hv : v*d=g (i+1) := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have huv : u.Coprime v := Nat.coprime_div_gcd_div_gcd hd
  have h₀ (j : ℕ) (hj : i≤j) : g (j+1)*u=v*g j := by
    apply Nat.eq_of_mul_eq_mul_right hd
    rw [mul_assoc,hu,mul_right_comm v,hv]
    exact he j hj
  have h₁ (k : ℕ) : g (i+k)*u^k=v^k*g i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',←Nat.add_assoc,←mul_assoc,h₀ _ (by omega),mul_assoc,ih,mul_assoc]
  have h₂ := h₁ (g i)
  have h₃ : u^(g i)∣g i := (huv.pow _ _).dvd_of_dvd_mul_left
    (by rw [←h₂];exact dvd_mul_left ..)
  have h₄ : u≤1 := le_of_not_gt fun ht => (Nat.lt_pow_self ht).not_ge (Nat.le_of_dvd hg h₃)
  have h₅ : u=1 := by
    have h := Nat.pos_of_mul_pos_right (by omega : 0<u*d)
    omega
  exact ⟨v,fun j hj => by simpa [h₅] using h₀ j hj⟩

theorem rigid_of_flat (he : ∀ j, i≤j → U j=0) : Rigid := by
  have h₀ : ∀ j, i≤j → S j = S i := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (sub_eq_zero.mp (he _ hj)).trans ih
  have h₁ : ∀ j, i≤j → Q 3 (3^(j+1))*Q 3 (3^i) = Q 3 (3^(i+1))*Q 3 (3^j) := by
    intro j hj
    have hp := Nat.mul_pos (Grid_Q_pos (j+1)) (Grid_Q_pos i)
    have hq := Nat.mul_pos (Grid_Q_pos (i+1)) (Grid_Q_pos j)
    have hl : L (Q 3 (3^(j+1))*Q 3 (3^i)) = L (Q 3 (3^(i+1))*Q 3 (3^j)) := by
      rw [L_mul (Grid_Q_pos _) (Grid_Q_pos _),L_mul (Grid_Q_pos _) (Grid_Q_pos _)]
      simp only [L_Q]
      have h₂ := h₀ j hj
      unfold S at h₂
      linarith only [h₂]
    exact le_antisymm (L_le hp hq hl.le) (L_le hq hp hl.ge)
  obtain ⟨c,hc⟩ := rational_step (g:=fun i => Q 3 (3^i)) (Grid_Q_pos i) h₁
  refine ⟨i,c,?_,hc⟩
  by_contra! hh
  obtain ⟨j,hj,hj'⟩ := ((R_far (R i)).and (eventually_ge_atTop i)).exists
  have h₂ : Q 3 (3^j)≤Q 3 (3^i) := by
    clear hj
    induction j,hj' using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      exact (hc j hj).le.trans ((Nat.mul_le_mul hh ih).trans_eq (one_mul _))
  have h₃ := L_mono (Grid_Q_pos j) h₂
  rw [L_Q,L_Q] at h₃
  exact hj.not_ge h₃

theorem seed_or_rigid (i : ℕ) :
    Rigid ∨ ∃ j, i≤j ∧ U j ≠ 0 := by
  by_cases h : ∀ j, i≤j → U j=0
  · exact .inl (rigid_of_flat h)
  push Not at h
  exact .inr h

theorem negative (hD : 0<D) (hd : D≤3^i) (hu : U i<0) (ht : 3^(i+3)<N) :
    ¬Profile N D := by
  intro h
  have h₁ := h.rise hD hd (j:=1) (k:=1) ht
  unfold U S at hu
  linarith only [hu,h₁]

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.rigid_of_flat
#print axioms SuperGrowth.Triple.Uniform.Grid.negative
