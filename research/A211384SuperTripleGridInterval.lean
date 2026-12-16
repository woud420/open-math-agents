import A211384SuperTripleGridNear

/-!
# Uniform power comparisons at an interval of logarithmic indices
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


variable {A H : ℕ}

theorem log_multiple (hp : 0<p) (ht : t≤H) (hh : H≤Nat.log 3 p) :
    3^(Nat.log 3 p-H)*t ≤ p := by
  have h : t≤3^H := ht.trans (Nat.lt_pow_self (by decide : 1<3)).le
  exact (Nat.mul_le_mul_left _ h).trans
    (by rw [←pow_add,Nat.sub_add_cancel hh];exact Nat.pow_log_le_self _ hp.ne')

theorem Q_le (h : A * R i ≤ (3*(A:ℝ)+1) * R k) :
    Q 3 (3^i)^A ≤ Q 3 (3^k)^(3*A+1) := by
  have h₁ (j : ℕ) : 0<Q 3 (3^j) := Nat.pos_of_mul_pos_right (b:=a (3^j))
    (by rw [mul_Q];exact apos (by positivity))
  have h₂ (j m : ℕ) : L (Q 3 (3^j)^m) = m * R j := by
    rw [←L_Q]
    unfold L
    rw [Nat.cast_pow,Real.log_pow]
  apply L_le (Nat.pow_pos (h₁ _)) (Nat.pow_pos (h₁ _))
  rw [h₂,h₂]
  push_cast
  exact h

/-- All offsets H from T to a fixed fraction of log₃ p must satisfy the
same near-cubic bound at k = ⌊log₃ q⌋ - H. -/
def Interval (p q T A : ℕ) : Prop :=
  ∀ H, T≤H → (3*A+1)*(4*H+10)+H≤Nat.log 3 p →
    Q 3 (3^(2*(Nat.log 3 q-H)))^A ≤ Q 3 (3^(Nat.log 3 q-H))^(3*A+1)

theorem interval :
    ∃ T, ∀ D G : ℕ, 0<D → 0<G → ∀ᶠ p : ℕ in atTop, ∀ q r : ℕ,
      p≤q → q≤r → p.Prime → q.Prime → r.Prime →
      a (2*(p*q*r)) ≤ G*M (p*q*r) → Profile (2*(p*q*r)) D → ∀ A, Interval p q T A := by
  obtain ⟨T,ht⟩ := adapted
  refine ⟨T,fun D G hD hg => ?_⟩
  obtain ⟨t,hd,hs⟩ := slope_seed D
  obtain ⟨s,hs'⟩ := eventually_atTop.mp (R_far (L G + 3*allowance D))
  filter_upwards [eventually_ge_atTop (3^(2*(s+t+1)))] with p hp₀ q r hpq hqr hp hq hr ha h A H hT hH
  let m := Nat.log 3 p-H
  let k := Nat.log 3 q-H
  have hm' := Nat.le_log_of_pow_le (by decide : 1<3) hp₀
  have hl : m≤k := Nat.sub_le_sub_right (Nat.log_mono_right hpq) H
  have hm : 4*H+10 ≤ m := by
    have h := Nat.le_mul_of_pos_left (4*H+10) (by omega : 0<3*A+1)
    unfold m
    omega
  have hm₁ : s+t+1≤m := by unfold m at *;omega
  have h₁ : 3^m*T ≤ p := log_multiple hp.pos hT (by omega)
  have h₂ : 3^k*T ≤ q := log_multiple hq.pos hT (by have := Nat.log_mono_right (b:=3) hpq;omega)
  obtain ⟨x,y,z,hx,hy,hz,hw⟩ :=
    ht p q r (3^m) (3^k) hp.pos hq.pos hr.pos (by positivity) (by positivity) hqr h₁ h₂
  have h₃ : 3^(2*k+m)<2*(p*q*r) := by
    have h' := Nat.le_mul_of_pos_right (3^(2*k+m)) (Nat.mul_pos (Nat.mul_pos hx.pos hy.pos) hz.pos)
    apply h'.trans_lt
    rw [show 2*k+m=m+k+k by omega,pow_add,pow_add]
    convert hw.top using 1
    ring
  have h₄ : 2*p≤3^(m+(H+2)) :=
    (index_upper p).trans (Nat.pow_le_pow_right (by decide) (by unfold m;omega))
  have h₅ : 2*q≤3^(k+(H+2)) :=
    (index_upper q).trans (Nat.pow_le_pow_right (by decide) (by unfold k;omega))
  have h₆ : 3^k≤q := (Nat.pow_le_pow_right (by decide) (Nat.sub_le (Nat.log 3 q) H)).trans
    (Nat.pow_log_le_self _ hq.pos.ne')
  have h₇ := h.payment hD hg hp hq hr ha hx hy hz hw (hs' (2*k) (by omega)).le
  have h₈ : (3*A+1)*(4*(H+2)+2)≤m := by
    rw [show 4*(H+2)+2=4*H+10 by omega]
    unfold m
    omega
  exact Q_le (h.cubic hD hd hs (by omega) (by omega) hl (by omega) h₃ h₄ hp.pos h₆ h₅ h₈ h₇)

theorem interval_drop :
    ∃ T, ∀ D : ℕ, 0<D → ∀ᶠ p : ℕ in atTop, ∀ q r : ℕ,
      p≤q → q≤r → p.Prime → q.Prime → r.Prime →
      Q 2 (p*q*r)=2 → 2<Q 2 (p*q*r-1) →
      (∀ A, Interval p q T A) ∨
      ∃ u v w d, Scale u ∧ Scale v ∧ Scale w ∧ factors d ∧ D≤d ∧ u*v*w*d<2*(p*q*r) ∧
        ¬Third u v w d 1 := by
  obtain ⟨T,h⟩ := interval
  refine ⟨T,fun D hD => ?_⟩
  filter_upwards [h D 4 hD (by decide)] with p h q r hpq hqr hp hq hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  have ha := two_m (by omega) hv hw
  by_cases hf : Profile (2*(p*q*r)) D
  · exact .inl (h q r hpq hqr hp hq hr ha hf)
  unfold Profile at hf
  push Not at hf
  exact .inr hf

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.interval
#print axioms SuperGrowth.Triple.Uniform.Grid.interval_drop
