import A211384SuperTripleGridAdapt

/-!
# An absolute comparison between powers with no exceptional common factor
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


def index (p : ℕ) := Nat.log 3 p / 12

theorem index_large (n : ℕ) : ∀ᶠ p : ℕ in atTop, n≤ index p := by
  filter_upwards [eventually_ge_atTop (3^(12*n))] with p hp
  have h₀ := Nat.le_log_of_pow_le (by decide : 1<3) hp
  unfold index
  omega

theorem index_lower (hp : 0<p) : 3^(12*index p) ≤ p :=
  (Nat.pow_le_pow_right (by decide) (by unfold index;omega : 12*index p≤Nat.log 3 p)).trans
    (Nat.pow_log_le_self _ hp.ne')

theorem index_upper (p : ℕ) : 2*p≤3^(Nat.log 3 p+2) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1<3) p
  rw [pow_succ]
  omega

theorem index_multiple (hp : 0<p) (ht : t≤ index p) :
    3^(10*index p)*t ≤ p := by
  have h : t≤3^(2*index p) :=
    ht.trans ((show index p≤2*index p by omega).trans (Nat.lt_pow_self (by decide : 1<3)).le)
  exact (Nat.mul_le_mul_left _ h).trans
    (by rw [←pow_add,show 10*index p+2*index p = 12*index p by omega];exact index_lower hp)

theorem growth_ratio (hD : 0<D) (hg : 0<G) :
    ∀ᶠ p : ℕ in atTop, ∀ q r : ℕ, p≤q → q≤r → p.Prime → q.Prime → r.Prime →
      a (2*(p*q*r)) ≤ G*M (p*q*r) → Profile (2*(p*q*r)) D →
      R (20*index q) ≤ 17*R (13*index q) := by
  obtain ⟨t,hd,hs⟩ := slope_seed D
  obtain ⟨T,ht⟩ := adapted
  obtain ⟨s,hs'⟩ := eventually_atTop.mp (R_far (L G + 3*allowance D))
  filter_upwards [index_large (s+t+T+13)] with p hp₀ q r hpq hqr hp hq hr ha h
  let m := index p
  let k := index q
  have hm : s+t+T+13 ≤ m := hp₀
  have hl : m≤k := Nat.div_le_div_right (Nat.log_mono_right hpq)
  have h₁ : 3^m*T ≤ p :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : m≤10*index p))).trans
      (index_multiple hp.pos (by change T≤ m;omega))
  have h₂ : 3^(10*k)*T ≤ q := index_multiple hq.pos (by change T≤k;omega)
  obtain ⟨x,y,z,hx,hy,hz,hw⟩ :=
    ht p q r (3^m) (3^(10*k)) hp.pos hq.pos hr.pos (by positivity) (by positivity) hqr h₁ h₂
  have h₃ : 3^(20*k+m)<2*(p*q*r) := by
    have h' := Nat.le_mul_of_pos_right (3^(20*k+m)) (Nat.mul_pos (Nat.mul_pos hx.pos hy.pos) hz.pos)
    apply h'.trans_lt
    rw [show 20*k+m=m+10*k+10*k by omega,pow_add,pow_add]
    convert hw.top using 1
    ring
  have h₄ : 2*p≤3^(13*m) :=
    (index_upper p).trans (Nat.pow_le_pow_right (by decide) (by unfold m index at hm ⊢;omega))
  have h₅ := h.receipt hD hg hp hq hr ha hx hy hz hw (hs' (13*k) (by omega)).le
  exact h.ratios hd hs (by omega) (by omega) hl (by omega) h₃ h₄ hp.pos
    (Nat.pow_log_le_self 3 hq.pos.ne') (index_upper q) (by unfold index;omega)
    (by unfold index;omega) h₅

theorem L_Q (i : ℕ) : L (Q 3 (3^i)) = R i := by
  have h₀ : 0<Q 3 (3^i) := Nat.pos_of_mul_pos_right (b:=a (3^i))
    (by rw [mul_Q];exact apos (by positivity))
  unfold R F f
  rw [pow_succ',←mul_Q,L_mul h₀ (apos (by positivity)),add_sub_cancel_right]

theorem power (hD : 0<D) (hg : 0<G) :
    ∀ᶠ p : ℕ in atTop, ∀ q r : ℕ, p≤q → q≤r → p.Prime → q.Prime → r.Prime →
      a (2*(p*q*r)) ≤ G*M (p*q*r) →
      Q 3 (3^(20*index q)) ≤ Q 3 (3^(13*index q))^17 ∨
      ∃ u v w d, Scale u ∧ Scale v ∧ Scale w ∧ factors d ∧ D≤d ∧ u*v*w*d<2*(p*q*r) ∧
        ¬Third u v w d 1 := by
  filter_upwards [growth_ratio hD hg] with p h q r hpq hqr hp hq hr ha
  by_cases hf : Profile (2*(p*q*r)) D
  · have h₀ := h q r hpq hqr hp hq hr ha hf
    have h₁ (i : ℕ) : 0<Q 3 (3^i) := Nat.pos_of_mul_pos_right (b:=a (3^i))
      (by rw [mul_Q];exact apos (by positivity))
    left
    apply L_le (h₁ _) (Nat.pow_pos (h₁ _))
    rw [L_Q,show L ((Q 3 (3^(13*index q)))^17) = 17*L (Q 3 (3^(13*index q))) by
      unfold L;rw [Nat.cast_pow,Real.log_pow];push_cast;rfl,L_Q]
    exact h₀
  unfold Profile at hf
  push Not at hf
  exact .inr hf

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.growth_ratio
#print axioms SuperGrowth.Triple.Uniform.Grid.power
