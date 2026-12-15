import A211384DilationSurplus
import A211384DilationExchange

/-!
# Two independent failures of divisibility in consecutive columns
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {i x y z d e g P : ℕ}

structure FirstRow (i x P : ℕ) : Prop where
  base : 3 ≤ i
  small : i < x
  level : 1 < P
  step : incrementAt x ∣ P
  low : mult i x*P<a i
  prior : ∀ j, 0<j → j < i → a j ≤ mult j x*P

theorem LightPair.first_row (h : LightPair x y) (ho : y≤x) :
    ∃ i, i < y ∧ FirstRow i x (incrementAt x*incrementAt y) := by
  let P := incrementAt x*incrementAt y
  have hP : 1<P := h.jump
  have hx := h.left
  have hy := h.right
  have h₀ := fast_prior (show 0<x-1 by omega) (by omega) (show y-1<y by omega)
    hy ho le_rfl h.jump h.small
  have h₁ : ∃ i, 0 < i ∧ mult i x*P<a i := ⟨y-1,by omega,h₀⟩
  let i := Nat.find h₁
  obtain ⟨hi,hl⟩ := Nat.find_spec h₁
  change 0 < i at hi
  change mult i x*P<a i at hl
  have h₂ : i≤y-1 := Nat.find_min' h₁ ⟨by omega,h₀⟩
  have h₃ : 3 ≤ i := by
    have h₄ := Nat.mul_le_mul (mult_lower (show 0<x by omega) i) hP
    change i*2 ≤ mult i x*P at h₄
    by_contra! hs
    have ha : a i ≤ 2*i := by
      rcases (show i=1 ∨ i=2 by omega) with he|he <;> rw [he] <;> decide
    omega
  refine ⟨i,by omega,h₃,by omega,hP,dvd_mul_right ..,hl,?_⟩
  intro j hj hj'
  exact le_of_not_gt fun hh => Nat.find_min h₁ hj' ⟨hj,hh⟩

theorem FirstRow.increases (h : FirstRow i x P) :
    mult i (x-1)<mult i x := by
  have hi := h.base
  have hx := h.small
  have hp := h.level
  exact gap_step (by omega) (by omega)
    ((Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega : 0<P) h.step)).trans_lt h.low)

theorem FirstRow.fast (h : FirstRow i x P) : FastRise i x P := by
  have hi := h.base
  have hx := h.small
  have h₀ := h.prior (i-1) (by omega) (by omega)
  have h₁ := predecessor_order (by omega : 2 ≤ i) hx.le
  have h₂ := h.increases
  have h₃ := Nat.mul_le_mul_right P (show mult (i-1) x+2≤mult i x by omega)
  rw [add_mul] at h₃
  have := h.low
  exact ⟨by omega,h₀,h.low,h₁,h₂,by omega⟩

def common (x : ℕ) := (a x).gcd (a (x-1))

theorem FirstRow.column (h : FirstRow i x P) (hz : z=x ∨ z=x-1) :
    (mult i z*P<a i) ∧ ∃ d, Surplus d i z (common x) P := by
  have hi := h.base
  have hx := h.small
  have hp := h.level
  have hg : common x∣a z := by
    rcases hz with rfl|rfl
    · exact Nat.gcd_dvd_left ..
    exact Nat.gcd_dvd_right ..
  have hg' : common x∣P :=
    (Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)).trans h.step
  have hu : mult i z*P<a i := by
    rcases hz with rfl|rfl
    · exact h.low
    exact (Nat.mul_le_mul_right _ h.increases.le).trans_lt h.low
  refine ⟨hu,first_surplus hi (by omega) hg hg' hp ?_ hu⟩
  intro j hj hj'
  apply (h.prior (j-1) (by omega) (by omega)).trans_lt
  apply Nat.mul_lt_mul_of_pos_right _ (by omega)
  rcases hz with rfl|rfl
  · exact mult_increasing (by omega) (by omega)
  exact predecessor_order hj (by omega)

theorem FirstRow.twin (h : FirstRow i x P) :
    ∃ d e p q : ℕ, Surplus d i x (common x) P ∧ Surplus e i (x-1) (common x) P ∧
      p.Prime ∧ q.Prime ∧ p≠q ∧ p∣a d/M d ∧ q∣a e/M e ∧
      p∣a x/common x ∧ q∣a (x-1)/common x ∧
      mult (i/d) (d*x)*(a d+M d)<a i ∧
      mult (i/e) (e*(x-1))*(a e+M e)<a i := by
  have hi := h.base
  have hx := h.small
  obtain ⟨hu,d,hd⟩ := h.column (.inl rfl)
  obtain ⟨hv,e,he⟩ := h.column (.inr rfl)
  obtain ⟨p,hp,hpd,hpx⟩ := hd.prime
  obtain ⟨q,hq,hqe,hqx⟩ := he.prime
  have h₀ := hd.amplified (by omega) hu
  have h₁ := he.amplified (by omega) hv
  rw [←mult_eq,Nat.div_mul_cancel hd.divides] at h₀
  rw [←mult_eq,Nat.div_mul_cancel he.divides] at h₁
  refine ⟨d,e,p,q,hd,he,hp,hq,?_,hpd,hqe,hpx,hqx,h₀,h₁⟩
  rintro rfl
  have hg : 0<common x := Nat.gcd_pos_of_pos_left _ (pos _ (by omega))
  have hc := Nat.coprime_div_gcd_div_gcd hg
  exact hp.ne_one ((Nat.Coprime.coprime_dvd_left hpx hc).eq_one_of_dvd hqx)

end A211384Global
#print axioms A211384Global.LightPair.first_row
#print axioms A211384Global.FirstRow.fast
#print axioms A211384Global.FirstRow.twin
