import A211384SuperTripleDualSemi

/-!
# Exact doubling growth and quotient decreases on a whole interval

At every semiprime fall with bounded quotient and p<q≤2p, all
sufficiently large p have a uniform block [1.1p,1.4p]. For every
integer t there, Q₂(t) diverges and Q_t drops by any fixed factor
from every small base u≥2 to every x≥q with tx≤2pq. At primes in
the block the diagonal product has a bounded integral multiplier.
-/
namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
open PairWindow
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
variable {p q C B U u t x : ℕ}

theorem diagonal_cap (hp : p.Prime) (hq : q.Prime) (hl : 3≤p) (ho : p≤q)
    (hu : q≤2*p) (hv : Q 2 (p*q)≤C) (hw : Q 2 (p*q)<Q 2 (p*q-1)) :
    a q ≤ C^2*a p ∧ a (2*(p*q)) ≤ (C^2*a p)^2 := by
  have h₁ := (Plateau.square (hl.trans ho) hq).trans
    (increasing.monotone (show q^2≤2*(p*q) by rw [sq,←mul_assoc];exact Nat.mul_le_mul_right _ hu))
  have h₂ := (semi_cap hp hq hv hw).2
  rw [←mul_assoc (C^2)] at h₂
  have h₃ : a q ≤ C^2*a p := Nat.le_of_mul_le_mul_right
    (by rw [←sq];exact h₁.trans h₂) (apos hq.pos)
  exact ⟨h₃,h₂.trans (by rw [sq (C^2*a p)];exact Nat.mul_le_mul_left _ h₃)⟩

theorem diagonal_index (ho : p≤q) (hh : 5*t≤7*p) : t^2≤2*(p*q) := by
  nlinarith only [Nat.pow_le_pow_left hh 2,Nat.mul_le_mul_left p ho,Nat.zero_le (p*p)]

theorem diagonal_multiple (hp : p.Prime) (hq : q.Prime) (hl : 3≤p)
    (hv : Q 2 (p*q)≤C) (hw : Q 2 (p*q)<Q 2 (p*q-1))
    (ht : t.Prime) (hh : q<t) (hi : t^2≤2*(p*q)) (ho : p<q) :
    ∃ J, 0<J ∧ J<C^2 ∧ a (t*(t-1))=J*(a t*a (t-1)) ∧ Q 2 t∣J*a (t-1) := by
  have hc : (a t).Coprime (a (t-1)) := by
    rw [OMA.A211384.prime_increment _ (by omega) ht, Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  obtain ⟨J,hJ⟩ := hc.mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_right t (t-1))) (term_dvd (dvd_mul_left (t-1) t))
  rw [mul_comm _ J] at hJ
  have hh' := apos (Nat.mul_pos ht.pos (by omega : 0<t-1))
  have hd : a (2*t) ∣ a (t*(t-1)) := by
    have := ht.eq_two_or_odd
    rw [mul_comm 2]
    exact term_dvd (Nat.mul_dvd_mul_left t (by omega))
  rw [hJ,←mul_Q,mul_comm _ (a t),mul_left_comm J] at hd
  refine ⟨J,Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hJ;omega),?_,hJ,
    Nat.dvd_of_mul_dvd_mul_left (apos ht.pos) hd⟩
  have h₁ := Nat.mul_lt_mul_of_pos_left (show t-1<t by omega) ht.pos
  rw [←sq] at h₁
  have h₂ := (increasing (h₁.trans_le hi)).trans_le (semi_cap hp hq hv hw).2
  rw [hJ] at h₂
  exact Nat.lt_of_mul_lt_mul_right
    (h₂.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (increasing.monotone (by omega : p≤t)) (increasing.monotone (by omega : q≤t-1)))))

theorem wide (B C U : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q, p.Prime → q.Prime → p<q → q≤2*p →
    Q 2 (p*q)≤C → Q 2 (p*q)<Q 2 (p*q-1) →
    ∀ t, 11*p≤10*t → 5*t≤7*p → q<t ∧ B<Q 2 t ∧
      (∀ u, 2≤u → u≤U → ∀ x, q≤x → t*x≤2*(p*q) → B*Q t x<Q t u) ∧
      (t.Prime → ∃ J, 0<J ∧ J<C^2 ∧ a (t*(t-1))=J*(a t*a (t-1)) ∧
        Q 2 t∣J*a (t-1)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (prime_cell (by decide : 0<1405))
  filter_upwards [narrow_fall (by decide : 0<10) C,
    above_two (B*C^2) 11 5 (by decide) (by decide),
    above_two (B*C^2*a U) 11 5 (by decide) (by decide),eventually_ge_atTop 2000000,
    eventually_ge_atTop (1000*N)] with
    p h₀ h₁ h₂ hl hnext q hp hq ho hu hv hw t hl' hu'
  have h₃ := h₀ q hp hq ho.le hu hv hw
  have h₄ := diagonal_cap hp hq (by omega) ho.le hu hv hw
  have h₅ : a t ≤ C^2*a p := by
    obtain ⟨r,hr,hr₁,hr₂⟩ := hN (p/1000) (by omega)
    have hr₃ : r^2≤2*(p*q) := by
      have hs := Nat.pow_le_pow_left (show 1000*r ≤ 1406*p by omega) 2
      nlinarith only [hs,Nat.mul_le_mul_left p ho.le,Nat.zero_le (p*p)]
    have hr₄ := ((Plateau.square (by omega) hr).trans (increasing.monotone hr₃)).trans h₄.2
    apply (increasing.monotone (by omega : t≤r)).trans
    by_contra! hh
    exact hr₄.not_gt (Nat.pow_lt_pow_left hh (by decide : 2≠0))
  refine ⟨by omega,?_,?_,fun ht => diagonal_multiple hp hq (by omega) hv hw ht
    (by omega) (diagonal_index ho.le hu') ho⟩
  · by_contra! h
    have h₆ := Nat.mul_le_mul h h₅
    rw [mul_Q,←mul_assoc] at h₆
    exact (h₁ (2*t) (by omega)).not_ge h₆
  intro u h₆ h₇ x h₈ h₉
  have h₁₀ : Q t x ≤ C^2*a p := by
    apply Nat.le_of_mul_le_mul_right _ (apos (hq.pos.trans_le h₈))
    rw [mul_Q,mul_assoc]
    exact ((increasing.monotone h₉).trans (semi_cap hp hq hv hw).2).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (increasing.monotone h₈)))
  apply Nat.lt_of_mul_lt_mul_right (a:=a u)
  rw [mul_Q]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left B h₁₀) (increasing.monotone h₇)).trans_lt ?_
  rw [←mul_assoc B,mul_right_comm]
  apply (h₂ (2*t) (by omega)).trans_le
  rw [mul_comm 2]
  exact increasing.monotone (Nat.mul_le_mul_left _ h₆)

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.wide
