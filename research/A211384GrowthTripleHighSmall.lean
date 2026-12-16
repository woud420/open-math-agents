import A211384GrowthTripleHighCert

/-!
# Soundness of the three small windows
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}
variable {G C i j w : ℕ}

private theorem mini_window (hp : 0<p) (hr : 1<r)
    (ho : ¬2∣p) (he : ¬Decrease (2*(p*q*r))) (h : Bound (2*(p*q*r)) p q r G C)
    (hc : Mini p q l x y) :
    G*a (x*l*r) ≤ C*a (p*l*r) := by
  rw [←mul_assoc 2,←mul_assoc 2] at he h
  obtain ⟨hl,hx,hy,hh,h₁,h₂,h₃,_⟩ := hc
  exact interval he h hp hr hl hx hy (.inl ho) hh
    (Nat.mul_lt_mul_of_pos_right h₁ (by omega)) (Nat.mul_lt_mul_of_pos_right h₂ (by omega)) h₃

private theorem cert_windows (hp : 0<p) (hr : 1<r) (hq : q<37) (hn : 2500000<p*q*r)
    (ho : ¬2∣p) (he : ¬Decrease (2*(p*q*r))) (h : Bound (2*(p*q*r)) p q r G C)
    (hg : 0<G) (hc : Cert p q i j k x y z u v w) :
    2^128 * G^3 < C^3 := by
  obtain ⟨h₁,h₂,h₃,hi,hij,hjk,hik⟩ := hc
  have hb := h₃.2.2.2.2.2.2.2
  have h₄ : 48000 ≤ p*r := by
    have h₅ := Nat.mul_le_mul_left (p*r) hq.le
    rw [mul_right_comm p r q] at h₅
    omega
  refine triple_overlap he (mini_window hp hr ho he h h₁) (mini_window hp hr ho he h h₂)
    (mini_window hp hr ho he h h₃) ?_ (Nat.mul_le_mul_right _ hij)
    (Nat.mul_le_mul_right _ hjk) ?_ ?_ hg
  · exact h₄.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
  · rw [←mul_assoc 3]
    exact Nat.mul_lt_mul_of_pos_right hik (by omega)
  rw [←mul_assoc 2,←mul_assoc 2]
  exact Nat.mul_lt_mul_of_pos_right hb (by omega)

theorem small_odd_cost (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p<q)
    (ho : ¬2∣p) (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) :
    2^41 * common p q r < cost p q r := by
  by_cases hu : 37≤q
  · exact odd_cost hp hq hr hu ho hv he
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  have hc := minimal_expense hp hq hr hpq hv he
  rw [←tableExpense_ok hp.pos hq.pos ((Nat.mul_le_mul (show p≤37 by omega) (show q≤37 by omega)).trans (by decide))] at hc
  have h₀ := small_certificate ⟨p,by omega⟩ ⟨q,by omega⟩ hp hq hpq hc
  change certSmall p q at h₀
  have h₁ : 2^128 * (common p q r)^3 < (2*cost p q r)^3 := by
    have hs := charge hp hq hr he (by omega) hv
    unfold certSmall at h₀
    dsimp only at h₀
    rcases h₀ with h|h|h <;>
      exact cert_windows hp.pos hr.one_lt (by omega) hn ho he hs (common_pos hp.pos q hr.pos) h
  by_contra! h
  have h₂ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) 3
  rw [mul_pow 2 (2^41*_),mul_pow (2^41)] at h₂
  omega

end A211384GrowthTriple
#print axioms A211384GrowthTriple.small_odd_cost
