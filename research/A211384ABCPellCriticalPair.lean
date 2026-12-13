import A211384ABCPellCriticalRoots
import A211384BoxHalfBound
import A211384BoxStrict

/-!
# The first descent step for arbitrary H in the prime pair case

If the multiplicity-five estimate fails, then the first descent
product cannot vanish. This exclusion is uniform in the multiplier,
including the critical range H close to X^(1/3).
-/

namespace A211384ABC
open Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 2000000

theorem critical_pair :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, p+1=2*q → q.Prime → p.Prime →
      a (p^2)=a (p^2-1)+1 →
      let K := a (p-1)/a (q-1)
      let W := a (p+1)/a q
      let H := (a (p^2)-a p)/(a p*a (p-1))
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 20000 ∨
        (1<H ∧ ¬ A211384BoxHalf.Root (a q) (a (q-1)) K W H ∧
          (K<a q → ∃ d R : ℕ, d≤2 ∧ W=K+d ∧ 0<R ∧
            a q*R+K*(H+1)=H*K^2 ∧
            (W:ℤ) ∣ ((R:ℤ)-H*d^2)*(R-H*d^2-d*(H+1)) ∧
            ((R:ℤ)-H*d^2)*(R-H*d^2-d*(H+1))≠0)) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (heightThreshold (1/20000) : ℝ)),
    h.eventually (eventually_ge_atTop (50000*L 2)),eventually_ge_atTop 20,
    A211384Vaughan.prime_square_strict]
    with p ht hl hp₀ hs q hq hq' hp hu K W H
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have he := OMA.A211384.prime_increment q (by omega) hq'
  have hk : a (p-1)=K*a (q-1) := by
    have h₀ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
    rw [mul_comm K,Nat.mul_div_cancel' h₀]
  have hw : a (p+1)=W*a q := by
    have h₀ := term_dvd (show q ∣ p+1 by rw [hq]; exact dvd_mul_left ..)
    rw [mul_comm W,Nat.mul_div_cancel' h₀]
  have hy := pos (p-1) (by omega)
  obtain ⟨J,hJ,ha,hb⟩ := split_square hp (by omega) hu
  have hh : 1<J := by
    by_contra! he
    rw [show J=1 by omega,mul_one,← hx,← sq] at ha
    exact (hs hp).ne ha.symm
  have hH : H=J := by
    unfold H
    rw [ha,mul_add,mul_one,←mul_assoc,Nat.add_sub_cancel,
      Nat.mul_div_cancel_left _ (Nat.mul_pos (pos p hp.pos) hy)]
  rw [hH]
  by_cases hm : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 20000
  · exact .inl hm
  have hno : ¬ A211384BoxHalf.Root (a q) (a (q-1)) K W J := by
    rintro ⟨d,R,hd,hd',_,hr,hR⟩
    have hr' : R=J*d^2 ∨ R=J*d^2+d*(J+1) := hR.imp And.left And.left
    have h₁ : J ≤ R := by
      have h₂ := Nat.le_mul_of_pos_right J (pow_pos hd 2)
      omega
    have h₂ := Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right (a q) h₁).trans
        (show R*a q ≤ J*K^2 by rw [mul_comm]; omega)) hJ
    have h₃ : q ≤ a q := increasing.id_le q
    have hK : 4 ≤ K := by
      by_contra! hn
      have := Nat.pow_le_pow_left (show K≤3 by omega) 2
      omega
    have h₄ := lmono hp.pos (increasing.id_le p)
    exact hm (critical_roots hx hy hh ha hb (le_trans ht h₄) (le_trans hl h₄)
      hK he hk hr hd hd' hr')
  refine .inr ⟨hh,hno,?_⟩
  intro hK
  have h₀ : 2≤K := by
    have h := increasing (show q-1 < p-1 by omega)
    exact Nat.lt_of_mul_lt_mul_right (show 1*a (q-1) < K*a (q-1) by omega)
  have h₁ : a p=K*a (q-1)+1 := by omega
  have hdiv : W*a q ∣ K*a (q-1)*(a p*J+1) := by
    rw [← hk,← hb,← hw]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  obtain ⟨h₂,h₃⟩ := A211384BoxHalf.narrow hq hq' (by omega) hp hk hw hK
  have hd : W=K+(W-K) := by omega
  obtain ⟨R,hr,hR⟩ := A211384BoxHalf.first he h₁ h₀ hh hdiv
  refine ⟨W-K,R,by omega,hd,hr,hR,A211384BoxHalf.polynomial he h₁ hdiv hR hd,?_⟩
  intro h₄
  have h₅ := A211384BoxHalf.roots he hR hd h₄ hr
  exact hno ⟨W-K,R,h₅.1,by omega,hd,hR,h₅.2⟩

end A211384ABC

#print axioms A211384ABC.critical_pair
