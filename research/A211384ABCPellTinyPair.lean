import A211384ABCPellTiny
import A211384ABCPellCriticalPair

/-!
# A strengthened pair exclusion at multiplicity five

Outside a finite set, if p=2q−1 is prime with q prime and has a unit
step at its square, a small mass forces the half-index ratio to
exceed a(p)^(1667/7500). In the narrow case H<R^1600 as well.
-/

namespace A211384ABC
open Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 30000000

theorem tiny_pair :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, p+1=2*q → q.Prime → p.Prime →
      a (p^2)=a (p^2-1)+1 →
      let K := a (p-1)/a (q-1)
      let W := a (p+1)/a q
      let H := (a (p^2)-a p)/(a p*a (p-1))
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 20000000 ∨
        (1<H ∧ (a p)^1667<K^7500 ∧ H^4001<K^6000 ∧
          ¬ A211384BoxHalf.Root (a q) (a (q-1)) K W H ∧
          (K<a q → ∃ d R : ℕ, d≤2 ∧ W=K+d ∧ H<R^1600 ∧
            a q*R+K*(H+1)=H*K^2 ∧
            ((W:ℤ) ∣ ((R:ℤ)-H*d^2)*(R-H*d^2-d*(H+1))) ∧
            ((R:ℤ)-H*d^2)*(R-H*d^2-d*(H+1))≠0)) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (heightThreshold (1/20000000) : ℝ)),
    h.eventually (eventually_ge_atTop (50000000*L 2)),eventually_ge_atTop 20,
    critical_pair] with p ht hl hp₀ hc q hq hq' hp hu K W H
  by_cases hm : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 20000000
  · exact .inl hm
  have h₀ := hc q hq hq' hp hu
  obtain ⟨hh,hroot,hsmall⟩ := h₀.resolve_left fun h' => hm (h'.trans_le
    (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have he := OMA.A211384.prime_increment q (by omega) hq'
  have hk : a (p-1)=K*a (q-1) := by
    have h₀ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
    rw [mul_comm K,Nat.mul_div_cancel' h₀]
  have hy := pos (p-1) (by omega)
  obtain ⟨J,hJ,ha,hb⟩ := split_square hp (by omega) hu
  have hH : H=J := by
    unfold H
    rw [ha,mul_add,mul_one,←mul_assoc,Nat.add_sub_cancel,
      Nat.mul_div_cancel_left _ (Nat.mul_pos (pos p hp.pos) hy)]
  rw [←hH] at ha hb
  have hK : 2≤K := by
    have h := increasing (show q-1 < p-1 by omega)
    exact Nat.lt_of_mul_lt_mul_right (show 1*a (q-1) < K*a (q-1) by omega)
  have h₁ := lmono hp.pos (increasing.id_le p)
  have ht' : (heightThreshold (1/20000000) : ℝ) ≤ L (a p) := le_trans ht h₁
  have hl' : 50000000*L 2 ≤ L (a p) := le_trans hl h₁
  by_cases hK' : K<a q
  · obtain ⟨d,R,hd,hW,hr,her,hdiv,hne⟩ := hsmall hK'
    change W=K+d at hW
    change (W:ℤ) ∣ ((R:ℤ)-H*d^2)*(R-H*d^2-d*(H+1)) at hdiv
    have hdiv' := hdiv
    rw [hW,Nat.cast_add] at hdiv'
    obtain ⟨hR,hP,hQ⟩ := tiny hx hy hh ha hb ht' hl' hm he hk hK hr her hd hdiv'
    have hQ' : (a p)^1667<K^7500 := by
      by_contra! h
      exact hQ.not_ge (show K^30000≤(a p)^6668 by
        rw [show (30000:ℕ)=7500*4 by decide,show (6668:ℕ)=1667*4 by decide,pow_mul,pow_mul]
        exact Nat.pow_le_pow_left h 4)
    exact .inr ⟨hh,hQ',hP,hroot,fun _ => ⟨d,R,hd,hW,hR,her,hdiv,hne⟩⟩
  have h₂ : a p≤K^2 := by
    calc
      _ ≤ K*a q := by rw [he,mul_add,mul_one]; omega
      _ ≤ K*K := Nat.mul_le_mul_left _ (not_lt.mp hK')
      _ = K^2 := by ring
  have h₃ : (a p)^1667<K^7500 := calc
    _ ≤ (K^2)^1667 := Nat.pow_le_pow_left h₂ _
    _ = K^3334 := by rw [←pow_mul]
    _ < _ := Nat.pow_lt_pow_right hK (by decide)
  obtain ⟨_,_,_,_,h₄,_⟩ := tight_modulus hx hy hh ha hb ht' hl' hm
  have h₅ := lmono (pos p hp.pos) h₂
  rw [lpow] at h₅
  norm_num at h₅
  refine .inr ⟨hh,h₃,?_,hroot,fun h' => (hK' h').elim⟩
  by_contra! h
  have h₆ := lmono (pow_pos (by omega : 0<K) 6000) h
  rw [lpow,lpow] at h₆
  norm_num at h₆
  linarith only [h₄,h₅,h₆,lpos hh]

end A211384ABC

#print axioms A211384ABC.tiny_pair
