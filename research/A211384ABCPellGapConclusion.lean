import A211384ABCPellGapHeight
import A211384ABCPellGapScale

/-!
# Half-index alternatives with no primality assumption on q

Put G=a(q)−a(q−1), j=G(L−K) and M=(100(n+2)+3)(n+2).
If neither the K bound nor the simple-prime bound holds, then j>0.
Either a(q)≤(100Hj)^M or there is a normalized orbit of depth at
most seven with H or j above any prescribed constant.
-/

namespace A211384ABC
open Filter SuperGrowth A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2200000

private theorem gap_eventual (n C : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q K L H G : ℕ, p+1=2*q → p.Prime →
      a (p-1)=K*a (q-1) → a (p+1)=L*a q → a q=a (q-1)+G → 2≤H →
      a (p^2)=a p*(a (p-1)*H+1) → a (p^2-1)=a (p-1)*(a p*H+1) →
      let j := G*(L-K)
      (a q)^(n+1)<(H*G^2)^(n+1)*K^(n+2) ∨
      (0<j ∧ (a q ≤ (100*(H*j))^((100*(n+2)+3)*(n+2)) ∨
        ∃ P m : ℕ, 3 ≤ m ∧ m≤7 ∧ m≤n+2 ∧ (C<H ∨ C<j) ∧
          (100*(H*j))^(100*m)<P ∧ GapOrbit (a q) G K L H P m)) ∨
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 1 ^ 145 := by
  let M := (100*(n+2)+3)*(n+2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (superpolynomial (2*M))
  obtain ⟨T,hT⟩ := eventually_atTop.mp (gap_height C)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2*N),eventually_ge_atTop T,eventually_ge_atTop 5,
    ht.eventually (eventually_ge_atTop (heightThreshold (1/1000) : ℝ))]
    with p hn ht₀ hp₀ ht₁ q K L H G hq hp hK hL hG hh ha hb j
  by_cases hs : (a q)^(n+1)<(H*G^2)^(n+1)*K^(n+2)
  · exact .inl hs
  right
  have hg : 0<G := by have := increasing (show q-1<q by omega); omega
  have hk : 2≤K := by
    have h := increasing (show q-1 < p-1 by omega)
    exact Nat.lt_of_mul_lt_mul_right (show 1*a (q-1) < K*a (q-1) by omega)
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have hx' : a p=K*a (q-1)+1 := by omega
  have hl := increasing (show p<p+1 by omega)
  rw [hL] at hl
  have hdiv : L*a q ∣ K*a (q-1)*(a p*H+1) := by
    rw [← hK,← hb,← hL]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  obtain ⟨_,hd,_,_⟩ := gap_descent hG hx' hg hk hh hl hdiv (not_lt.mp hs)
  have hj : 0<j := Nat.mul_pos hg hd
  by_cases he : a q ≤ (100*(H*j))^M
  · exact .inl ⟨hj,.inl he⟩
  let W := max p (100*(H*j))
  have hw : W^M<a q := by
    have h₀ := hN q (by omega)
    rw [pow_mul] at h₀
    rcases max_choice p (100*(H*j)) with h|h
    · unfold W; rw [h]; exact (Nat.pow_le_pow_left (by nlinarith : p≤q^2) M).trans_lt h₀
    unfold W; rw [h]; exact not_le.mp he
  have hw₀ : p≤W := le_max_left ..
  have hw₁ : 100*(H*j)≤W := le_max_right ..
  have hh' := Nat.le_mul_of_pos_right H hj
  have hj' := Nat.le_mul_of_pos_left j (show 0<H by omega)
  have hg' : G≤j := Nat.le_mul_of_pos_right _ hd
  have hd' : L-K≤j := Nat.le_mul_of_pos_left _ hg
  obtain ⟨P,m,hp',hm,hm',hr⟩ := gap_alternative hG hx' hg hk hh hl hdiv
    (not_lt.mp hs) (by omega : H≤W) (by omega) (by omega) hw
  have hP : p≤P := hw₀.trans ((Nat.le_self_pow (by omega : 100*(n+2)≠0) _).trans hp'.le)
  have ht' := ht₁.trans (lmono hp.pos hP)
  have hp'' : (100*(H*j))^(100*m)<P :=
    ((Nat.pow_le_pow_left hw₁ _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left 100 hm'))).trans_lt hp'
  have h₀ := (gap_normalize hh hg (by omega : 0<K) hx' hG hr).2
  rcases hT P (ht₀.trans hP) H j m _ _ _ _ hh hj hm hp'' ht' h₀
    (pos (p-1) (by omega)) hx ha hb with ⟨hm₁,h⟩|h
  · exact .inl ⟨hj,.inr ⟨P,m,hm,hm₁,hm',h,hp'',hr⟩⟩
  exact .inr h

theorem gap_conclusion (n C : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q H : ℕ, p+1=2*q → p.Prime → 2≤H →
      a (p^2)=a p*(a (p-1)*H+1) → a (p^2-1)=a (p-1)*(a p*H+1) →
      let K := a (p-1)/a (q-1)
      let L := a (p+1)/a q
      let G := a q-a (q-1)
      let j := G*(L-K)
      (a q)^(n+1)<(H*G^2)^(n+1)*K^(n+2) ∨
      (0<j ∧ (a q ≤ (100*(H*j))^((100*(n+2)+3)*(n+2)) ∨
        ∃ P m : ℕ, 3 ≤ m ∧ m≤7 ∧ m≤n+2 ∧ (C<H ∨ C<j) ∧
          (100*(H*j))^(100*m)<P ∧ GapOrbit (a q) G K L H P m)) ∨
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 1 ^ 145 := by
  filter_upwards [gap_eventual n C] with p h q H hq hp hh ha hb K L G j
  have hk : a (p-1)=K*a (q-1) := by
    have h₀ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
    rw [mul_comm K,Nat.mul_div_cancel' h₀]
  have hl : a (p+1)=L*a q := by
    have h₀ := term_dvd (show q ∣ p+1 by rw [hq]; exact dvd_mul_left ..)
    rw [mul_comm L,Nat.mul_div_cancel' h₀]
  have hg : a q=a (q-1)+G := (Nat.add_sub_of_le (increasing.monotone (Nat.sub_le ..))).symm
  exact h q K L H G hq hp hk hl hg hh ha hb

theorem gap_polynomial (D n C : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q H : ℕ, p+1=2*q → p.Prime → 2≤H →
      a (p^2)=a p*(a (p-1)*H+1) → a (p^2-1)=a (p-1)*(a p*H+1) →
      let K := a (p-1)/a (q-1)
      let L := a (p+1)/a q
      let G := a q-a (q-1)
      let j := G*(L-K)
      H*j ≤ p^D →
      (a q)^(n+1)<(H*G^2)^(n+1)*K^(n+2) ∨
      (∃ P m : ℕ, 0<j ∧ 3 ≤ m ∧ m≤7 ∧ m≤n+2 ∧ (C<H ∨ C<j) ∧
        (100*(H*j))^(100*m)<P ∧ GapOrbit (a q) G K L H P m) ∨
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 1 ^ 145 := by
  let M := (100*(n+2)+3)*(n+2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (superpolynomial (2*(D+1)*M))
  filter_upwards [gap_conclusion n C,eventually_ge_atTop 100,eventually_ge_atTop (2*N)]
    with p h hp₀ hn q H hq hp hh ha hb K L G j hj
  have he : (100*(H*j))^M < a q := by
    have h₁ := hN q (by omega)
    rw [pow_mul,pow_mul q 2 (D+1)] at h₁
    refine (Nat.pow_le_pow_left ?_ _).trans_lt h₁
    exact (show 100*(H*j)≤p^(D+1) by rw [pow_succ']; exact Nat.mul_le_mul hp₀ hj).trans
      (Nat.pow_le_pow_left (by nlinarith) _)
  rcases h q H hq hp hh ha hb with h|⟨hj,h⟩|h
  · exact .inl h
  · obtain ⟨P,m,ht⟩ := h.resolve_left he.not_ge
    exact .inr (.inl ⟨P,m,hj,ht⟩)
  exact .inr (.inr h)

theorem bounded_gap (n C : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q H : ℕ, p+1=2*q → p.Prime → 2≤H → H≤C →
      a (p^2)=a p*(a (p-1)*H+1) → a (p^2-1)=a (p-1)*(a p*H+1) →
      let K := a (p-1)/a (q-1)
      let L := a (p+1)/a q
      let G := a q-a (q-1)
      G*(L-K) ≤ C →
      (a q)^(n+1)<(H*G^2)^(n+1)*K^(n+2) ∨
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 1 ^ 145 := by
  filter_upwards [gap_polynomial 2 n C,eventually_ge_atTop C]
    with p h hc q H hq hp hh hh' ha hb K L G hj
  have h₀ : H*(G*(L-K))≤p^2 := by rw [sq]; exact Nat.mul_le_mul (hh'.trans hc) (hj.trans hc)
  rcases h q H hq hp hh ha hb h₀ with h|⟨P,m,_,_,_,_,h,_⟩|h
  · exact .inl h
  · exact (h.elim hh'.not_gt hj.not_gt).elim
  exact .inr h

end A211384ABC

#print axioms A211384ABC.gap_conclusion
#print axioms A211384ABC.gap_polynomial
#print axioms A211384ABC.bounded_gap
