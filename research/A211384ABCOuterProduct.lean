import A211384ABCOuter
import A211384ABCBilateral

/-!
# A large product at the earlier index p+1

The term there is a divisor of B. Any factor left after removing
Y(H+1) must be accounted for by the new sixth powers and the
residual. The latter is smaller than the lower bound for this factor.
-/

namespace A211384ABC
open A211384Bridge Filter Finset OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 10000000000000

private theorem early_product {A B X Y H P : ℕ} (hx : X=Y+1) (hy : 0<Y)
    (hh : 1<H) (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/10000000000000) : ℝ) ≤ L X) (hl : 25000000000000*L 2≤L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 10000000000000) (hp : 0<P) (hd : P ∣ B)
    (hno : ∀ s : ℕ, 0<s → s^100000000≤H → ¬P ∣ s*Y*(H+1)) :
    H < sixthProduct (A*B) (X*Y) P^2000000000 := by
  let U := Y*H+1
  let V := X*H+1
  let S := X*Y
  let G := radical (S.gcd (U*V))
  have hX : 0<X := by omega
  have hs := Nat.mul_pos hX hy
  obtain ⟨R,D,_,hr,hd₀,he,_,hR⟩ := fine_residual hx hy hh ha hb ht hl hm
  have hg : G ∣ S := (rad_dvd _).trans (Nat.gcd_dvd_left ..)
  have h₁ : V.gcd G ∣ H+1 := by
    have hc : V.Coprime X := ((Nat.coprime_mul_left_add_right X 1 H).mpr
      (Nat.coprime_one_right _)).symm
    have hd := (hc.of_dvd_left (Nat.gcd_dvd_left V G)).dvd_of_dvd_mul_left
      ((Nat.gcd_dvd_right ..).trans hg)
    have hv := Nat.dvd_sub (Nat.gcd_dvd_left V G) (dvd_mul_of_dvd_left hd H)
    rw [show V-Y*H=H+1 by unfold V;rw [hx,add_mul,one_mul];omega] at hv
    exact hv
  let w := P/P.gcd Y
  have hpg : 0<P.gcd Y := Nat.gcd_pos_of_pos_left _ hp
  have hd₁ := Nat.gcd_dvd_left P Y
  have hw : 0<w := Nat.div_pos (Nat.le_of_dvd hp hd₁) hpg
  have hw₁ : w ∣ V := by
    apply (Nat.coprime_div_gcd_div_gcd hpg).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hpg
    rw [←mul_assoc,Nat.mul_div_cancel' hd₁,Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
    exact hd.trans (dvd_of_eq hb)
  have hw₂ : w ∣ P := Nat.div_dvd_of_dvd hd₁
  have he' := (show A*B=S*(U*V) by unfold S U V;rw [ha,hb];ring).trans
    (congrArg (S*·) he)
  have h₂ := sixth_cover_dvd hw hs hg hr he'
    (hw₁.trans ((dvd_mul_left V U).trans (dvd_of_eq he)))
  let C := sixthProduct (A*B) S P
  have hc : 0<C := sixth_pos ..
  have h₃ : sixthProduct (A*B) S w ∣ C := by
    apply Finset.prod_dvd_prod_of_subset
    intro t ht
    obtain ⟨ht₁,ht₂,ht₃⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht₁,ht₂.trans hw₂,ht₃⟩
  have h₄ : w ∣ (H+1)*(C*R)^6*R := h₂.trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    ((Nat.gcd_dvd_gcd_of_dvd_left _ hw₁).trans h₁)
    (pow_dvd_pow_of_dvd (Nat.mul_dvd_mul h₃ dvd_rfl) 6)) dvd_rfl)
  have h₅ : P ∣ (C^6*R^7)*Y*(H+1) := by
    have h₆ := Nat.mul_dvd_mul (Nat.gcd_dvd_right P Y) h₄
    rw [show P.gcd Y*w=P from Nat.mul_div_cancel' hd₁] at h₆
    exact h₆.trans (dvd_of_eq (by ring))
  by_contra! h
  have h₇ : R^1000000000≤H := (Nat.pow_le_pow_left
    (Nat.le_mul_of_pos_right R hd₀) _).trans hR.le
  apply hno _ (by positivity) _ h₅
  have hH : 0<H := by omega
  apply (Nat.pow_le_pow_iff_left (by decide : 10≠0)).mp
  rw [←pow_mul,mul_pow,←pow_mul,←pow_mul]
  have h₈ := Nat.mul_le_mul (Nat.pow_le_pow_left h 3) (Nat.pow_le_pow_left h₇ 7)
  rw [←pow_mul,←pow_mul,←pow_add] at h₈
  exact h₈


theorem earlier_six :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      let X := a p
      let Y := a (p-1)
      let H := (a (p^2)-X)/(X*Y)
      let P := a (p+1)
      let T := a (p^2)*a (p^2-1)
      a (p^2) < mass T (X*Y) 5 ^ 10000000000000 ∨
      ∀ q : ℕ, p+1=2*q →
        (q.Prime ∨ ((a q-a (q-1))^100000000≤H ∧
          ∃ J : ℕ, J^100000000≤H ∧ P≤Y+J*a q)) →
        H < sixthProduct T (X*Y) P^2000000000 := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [outside_next,uniform_scale,eventually_ge_atTop 20,
    h.eventually (eventually_ge_atTop (heightThreshold (1/10000000000000) : ℝ)),
    h.eventually (eventually_ge_atTop (25000000000000*L 2))]
    with p ho hs hp₀ ht hl hp hu X Y H P T
  by_cases hm : a (p^2) < mass T (X*Y) 5 ^ 10000000000000
  · exact .inl hm
  obtain ⟨N,_,_,_,_,_,hn,hn',_,_,_,hx,ha,hb,_⟩ := (hs hp hu).resolve_left hm
  have hH : 1<H := lt_of_lt_of_le (show 1<N by omega)
    ((Nat.le_self_pow (by decide) N).trans hn')
  have h₁ := lmono hp.pos (increasing.id_le p)
  have hd : P ∣ a (p^2-1) := term_dvd (show p+1 ∣ p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..)
  right
  intro q hpq hq
  exact early_product hx (pos _ (by omega)) hH ha hb (ht.trans h₁) (hl.trans h₁)
    hm (pos _ (by omega)) hd (((ho hp hu).resolve_left hm) q hpq hq).1

#print axioms earlier_six
end A211384ABC
