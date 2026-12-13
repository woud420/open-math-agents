import A211384ABCPellTiny
import A211384ABCPellGap
import A211384ABCPellSlopeMod
import A211384BoxStrict

/-!
# Normalizing the small-quotient exclusion for arbitrary increments

Replace K by KG, R by RG, and d by dG. The two congruences
are invariant after normalization, and a small dG permits exactly the
same coefficient argument for composite and prime half-indices.
-/

namespace A211384ABC
open Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 30000000

private theorem shape {H K R X : ℕ}
    (hk : 2≤K) (hh : 1<H) (hx : K≤X)
    (her : (X:ℤ)*R=K^3*H-K^2*(H+1)+(1-(K:ℤ))*R) :
    X*R≤H*K^3 ∧ H*K^3≤8*X*R := by
  have h : X*R+K^2*(H+1)+K*R=K^3*H+R := by
    exact_mod_cast (show (X:ℤ)*R+K^2*(H+1)+K*R=K^3*H+R by linear_combination her)
  have h₀ : 4*(H+1)≤3*H*K := by nlinarith
  constructor
  · nlinarith only [h,Nat.le_mul_of_pos_left R (show 0<K by omega),Nat.zero_le (K^2*(H+1))]
  nlinarith only [h,Nat.mul_le_mul_right R hx,Nat.mul_le_mul_right (K^2) h₀,Nat.zero_le R]

private theorem normalized_polynomial {E G H K L d R P : ℤ}
    (hd : L=K+d) (her : E*R+G*K*(H+1)=H*G^2*K^2)
    (hp : P*L=H*d^2*E+R-2*H*G*d^2-d*(H+1)) :
    G*K+G*d ∣ (G*R-H*(G*d)^2)*(G*R-H*(G*d)^2-G*d*(H+1)) := by
  let C := H*G*d
  let A := H*G*d^2
  let B := A+d*(H+1)
  have h := gap_pair hd her hp
  change L*(P*R-C^2*L+(A+B)*C)=(R-A)*(R-B) at h
  refine ⟨G*(P*R-C^2*L+(A+B)*C),?_⟩
  rw [←mul_add,← hd,show G*L*(G*(P*R-C^2*L+(A+B)*C))=G^2*(L*(P*R-C^2*L+(A+B)*C)) by ring,h]
  unfold A B
  ring

theorem tiny_gap {A B X Y E F H K W G : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (hh : 1<H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/20000000) : ℝ) ≤ L X) (hl : 50000000*L 2 ≤ L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 20000000)
    (he : E=F+G) (hy' : Y=K*F) (hk : 2≤K) (hg : 0<G)
    (ho : X<W*E) (hdiv : W*E ∣ B)
    (hd : (G*(W-K))^12800≤H) :
    H^4001<(G*K)^6000 ∧ X^1667<(G*K)^7500 := by
  have hX : 0<X := by omega
  have hK : 2≤G*K := hk.trans (Nat.le_mul_of_pos_left _ hg)
  by_cases hs : X≤(G*K)^2
  · obtain ⟨_,_,_,_,h₁,_⟩ := tight_modulus hx hy hh ha hb ht hl hm
    have h₂ := lmono hX hs
    rw [lpow] at h₂
    norm_num at h₂
    constructor
    · by_contra! h
      have h₃ := lmono (pow_pos (by omega : 0<G*K) 6000) h
      rw [lpow,lpow] at h₃
      norm_num at h₃
      linarith only [h₂,h₃,h₁,lpos hh]
    calc
      _ ≤ ((G*K)^2)^1667 := Nat.pow_le_pow_left hs _
      _ = (G*K)^3334 := by rw [←pow_mul]
      _ < _ := Nat.pow_lt_pow_right hK (by decide)
  have h₁ : G*K<X := (Nat.le_self_pow (by decide : 2≠0) _).trans_lt (not_le.mp hs)
  have h₂ : K≤W := by
    by_contra! h
    have h₃ := Nat.mul_le_mul_right E (show W+1≤K by omega)
    rw [add_mul,one_mul] at h₃
    have h₄ : E<G*K := by
      have h₅ : K*E=K*F+G*K := by rw [he]; ring
      omega
    have h₅ : X≤K*E := by rw [he,mul_add]; rw [mul_comm K G]; omega
    have h₆ : K≤G*K := Nat.le_mul_of_pos_left _ hg
    exact hs (h₅.trans (by rw [sq];exact Nat.mul_le_mul h₆ h₄.le))
  let d := W-K
  have hw : W=K+d := by unfold d;omega
  have hx' : X=K*F+1 := by omega
  obtain ⟨R,P,hr,her,hp⟩ := gap_relation he hx' hg hk hh (by rw [←hy',←hb];exact hdiv) hw
  have h₃ : (E:ℤ)*R+G*K*(H+1)=H*G^2*K^2 := by exact_mod_cast her
  have h₄ : (X:ℤ)*(G*R)=(G*K)^3*H-(G*K)^2*(H+1)+(1-(G:ℤ)*K)*(G*R) :=
    Slope.normalized (K:=K) (G:=G) (E:=E) (F:=F) (by exact_mod_cast hx') (by exact_mod_cast he)
      (by rw [mul_comm (K:ℤ) G];exact h₃)
  have h₅ := normalized_polynomial (K:=K) (by exact_mod_cast hw) h₃ hp
  have h₆ : (X:ℤ)*((G*R:ℕ):ℤ)=((G*K:ℕ):ℤ)^3*H-((G*K:ℕ):ℤ)^2*(H+1)+
      (1-((G*K:ℕ):ℤ))*((G*R:ℕ):ℤ) := by push_cast; exact h₄
  obtain ⟨h₇,h₈⟩ := shape hK hh h₁.le h₆
  obtain ⟨_,h₉,h₁₀⟩ := tiny_shift hx hy hh ha hb ht hl hm hK (by positivity) h₆ h₇ h₈
    (d:=G*d) (by rw [←pow_mul];exact hd) (by push_cast;exact h₅)
  refine ⟨h₉,?_⟩
  by_contra! h
  exact h₁₀.not_ge (show (G*K)^30000≤X^6668 by
    rw [show (30000:ℕ)=7500*4 by decide,show (6668:ℕ)=1667*4 by decide,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left h 4)

theorem tiny_normalized :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, p+1=2*q → p.Prime →
      a (p^2)=a (p^2-1)+1 →
      let K := a (p-1)/a (q-1)
      let W := a (p+1)/a q
      let G := a q-a (q-1)
      let H := (a (p^2)-a p)/(a p*a (p-1))
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 20000000 ∨
        ((G*(W-K))^12800≤H → H^4001<(G*K)^6000 ∧ (a p)^1667<(G*K)^7500) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (heightThreshold (1/20000000) : ℝ)),
    h.eventually (eventually_ge_atTop (50000000*L 2)),eventually_ge_atTop 10,
    A211384Vaughan.prime_square_strict] with p ht hl hp₀ hs q hq hp hu K W G H
  by_cases hm : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 5 ^ 20000000
  · exact .inl hm
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have he : a q=a (q-1)+G := by have := increasing (show q-1<q by omega); unfold G; omega
  have hg : 0<G := by have := increasing (show q-1<q by omega); omega
  have hk : a (p-1)=K*a (q-1) := by
    have h₀ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
    rw [mul_comm K,Nat.mul_div_cancel' h₀]
  have hw : a (p+1)=W*a q := by
    have h₀ := term_dvd (show q ∣ p+1 by rw [hq];exact dvd_mul_left ..)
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
  have hK : 2≤K := by
    have h := increasing (show q-1 < p-1 by omega)
    exact Nat.lt_of_mul_lt_mul_right (show 1*a (q-1) < K*a (q-1) by omega)
  have h₁ := lmono hp.pos (increasing.id_le p)
  have ht' : (heightThreshold (1/20000000) : ℝ) ≤ L (a p) := le_trans ht h₁
  have hl' : 50000000*L 2 ≤ L (a p) := le_trans hl h₁
  have hdiv : W*a q ∣ a (p^2-1) := by
    rw [←hw]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  exact .inr (tiny_gap hx hy hh ha hb ht' hl' hm he hk hK hg
    (by rw [←hw];exact increasing (by omega)) hdiv)

end A211384ABC

#print axioms A211384ABC.tiny_normalized

#print axioms A211384ABC.tiny_gap
