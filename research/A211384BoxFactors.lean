import A211384BoxHalfStep

/-!
# Prime powers dividing the upper half-index term

For every prime factor r of E=a(q), every r-power dividing E
also divides either (H+1)K or (H+1)(HK−H−1).
The second root of the resultant gives two more factors for E−1.
The first root instead supplies three factors for HX+1.
-/

namespace A211384BoxHalf
open Filter SuperGrowth A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1000000

theorem split {r n a b : ℕ} (hr : r.Prime) (ha : 0 < a) (h : r^n ∣ a*b) :
    r^n ∣ a*(a.gcd b) ∨ r^n ∣ b*(a.gcd b) := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hc : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  have hx : (a/g)*(b*g) = a*b := by
    rw [mul_comm b g,← mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
  have hy : (b/g)*(a*g) = a*b := by
    rw [mul_comm a g,← mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_right ..),mul_comm]
  by_cases h₁ : r ∣ a/g
  · have h₂ := hc.of_dvd_left h₁
    exact .inl (h₂.pow_left n |>.dvd_of_dvd_mul_left (by rw [hy]; exact h))
  exact .inr ((hr.coprime_iff_not_dvd.mpr h₁).pow_left n |>.dvd_of_dvd_mul_left
    (by rw [hx]; exact h))

theorem two {r n a b H W : ℕ} (hr : r.Prime) (ha : 0 < a)
    (h : r^n ∣ a*b) (h₀ : b + W = H*a) :
    r^n ∣ a*W ∨ r^n ∣ b*W := by
  have hg : a.gcd b ∣ W :=
    (Nat.dvd_add_right (Nat.gcd_dvd_right a b)).mp
      (by rw [h₀]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _)
  exact (split hr ha h).imp
    (fun hh => hh.trans (Nat.mul_dvd_mul_left _ hg))
    (fun hh => hh.trans (Nat.mul_dvd_mul_left _ hg))

theorem factor_E {E H K R r n : ℕ} (hr : r.Prime) (hk : 2 ≤ K) (hh : 2 ≤ H)
    (hR : E*R + K*(H+1) = H*K^2) (hd : r^n ∣ E) :
    r^n ∣ K*(H+1) ∨ r^n ∣ (H*K-(H+1))*(H+1) := by
  have h : H+1 ≤ H*K := by nlinarith
  apply two (H:=H) hr (by omega) _ (Nat.sub_add_cancel h)
  have hm : E*R = K*(H*K-(H+1)) := by
    apply Nat.add_right_cancel (m:=K*(H+1))
    rw [hR,← mul_add,Nat.sub_add_cancel h]
    ring
  exact hd.trans (show E ∣ _ by rw [← hm]; exact dvd_mul_right ..)

theorem power_E {E H K R r n : ℕ} (hr : r.Prime) (hk : 2 ≤ K) (hh : 2 ≤ H)
    (hR : E*R + K*(H+1) = H*K^2) (hd : r^n ∣ E) :
    r^n < H*K*(H+1) := by
  rcases factor_E hr hk hh hR hd with h|h
  · exact (Nat.le_of_dvd (by positivity) h).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by nlinarith) (by omega))
  have hp : H+1 < H*K := by nlinarith
  have ht := Nat.sub_pos_of_lt hp
  exact (Nat.le_of_dvd (by positivity) h).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))

theorem second_product {E F H K L R d : ℕ} (hE : E=F+1) (hR : E*R+K*(H+1)=H*K^2)
    (hd : L=K+d) (hz : R=H*d^2+d*(H+1)) :
    R*F+L*(H*d+(H+1)) = L*(H*K) := by
  rw [hE,hz] at hR
  rw [hd,hz]
  nlinarith only [hR]

theorem second_factors {E F H K L R d r n : ℕ} (hE : E=F+1) (hR : E*R+K*(H+1)=H*K^2)
    (hd : L=K+d) (hz : R=H*d^2+d*(H+1)) (hK : 0 < K)
    (hr : r.Prime) (h : r^n ∣ F) :
    let T := H*K-(H*d+(H+1))
    let W := 2*H*d+H+1
    r^n ∣ L*W ∨ r^n ∣ T*W := by
  intro T W
  have hp : 0 < L := by omega
  have hm := second_product hE hR hd hz
  have h₀ : H*d+(H+1) ≤ H*K := Nat.le_of_mul_le_mul_left
    ((Nat.le_add_left _ _).trans hm.le) hp
  have ht : T+(H*d+(H+1)) = H*K := Nat.sub_add_cancel h₀
  have h₁ : T+W = H*L := by
    unfold W
    rw [hd]
    nlinarith only [ht]
  have h₂ : R*F = L*T := by
    apply Nat.add_right_cancel (m:=L*(H*d+(H+1)))
    rw [hm,← mul_add,ht]
  apply two hr hp _ h₁
  rw [← h₂]
  exact dvd_mul_of_dvd_right h _


theorem first_products {E F X K H d : ℕ} (hE : E=F+1) (hX : X=K*F+1)
    (hR : E*(H*d^2)+K*(H+1)=H*K^2) (hk : 2 < K) (hd : d ≤ 2) (hh : 2 ≤ H) :
    (H*X+1)*d^2 = (H*K-(H+1))*((K-d)*(K+d)) := by
  let b := H*K-(H+1)
  have hp : H+1 ≤ H*K := by nlinarith
  have hb : b+(H+1)=H*K := Nat.sub_add_cancel hp
  have hc : K-d+d=K := Nat.sub_add_cancel (by omega)
  have h₁ : E*(H*d^2) = K*b := by
    apply Nat.add_right_cancel (m:=K*(H+1))
    rw [hR,← mul_add,hb]
    ring
  have h₂ : (K-d)*(K+d)+d^2=K^2 := by
    nlinarith only [congrArg (fun a => a*(K+d)) hc]
  change _ = b*_
  have h₃ : H*X+1+b=H*K*E := by rw [hX,hE]; nlinarith only [hb]
  apply Nat.add_right_cancel (m:=b*d^2)
  rw [← add_mul,h₃,← mul_add,h₂]
  nlinarith only [congrArg (fun a => K*a) h₁]



theorem triple {r n a b c U V W : ℕ} (hr : r.Prime) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.gcd b ∣ U) (hac : a.gcd c ∣ V) (hbc : b.gcd c ∣ W)
    (h : r^n ∣ a*(b*c)) :
    r^n ∣ a*(U*V) ∨ r^n ∣ b*(U*W) ∨ r^n ∣ c*(V*W) := by
  have h₁ := (hr.pow_dvd_iff_le_factorization (by positivity)).mp h
  rw [Nat.factorization_mul ha.ne' (by positivity),Nat.factorization_mul hb.ne' hc.ne',
    Finsupp.add_apply,Finsupp.add_apply] at h₁
  have h₀ (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
      (h : n ≤ a.factorization r + (b.factorization r + c.factorization r))
      (h₂ : b.factorization r ≤ a.factorization r) (h₃ : c.factorization r ≤ a.factorization r) :
      r^n ∣ a*(a.gcd b*a.gcd c) := by
    have hg := Nat.gcd_pos_of_pos_left b ha
    have hf := Nat.gcd_pos_of_pos_left c ha
    apply (hr.pow_dvd_iff_le_factorization (by positivity)).mpr
    rw [Nat.factorization_mul ha.ne' (by positivity),Nat.factorization_mul hg.ne' hf.ne',
      Nat.factorization_gcd ha.ne' hb.ne',Nat.factorization_gcd ha.ne' hc.ne',
      Finsupp.add_apply,Finsupp.add_apply,Finsupp.inf_apply,Finsupp.inf_apply,
      inf_eq_right.mpr h₂,inf_eq_right.mpr h₃]
    exact h
  by_cases h₂ : b.factorization r ≤ a.factorization r ∧ c.factorization r ≤ a.factorization r
  · exact .inl ((h₀ a b c ha hb hc h₁ h₂.1 h₂.2).trans
      (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul hab hac)))
  by_cases h₃ : c.factorization r ≤ b.factorization r
  · have h₄ := h₀ b a c hb ha hc (by omega) (by omega) h₃
    rw [Nat.gcd_comm b a] at h₄
    exact .inr (.inl (h₄.trans (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul hab hbc))))
  have h₄ := h₀ c a b hc ha hb (by omega) (by omega) (by omega)
  rw [Nat.gcd_comm c a,Nat.gcd_comm c b] at h₄
  exact .inr (.inr (h₄.trans (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul hac hbc))))

theorem first_factors {E F X K H d r n : ℕ} (hE : E=F+1) (hX : X=K*F+1)
    (hR : E*(H*d^2)+K*(H+1)=H*K^2) (hk : 2 < K) (hd : d ≤ 2)
    (hh : 2 ≤ H) (hd₀ : 0 < d)
    (hr : r.Prime) (h : r^n ∣ H*X+1) :
    let A := H*K-(H+1)
    let B := K-d
    let C := K+d
    let U := H*(d-1)-1
    let V := H*(d+1)+1
    let W := 2*d
    r^n ∣ A*((if d=1 then 1 else U)*V) ∨
    r^n ∣ B*((if d=1 then 1 else U)*W) ∨ r^n ∣ C*(V*W) := by
  intro A B C U V W
  have hp : H+1 < H*K := by nlinarith
  have ha : 0 < A := Nat.sub_pos_of_lt hp
  have hb : 0 < B := Nat.sub_pos_of_lt (by omega)
  have hc : 0 < C := by unfold C; omega
  have h₁ : A + (H+1) = H*K := Nat.sub_add_cancel hp.le
  have h₂ : B+d=K := Nat.sub_add_cancel (by omega)
  have hab : A.gcd B ∣ if d=1 then 1 else U := by
    have h₃ := dvd_mul_of_dvd_right (Nat.gcd_dvd_right A B) H
    have h₄ := Nat.gcd_dvd_left A B
    rcases show d=1 ∨ d=2 by omega with hd|hd
    · rw [ite_eq_left hd]
      rw [hd] at h₂
      have he : A+1=H*B := by nlinarith only [h₁,congrArg (fun t => H*t) h₂]
      exact (Nat.dvd_add_right h₄).mp (by rwa [he])
    rw [ite_eq_right (by omega),show U=H-1 by unfold U; rw [hd]; norm_num]
    rw [hd] at h₂
    have he : H*B+(H-1)=A := by
      have he : H*B+2*H=H*K := by nlinarith only [congrArg (fun t => H*t) h₂]
      omega
    exact (Nat.dvd_add_right h₃).mp (by rwa [he])
  have hac : A.gcd C ∣ V := by
    apply (Nat.dvd_add_right (Nat.gcd_dvd_left A C)).mp
    rw [show A+V=H*C by unfold V C; nlinarith only [h₁]]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _
  have hbc : B.gcd C ∣ W := by
    apply (Nat.dvd_add_right (Nat.gcd_dvd_left B C)).mp
    rw [show B+W=C by unfold W C; omega]
    exact Nat.gcd_dvd_right ..
  apply triple hr ha hb hc hab hac hbc
  exact (dvd_mul_of_dvd_left h (d^2)).trans
    (dvd_of_eq (first_products hE hX hR hk hd hh))

end A211384BoxHalf
