import A211384FreeLargest

/-!
# Largest prime factor with arbitrary half-index

Assume a prime square p² is the first composite unit step beyond 25.
Write q=(p+1)/2, F=a(q−1), E=a(q), X=a(p), Y=a(p−1), P=a(p+1).
Let M be any integer for which P−X ≤ MF. If B=a(p²−1)=Yℓr with r
prime then X has an explicit upper bound depending only on ℓ, M, E−F,
and gcd(E,F). Neither q nor any of the sequence values need be prime.
-/

namespace A211384FreeGeneral
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1800000

private theorem half {K E F X H l r : ℕ} (hF : 0 < F) (hE : F < E)
    (hK : 2 ≤ K) (hX : X = K*F+1) (hH : 0 < H)
    (hv : X*H+1 = l*r) (hr : r ∣ E) :
    X < l*(l+1)*(E-F) ∨ (H=1 ∧ K=2 ∧ E=F+1) := by
  let D := E-F
  have hd : 1 ≤ D := Nat.sub_pos_of_lt hE
  have hd' : E = F+D := (Nat.add_sub_of_le hE.le).symm
  have hs : 2 ≤ K*D := hK.trans (Nat.le_mul_of_pos_right _ hd)
  have hs' := Nat.le_mul_of_pos_left (K*D-1) hH
  by_cases hh : H*(K*D-1) = 1
  · have hh' : H = 1 := by
      have := Nat.le_mul_of_pos_right H (show 0 < K*D-1 by omega)
      omega
    have hk := Nat.le_mul_of_pos_right K hd
    have hd2 := Nat.mul_le_mul_right D hK
    exact Or.inr ⟨hh',by omega,by omega⟩
  have hz : 0 < H*(K*D-1)-1 := by omega
  have h₁ : X*H+1 + (H*(K*D-1)-1) = E*(H*K) := by
    have h₂ : X*H + H*(K*D) = E*(H*K)+H := by rw [hX,hd']; ring
    rw [Nat.mul_sub H (K*D) 1,mul_one] at hz ⊢
    omega
  have hdiv : r ∣ H*(K*D-1)-1 := by
    apply (Nat.dvd_add_right (show r ∣ X*H+1 by rw [hv]; exact dvd_mul_left ..)).mp
    rw [h₁]
    exact dvd_mul_of_dvd_left hr _
  have h₂ : r ≤ H*(K*D) := (Nat.le_of_dvd hz hdiv).trans
    ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  have h₃ : F < l*D := by
    apply Nat.lt_of_mul_lt_mul_left (a:=H*K)
    calc
      _ = (K*F)*H := by ring
      _ ≤ X*H := Nat.mul_le_mul_right H (by omega)
      _ < l*r := by omega
      _ ≤ l*(H*(K*D)) := Nat.mul_le_mul_left _ h₂
      _ = _ := by ring
  have hre := Nat.le_of_dvd (show 0 < E by omega) hr
  have h₄ : r ≤ (l+1)*D := by rw [add_mul,one_mul]; omega
  have hx := Nat.le_mul_of_pos_right X hH
  left
  rw [mul_assoc]
  exact (show X < l*r by omega).trans_le (Nat.mul_le_mul_left _ h₄)

private theorem multiple {E F X P H M l r : ℕ} (hF : 0 < F) (hE : F < E)
    (hH : 0 < H) (hv : X*H+1 = l*r) (hr : r ∣ P)
    (hd : r*E ≤ P) (hlt : X+2 ≤ P) (hup : P ≤ X+M*F) :
    X < l*(l+1)*M := by
  have hz : 1 < H*(P-X) := (show 1 < P-X by omega).trans_le
    (Nat.le_mul_of_pos_left _ hH)
  have hdiv : r ∣ H*(P-X)-1 := by
    apply (Nat.dvd_add_right (show r ∣ X*H+1 by rw [hv]; exact dvd_mul_left ..)).mp
    have he : X*H + H*(P-X) = P*H := by
      rw [mul_comm H (P-X),← add_mul,Nat.add_sub_of_le (by omega)]
    rw [show X*H+1+(H*(P-X)-1) = P*H by omega]
    exact dvd_mul_of_dvd_left hr _
  have h1 : r ≤ H*(M*E) := by
    apply (Nat.le_of_dvd (Nat.sub_pos_of_lt hz) hdiv).trans
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ ((show P-X ≤ M*F by omega).trans
      (Nat.mul_le_mul_left M hE.le)))
  have h2 : X < l*(M*E) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=H)
    calc
      _ < l*r := by omega
      _ ≤ l*(H*(M*E)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have h3 : r ≤ (l+1)*M := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < E by omega)
    rw [mul_assoc,add_mul,one_mul]
    have := Nat.mul_le_mul_left M hE.le
    omega
  have hx := Nat.le_mul_of_pos_right X hH
  rw [mul_assoc]
  exact (show X < l*r by omega).trans_le (Nat.mul_le_mul_left _ h3)

private theorem away {K E F X P M l : ℕ} (hF : 0 < F) (hE : F < E)
    (hK : 2 ≤ K) (hX : X = K*F+1) (hl : 0 < l)
    (hP : P ∣ K*F*l) (hd : E ∣ P) (hlt : X < P) (hup : P ≤ X+M*F) :
    X ≤ (M+1)^2*l*(l-1)^2*E.gcd F := by
  have hg : E ∣ (K*l)*E.gcd F := by
    rw [← Nat.gcd_mul_left]
    apply Nat.dvd_gcd
    · exact dvd_mul_left ..
    rw [mul_right_comm]
    exact hd.trans hP
  have hh : E ≤ (K*l)*E.gcd F :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by omega) hl) (Nat.gcd_pos_of_pos_right E hF)) hg
  obtain ⟨s,hs⟩ := hP
  have hsl : s < l := Nat.lt_of_mul_lt_mul_left (show P*s < P*l by
    rw [← hs]; exact Nat.mul_lt_mul_of_pos_right (by omega) hl)
  have h1 := Nat.mul_le_mul_left P (show s ≤ l-1 by omega)
  rw [← hs] at h1
  have h2 : P ≤ K*F+(M+1)*F := by rw [add_mul,one_mul]; omega
  have h3 := h1.trans (Nat.mul_le_mul_right _ h2)
  rw [add_mul,Nat.mul_sub (K*F) l 1,mul_one] at h3
  have h4 := Nat.le_mul_of_pos_right (K*F) hl
  have h5 : K ≤ (M+1)*(l-1) := by
    apply Nat.le_of_mul_le_mul_right _ hF
    rw [mul_right_comm (M+1)]
    omega
  have h6 := hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h5))
  calc
    _ ≤ K*E := by
      have := Nat.mul_lt_mul_of_pos_left hE (show 0 < K by omega)
      omega
    _ ≤ (M+1)*(l-1)*((M+1)*(l-1)*l*E.gcd F) := Nat.mul_le_mul h5 h6
    _ = _ := by ring

theorem alternatives {p q l r M : ℕ} (hp : p.Prime) (hq : 26 ≤ q)
    (h : p+1=2*q) (hu : a (p^2) = a (p^2-1)+1)
    (hr : r.Prime) (he : a (p^2-1) = a (p-1)*(l*r))
    (hM : a (p+1) ≤ a p + M*a (q-1))
    (hmin : ∀ j : ℕ, 26 ≤ j → j < p^2 → ¬ j.Prime → a j ≠ a (j-1)+1) :
    (r ∣ a q ∧ a p < l*(l+1)*(a q - a (q-1))) ∨
    (r ∣ a (p+1) ∧ a p < l*(l+1)*M) ∨
    (¬ r ∣ a (p+1) ∧ a p ≤ (M+1)^2*l*(l-1)^2*Nat.gcd (a q) (a (q-1))) := by
  have hp' := OMA.A211384.prime_increment p (by omega) hp
  have hE := increasing (show q-1 < q by omega)
  have hF := positive _ (show 0 < q-1 by omega)
  have hPE : a q ∣ a (p+1) := term_dvd (by rw [h]; exact dvd_mul_left ..)
  have hlt := increasing (show p < p+1 by omega)
  obtain ⟨K,hK⟩ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
  rw [mul_comm _ K] at hK
  have hX : a p = K*a (q-1)+1 := by rw [hp',hK]
  have hK2 : 2 ≤ K := by
    have h₀ := increasing (show q-1 < p-1 by omega)
    by_contra! hh
    have := Nat.mul_le_mul_right (a (q-1)) (show K ≤ 1 by omega)
    rw [one_mul] at this
    omega
  obtain ⟨k,w,hk,_,hb,_,ha⟩ := A211384SquareInterval.decomposition hp (by omega) hu
  have hV := Nat.eq_of_mul_eq_mul_left (positive _ (by omega : 0 < p-1)) (hb.symm.trans he)
  have hlo : 0 < l := Nat.pos_of_mul_pos_right (show 0 < l*r by omega)
  have hp2 : p+1 < p^2 := by nlinarith
  by_cases hreq : r ∣ a q
  · left
    refine ⟨hreq,?_⟩
    rcases half hF hE hK2 hX (by omega) hV hreq with hle|⟨hH,hK',hEq⟩
    · exact hle
    have hq' : q.Prime := by
      by_contra hn
      exact hmin q hq (by omega) hn hEq
    rw [hH,mul_one,← hp',← sq] at ha
    have h2 : a p+1 = 2*a q := by rw [hX,hK',hEq]; omega
    have hbad := A211384Largest.descent hp hq' (by omega) h ha h2
    exfalso
    apply hmin (q*p) (by nlinarith) (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos) _ hbad
    intro hpr
    rcases (Nat.dvd_prime hpr).mp (dvd_mul_right q p) with h₁|h₁
    · omega
    have := Nat.mul_lt_mul_of_pos_left hp.one_lt hq'.pos
    omega
  right
  by_cases hrp : r ∣ a (p+1)
  · left
    have hdp := (hr.coprime_iff_not_dvd.mpr hreq).mul_dvd_of_dvd_of_dvd hrp hPE
    have hlt' : a p+2 ≤ a (p+1) := by
      by_contra! hh
      have hc : ¬ (p+1).Prime := by
        intro hh'
        have := (Nat.dvd_prime hh').mp (show 2 ∣ p+1 from ⟨q,h⟩)
        omega
      exact hmin (p+1) (by omega) hp2 hc (by rw [Nat.add_sub_cancel]; omega)
    exact ⟨hrp,multiple hF hE (by omega) hV hrp
      (Nat.le_of_dvd (by omega) hdp) hlt' hM⟩
  right
  have hd : a (p+1) ∣ a (p-1)*l*r := by
    rw [mul_assoc,← he]
    apply term_dvd
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..
  have hd' := (hr.coprime_iff_not_dvd.mpr hrp).symm.dvd_of_dvd_mul_right hd
  rw [hK] at hd'
  exact ⟨hrp,away hF hE hK2 hX hlo hd' hPE hlt hM⟩

end A211384FreeGeneral
