import A211384FreeGeneral

/-!
# Bounds on both sides of a common factor

For a first composite unit step p² beyond 25 write p+1=2q,
X=a(p), Y=a(p−1), E=a(q), F=a(q−1), P=a(p+1), and a(p²−1)=YV.
Put U=gcd(V,P), W=V/U. Both U and W must be large. In fact, if
P−X ≤ MF, each must satisfy a cubic inequality involving only
X, M, gcd(E,F) and E−F. In the proof any splitting V=UW with
U dividing P and P dividing YU works. There are no primality
or perfect power hypotheses on V, U, W, or any term.
-/

namespace A211384FreeCommon
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1800000

private theorem lower {K E F X P M l : ℕ} (hF : 0 < F) (hE : F < E)
    (hK : 2 ≤ K) (hX : X = K*F+1) (hl : 0 < l)
    (hP : P ∣ K*F*l) (hd : E ∣ P) (hlt : X < P) (hup : P ≤ X+M*F) :
    K ≤ (M+1)*(l-1) ∧ E ≤ K*l*E.gcd F ∧ X ≤ (M+1)^2*l*(l-1)^2*E.gcd F := by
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
  refine ⟨h5,hh,?_⟩
  calc
    _ ≤ K*E := by
      have := Nat.mul_lt_mul_of_pos_left hE (show 0 < K by omega)
      omega
    _ ≤ (M+1)*(l-1)*((M+1)*(l-1)*l*E.gcd F) := Nat.mul_le_mul h5 h6
    _ = _ := by ring

private theorem upper {K E F X P H M U W : ℕ} (hF : 0 < F) (hE : F < E)
    (hK : 2 ≤ K) (hX : X = K*F+1) (hH : 0 < H)
    (hv : X*H+1 = W*U) (hu : U ∣ P) (he : E ∣ P)
    (hlt : X+2 ≤ P) (hup : P ≤ X+M*F)
    (hreg : ¬ (H=1 ∧ K=2 ∧ E=F+1)) :
    K < W*M ∧ X < W*(K+M)*K*(E-F) ∧ X < W^2*(W+1)*M^2*(E-F) := by
  have hw := Nat.pos_of_mul_pos_right (show 0 < W*U by omega)
  have hz : 1 < H*(P-X) := (show 1 < P-X by omega).trans_le
    (Nat.le_mul_of_pos_left _ hH)
  have hdiv : U ∣ H*(P-X)-1 := by
    apply (Nat.dvd_add_right (show U ∣ X*H+1 by rw [hv]; exact dvd_mul_left ..)).mp
    have he' : X*H + H*(P-X) = P*H := by
      rw [mul_comm H (P-X),← add_mul,Nat.add_sub_of_le (by omega)]
    rw [show X*H+1+(H*(P-X)-1) = P*H by omega]
    exact dvd_mul_of_dvd_left hu _
  have h1 : U ≤ H*(M*F) := by
    apply (Nat.le_of_dvd (Nat.sub_pos_of_lt hz) hdiv).trans
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (by omega))
  have hk : K < W*M := by
    apply Nat.lt_of_mul_lt_mul_right (a:=F*H)
    calc
      _ = K*F*H := by ring
      _ ≤ X*H := Nat.mul_le_mul_right _ (by omega)
      _ < W*U := by omega
      _ ≤ W*(H*(M*F)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  let D := E-F
  have hd : 1 ≤ D := Nat.sub_pos_of_lt hE
  have hd' : E = F+D := (Nat.add_sub_of_le hE.le).symm
  have hs : 2 ≤ K*D := hK.trans (Nat.le_mul_of_pos_right _ hd)
  have hs' := Nat.le_mul_of_pos_left (K*D-1) hH
  have hh : H*(K*D-1) ≠ 1 := by
    intro hh'
    have hH' := Nat.le_mul_of_pos_right H (show 0 < K*D-1 by omega)
    have hk' := Nat.le_mul_of_pos_right K hd
    have hd2 := Nat.mul_le_mul_right D hK
    exact hreg ⟨by omega,by omega,by omega⟩
  have hg : U.gcd E ≤ H*(K*D) := by
    have hz' : 0 < H*(K*D-1)-1 := by omega
    have h₁ : X*H+1 + (H*(K*D-1)-1) = E*(H*K) := by
      have h₂ : X*H + H*(K*D) = E*(H*K)+H := by rw [hX,hd']; ring
      rw [Nat.mul_sub H (K*D) 1,mul_one] at hz' ⊢
      omega
    have hdiv' : U.gcd E ∣ H*(K*D-1)-1 := by
      apply (Nat.dvd_add_right (show U.gcd E ∣ X*H+1 by
        rw [hv]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _)).mp
      rw [h₁]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _
    exact (Nat.le_of_dvd hz' hdiv').trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  have hu' : U ≤ (K+M)*(H*(K*D)) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < E by omega)
    have hp : P ≤ (K+M)*E := by
      have h₂ := Nat.mul_lt_mul_of_pos_left hE (show 0 < K by omega)
      have h₃ := Nat.mul_le_mul_left M hE.le
      rw [add_mul]
      omega
    calc
      U*E = Nat.lcm U E*U.gcd E := (Nat.lcm_mul_gcd ..).symm
      _ ≤ (K+M)*E*(H*(K*D)) := Nat.mul_le_mul
        ((Nat.le_of_dvd (by omega : 0 < P) (Nat.lcm_dvd hu he)).trans hp) hg
      _ = _ := by ring
  have hx : X < W*(K+M)*K*D := by
    apply Nat.lt_of_mul_lt_mul_right (a:=H)
    calc
      _ < W*U := by omega
      _ ≤ W*((K+M)*(H*(K*D))) := Nat.mul_le_mul_left _ hu'
      _ = _ := by ring
  refine ⟨hk,hx,hx.trans_le ?_⟩
  calc
    _ ≤ W*(W*M+M)*(W*M)*D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right hk.le _)) hk.le)
    _ = _ := by unfold D; ring

theorem split {p q U W M : ℕ} (hp : p.Prime) (hq : 26 ≤ q)
    (h : p+1=2*q) (hu : a (p^2) = a (p^2-1)+1)
    (hv : U ∣ a (p+1)) (hd : a (p+1) ∣ a (p-1)*U)
    (he : a (p^2-1) = a (p-1)*(W*U))
    (hM : a (p+1) ≤ a p + M*a (q-1))
    (hmin : ∀ j : ℕ, 26 ≤ j → j < p^2 → ¬ j.Prime → a j ≠ a (j-1)+1) :
    a p ≤ (M+1)^2*U*(U-1)^2*Nat.gcd (a q) (a (q-1)) ∧
    a p < W^2*(W+1)*M^2*(a q - a (q-1)) ∧
    ∃ K : ℕ, a (p-1) = K*a (q-1) ∧ K ≤ (M+1)*(U-1) ∧ K < W*M ∧
      a q ≤ K*U*Nat.gcd (a q) (a (q-1)) ∧ a p < W*(K+M)*K*(a q - a (q-1)) := by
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
  have hp2 : p+1 < p^2 := by nlinarith
  have hreg : ¬ (k+w=1 ∧ K=2 ∧ a q=a (q-1)+1) := by
    rintro ⟨hH,hK',hEq⟩
    have hq' : q.Prime := by
      by_contra hn
      exact hmin q hq (by omega) hn hEq
    rw [hH,mul_one,← hp',← sq] at ha
    have h2 : a p+1 = 2*a q := by rw [hX,hK',hEq]; omega
    have hbad := A211384Largest.descent hp hq' (by omega) h ha h2
    apply hmin (q*p) (by nlinarith) (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos) _ hbad
    intro hpr
    rcases (Nat.dvd_prime hpr).mp (dvd_mul_right q p) with h₁|h₁
    · omega
    have := Nat.mul_lt_mul_of_pos_left hp.one_lt hq'.pos
    omega
  have hlt' : a p+2 ≤ a (p+1) := by
    by_contra! hh
    have hc : ¬ (p+1).Prime := by
      intro hh'
      have := (Nat.dvd_prime hh').mp (show 2 ∣ p+1 from ⟨q,h⟩)
      omega
    exact hmin (p+1) (by omega) hp2 hc (by rw [Nat.add_sub_cancel]; omega)
  have hu0 := Nat.pos_of_mul_pos_left (show 0 < W*U by omega)
  rw [hK] at hd
  obtain ⟨hl₁,hl₂,hl₃⟩ := lower hF hE hK2 hX hu0 hd hPE hlt hM
  obtain ⟨hu₁,hu₂,hu₃⟩ := upper hF hE hK2 hX (by omega) hV hv hPE hlt' hM hreg
  exact ⟨hl₃,hu₃,K,hK,hl₁,hu₁,hl₂,hu₂⟩

theorem common {p q V M : ℕ} (hp : p.Prime) (hq : 26 ≤ q)
    (h : p+1=2*q) (hu : a (p^2) = a (p^2-1)+1)
    (he : a (p^2-1) = a (p-1)*V)
    (hM : a (p+1) ≤ a p + M*a (q-1))
    (hmin : ∀ j : ℕ, 26 ≤ j → j < p^2 → ¬ j.Prime → a j ≠ a (j-1)+1) :
    let U := Nat.gcd V (a (p+1))
    let W := V/U
    a p ≤ (M+1)^2*U*(U-1)^2*Nat.gcd (a q) (a (q-1)) ∧
    a p < W^2*(W+1)*M^2*(a q - a (q-1)) := by
  intro U W
  have hP : a (p+1) ∣ a (p-1)*V := by
    rw [← he]
    apply term_dvd
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..
  have hU : a (p+1) ∣ a (p-1)*U := by
    unfold U
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd hP (dvd_mul_left ..)
  have hV : a (p^2-1) = a (p-1)*(W*U) := by
    rw [he,show W*U = V from Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
  obtain ⟨h₁,h₂,_⟩ := split hp hq h hu (Nat.gcd_dvd_right ..) hU hV hM hmin
  exact ⟨h₁,h₂⟩

end A211384FreeCommon
