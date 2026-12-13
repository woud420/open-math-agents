import A211384OrderPair
import A211384TwoCrossings

/-!
# Multiplier bound from the upper half-index

Write X = a(p), Y = X−1, p+1 = 2q, E = a(q), D = E−a(q−1),
and Y = K a(q−1). At a unit step a(p²−1) = Y(XH+1), reducing
modulo E gives E ∣ KD(H(KD−1)−1). If KD=2 then the gap is one
at q and K=2. The two-crossing argument excludes this equality
case when q is prime and two nearby primes occur after p.
-/

namespace A211384HalfMultiplier
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1200000

private theorem reduced {X Y E H K D : ℕ} (hX : X=Y+1)
    (hY : Y+K*D = K*E) (hH : 0 < H) (hKD : 2 ≤ K*D)
    (hd : E ∣ Y*(X*H+1)) :
    E ∣ (K*D)*(H*(K*D-1)-1) := by
  have h₁ : X+(K*D-1) = K*E := by omega
  have h₂ : 1 ≤ H*(K*D-1) := Nat.mul_pos hH (by omega)
  have h₃ : X*H+1+(H*(K*D-1)-1) = H*(K*E) := by
    rw [← h₁,mul_add,mul_comm H X]
    omega
  have h₄ : E ∣ (K*D)*(X*H+1) := by
    apply (Nat.dvd_add_right hd).mp
    rw [← add_mul,hY]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  apply (Nat.dvd_add_right h₄).mp
  rw [← mul_add,h₃]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left ..) _) _

theorem residue {p q H K : ℕ} (hp : p.Prime) (hq : 2 ≤ q)
    (h : p+1 = 2*q) (hH : 0 < H) (hK : a (p-1) = K*a (q-1))
    (hb : a (p^2-1) = a (p-1)*(a p*H+1)) :
    let D := a q-a (q-1)
    2 ≤ K ∧ a q ∣ (K*D)*(H*(K*D-1)-1) ∧
    ((K=2 ∧ D=1 ∧ H=1) ∨ a q < H*(K*D)^2) := by
  let D := a q-a (q-1)
  have hq' := increasing (show q-1 < q by omega)
  have hD : 0 < D := by unfold D; omega
  have hd : q ∣ p^2-1 := by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1,h]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hK2 : 2 ≤ K := by
    have hg := increasing (show q-1<p-1 by omega)
    rw [hK] at hg
    exact Nat.lt_of_mul_lt_mul_right (show 1*a (q-1) < K*a (q-1) by omega)
  have hKD : 2 ≤ K*D := hK2.trans (Nat.le_mul_of_pos_right _ hD)
  have hY : a (p-1)+K*D=K*a q := by
    rw [hK,← mul_add,show a (q-1)+D = a q by unfold D; omega]
  have hdiv := reduced (OMA.A211384.prime_increment p (by omega) hp) hY hH hKD
    (E:=a q) (by rw [← hb]; exact term_dvd hd)
  refine ⟨hK2,hdiv,?_⟩
  change K=2 ∧ D=1 ∧ H=1 ∨ a q < H*(K*D)^2
  have h₀ := Nat.le_mul_of_pos_left (K*D-1) hH
  rcases eq_or_ne (H*(K*D-1)) 1 with h₁|h₁
  · have h₂ := Nat.le_mul_of_pos_right H (show 0 < K*D-1 by omega)
    have h₃ := Nat.le_mul_of_pos_right K hD
    have h₄ := Nat.mul_le_mul_right D hK2
    exact Or.inl ⟨by omega,by omega,by omega⟩
  right
  have h₂ := Nat.le_of_dvd (Nat.mul_pos (show 0 < K*D by omega)
    (show 0 < H*(K*D-1)-1 by omega)) hdiv
  have h₃ := Nat.mul_le_mul_left H (show K*D-1 ≤ K*D by omega)
  rw [sq,mul_left_comm]
  exact h₂.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

theorem bound {p q H K s r : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q)
    (h : p+1 = 2*q) (hH : 0 < H) (hK : a (p-1) = K*a (q-1))
    (hu : a (p^2) = a (p^2-1)+1) (hb : a (p^2-1) = a (p-1)*(a p*H+1))
    (hs : 2 ≤ s) (hr : s < r) (hr' : r^2 ≤ p)
    (ht : (p+s).Prime) (hv : (p+r).Prime) :
    a q < H*K^2 := by
  have hq' := OMA.A211384.prime_increment q hq3 hq
  obtain ⟨_,_,hh⟩ := residue hp hq.two_le h hH hK hb
  rw [show a q-a (q-1)=1 by omega,mul_one] at hh
  rcases hh with ⟨hK',_,hH'⟩|hh
  · have hx := OMA.A211384.prime_increment p (by omega) hp
    have hm : a (p^2)=(a p)^2 := by
      rw [hu,hb,hH',mul_one,hx]
      ring
    have hsmall := A211384TwoCrossings.successor_small hp (by omega) hs hr hr' ht hv hm
    have ho : 2 ∣ q-1 := by obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega); omega
    have h₁ := (show 3 ∣ a 2 by decide).trans (term_dvd ho)
    have h₂ := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬ 3 ∣ a q by omega)
    have h₃ := h₂.mul_dvd_of_dvd_of_dvd
      ((show 3 ∣ a 2 by decide).trans (term_dvd (dvd_mul_right 2 q)))
      (term_dvd (dvd_mul_left q 2))
    have h₄ := Nat.le_of_dvd (positive _ (by omega)) h₃
    rw [h] at hsmall
    rw [hK'] at hK
    omega
  exact hh

private theorem first {E w : ℕ} (hE : 32 ≤ E)
    (hd : (E+2)*E ∣ w*((E+2)*(E-1)+1+1)) :
    E+2 ∣ w := by
  have h : (E+2)*(E-1)+1+1=(E+1)*E := by
    rw [Nat.mul_sub,mul_one,add_mul,add_mul,one_mul]
    have := Nat.mul_le_mul_left E hE
    omega
  rw [h,← mul_assoc] at hd
  have h₀ := Nat.dvd_of_mul_dvd_mul_right (show 0 < E by omega) hd
  have h₁ : (E+2).Coprime (E+1) := by
    rw [show E+2=E+1+1 by omega,Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  exact h₁.dvd_of_dvd_mul_right h₀

private theorem second {E w : ℕ} (hE : 32 ≤ E) (he : E.Prime)
    (h₃ : 3 ∣ E-1)
    (hd : (9*E-6)*E ∣ w*(9*E*(E-1)+1+1)) :
    3*E ∣ w := by
  have h₁ : 3*E ∣ (9*E-6)*E := Nat.mul_dvd_mul (by omega) dvd_rfl
  have h₂ : E.Coprime (9*E*(E-1)+1+1) := by
    apply he.coprime_iff_not_dvd.mpr
    intro h
    rw [add_assoc,Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left ..) _)] at h
    have := Nat.le_of_dvd (by decide : 0 < 1+1) h
    omega
  have h₄ : Nat.Coprime 3 (9*E*(E-1)+1+1) := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    have h₅ := dvd_mul_of_dvd_right h₃ (9*E)
    omega
  exact (Nat.coprime_mul_iff_left.mpr ⟨h₄,h₂⟩).dvd_of_dvd_mul_right (h₁.trans hd)

theorem strong_common {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq' : 32 ≤ q)
    (h : p+1=2*q) (he : (a q).Prime) (hx : (a p).Prime)
    (hm : a (p^2) = (a p)^2) :
    (∀ i, A211384TwoCrossings.Top p i → a q+2 ∣ a (i-1)) ∨
    (∀ i, A211384TwoCrossings.Top p i → 3*a q ∣ a (i-1)) := by
  have hp3 : 3 ≤ p := by omega
  have hE := hq'.trans (increasing.id_le q)
  have h₃ : 3 ∣ a q-1 := by
    rw [OMA.A211384.prime_increment q (by omega) hq,Nat.add_sub_cancel]
    exact (show 3 ∣ a 2 by decide).trans (term_dvd (show 2 ∣ q-1 by
      obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega)
      omega))
  have hc := (A211384SquareInterval.equality hp hp3
    (A211384GapDescent.equality hp hp3 hm) hm).1
  have hd (i : ℕ) (hi : A211384TwoCrossings.Top p i) :
      a (p+1) ∣ a (i-1)*(a (p-1)+1+1) := by
    obtain ⟨hi,hi3,hlt,hhalf⟩ := hi
    rw [← OMA.A211384.prime_increment p hp3 hp]
    exact (A211384SquareRatios.failure hp hx hc hi hi3 hlt hhalf).2.2
  rcases A211384OrderPair.square_pair hp hq hq' h he hm with ⟨hY,hQ⟩|⟨hY,hQ⟩
  · left
    intro i hi
    apply first hE
    rw [← hY,← hQ]
    exact hd i hi
  right
  intro i hi
  apply second hE he h₃
  rw [← hY,← hQ]
  exact hd i hi

end A211384HalfMultiplier
