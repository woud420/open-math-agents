import A211384Joint

/-!
# A two-sided restriction at twin primes

Write X = a(p), Y = a(p+1), Z = a(p−2) and D = Y−X. Under square
equality with p+2 prime, the quotient K = (D²−1)/Y is 3 modulo 4.
Any common divisor g of Z and X−1 divides Y(Y+1), with the two
coprime parts dividing K+1 and K+3, respectively. This gives lower
bounds on D in terms of earlier common factors.
-/

namespace A211384SquareTwin
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384Joint
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

private theorem arithmetic {X Y D Z K u g : ℕ}
    (hY : 0 < Y) (hD : X+D=Y) (hK : D^2=Y*K+1)
    (hu : X^2=Y*(u+1)+1) (hv : Z ∣ (Y+1)*u)
    (hg : g ∣ Z) (hg' : g ∣ X-1) (hx : 1 ≤ X) :
    u+1+Y=2*X+K ∧ g ∣ Y*(Y+1) ∧ g ∣ (K+1)*(K+3) ∧
    g.gcd Y ∣ K+1 ∧ g.gcd (Y+1) ∣ K+3 ∧
    (Z.Coprime (Y+1) → g ∣ K+1) := by
  have hm : u+1+Y=2*X+K := by
    apply Nat.eq_of_mul_eq_mul_left hY
    nlinarith only [congrArg (fun n => n^2) hD,congrArg (fun n => X*n) hD,hK,hu]
  have ha : g ∣ Y*(u+1) := by
    rw [show Y*(u+1)=X^2-1 by omega,show X^2-1=(X+1)*(X-1) by
      simpa using Nat.pow_two_sub_pow_two X 1]
    exact dvd_mul_of_dvd_right hg' _
  have hb := hg.trans hv
  have hc : g ∣ Y*(Y+1) := by
    have hh := dvd_mul_of_dvd_left ha (Y+1)
    rw [show Y*(u+1)*(Y+1)=Y*((Y+1)*u)+Y*(Y+1) by ring] at hh
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hb Y)).mp hh
  have hf : g ∣ (Y+1)*(K+1) := by
    have hh := dvd_add hb hc
    rw [mul_comm Y (Y+1),← mul_add,show u+Y = 2*(X-1)+(K+1) by omega,mul_add] at hh
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hg' 2) (Y+1))).mp hh
  have hj : g ∣ Y*(K+3) := by
    have hh := dvd_add ha hc
    rw [← mul_add,show u+1+(Y+1) = 2*(X-1)+(K+3) by omega,mul_add] at hh
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hg' 2) Y)).mp hh
  have hl : g ∣ (K+1)*(K+3) := by
    have hh := dvd_mul_of_dvd_left hf (K+3)
    rw [show (Y+1)*(K+1)*(K+3)=Y*(K+3)*(K+1)+(K+1)*(K+3) by ring] at hh
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hj (K+1))).mp hh
  have h₁ : g.gcd Y ∣ K+1 := by
    have hh := (Nat.gcd_dvd_left g Y).trans hf
    rw [add_mul,one_mul] at hh
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _)).mp hh
  have h₂ : g.gcd (Y+1) ∣ K+3 := by
    have hh := (Nat.gcd_dvd_left g (Y+1)).trans hj
    have hh' := dvd_mul_of_dvd_left (Nat.gcd_dvd_right g (Y+1)) (K+3)
    rw [add_mul,one_mul] at hh'
    exact (Nat.dvd_add_right hh).mp hh'
  exact ⟨hm,hc,hl,h₁,h₂,fun h => (h.of_dvd_left hg).dvd_of_dvd_mul_left hf⟩

theorem quotient {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : a (p^2) = (a p)^2) (ht : (p+2).Prime) :
    let X := a p
    let Y := a (p+1)
    let Z := a (p-2)
    let D := Y-X
    ∃ K, K%4=3 ∧ D^2=Y*K+1 ∧
      ∀ g, g ∣ Z → g ∣ a (p-1) →
        g ∣ Y*(Y+1) ∧ g ∣ (K+1)*(K+3) ∧
        g.gcd Y ∣ K+1 ∧ g.gcd (Y+1) ∣ K+3 ∧
        (Z.Coprime (Y+1) → g ∣ K+1) := by
  let X := a p
  let Y := a (p+1)
  let Z := a (p-2)
  let D := Y-X
  obtain ⟨u,_,hu,_,_,hv,hw,h8,_⟩ := twin hp hp5 he ht
  have h₀ := A211384GapDescent.equality hp (by omega) he
  have h₁ : X^2=Y*(u+1)+1 := by unfold X Y; rw [← hv,← h₀,he]
  have h₃ := OMA.A211384.prime_increment (p+2) (by omega) ht
  rw [show p+2-1=p+1 by omega] at h₃
  rw [h₃] at hw
  obtain ⟨hD,_,hd,_⟩ := A211384OddSquare.signed hp (by omega)
    (show 2 ≤ 2 by decide) he h₀
  obtain ⟨K,hK⟩ := hd (by decide)
  have hD' : D^2=Y*K+1 := by
    change D^2-1=Y*K at hK
    change 2 ≤ D at hD
    have hh := one_lt_pow₀ (by omega : 1 < D) (by decide : 2 ≠ 0)
    omega
  have hX : 1 ≤ X := positive _ hp.pos
  have hY : 0 < Y := positive _ (by omega)
  have hXY : X+D=Y := Nat.add_sub_of_le (increasing (show p < p+1 by omega)).le
  have h₂ := (arithmetic (Z:=Z) (g:=1) hY hXY hD' h₁ hw (one_dvd _) (one_dvd _) hX).1
  have h₂' : Odd X := by
    have h : 2 ∣ Y := (by decide : 2 ∣ 8).trans h8
    rw [Nat.odd_iff]
    by_contra hh
    have hh' := (show 2 ∣ X by omega).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    have := dvd_mul_of_dvd_left h (u+1)
    omega
  rw [Nat.odd_iff] at h₂'
  change 8 ∣ Y at h8
  refine ⟨K,by omega,hD',?_⟩
  intro g hg hg'
  have hx' : g ∣ X-1 := by
    unfold X
    rw [OMA.A211384.prime_increment p (by omega) hp,Nat.add_sub_cancel]
    exact hg'
  exact (arithmetic (Z:=Z) (g:=g) hY hXY hD' h₁ hw hg hx' hX).2

theorem bound {p g : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : a (p^2) = (a p)^2) (ht : (p+2).Prime)
    (hg : g ∣ a (p-2)) (hg' : g ∣ a (p-1)) :
    let Y := a (p+1)
    let D := Y-a p
    3*Y < D^2 ∧
    g*Y^2 < (D^2+Y)*(D^2+3*Y) ∧
    (g.gcd Y)*Y < D^2+Y ∧
    (g.gcd (Y+1))*Y < D^2+3*Y ∧
    ((a (p-2)).Coprime (a (p+2)) → g*Y < D^2+Y) := by
  obtain ⟨K,hK,hk,h⟩ := quotient hp hp5 he ht
  obtain ⟨_,hG,hl,hr,hc⟩ := h g hg hg'
  let Y := a (p+1)
  let D := Y-a p
  change D^2=Y*K+1 at hk
  have hY : 0 < Y := positive _ (by omega)
  have h₁ : (K+1)*Y < D^2+Y := by rw [add_mul,one_mul,mul_comm K]; omega
  have h₂ : (K+3)*Y < D^2+3*Y := by rw [add_mul,mul_comm K]; omega
  have h₃ := Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hG
  have hy : 3*Y < D^2 := by
    have := Nat.mul_le_mul_left Y (by omega : 3 ≤ K)
    rw [mul_comm 3]; omega
  refine ⟨hy,?_,(Nat.mul_le_mul_right Y (Nat.le_of_dvd (by omega) hl)).trans_lt h₁,
    (Nat.mul_le_mul_right Y (Nat.le_of_dvd (by omega) hr)).trans_lt h₂,?_⟩
  · apply (Nat.mul_le_mul_right (Y^2) h₃).trans_lt
    rw [show ((K+1)*(K+3))*Y^2 = ((K+1)*Y)*((K+3)*Y) by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt h₁ h₂
  intro hcop
  have hh := OMA.A211384.prime_increment (p+2) (by omega) ht
  rw [hh,show p+2-1=p+1 by omega] at hcop
  exact (Nat.mul_le_mul_right Y (Nat.le_of_dvd (Nat.succ_pos _) (hc hcop))).trans_lt h₁

theorem common {p g : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : a (p^2) = (a p)^2) (ht : (p+2).Prime)
    (hg : g ∣ a (p-2)) (hg' : g ∣ (a p)^2-1) :
    g ∣ a (p+1)*a (p+2) ∧
    ((a (p-2)).Coprime (a (p+2)) → g ∣ a (p+1)) := by
  obtain ⟨u,_,_,_,_,hv,hw,_⟩ := twin hp hp5 he ht
  have hu : g ∣ a (p+1)*(u+1) := by
    rw [← hv,← Nat.add_sub_cancel (a (p^2-1)) 1,
      ← A211384GapDescent.equality hp (by omega) he,he]
    exact hg'
  have hu' := hg.trans hw
  have h := dvd_mul_of_dvd_left hu (a (p+2))
  rw [show a (p+1)*(u+1)*a (p+2) = a (p+1)*(a (p+2)*u)+a (p+1)*a (p+2) by ring] at h
  have hh := (Nat.dvd_add_right (dvd_mul_of_dvd_right hu' (a (p+1)))).mp h
  exact ⟨hh,fun hc => (hc.of_dvd_left hg).dvd_of_dvd_mul_right hh⟩

end A211384SquareTwin
