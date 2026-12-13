import A211384ResidueJoint

/-!
# Simultaneous congruences for repeated factors in A211384

Write X=a(p), Y=a(p−1)=X−1, B=a(p²−1). At a unit step
M = gcd(a(p²),X^k) and N = gcd(B,Y^j) are coprime. Thus B is
fixed modulo MN. A geometric series computes the residue, with a
particularly short expression when k=2. All divisors of M and N
also work, regardless of any remaining factors at either index.
-/

namespace A211384ResidueCRT
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research Finset

set_option maxHeartbeats 1200000

def inverse (X j k : ℕ) : ℕ := ((∑ i ∈ range k, X^i)^j) % X^k

private theorem signed {X Y B M N j k f : ℕ}
    (hx : X = Y+1) (hma : M ∣ B+1) (hm : M ∣ X^k)
    (hnb : N ∣ B) (hn : N ∣ Y^j)
    (hf : f ≡ (∑ i ∈ range k, X^i)^j [MOD M]) :
    (Even j → M*N ∣ B + Y^j*f) ∧ (Odd j → B ≡ Y^j*f [MOD M*N]) := by
  have hco : M.Coprime N := by
    have hc : (B+1).Coprime B := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left B)
    exact (hc.of_dvd_left hma).of_dvd_right hnb
  let S := ∑ i ∈ range k, X^i
  have ht : Y*S+1 = X^k := by
    rw [mul_comm]
    dsimp [S]
    rw [hx]
    exact geom_sum_mul_add Y k
  have hs : (Y:ZMod M)*S = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hd : M ∣ Y*S+1 := by rw [ht]; exact hm
    simpa using (ZMod.natCast_eq_zero_iff ..).mpr hd
  have hb : (B:ZMod M) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff ..).mpr hma
  have hw : ((Y^j*f : ℕ) : ZMod M) = (-1)^j := by
    rw [Nat.cast_mul,(ZMod.natCast_eq_natCast_iff ..).mpr hf,Nat.cast_pow,Nat.cast_pow,
      ← mul_pow,hs]
  have hnf := dvd_mul_of_dvd_left hn f
  constructor
  · intro he
    apply hco.mul_dvd_of_dvd_of_dvd _ (dvd_add hnb hnf)
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,hb,hw,he.neg_one_pow,neg_add_cancel]
  · intro ho
    apply (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
    refine ⟨?_,(Nat.modEq_zero_iff_dvd.mpr hnb).trans (Nat.modEq_zero_iff_dvd.mpr hnf).symm⟩
    rw [← ZMod.natCast_eq_natCast_iff,hb,hw,ho.neg_one_pow]

theorem crt {p M N j k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1)
    (hma : M ∣ a (p^2)) (hm : M ∣ (a p)^k)
    (hnb : N ∣ a (p^2-1)) (hn : N ∣ (a (p-1))^j) :
    let w := (a (p-1))^j * inverse (a p) j k
    (Even j → M*N ∣ a (p^2-1)+w) ∧ (Odd j → a (p^2-1) ≡ w [MOD M*N]) := by
  rw [hu] at hma
  exact signed (OMA.A211384.prime_increment p hp3 hp) hma hm hnb hn
    ((Nat.mod_modEq ..).of_dvd hm)

private theorem linear (X j : ℕ) : 1+j*X ≡ (1+X)^j [MOD X^2] := by
  induction j with
  | zero => simp only [zero_mul,add_zero,pow_zero]; exact Nat.ModEq.rfl
  | succ j ih =>
    rw [pow_succ]
    apply Nat.ModEq.trans _ (ih.mul_right _)
    rw [show (1+j*X)*(1+X) = X^2*j+(1+(j+1)*X) by ring]
    exact Nat.ModEq.modulus_mul_add.symm

theorem quadratic {p M N j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1)
    (hma : M ∣ a (p^2)) (hm : M ∣ (a p)^2)
    (hnb : N ∣ a (p^2-1)) (hn : N ∣ (a (p-1))^j) :
    let w := (a (p-1))^j * (1+j*a p)
    (Even j → M*N ∣ a (p^2-1)+w) ∧ (Odd j → a (p^2-1) ≡ w [MOD M*N]) := by
  rw [hu] at hma
  apply signed (OMA.A211384.prime_increment p hp3 hp) hma hm hnb hn
  simpa [sum_range_succ] using (linear (a p) j).of_dvd hm

theorem bound {p j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (he : Even j) :
    let M := (a (p^2)).gcd ((a p)^2)
    let N := (a (p^2-1)).gcd ((a (p-1))^j)
    M*N ≤ a (p^2-1) + (a (p-1))^j * (1+j*a p) := by
  have hy := positive (p-1) (by omega)
  apply Nat.le_of_dvd (by positivity)
  exact (quadratic hp hp3 hu (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
    (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)).1 he



/-- The two factors left over after removing XY have an exact gcd with XY. -/
theorem shared_exact {X Y H : ℕ} (hx : X = Y+1) :
    Nat.gcd (X*Y) ((Y*H+1)*(X*H+1)) = Nat.gcd (X*Y) (H+X+Y) := by
  let U := Y*H+1
  let V := X*H+1
  have h₁ : (X+Y)*(U*V) = X*Y*((X+Y)*H^2+4*H) + (H+X+Y) := by
    dsimp [U,V]
    rw [hx]
    ring
  have h₂ : (H+X+Y)*(X+Y) + X*Y*H^2 = X*Y*4 + U*V := by
    dsimp [U,V]
    rw [hx]
    ring
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    have hd := dvd_mul_of_dvd_right (Nat.gcd_dvd_right (X*Y) (U*V)) (X+Y)
    rw [h₁] at hd
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _)).mp hd
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    have hd := dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (X*Y) (H+X+Y)) (X+Y))
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) (H^2))
    rw [h₂] at hd
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _)).mp hd

theorem shared_linear {X Y H : ℕ} (hx : X = Y+1) :
    Nat.gcd (X*Y) ((Y*H+1)*(X*H+1)) ≤ H+X+Y := by
  rw [shared_exact hx]
  exact Nat.gcd_le_right _ (by omega)

theorem restricted {p H d : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a (p^2) = a p*(a (p-1)*H+1))
    (hb : a (p^2-1) = a (p-1)*(a p*H+1))
    (hd : d ∣ a p*a (p-1)) :
    (a p*a (p-1)*d ∣ a (p^2)*a (p^2-1) ↔ d ∣ H+a p+a (p-1)) := by
  have hpos := Nat.mul_pos (positive _ hp.pos) (positive _ (by omega : 0 < p-1))
  have hdg (x : ℕ) : d ∣ Nat.gcd (a p*a (p-1)) x ↔ d ∣ x :=
    ⟨fun h => h.trans (Nat.gcd_dvd_right ..),Nat.dvd_gcd hd⟩
  rw [ha,hb,mul_mul_mul_comm (a p) (_+1),Nat.mul_dvd_mul_iff_left hpos,
    ← hdg ((a (p-1)*H+1)*(a p*H+1)),shared_exact (OMA.A211384.prime_increment p hp3 hp),hdg]

end A211384ResidueCRT
