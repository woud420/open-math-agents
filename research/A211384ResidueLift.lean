import A211384ResidueCRT
import A211384FreeResidue

/-!
# Lifting multiplicity congruences to a cube

Suppose a(p²)=B+1 is divisible by X^k, with X=a(p)=Y+1.
After extracting X^k write a(p²)=X^k(1+Yc). Simultaneous divisibility
of B and Y³ by q forces c+k ≡ Y * choose(k+1,2) modulo q/gcd(q,Y).
In particular q=216 is always available at primes p≥5.
-/

namespace A211384ResidueLift
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

private theorem inverse {q : ℕ} (y : ZMod q) (hy : y^3 = 0) (k : ℕ) :
    (y+1)^k * (1+y^2*(Nat.choose (k+1) 2:ℕ)-y*k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_assoc,Nat.choose_succ_succ (k+1) 1,Nat.choose_one_right]
    push_cast
    have he (t : ZMod q) :
        (y+1)*(1+y^2*((k+1)+t)-y*(k+1)) = 1+y^2*t-y*k+y^3*(k+1+t) := by ring
    rw [he,hy,zero_mul,add_zero]
    exact ih

theorem cubic {Y B k c q : ℕ} (hq : 0 < q)
    (ha : B+1 = (Y+1)^k*(1+Y*c)) (hd : q ∣ B) (hy : q ∣ Y^3) :
    c+k ≡ Y * Nat.choose (k+1) 2 [MOD q / q.gcd Y] := by
  have h₀ : ((Y:ZMod q)+1)^k*(1+(Y:ZMod q)*c) = 1 := by
    have he := congrArg (fun n : ℕ => (n : ZMod q)) ha.symm
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff ..).mpr hd,zero_add] using he
  have hi := inverse (Y:ZMod q)
    (by simpa using (ZMod.natCast_eq_zero_iff ..).mpr hy) k
  have hm : 1+(Y:ZMod q)*c = 1+(Y:ZMod q)^2*(Nat.choose (k+1) 2:ℕ)-(Y:ZMod q)*k := by
    calc
      _ = (((Y:ZMod q)+1)^k*(1+(Y:ZMod q)^2*(Nat.choose (k+1) 2:ℕ)-(Y:ZMod q)*k))*
          (1+(Y:ZMod q)*c) := by rw [hi,one_mul]
      _ = _ := by rw [mul_right_comm,h₀,one_mul]
  apply Nat.ModEq.cancel_left_div_gcd hq
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  linear_combination hm

theorem lift {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hk : (a p)^k ∣ a (p^2)) :
    let Y := a (p-1)
    ∃ c : ℕ, a (p^2) = (a p)^k*(1+Y*c) ∧
      ∀ q, 0 < q → q ∣ a (p^2-1) → q ∣ Y^3 →
        c+k ≡ Y*Nat.choose (k+1) 2 [MOD q / q.gcd Y] := by
  obtain ⟨c,he,_⟩ := A211384ResidueJoint.joint hp hp3 hu hk
  refine ⟨c,he,fun _ hq hd hy => cubic hq ?_ hd hy⟩
  rwa [hu,OMA.A211384.prime_increment p hp3 hp] at he

private theorem gcd_eq_six {Y : ℕ} (h6 : 6 ∣ Y) (h4 : ¬4 ∣ Y)
    (h9 : ¬9 ∣ Y) : (216:ℕ).gcd Y = 6 := by
  apply (Nat.gcd_eq_iff ..).mpr
  refine ⟨by decide,h6,?_⟩
  intro d hd hy
  have table : ∀ i : Fin 217, i.val ∣ 216 → ¬4 ∣ i.val → ¬9 ∣ i.val → i.val ∣ 6 := by
    decide
  exact table ⟨d,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
    (fun h => h4 (h.trans hy)) (fun h => h9 (h.trans hy))

theorem square {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hk : (a p)^2 ∣ a (p^2)) :
    let Y := a (p-1)
    ∃ c : ℕ, a (p^2) = (a p)^2*(1+Y*c) ∧
      (¬9 ∣ Y → c%9 = 7) ∧ (¬4 ∣ Y → ¬9 ∣ Y → c%36 = 16) := by
  have hp3 : 3 ≤ p := by omega
  obtain ⟨_,_,_,_,hb,_⟩ := A211384SquareInterval.decomposition hp hp3 hu
  obtain ⟨h6,h216,_⟩ := A211384FreeResidue.forced hp hp5 hb
  obtain ⟨c,he,hm⟩ := lift hp hp3 hu hk
  have hy : 216 ∣ (a (p-1))^3 := pow_dvd_pow_of_dvd h6 3
  refine ⟨c,he,?_,?_⟩
  · intro h9
    have hg : (27:ℕ).gcd (a (p-1)) = 3 := by
      have table : ∀ i : Fin 28, i.val ∣ 27 → ¬9 ∣ i.val → i.val ∣ 3 := by decide
      apply (Nat.gcd_eq_iff ..).mpr
      refine ⟨by decide,by omega,fun d hd ht => ?_⟩
      exact table ⟨d,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (fun h => h9 (h.trans ht))
    have hh := hm 27 (by decide) ((by decide : 27 ∣ 216).trans h216)
      ((by decide : 27 ∣ 216).trans hy)
    rw [hg] at hh
    change (c+2)%9 = (a (p-1)*3)%9 at hh
    omega
  · intro h4 h9
    have hh := hm 216 (by decide) h216 hy
    rw [gcd_eq_six h6 h4 h9] at hh
    change (c+2)%36 = (a (p-1)*3)%36 at hh
    omega

theorem large {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hk : (a p)^2 ∣ a (p^2))
    (h9 : ¬9 ∣ a (p-1)) :
    (a p)^2*(1+a (p-1)*7) ≤ a (p^2) ∧
      (¬4 ∣ a (p-1) → (a p)^2*(1+a (p-1)*16) ≤ a (p^2)) := by
  obtain ⟨c,he,hm,hm'⟩ := square hp hp5 hu hk
  rw [he]
  constructor
  · have := hm h9
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  intro h4
  have := hm' h4 h9
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end A211384ResidueLift
