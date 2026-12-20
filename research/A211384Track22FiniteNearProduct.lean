import A211384Track22FiniteNearCert

/-!
# Every small candidate passes through the product test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem near_prime {p : Nat} (hp : IsPrime p) (hl : 11≤p) (hu : p≤122) :
    p∈nearPrimes :=
  (of_decide_eq_true (List.all_eq_true.mp near_primes p
    (List.mem_range.mpr (by omega)))) hl (prime_iff.mp hp)

theorem near_product (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hu : IsPrime u)
    (hl : 11≤p) (hh : 17≤r) (hi : p<r) (hj : r<s) (hk : s<t) (hv : t<u)
    (hm : p*r*s*t*u≤9897612) : nearTest (p*r*s*t*u)=true := by
  have h₁ := lane_small_prime hs (by omega)
  have h₂ := lane_small_prime ht (by omega)
  have h₃ := Nat.mul_le_mul_right u (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul hl hh) (by omega : 19≤s)) (by omega : 23≤t))
  have hb : u≤122 := by omega
  have ha : p≤25 := by
    by_contra! hx
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (by omega : 26≤p) (by omega : 26≤r)) (by omega : 26≤s)) (by omega : 26≤t))
        (by omega : 26≤u)
    omega
  have hc := Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.le_refl (p*r)) hj.le) (by omega : r≤t)) (by omega : r≤u)) hm
  have hd := Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl (p*r*s))
    hk.le) (by omega : s≤u)) hm
  have he := Nat.le_trans (Nat.mul_le_mul (Nat.le_refl (p*r*s*t)) hv.le) hm
  rw [show p*r*r*r*r=p*r^4 by ring] at hc
  rw [show p*r*s*s*s=p*r*s^3 by ring] at hd
  rw [show p*r*s*t*t=p*r*s*t^2 by ring] at he
  have h₄ := List.all_eq_true.mp near_search p (near_prime hp hl (by omega))
  rw [if_neg (by omega),nearSearch] at h₄
  have h₅ := List.all_eq_true.mp h₄ r (near_prime hr (by omega) (by omega))
  rw [if_neg (by omega)] at h₅
  have h₆ := List.all_eq_true.mp h₅ s (near_prime hs (by omega) (by omega))
  rw [if_neg (by omega)] at h₆
  have h₇ := List.all_eq_true.mp h₆ t (near_prime ht (by omega) (by omega))
  rw [if_neg (by omega)] at h₇
  have h₈ := List.all_eq_true.mp h₇ u (near_prime hu (by omega) hb)
  rwa [if_neg (by omega)] at h₈

end A211384Rounding
#print axioms A211384Rounding.near_prime
#print axioms A211384Rounding.near_product
