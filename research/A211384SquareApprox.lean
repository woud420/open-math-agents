import A211384SquareLift

/-!
# Rational approximation at a prime square

For X=a(p) and Q=a(d) with d dividing p²−1, a unit step to X^m
forces (rX)^m ≡ r^m modulo Q. Hence an approximation rX ≈ sQ
with |rX−sQ|^m + r^m < Q has only two possible errors.
The positive error r forces Q / gcd(Q,X−1) to divide r.
The negative error −r requires m even and Q dividing r(X+1).
For odd m and d > p, this excludes every dyadic denominator.
-/

namespace A211384SquareApprox
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384SquareLift

set_option maxHeartbeats 1200000

private theorem short {u v m Q : ℕ} (hm : 0 < m) (h : u^m+v^m<Q)
    (hg : (u : ZMod Q)^m = (v : ZMod Q)^m) : u=v := by
  have h₁ : u^m ≡ v^m [MOD Q] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow]
    exact hg
  have h₂ : u^m=v^m := by
    change u^m%Q=v^m%Q at h₁
    rwa [Nat.mod_eq_of_lt (by omega : u^m<Q), Nat.mod_eq_of_lt (by omega : v^m<Q)] at h₁
  exact (Nat.pow_left_injective hm.ne') h₂

private theorem reduce {X Q r : ℕ} (hx : 1<X) (h : Q ∣ r*(X-1)) :
    excess X Q ∣ r := by
  have hg := Nat.gcd_pos_of_pos_right Q (show 0<X-1 by omega)
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

private theorem forced {X Q m r s D : ℕ} (hx : 1<X) (hm : 0 < m) (hr : 0 < r)
    (hq : Q ∣ X^m-1) (h : r*X=s*Q+D ∨ r*X+D=s*Q) (hD : D^m+r^m<Q) :
    (r*X=s*Q+r ∧ excess X Q ∣ r) ∨ (r*X+r=s*Q ∧ Even m ∧ Q ∣ r*(X+1)) := by
  have hm' : 1 ≡ X^m [MOD Q] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow m X (by omega))).mpr hq
  have hg : ((r*X : ℕ) : ZMod Q)^m = (r : ZMod Q)^m := by
    have hx' : (X : ZMod Q)^m=1 := by
      simpa using ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hm').symm
    rw [Nat.cast_mul,mul_pow,hx',mul_one]
  have hq' : ((s*Q : ℕ) : ZMod Q)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (dvd_mul_left ..)
  rcases h with h|h
  · rw [h,Nat.cast_add,hq',zero_add] at hg
    have h' := short hm hD hg
    subst D
    refine Or.inl ⟨h,reduce hx ?_⟩
    rw [Nat.mul_sub,mul_one,h,Nat.add_sub_cancel]
    exact dvd_mul_left ..
  have h₁ : ((r*X : ℕ) : ZMod Q) = -(D : ZMod Q) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add,h,hq']
  rw [h₁] at hg
  rcases Nat.even_or_odd m with he|ho
  · rw [he.neg_pow] at hg
    have h' := short hm hD hg
    subst D
    refine Or.inr ⟨h,he,?_⟩
    rw [mul_add,mul_one,h]
    exact dvd_mul_left ..
  rw [ho.neg_pow] at hg
  have h₂ : Q ∣ D^m+r^m := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow,← hg,add_neg_cancel]
  exact (hD.not_ge (Nat.le_of_dvd (by positivity) h₂)).elim

theorem approximation {p d m r s D : ℕ} (hp : p.Prime) (hm : 0 < m) (hr : 0 < r)
    (he : a (p^2) = (a p)^m) (hu : a (p^2) = a (p^2-1)+1)
    (hd : d ∣ p^2-1)
    (h : r*a p=s*a d+D ∨ r*a p+D=s*a d) (hD : D^m+r^m < a d) :
    (r*a p=s*a d+r ∧ excess (a p) (a d) ∣ r) ∨
    (r*a p+r=s*a d ∧ Even m ∧ a d ∣ r*(a p+1)) := by
  exact forced (hp.one_lt.trans_le (increasing.id_le p)) hm hr
    (by rw [← he,hu,Nat.add_sub_cancel]; exact term_dvd hd) h hD

theorem dyadic {p d m s k D : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ho : Odd m)
    (he : a (p^2) = (a p)^m) (hu : a (p^2) = a (p^2-1)+1)
    (hd : d ∣ p^2-1) (hlt : p < d)
    (h : 2^k*a p=s*a d+D ∨ 2^k*a p+D=s*a d) :
    a d ≤ D^m+2^(k*m) := by
  rw [pow_mul]
  by_contra! hD
  have hm : 0 < m := by rw [Nat.odd_iff] at ho; omega
  have hn : ¬Even m := by rw [Nat.odd_iff] at ho; rw [even_iff_two_dvd]; omega
  rcases approximation hp hm (by positivity) he hu hd h hD with ⟨_,h₂⟩|⟨_,hev,_⟩
  · have hn₂ : ¬2 ∣ excess (a p) (a d) := fun hi =>
      hn ((filters hp hp3 hm he hu hd).1 hi)
    have h₁ : excess (a p) (a d) = 1 := by
      obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h₂
      rcases eq_or_ne j 0 with h'|h'
      · rwa [h',pow_zero] at hj
      exact (hn₂ (by rw [hj]; exact dvd_pow_self _ h')).elim
    have h₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left (a d) (a p-1))
    unfold excess at h₁
    rw [h₁,mul_one] at h₂
    have h₃ := Nat.gcd_le_right (a d) (show 0<a p-1 by
      exact Nat.sub_pos_of_lt (hp.one_lt.trans_le (increasing.id_le p)))
    have h₄ := increasing hlt
    omega
  exact hn hev

end A211384SquareApprox
