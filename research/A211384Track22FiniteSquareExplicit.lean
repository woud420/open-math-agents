import A211384Track22FiniteSquareRatio
import A211384Track22InterpPackThirtySeven

/-!
# Explicit exponent bounds at p+1=2q

The odd multipliers i = 3, 7, 15, ... satisfy i' = 2i+1, so
each additional doubling gains Q₂(q−1) before reaching the next
multiplier. The last doubling at i ≤ p+1 fits below p².
-/
namespace A211384Rounding

variable {p q m r k n i j x z e : Nat}

theorem Prior.odd_doublings (h : Prior n) (hj : 1<j) (hi : 0 < i) (ho : ¬2 ∣ i)
    (hn : (2^r*(i+1)-1)*j<n) :
    Q 2 j^r * a (i*j) ≤ a ((2^r*(i+1)-1)*j) := by
  induction r with
  | zero =>
    rw [Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul,Nat.add_sub_cancel]
  | succ r ih =>
    let w := 2^r*(i+1)-1
    have h₀ : 0<2^r := Nat.pow_pos (by decide)
    have h₁ := Nat.le_mul_of_pos_left (i+1) h₀
    have hw : 0<w := by unfold w;omega
    have he : ¬2∣w := by
      rcases r with _|r
      · unfold w
        rw [Nat.pow_zero,Nat.one_mul,Nat.add_sub_cancel]
        exact ho
      unfold w
      rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
      have := Nat.mul_pos (Nat.pow_pos (n:=r) (by decide : 0<2)) (show 0 < i+1 by omega)
      omega
    have ht : 2^(r+1)*(i+1)-1=2*w+1 := by
      unfold w
      rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc];omega
    rw [ht,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hn ⊢
    have h₂ := Nat.mul_le_mul_right (a (w*j))
      (h.row (by decide : 0<2) hw hj (.inr he) (by omega))
    rw [quot] at h₂
    rw [Nat.pow_succ,Nat.mul_comm _ (Q 2 j),Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (ih (by change w*j<n;omega)))
      (Nat.le_trans h₂ (term_mono (by omega)))

private theorem pair_residue (hz : 1<z) (hm : 0<m) (hk : x+z=k*e)
    (he : x^m ≡ 1 [MOD e]) : e≤z^m+1 := by
  have h₁ : ((x:ℤ)+z) ≡ 0 [ZMOD (e:ℤ)] := by
    rw [←Int.natCast_add,hk]
    exact Int.natCast_modEq_iff.mpr (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left ..))
  have h₂ := h₁.sub_right z
  rw [Int.add_sub_cancel,Int.zero_sub] at h₂
  have h₃ : ((x:ℤ)^m) ≡ 1 [ZMOD (e:ℤ)] := by
    rw [←Int.natCast_pow]
    exact Int.natCast_modEq_iff.mpr he
  have h₄ := Int.modEq_iff_dvd.mp (h₃.symm.trans (h₂.pow m))
  have h₅ : e∣((-(z:ℤ))^m-1).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h₄)
  have h₆ := Int.natAbs_sub_le ((-(z:ℤ))^m) 1
  rw [Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast,Int.natAbs_one] at h₆
  have h₇ : 0<((-(z:ℤ))^m-1).natAbs := by
    apply Int.natAbs_pos.mpr
    intro h
    have h₈ := congrArg Int.natAbs (show (-(z:ℤ))^m=1 by omega)
    rw [Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast,Int.natAbs_one] at h₈
    have := Nat.le_self_pow (by omega : m≠0) z
    omega
  exact Nat.le_trans (Nat.le_of_dvd h₇ h₅) h₆

private theorem pair_cap (hp : 5≤p) (ht : Nat.Prime p) (hq : Nat.Prime q)
    (he : p+1=2*q) (hk : 2<Q 2 (q-1)) (hm : 0<m)
    (hh : a (p*p)=a (p*p-1)+1) (hr : a (p*p)=a p^m) :
    a p≤Q 2 (q-1)^(m+1) := by
  let k := Q 2 (q-1)
  have h₀ : p*p-1=(p-1)*(p+1) := by
    have := lt_index (by omega : 1<p) (by omega : 0<p)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_sub_right_distrib,Nat.one_mul];omega
  have h₁ : q∣p*p-1 := by
    rw [h₀,he]
    exact Nat.dvd_trans (Nat.dvd_mul_left q 2) (Nat.dvd_mul_left ..)
  have h₂ : a p^m ≡ 1 [MOD a q] := by
    rw [←hr,hh]
    have := (Nat.modEq_zero_iff_dvd.mpr (divides h₁)).add_right 1
    rwa [Nat.zero_add] at this
  have h₃ := prime_step (prime_iff.mpr ht) (by omega)
  have h₄ := prime_step (prime_iff.mpr hq) (by omega)
  have h₅ : k*a (q-1)=a (p-1) := by
    unfold k
    rw [quot,show 2*(q-1)=p-1 by omega]
  have h₆ : a p+(k-1)=k*a q := by rw [h₄,Nat.mul_add,Nat.mul_one,h₅];omega
  have h₇ := pair_residue (by omega : 1<k-1) hm h₆ h₂
  have h₈ := Nat.pow_lt_pow_left (by omega : k-1<k) (by omega : m≠0)
  change a p≤k^(m+1)
  rw [Nat.pow_succ,Nat.mul_comm]
  have := Nat.mul_le_mul_left k (by omega : a q≤k^m)
  omega

theorem prior_pair_explicit (hp : 193≤p) (ht : Nat.Prime p) (hq : Nat.Prime q)
    (he : p+1=2*q) (h : Prior (p*p)) (hh : a (p*p)=a (p*p-1)+1)
    (hr : a (p*p)=a p^m) : p<2^(m*m) := by
  have h₀ := lt_index (by omega : 1<p) (by omega : 0<p)
  have hm : 0<m := by
    have h₁ := above (by omega : 1<p*p)
    by_contra! h₂
    rw [show m=0 by omega,Nat.pow_zero] at hr
    omega
  let r := m*m-1
  let j := q-1
  have hj : 2*j=p-1 := by unfold j;omega
  have h₁ := h.pack_thirtySeven (by omega : 96≤j) (by omega)
  have h₂ := pair_cap (by omega) ht hq he (by change 2<Q 2 j;omega) hm hh hr
  have h₃ : a p^m≤Q 2 j^r*a p := by
    have h₄ := Nat.pow_le_pow_left h₂ (m-1)
    have h₅ : (m+1)*(m-1)=r := by
      unfold r
      have := Nat.le_mul_of_pos_right m hm
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub_left_distrib,Nat.mul_one];omega
    rw [←Nat.pow_mul,h₅] at h₄
    have h₆ := Nat.mul_le_mul_right (a p) h₄
    rw [←Nat.pow_succ,show (m-1).succ=m by omega] at h₆
    exact h₆
  apply Nat.lt_of_not_ge
  intro hf
  have h₄ : (2^r*(3+1)-1)*j < p*p := by
    have h₅ : 2^r*2=2^(m*m) := by
      have := Nat.mul_pos hm hm
      rw [←Nat.pow_succ,show r.succ=m*m by unfold r;omega]
    have h₆ := Nat.mul_le_mul_right j (show 2^r*(3+1)-1≤2*p by omega)
    rw [Nat.mul_comm 2 p,Nat.mul_assoc,hj,Nat.mul_sub_left_distrib p p,Nat.mul_one] at h₆
    omega
  have h₅ := h.odd_doublings (by omega : 1<j) (by decide : 0<3) (by decide) h₄
  have h₆ := Nat.le_trans h₃ (Nat.le_trans
    (Nat.mul_le_mul_left _ (term_mono (by omega : p≤3*j))) h₅)
  have := gap h₄.le
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.odd_doublings
#print axioms A211384Rounding.prior_pair_explicit
