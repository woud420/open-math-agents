import A211384GreedyPrefix

/-!
# A growth test independent of whether the half index is prime
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem growth_test {n p q K W : ℕ} (hu : Bad n) (hp : p.Prime) (hq : 26≤q)
    (he : p+1=2*q) (hn : p<n) (hd : p∣n) (hm : p-1∣n-1) (hp' : p+1∣n-1)
    (hk : a (p-1)=K*a (q-1)) (hw : a (p+1)=W*a q) :
    let H := height n p
    let Q := a (p+1)-a (p-1)
    let P := a (p+1)
    let Y := a (p-1)
    let J := diff (K*Q*H) (W*Q*H+K*(H+1))
    (a (q-1))^2 ≥ 8*P → 0<J ∧ spacing P Y K W ≤ J := by
  intro H Q P Y J hg
  have h₀ : 0<spacing P Y K W := by
    have h₁ := Nat.pos_of_mul_pos_right (show 0<K*a (q-1) by rw [←hk];exact pos _ (by omega))
    exact Nat.gcd_pos_of_pos_left _ (Nat.mul_pos h₁ (missing_pos _ (pos _ (by omega))))
  have h₁ : spacing P Y K W ≤ J := by
    by_contra! hl
    obtain ⟨_,h₂,D,L,_,_,_,_,h₃,h₄,_⟩ := aligned hu hp (by omega) he hn hd hm hp' hk hw hl
    have h₅ : 5≤D+L := by unfold ratios at h₃;omega
    have h₆ := increasing (show p-1<p+1 by omega)
    have h₇ := increasing (show q-1<q by omega)
    have h₈ := Nat.mul_le_mul (Nat.pow_le_pow_left h₂ 2) h₆.le
    have h₉ := Nat.mul_le_mul_right (a (q-1)) (Nat.mul_le_mul h₅ h₇.le)
    change 8*a (p+1)≤a (q-1)^2 at hg
    nlinarith only [h₈,h₄,h₉,hg,pos (p+1) (by omega)]
  exact ⟨h₀.trans_le h₁,h₁⟩

theorem large_budget {p q : ℕ} (hp : p.Prime) (hq : 26≤q) (he : p+1=2*q)
    (hu : Bad (p^2)) (hg : 8*a (p+1)≤a (q-1)^2) :
    a (q-1)<budget q (scale p) (missing (a q) (a (p-1))) := by
  by_contra! hs
  have h₀ : p<p^2 := by nlinarith
  have h₁ : p-1∣p^2-1 ∧ p+1∣p^2-1 := by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact ⟨dvd_mul_left ..,dvd_mul_right ..⟩
  obtain ⟨K,hK⟩ := term_dvd (show q-1∣p-1 from ⟨2,by omega⟩)
  obtain ⟨W,hW⟩ := term_dvd (show q∣p+1 by rw [he];exact dvd_mul_left ..)
  rw [mul_comm] at hK hW
  have h₂ := (growth_test hu hp hq he h₀ (dvd_pow_self _ (by decide)) h₁.1 h₁.2 hK hW hg).1
  have h₃ := (quotient_test hp (by omega) he hu hK hW hs).2.2.1
  unfold diff height at h₂
  unfold scale at h₃
  rw [Nat.sub_mul,Nat.sub_mul] at h₃
  have h₄ := (scale_eq hp (by omega) hu).1
  have h₅ := Nat.pos_of_mul_pos_right (show 0<K*a (q-1) by rw [←hK];exact pos _ (by omega))
  have h₆ := Nat.mul_pos h₅ (show 0<scale p+1 by omega)
  unfold scale at h₆
  omega

#print axioms large_budget
end A211384Greedy
