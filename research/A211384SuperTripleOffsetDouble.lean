import A211384SuperTripleOffsetShift

/-!
# Large residual factors at both doubled cofactors of an odd index
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

theorem strong_pair (C A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 2≤t → Q t n<Q t (n-1) → Q t n≤C →
    ∀ p : ℕ, p∣n → 3≤p →
      ∃ q : ℕ, q.Prime ∧ q∣n ∧ p≠q ∧ A<n/q ∧
        A<residual (a (n/q)) (a (2*(n/p))) ∧ A<missing n p q := by
  filter_upwards [survives C (A+1),eventually_gt_atTop 0] with n h hn t ht hw hv p hp hp'
  have hl := Nat.div_pos (Nat.le_of_dvd hn hp) (by omega : 0<p)
  have hu : 3*(2*(n/p))≤2*n := by
    have h₀ := Nat.mul_le_mul_right (n/p) hp'
    rw [Nat.mul_div_cancel' hp] at h₀
    omega
  obtain ⟨q,hq,hq',he,hx⟩ := h t ht hw hv _ (by omega : 0<2*(n/p)) hu
  have h₁ := apos (Nat.div_pos (Nat.le_of_dvd hn hq') hq.pos)
  have h₂ : residual (a (n/q)) (a (2*(n/p)))∣missing n p q :=
    residual_dvd h₁ h₁ dvd_rfl (term_dvd (dvd_mul_left ..))
  have h₃ : missing n p q∣a (n/q) := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have h₄ := hx.trans_le (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos h₃ h₁) h₂)
  refine ⟨q,hq,hq',?_,by omega,by omega,by omega⟩
  rintro rfl
  rw [missing,Nat.gcd_self,Nat.div_self h₁] at h₄
  omega

theorem doubled_pair (C A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 2≤t → Q t n<Q t (n-1) → Q t n≤C → ¬2∣n →
    let p := n.minFac
    ∃ q r s i j : ℕ, q.Prime ∧ q∣n ∧ p<q ∧ A<n/q ∧ n/q<n/p ∧
      r.Prime ∧ s.Prime ∧ r≠s ∧ A<r^i ∧ A<s^j ∧
      r^i∣residual (a (n/q)) (a (2*(n/p))) ∧
      s^j∣residual (a (2*(n/p))) (a (2*(n/q))) := by
  filter_upwards [strong_pair C (A+(A+1).factorial),eventually_gt_atTop 1]
    with n h hn t ht hw hv ho
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have hd : p∣n := Nat.minFac_dvd n
  have hp' : 3≤p := by
    have := hp.two_le
    exact le_of_not_gt fun e => ho ((show p=2 by omega) ▸ hd)
  obtain ⟨q,hq,hq',hne,hu,hg,_⟩ := h t ht hw hv p hd hp'
  have he : p<q := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le hq') hne
  have hh := (Nat.div_lt_div_left (by omega : n≠0) hq' hd).mpr he
  let x := a (2*(n/q))
  let y := a (2*(n/p))
  have hz := apos (Nat.div_pos (Nat.le_of_dvd (by omega : 0<n) hq') hq.pos)
  have hx : 0<x := apos (by have := Nat.div_pos (Nat.le_of_dvd (by omega : 0<n) hq') hq.pos;omega)
  have hy : x<y := increasing (by omega)
  have h₁ : residual (a (n/q)) y∣residual x y :=
    residual_dvd hz hx (term_dvd (dvd_mul_left ..)) dvd_rfl
  have h₂ : residual x y∣x := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have h₃ := hg.trans_le (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos h₂ hx) h₁)
  have h₄ : residual x y ≤ residual y x := by
    unfold residual
    rw [Nat.gcd_comm y]
    exact Nat.div_le_div_right hy.le
  obtain ⟨r,i,hr,hi,hri⟩ := big_power (show (A+1).factorial<residual (a (n/q)) y by
    exact (Nat.le_add_left ..).trans_lt hg)
  obtain ⟨s,j,hs,hj,hsj⟩ := big_power (show (A+1).factorial<residual y x by omega)
  refine ⟨q,r,s,i,j,hq,hq',he,by omega,hh,hr,hs,?_,by omega,by omega,hri,hsj⟩
  rintro rfl
  have hi' : i≠0 := by rintro rfl;rw [pow_zero] at hi;omega
  have hj' : j≠0 := by rintro rfl;rw [pow_zero] at hj;omega
  have hc : (residual x y).Coprime (residual y x) := by
    unfold residual
    rw [Nat.gcd_comm y]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hx)
  have h₅ := Nat.dvd_gcd ((dvd_pow_self r hi').trans (hri.trans h₁)) ((dvd_pow_self r hj').trans hsj)
  rw [hc.gcd_eq_one] at h₅
  exact hr.ne_one (Nat.eq_one_of_dvd_one h₅)

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.strong_pair
#print axioms SuperGrowth.Triple.Offset.doubled_pair
