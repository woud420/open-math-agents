import A211384TriDiscard
import A211384TriFour
import A211384ProngSharp
import A211384GreedyPrefix

/-!
# Descent by bounding the contributions of maximal proper divisors
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

open A211384Tri A211384Prong A211384Edge

variable {h k m R V b t N : ℕ}

theorem Cut.weaken {W S : ℕ} (hc : Cut h k m R V b) (hp : h.Prime)
    (hk : 0 < k) (hw : W*S ∣ V*R) : Cut h k m S W b := by
  intro q hq h
  obtain ⟨j,hj⟩ := hc q hq h
  obtain ⟨hq,hd,hm⟩ := Nat.mem_primeFactors.mp hq
  have hl := Nat.mul_pos hp.pos (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd) hq.pos)
  have hx := hk.trans_le (mult_lower hl k)
  refine ⟨j,hj.trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd ?_ j))⟩
  exact (lift_iff hx).mp (((lift_iff hx).mpr (dvd_refl _)).trans (Nat.mul_dvd_mul_right hw _))

theorem Cut.prefix (hc : Cut h k m R V b) (hp : h.Prime) (hk : 2 ≤ k)
    (hm : 2 ≤ m) (hd : 26 ≤ h*m) (hb : 0 < b)
    (ha : a (h*m)=R*M (h*m)) (hv : mult k (h*m)=V)
    (hu : Bad (k*(h*m))) (hs : window k (h*m)<2*mult k (h*m-1))
    (ht : mult k (h*m-1)*b ≤ mult h m) : Earlier (k*(h*m)) := by
  have hf := hc.bound hp (by omega) (by omega) (by omega) hb ha hv
  have hg := (greedy _ (by omega : 3 ≤ h*m)).trans
    (Nat.le_of_dvd (Nat.mul_pos (pos _ (by omega : 0 < m)) hb) hf)
  have hnp : ¬Nat.Prime (h*m) := by
    have := hp.two_le
    intro hf'
    rcases (Nat.prime_mul_iff.mp hf') with ⟨_,ha'⟩|⟨ha',_⟩ <;> omega
  apply prefix_descent hk hd hnp hu hs
  apply (Nat.mul_le_mul_left _ hg).trans
  rw [mul_comm (a m),←mul_assoc,mult_eq h m]
  exact Nat.mul_le_mul_right _ ht

theorem dilation_gap (hm : 0 < m) {i j : ℕ} (hi : i ≤ j) :
    mult i m+(j-i) ≤ mult j m := by
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hu := increasing (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) hm)
    rw [mult_eq j m,mult_eq (j+1) m] at hu
    have := Nat.lt_of_mul_lt_mul_right hu
    omega

theorem drop_at_scale (hp : h.Prime) (hd : 8 ≤ h*m) (hn : 2*(h*m) ≤ N)
    (he : ¬Earlier N) (hv : mult 2 (h*m)=2) :
    h+2*(h/2) < mult h m := by
  have ht := hp.two_le
  have hl := low_double (by omega) hv
  have hm : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < h*m)
  have h₀ := Nat.mul_le_mul_right m (show h ≤ 3*(h/2) by omega)
  rw [mul_assoc] at h₀
  have h₁ := Nat.mul_le_mul_right m (show 4*(h/2) ≤ 2*h by omega)
  rw [mul_assoc,mul_assoc] at h₁
  have h₂ := four_growth (by omega : 200 ≤ h/2*m) (h₁.trans hn) he
  rw [←mul_assoc,mult_eq (4*(h/2)) m,mult_eq (h/2) m,←mul_assoc] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_right h₂
  have h₄ := mult_lower hm (h/2)
  have h₅ := dilation_gap hm (show 4*(h/2) ≤ 2*h by omega)
  have h₆ : mult (2*h) m=2*mult h m := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hm)
    rw [←mult_eq,mul_assoc,mult_eq 2 (h*m),hv,mult_eq h m,mul_assoc]
  omega

end A211384Greedy
#print axioms A211384Greedy.Cut.weaken
#print axioms A211384Greedy.Cut.prefix
#print axioms A211384Greedy.drop_at_scale
