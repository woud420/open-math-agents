import A211384Direct20Split

/-!
# Opposite terms limit common divisors on scaled rows

Suppose a(m) and a(e) are coprime. Write m=kp and suppose the
quotients Q_k at p and x agree. For every d dividing x, the part
of Q_d(kx/d) that divides a(e) already divides Q_d(x/d).

For example, x=p−1 and d=2 work at both orientations of a unit
step with odd p. Primality and a least-counterexample assumption
are unnecessary.
-/

namespace A211384Direct21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384GrowthTriple A211384Direct20
variable {m e j w r s z c : ℕ}

theorem shared (he : (a (k*p)).Coprime (a e)) (hj : 0<j)
    (hd : d*j=x) (hw : mult k x=mult k p)
    (h₁ : g∣mult d (k*j)) (h₂ : g∣a e) : g∣mult d j := by
  have h₀ := h₁.trans (dvd_mul_left _ (mult k j))
  rw [factor_identity k d hj,hd,hw,mul_comm] at h₀
  have h₃ : mult k p∣a (k*p) := by rw [mult_eq];exact dvd_mul_right ..
  exact ((he.of_dvd_left h₃).of_dvd_right h₂).symm.dvd_of_dvd_mul_left h₀

theorem shared_error (he : (a (k*p)).Coprime (a e)) (hj : 0<j)
    (hd : d*j=x) (hw : mult k x=mult k p)
    (h₁ : g∣mult d (k*j)) (h₂ : g∣a e)
    (hu : a (k*p)+u=a e+v) (hv : a p=a x+1) :
    mult k p+u ≡ v [MOD g] := by
  have h₃ := shared he hj hd hw h₁ h₂
  have h₄ : g∣a x := by rw [←hd,mult_eq];exact h₃.trans (dvd_mul_right ..)
  have h₅ : a (k*p)+u=(mult k p+u)+mult k p*a x := by
    rw [mult_eq,hv];ring
  rw [h₅] at hu
  have h₆ := (dvd_mul_of_dvd_right h₄ (mult k p)).modEq_zero_nat.add_left (mult k p+u)
  have h₇ := h₂.modEq_zero_nat.add_right v
  rw [add_zero,hu] at h₆
  rw [zero_add] at h₇
  exact h₆.symm.trans h₇

theorem shared_equal (he : (a (k*p)).Coprime (a e)) (hj : 1<j)
    (hk : 0<k) (hd : 0<d) (hw : mult k (d*j)=mult k p)
    (hb : mult d (k*j)∣a e) (hs : d*k*j<n)
    (ho : ¬2∣d ∨ ¬2∣k) (hm : ¬Decrease n) :
    mult d (k*j)=mult d j ∧ mult k j=mult k p := by
  have hj' : 0<j := by omega
  have h₀ := shared he hj' rfl hw dvd_rfl hb
  have h₁ := mono_product hm hd hj hk ho hs
  have h₂ := le_antisymm (Nat.le_of_dvd (hd.trans_le (mult_lower hj' _)) h₀) h₁
  have h₃ := factor_identity k d hj'
  rw [hw,h₂,mul_comm (mult k j)] at h₃
  exact ⟨h₂,Nat.eq_of_mul_eq_mul_left (hd.trans_le (mult_lower hj' _)) h₃⟩

theorem every_factor (hm : ¬Decrease n) (hj : 1<j)
    (hk : 0<k) (hd : 0<d) (ho : ¬2∣d ∨ ¬2∣k) (hs : d*k*j<n)
    (hw : mult d (k*j)=mult d j) (hr : r∣k) : mult d (r*j)=mult d j := by
  have hr' := Nat.pos_of_dvd_of_pos hr hk
  have h₀ := mono_product hm hd hj hr' (ho.imp_right (fun hh h => hh (h.trans hr)))
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d (Nat.le_of_dvd hk hr))).trans_lt hs)
  obtain ⟨s,hs'⟩ := hr
  have hs₀ := Nat.pos_of_mul_pos_left (by rwa [←hs'] : 0<r*s)
  have h₁ := mono_product hm hd (hj.trans_le (Nat.le_mul_of_pos_left _ hr')) hs₀
    (ho.imp_right (fun hh h => hh (by rw [hs'];exact dvd_mul_of_dvd_right h _)))
    (by rw [hs'] at hs;convert hs using 1;ring)
  rw [←mul_assoc,mul_comm s,←hs',hw] at h₁
  exact le_antisymm h₁ h₀

end A211384Direct21
#print axioms A211384Direct21.shared
#print axioms A211384Direct21.shared_error
#print axioms A211384Direct21.shared_equal
#print axioms A211384Direct21.every_factor
