import A211384Direct21Half

/-!
# From equal endpoints to a quantitative earlier decrease

At an endpoint equality for Q_d, let H=Q_d(j) be the earlier
quotient. Its entire common factor with any divisor of a(kp)
is removed before Q_d(kj). If no prime-scale decrease occurs, the
two quotients agree and dominate all Q_d at bases whose suitable
multiple belongs to the interval.
-/

namespace A211384Direct21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384GrowthTriple
variable {m e j w r s z c b : ℕ}

namespace Endpoints

theorem lost_factor (h : Endpoints k p d j e) (ht : mult d (k*j)=mult d e)
    (hz : z∣a (k*p)) :
    mult d (k*j)*Nat.gcd (mult d j) z ∣ mult d j := by
  have h₀ := (h.constant ht).1
  have h₁ : mult d (k*j)∣a (d*e) := by rw [ht,mult_eq];exact dvd_mul_right ..
  have h₂ := h.coprime.symm.of_dvd_left h₁
  have h₃ := h₂.of_dvd_right ((Nat.gcd_dvd_right (mult d j) z).trans hz)
  exact h₃.mul_dvd_of_dvd_of_dvd h₀ (Nat.gcd_dvd_left ..)

theorem flat (h : Endpoints k p d j e) (ht : mult d (k*j)=mult d e)
    (hs : d*e<n) (ho : ¬2∣d ∨ ¬2∣k) (hm : ¬Decrease n) :
    mult k j=mult k p ∧
    (mult d j).Coprime (a (k*p)) ∧
    (∀ r, r∣k → mult d (r*j)=mult d j) ∧
    (∀ i, k*j≤ i → i≤e → mult d i=mult d j) := by
  have h₀ : mult d (k*j)∣a (d*e) := by rw [ht,mult_eq];exact dvd_mul_right ..
  have h₁ : d*k*j<n := by
    rw [mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_left h.above h.scale).trans hs
  obtain ⟨h₂,h₃⟩ := shared_equal h.coprime h.base h.pos h.scale h.steady h₀ h₁ ho hm
  exact ⟨h₃,h₂ ▸ h.coprime.symm.of_dvd_left h₀,
    fun _ hr => every_factor hm h.base h.pos h.scale ho h₁ h₂ hr,
    fun _ hi hi' => ((h.constant ht).2 _ hi hi').trans h₂⟩

theorem flat_cap (h : Endpoints k p d j e) (ht : mult d (k*j)=mult d e)
    (hs : d*e<n) (hm : ¬Decrease n) (hb : 1<b)
    (hx : k*j≤ s*b) (hy : s*b≤e) (ho : ¬2∣d ∨ ¬2∣s) :
    mult d b ≤ mult d (k*j) := by
  have hs' := Nat.pos_of_mul_pos_right ((Nat.mul_pos h.pos
    (by have := h.base;omega : 0 < j)).trans_le hx)
  have h₀ := mono_product hm h.scale hb hs' ho
    (by rw [mul_assoc];exact (Nat.mul_le_mul_left d hy).trans_lt hs)
  exact h₀.trans_eq ((h.constant ht).2 _ hx hy)

theorem record (h : Endpoints k p d j e) (ht : mult d (k*j)=mult d e)
    (hs : d*e<n) (hm : ¬Decrease n) (hb : 1<b)
    (hx : k*j+2*b≤e) : mult d b ≤ mult d (k*j) := by
  let s := k*j/b
  have h₀ : s*b≤k*j := Nat.div_mul_le_self _ _
  have h₁ : k*j<(s+1)*b := by
    by_contra! hh
    have : s+1≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr hh
    omega
  rw [add_mul,one_mul] at h₁
  by_cases hh : 2∣s+1
  · exact h.flat_cap ht hs hm hb (s:=s+2) (by rw [add_mul];omega)
      (by rw [add_mul];omega) (.inr (by omega))
  exact h.flat_cap ht hs hm hb (s:=s+1) (by rw [add_mul,one_mul];omega)
    (by rw [add_mul,one_mul];omega) (.inr hh)

end Endpoints
end A211384Direct21
#print axioms A211384Direct21.Endpoints.lost_factor
#print axioms A211384Direct21.Endpoints.flat
#print axioms A211384Direct21.Endpoints.record
