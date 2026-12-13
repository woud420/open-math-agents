import A211384LowPredecessor

/-!
# Congruences after removing one complete prime power

Write Y=a(p−1), V=a(p²−1)/Y=r^e t and P=a(p+1). Put g=gcd(Y,P),
h=Y/g, u=P/g and δ=u−h. For u=r^i s we use u≡δ and V≡H+1
modulo h to eliminate r. If the resulting two integers are both
smaller than h, their equality forces δ^e to divide (H+1)^i.
-/

namespace A211384LowGap
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

theorem factor {r u e t : ℕ} (hr : r.Prime) (hu : 0 < u) (hd : u ∣ r^e*t) :
    ∃ i s : ℕ, i ≤ e ∧ u = r^i*s ∧ s ∣ t := by
  obtain ⟨i,hi,hi'⟩ := (Nat.dvd_prime_pow hr).mp (Nat.gcd_dvd_right u (r^e))
  refine ⟨i,u / Nat.gcd u (r^e),hi,?_,?_⟩
  · rw [← hi',Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  have hg := Nat.gcd_pos_of_pos_left (r^e) hu
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact hd

theorem eliminate {Y h u δ H r e t i s : ℕ}
    (hy : h ∣ Y) (hc : u.Coprime h) (hu : u = h+δ)
    (hs : u = r^i*s) (hv : (Y+1)*H+1 = r^e*t) :
    t^i*δ^e ≡ s^e*(H+1)^i [MOD h] ∧
    (t^i*δ^e < h → s^e*(H+1)^i < h → δ^e ∣ (H+1)^i ∧ s^e ∣ t^i) := by
  have hm : u ≡ δ [MOD h] := by rw [hu]; simp [Nat.ModEq]
  have hv' : (Y+1)*H+1 ≡ H+1 [MOD h] := by
    simpa using ((hy.modEq_zero_nat.add_right 1).mul_right H).add_right 1
  have he : t^i*u^e = s^e*((Y+1)*H+1)^i := by
    rw [hs,hv,mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm i e]
    ring
  have h₁ := (hm.pow e).mul_left (t^i)
  rw [he] at h₁
  have h₂ := h₁.symm.trans ((hv'.pow i).mul_left (s^e))
  refine ⟨h₂,fun hl hr => ?_⟩
  have heq := h₂.eq_of_lt_of_lt hl hr
  have hcd : δ.Coprime s := by
    apply Nat.Coprime.of_dvd_right (show s ∣ u by rw [hs]; exact dvd_mul_left ..)
    rw [hu,Nat.coprime_add_self_right]
    rwa [hu,Nat.coprime_self_add_left] at hc
  have hcd' := (hcd.pow_left e).pow_right e
  exact ⟨hcd'.dvd_of_dvd_mul_left (by rw [← heq]; exact dvd_mul_left ..),
    hcd'.symm.dvd_of_dvd_mul_right (by rw [heq]; exact dvd_mul_right ..)⟩

end A211384LowGap
