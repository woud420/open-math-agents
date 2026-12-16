import A211384SuperTripleRough
import A211384SuperTripleReduced

/-!
# Relative thresholds for large earlier decreases

The two bounds E and B are independent and may vary with q and r.
There is no requirement on the doubling quotient in the first result.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Uniform
namespace Sampling
variable {s E K L : ℕ}

theorem short_product (hq : 0<q) (hr : 0<r) (ht : 0<t)
    (hy : Nat.Prime (2*s+1)) (hl : 3*r≤4*s) (hu : 2*s+1≤2*r)
    (ht₀ : q≤3*t) (ht₁ : 8*t≤3*q)
    (he : ¬Loss 3 3 E (t*r))
    (h₁ : Balanced 2 t r B) (h₂ : Balanced 2 q s B) (h₃ : Balanced 2 q (2*s+1) B) :
    Q 2 t*(Q 2 q*Q 2 r)^2 ≤ 54*(E*B^3*Q 4 (q*r)^2) := by
  have hs : 0<s := by omega
  have hh : Q 2 r ≤ Q 4 s := by
    apply Nat.le_of_mul_le_mul_right _ (apos hs)
    rw [mul_Q]
    have h := Nat.mul_le_mul_left (Q 2 r) (increasing.monotone (show s≤r by omega))
    rw [mul_Q] at h
    exact h.trans (increasing.monotone (by omega))
  have hs₀ : 2*t*r≤q*s := by
    have := Nat.mul_le_mul_right r ht₁
    have := Nat.mul_le_mul_left q hl
    nlinarith
  have hc := stack hq hr hs ht hu hy hs₀ h₁ h₂ h₃
  have hd := square (Nat.mul_pos ht hr) he (by
    rw [←mul_assoc];exact Nat.mul_le_mul_right _ ht₀ : q*r≤3*(t*r))
    (by rw [←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ (by omega))
  have hf := Nat.mul_le_mul
    ((Nat.mul_le_mul_right (a (t*r)) (Nat.mul_le_mul_left _ hh)).trans hc) hd
  rw [←mul_Q 4 (q*r)] at hf
  apply Nat.le_of_mul_le_mul_right _
    (Nat.mul_pos (pow_pos (apos (Nat.mul_pos hq hr)) 2)
      (apos (Nat.mul_pos ht hr)))
  convert hf using 1 <;> ring

theorem relative (hK : 0<K) (L C : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r E B, q≤r →
      E*B^3*Q 4 (q*r)^2 ≤ C*(Q 2 q*Q 2 r)^2 → ScaledAnswers q r E B L K := by
  filter_upwards [choose_alternative hK L (54*C),eventually_ge_atTop 3]
    with q h hq r E B ho ha
  have hq₀ : 0<q := by omega
  have hr₀ : 0<r := by omega
  apply h r E B ho hq
  intro t s ht hy hl hu ht₀ ht₁ he h₁ h₂ h₃
  have hc := short_product hq₀ hr₀ ht hy hl hu ht₀ ht₁ he h₁ h₂ h₃
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.mul_pos
    (qpos (by decide : 0<2) hq₀) (qpos (by decide : 0<2) hr₀)) 2)
  rw [mul_assoc 54]
  exact hc.trans (Nat.mul_le_mul_left _ ha)

theorem relative_at_two (hK : 0<K) (L C : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r E B, q≤r → Q 2 (2*q*r)=2 →
      E*B^3*Q 2 (q*r)^2 ≤ C*(Q 2 q*Q 2 r)^2 → ScaledAnswers q r E B L K := by
  filter_upwards [relative hK L (4*C),eventually_ge_atTop 3]
    with q h hq r E B ho hv ha
  have h₀ : Q 4 (q*r) = 2*Q 2 (q*r) := by
    apply Nat.eq_of_mul_eq_mul_right (apos (Nat.mul_pos (by omega : 0<q) (by omega : 0<r)))
    rw [mul_Q,mul_assoc,mul_Q,←mul_assoc 2 q r]
    have h₂ := mul_Q 2 (2*q*r)
    rw [hv,show 2*(2*q*r)=4*(q*r) by ring] at h₂
    exact h₂.symm
  apply h r E B ho
  rw [h₀,mul_assoc 4]
  apply le_trans _ (Nat.mul_le_mul_left 4 ha)
  exact le_of_eq (by ring)

theorem relative_prime (hK : 0<K) (L C G : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r E B, q≤r → q.Prime → r.Prime →
      a (4*(q*r)) ≤ G*M (2*q*r) →
      E*B^3 ≤ C*deficit q r^2 → ScaledAnswers q r E B L K := by
  filter_upwards [relative hK L (C*G^2)] with q h r E B ho hq hr hv ha
  have hj : Q 4 (q*r) ≤ G*joint q r := by
    apply Nat.le_of_mul_le_mul_right _ (apos (Nat.mul_pos hq.pos hr.pos))
    rw [mul_Q,mul_assoc G,←joint_M hq hr]
    exact hv
  apply h r E B ho
  apply (Nat.mul_le_mul ha (Nat.pow_le_pow_left hj 2)).trans_eq
  unfold deficit
  rw [←joint_identity q r]
  ring

theorem relative_at_drop (hK : 0<K) (L C : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r E B, q≤r → q.Prime → r.Prime →
      Q 2 (2*q*r)=2 → 2 < Q 2 (2*q*r-1) →
      E*B^3 ≤ C*deficit q r^2 → ScaledAnswers q r E B L K := by
  filter_upwards [relative_prime hK L C 4] with q h r E B ho hq hr hv hw ha
  have hn := Nat.mul_le_mul (Nat.mul_le_mul Nat.prime_two.two_le hq.two_le) hr.two_le
  have h₀ := two_m (by omega) hv hw
  rw [show 2*(2*q*r)=4*(q*r) by ring] at h₀
  exact h r E B ho hq hr h₀ ha

theorem fifth_at_drop (hK : 0<K) :
    ∀ᶠ q : ℕ in atTop, ∀ r B, q.Prime → r.Prime →
      Q 2 (2*q*r)=2 → 2 < Q 2 (2*q*r-1) →
      Q 2 r^5 ≤ B^7*(4*joint q r)^3 ∨ PrimeLoss q r B K := by
  filter_upwards [fifth hK] with q h r B hq hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul Nat.prime_two.two_le hq.two_le) hr.two_le
  have h₀ := two_m (by omega) hv hw
  rw [show 2*(2*q*r)=4*(q*r) by ring,joint_M hq hr] at h₀
  have hj : Q 4 (q*r) ≤ 4*joint q r := by
    apply Nat.le_of_mul_le_mul_right _ (apos (Nat.mul_pos hq.pos hr.pos))
    rw [mul_Q,mul_assoc 4]
    exact h₀
  exact Or.imp_left (fun hb => hb.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left hj 3))) (h r B hr.pos)

end Sampling
end Uniform
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Sampling.relative
#print axioms SuperGrowth.Triple.Uniform.Sampling.relative_at_two
#print axioms SuperGrowth.Triple.Uniform.Sampling.relative_at_drop
#print axioms SuperGrowth.Triple.Uniform.Sampling.fifth_at_drop
