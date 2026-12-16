import A211384SuperTripleDualBands
import A211384SuperTriplePlateauBridge
import A211384SuperTriplePrimeBlocks

/-!
# Unconditional product growth on the interval between ratios one and two

When q is prime and p≤q≤2p the square estimate gives a(q)^2 ≤ a(2pq).
A prime t slightly above 2p has 2s=t−1, so a(t) and a(s) are coprime.
For q/p bounded away from one we may fit ts below 2pq, giving another
lower bound that exceeds every fixed multiple of a(p)^2.
-/

namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
variable {m n u v p q t s D K C : ℕ}

theorem consecutive (ht : 3 ≤ t) (hp : t.Prime) (hs : s∣t-1) (hn : t*s≤n) :
    a t*a s ≤ a n := by
  have hh : (a t).Coprime (a (t-1)) := by
    rw [OMA.A211384.prime_increment _ ht hp, Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  have hs₀ : 0<s := Nat.pos_of_dvd_of_pos hs (by omega)
  exact (Nat.le_of_dvd (apos (Nat.mul_pos hp.pos hs₀))
    ((hh.of_dvd_right (term_dvd hs)).mul_dvd_of_dvd_of_dvd
      (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))).trans
        (increasing.monotone hn)

theorem above_pair (hD : 0<D) :
    ∀ᶠ p : ℕ in atTop, ∃ t : ℕ, t.Prime ∧
      (16*D+1)*p ≤ 8*D*t ∧ 8*D*t ≤ (16*D+4)*p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (prime_cell (by omega : 0<16*D+2))
  filter_upwards [eventually_ge_atTop (8*D*(N+16*D+1))] with p hm
  let b := p/(8*D)
  have hb : N+16*D+1 ≤ b := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  obtain ⟨t,hp,hl,hu⟩ := hN b (by omega)
  have hl' : 8*D*b ≤ p := Nat.mul_div_le ..
  have hu' : p < 8*D*(b+1) := Nat.lt_mul_div_succ _ (by omega)
  refine ⟨t,hp,?_,?_⟩
  · exact (Nat.mul_le_mul_left _ hu'.le).trans (by
      rw [mul_left_comm]
      apply Nat.mul_le_mul_left
      rw [mul_add,mul_one]
      rw [add_mul] at hl
      rw [add_mul]
      omega)
  exact (Nat.mul_le_mul_left _ hu).trans (by
    rw [mul_left_comm]
    exact Nat.mul_le_mul (by omega) hl')

theorem fit (hD : 0<D) (hg : p ≤ D*(q-p)) (hu : 8*D*t ≤ (16*D+4)*p)
    (ho : p≤q) : t^2 ≤ 4*(p*q) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<(8*D)^2 by positivity)
  rw [←mul_pow]
  apply le_trans (Nat.pow_le_pow_left hu 2)
  have hde := Nat.mul_le_mul_left D ho
  rw [Nat.mul_sub] at hg
  have hh : (D+1)*p ≤ D*q := by rw [add_mul,one_mul];omega
  nlinarith only [Nat.mul_le_mul_left (256*D*p) hh,
    Nat.mul_le_mul_right (p*p) hD, show 0≤p*p by positivity]

theorem diagonal (hD : 0<D) (C : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, p≤q → p ≤ D*(q-p) →
      C*a p^2 < a (2*(p*q)) := by
  filter_upwards [above_pair hD,above_two C (16*D+1) (8*D) (by omega) (by omega),
    eventually_gt_atTop 0] with p ht hg hp q ho hh
  obtain ⟨t,ht,hl,hu⟩ := ht
  have hp' : 2*p<t := by
    apply Nat.lt_of_mul_lt_mul_left (a:=8*D)
    rw [show 8*D*(2*p)=16*D*p by ring]
    rw [add_mul,one_mul] at hl
    omega
  have hj := ht.eq_two_or_odd
  let s := (t-1)/2
  have hs : 2*s=t-1 := by unfold s;omega
  have hn : t*s≤2*(p*q) := by
    have h₁ := fit hD hh hu ho
    have h₂ := Nat.mul_le_mul_left t (show 2*s≤t by omega)
    rw [mul_left_comm,←sq] at h₂
    omega
  rw [sq,←mul_assoc]
  exact ((Nat.mul_lt_mul_of_pos_right (hg t hl) (apos hp)).trans_le
    (Nat.mul_le_mul_left _ (increasing.monotone (by omega : p≤s)))).trans_le
      (consecutive (by omega) ht ⟨2,by omega⟩ hn)

theorem growth (hD : 0<D) (C : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, p≤q → p ≤ D*(q-p) → q≤2*p → q.Prime →
      C*(a p*a q) < a (2*(p*q)) := by
  filter_upwards [diagonal hD (C^2),eventually_ge_atTop 3] with p h hp q ho hg hu hq
  have h₁ := h q ho hg
  have h₂ := (Plateau.square (hp.trans ho) hq).trans
    (increasing.monotone (show q^2 ≤ 2*(p*q) by rw [sq,←mul_assoc];exact Nat.mul_le_mul_right _ hu))
  have h₃ := (Nat.mul_lt_mul_of_pos_right h₁ (Nat.pow_pos (apos hq.pos))).trans_le
    (Nat.mul_le_mul_left _ h₂)
  by_contra! ha
  have h₄ := Nat.pow_le_pow_left ha 2
  rw [mul_pow,mul_pow,←mul_assoc (C^2),sq (a (2*(p*q)))] at h₄
  exact h₃.not_ge h₄

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.growth
