import A211384ABCRoots
import A211384BoxHalfStep

/-!
# The two upper half-index roots force many simple factors

For p = 2q−1 with p and q both prime, write K = (a(p)−1)/(a(q)−1).
If H ≥ 2 is bounded, for sufficiently large p either
a(q)² < H² K³ or the simple primes of a(p²)a(p²−1) outside
a(p)a(p−1) have product larger than a(p²)^(1/7).
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1500000

theorem pair_fixed {H : ℕ} (hh : 2 ≤ H) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ q K : ℕ, p+1=2*q → q.Prime →
      a (p-1) = K*a (q-1) →
      a (p^2) = a p*(a (p-1)*H+1) → a (p^2-1) = a (p-1)*(a p*H+1) →
      (a q)^2 < H^2*K^3 ∨
        (K^7 < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 1 ^ 8 ∧
          a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 1 ^ 7) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (eventual_roots hh)
  filter_upwards [eventually_gt_atTop (2*(784*H^5)),eventually_gt_atTop (2*J^2),
    eventually_ge_atTop 5] with p hp₁ hp₂ hp₀ hp q K he hq hK ha hb
  have hq' : 3 ≤ q := by omega
  have hi : q ≤ a q := increasing.id_le q
  obtain ⟨L,hL⟩ := term_dvd (show q ∣ p+1 by rw [he]; exact dvd_mul_left ..)
  rw [mul_comm _ L] at hL
  rcases A211384BoxHalf.restriction he hq hq' hp hK hL hh hb with h|h|h
  · omega
  · exact .inl h
  obtain ⟨d,R,hd,hd',_,hr,hR⟩ := h
  have hR' : R=H*d^2 ∨ R=H*d^2+d*(H+1) := hR.imp (·.1) (·.1)
  have h₀ : H ≤ R := by
    have := Nat.le_mul_of_pos_right H (pow_pos hd 2)
    omega
  have h₁ : a q ≤ K^2 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < H)
    rw [mul_comm (K^2)]
    exact (Nat.mul_le_mul_left _ h₀).trans (by omega)
  have h₂ : J ≤ K := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  exact .inr (hJ K h₂ d _ _ _ _ _ _ _ R hd hd'
    (OMA.A211384.prime_increment q hq' hq) hK (OMA.A211384.prime_increment p (by omega) hp)
    (pos _ (by omega)) rfl ha hb hr hR')

theorem pair_bounded (T : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ q : ℕ, p+1=2*q → q.Prime →
      ∀ H : ℕ, 2 ≤ H → H ≤ T →
      a (p^2) = a p*(a (p-1)*H+1) → a (p^2-1) = a (p-1)*(a p*H+1) →
      let K := a (p-1)/a (q-1)
      (a q)^2 < H^2*K^3 ∨
        (K^7 < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 1 ^ 8 ∧
          a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 1 ^ 7) := by
  have h : ∀ᶠ p : ℕ in atTop, ∀ H ∈ Finset.Icc 2 T, p.Prime →
      ∀ q K : ℕ, p+1=2*q → q.Prime → a (p-1) = K*a (q-1) →
      a (p^2) = a p*(a (p-1)*H+1) → a (p^2-1) = a (p-1)*(a p*H+1) →
      (a q)^2 < H^2*K^3 ∨
        (K^7 < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 1 ^ 8 ∧
          a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) 1 ^ 7) := by
    apply (eventually_all_finset _).mpr
    intro H hH
    exact pair_fixed (Finset.mem_Icc.mp hH).1
  filter_upwards [h] with p h hp q he hq H hh hh' ha hb K
  have hK : a (p-1)=K*a (q-1) := by
    have hd := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
    rw [mul_comm K,Nat.mul_div_cancel' hd]
  exact h H (Finset.mem_Icc.mpr ⟨hh,hh'⟩) hp q K he hq hK ha hb

end A211384ABC

#print axioms A211384ABC.pair_bounded
