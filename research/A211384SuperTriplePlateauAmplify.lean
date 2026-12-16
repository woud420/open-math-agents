import A211384SuperTriplePlateauWindow

/-!
# Iterating the recovered row estimate

Unless an array of simultaneous interior losses occurs, consecutive
scales up to n/p can be traversed in steps of ratio floor(8p/5).
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


open PairWindow
variable {K R B D c z v T : ℕ}

def DenseLoss (n p K B : ℕ) : Prop :=
  ∃ D : ℕ, 20 ≤ D ∧ D ≤ n/p ∧ RowGrid n p K B D

theorem cap (hR : 2 ≤ R) (hp : 5*R ≤ p) (hx : 20*R ≤ x)
    (hc : 5*c ≤ 8*p) (hz : 0 < z) :
    ∃ D : ℕ, 20 ≤ D ∧ R*D ≤ x ∧ 21*D ≤ 20*(21*z) ∧
      10*min (4*x) (21*(z*c)) ≤ 17*p*D := by
  have hw := (Nat.le_div_iff_mul_le (by omega : 0<R)).mpr hx
  rcases le_total (20*z) (x/R) with h|h
  · refine ⟨20*z,by omega,by rw [mul_comm];exact (Nat.le_div_iff_mul_le (by omega : 0<R)).mp h,by omega,?_⟩
    nlinarith only [min_le_right (4*x) (21*(z*c)),Nat.mul_le_mul_left z hc,
      Nat.zero_le (p*z)]
  refine ⟨x/R,hw,Nat.mul_div_le ..,by omega,?_⟩
  have h₀ := Nat.lt_mul_div_succ x (by omega : 0<R)
  rw [mul_add,mul_one] at h₀
  nlinarith only [h₀,min_le_left (4*x) (21*(z*c)),Nat.mul_le_mul_right (x/R) hp,
    Nat.mul_le_mul_left R hw,hR]

theorem amplify (hK : 0 < K) :
    ∃ R : ℕ, 0 < R ∧ ∀ᶠ p : ℕ in atTop, ∀ n : ℕ, p.Prime → p ∣ n → 3 ≤ n →
      Q 2 n = 2 → 2 < Q 2 (n-1) → R ≤ n/p →
      ∀ B : ℕ, 0 < B → ¬DenseLoss n p K B →
      ∀ j s : ℕ, 0 < s → a (min (4*(n/p)) (21*(s*(8*p/5)^j))) ≤ (4*B*row n p)^j * a (21*s) := by
  obtain ⟨R,hR,hs⟩ := grid_cut hK
  refine ⟨20*(R+1),by omega,?_⟩
  filter_upwards [hs,eventually_ge_atTop (5*(R+1))] with p h hp₀
  intro n hp hd hn hv hw hx B _hB he j s hs₀
  induction j with
  | zero => simpa using increasing.monotone (min_le_right (4*(n/p)) (21*s))
  | succ j ih =>
    let z := s*(8*p/5)^j
    have hz : 0 < z := Nat.mul_pos hs₀ (pow_pos (by omega) _)
    obtain ⟨D,hD,hDx,h₁,h₂⟩ := cap (by omega : 2≤R+1) hp₀ hx (by omega : 5*(8*p/5) ≤ 8*p) hz
    have hd₀ : D ≤ n/p := (Nat.le_mul_of_pos_left _ (by omega : 0<R+1)).trans hDx
    have hDx₀ := (Nat.mul_le_mul_right D (Nat.le_succ R)).trans hDx
    have he₀ := fun T v (hv' : 21*D ≤ 20*v) (ht : 10*T ≤ 17*p*D) =>
      lt_of_not_ge fun hh => he ⟨D,hD,hd₀,h n hp hd hn hv hw D B v T (by omega) hDx₀ hv' ht hh⟩
    have hu := he₀ _ (min (4*(n/p)) (21*z)) (by
      rcases le_total (4*(n/p)) (21*z) with h|h
      · rw [min_eq_left h]
        nlinarith only [hDx,Nat.mul_le_mul_right D (by omega : 21 ≤ 20*(R+1))]
      rw [min_eq_right h]; exact h₁) h₂
    rw [pow_succ, ←mul_assoc s, pow_succ',mul_assoc (4*B*row n p)]
    exact hu.le.trans (Nat.mul_le_mul_left _ ih)

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.amplify
