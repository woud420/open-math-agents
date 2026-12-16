import A211384GrowthTripleCrossBand

/-!
# Comparison with the two successive doubling quotients at the larger prime
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}
open A211384Short.Triple
variable {k D H t : ℕ}

variable {L : ℕ}

theorem join_binary (hq : 0<q) (hr : 0<r) (hx : 0<x)
    (hx₁ : 2*x≤3*r) (hx₂ : 4*r≤3*x) (hy₁ : y≤q)
    (h₀ : 3*L*mult 3 q*mult 3 r*amount 3 q r < 8*H*mult 2 q*mult 2 r*pairs 3 q r)
    (h₁ : 3*L*mult 3 x*amount 3 x y*a q < 8*H*mult 2 r*pairs 3 x y*a y) :
    9*L^2*amount 3 q r*amount 3 x y*mult 2 x*mult 2 (2*r) <
      64*H^2*pairs 3 q r*pairs 3 x y*mult 2 r := by
  have h₂ : mult 2 q ≤ mult 3 q := by
    apply Nat.le_of_mul_le_mul_right _ (pos _ hq)
    rw [←mult_eq,←mult_eq]
    exact increasing.monotone (by omega)
  have h₃ : mult 2 x*mult 2 (2*r)*mult 2 r ≤ mult 3 r*mult 3 x := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos _ hr) (pos _ hx))
    calc
      _ = (mult 2 x*a x)*(mult 2 (2*r)*(mult 2 r*a r)) := by ring
      _ ≤ a (3*r)*a (3*x) := by
        rw [←mult_eq,←mult_eq,←mult_eq]
        exact Nat.mul_le_mul (increasing.monotone hx₁) (increasing.monotone (by omega))
      _ = _ := by rw [mult_eq 3 r,mult_eq 3 x];ring
  have h₄ := h₁.trans_le (Nat.mul_le_mul_left _ (increasing.monotone hy₁))
  have h₅ := Nat.lt_of_mul_lt_mul_right h₄
  have h₆ := Nat.mul_lt_mul_of_pos_left h₅ (Nat.zero_lt_of_lt h₀)
  have h₇ := h₆.trans_le' (Nat.mul_le_mul_right _ h₀.le)
  apply Nat.lt_of_mul_lt_mul_right (a:=mult 2 q*mult 2 r)
  calc
    _ = (9*L^2*amount 3 q r*amount 3 x y)*(mult 2 q*(mult 2 x*mult 2 (2*r)*mult 2 r)) := by ring
    _ ≤ (9*L^2*amount 3 q r*amount 3 x y)*(mult 3 q*(mult 3 r*mult 3 x)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h₂ h₃)
    _ = (3*L*mult 3 q*mult 3 r*amount 3 q r)*(3*L*mult 3 x*amount 3 x y) := by ring
    _ < (8*H*mult 2 q*mult 2 r*pairs 3 q r)*(8*H*mult 2 r*pairs 3 x y) := h₇
    _ = _ := by ring

theorem binary (hq : q.Prime) (hr : r.Prime) (hq₀ : 5≤q) (hqr : q<r)
    (hv : mult 2 (2*q*r)=2) (hw : 2 < mult 2 (2*q*r-1))
    (hd : M (2*q*r)*singles 2 q r*L ∣ pairs 2 q r*A211384Short.Triple.overlap 2 q r) :
    ∃ H, (H=1 ∨ H=2 ∧ mult 2 (2*q*r-1)=3) ∧
      ∀ x y, 4*r≤3*x → 2*x≤3*r → 3*q≤4*y → 9*y<8*q →
      9*L^2*amount 3 q r*amount 3 x y*mult 2 x*mult 2 (2*r) <
        64*H^2*pairs 3 q r*pairs 3 x y*mult 2 r := by
  have hL := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd
    (Nat.mul_pos (pairs_pos Nat.prime_two.pos hq.pos hr.pos) (overlap_pos Nat.prime_two.pos q r)))
  obtain ⟨H,hH,ht⟩ := even_upper hq hr (by omega) hv hw hd
  refine ⟨H,hH,?_⟩
  intro x y hx hx' hy hy'
  apply join_binary hq.pos hr.pos (by omega) hx' hx (by omega) (direct hq.pos hr.pos hL ht)
  have ht' : L*(a (2*(2*r*q))*singles 2 r q) ≤ 2*H*pairs 2 r q := by
    rwa [mul_right_comm 2 r q,singles,pairs,mul_right_comm (a 2),
      mul_comm (a (2*r)) (a (2*q)),mul_comm r q]
  have h₀ := Nat.mul_le_mul hx hy
  have h₁ := Nat.mul_lt_mul_of_pos_left hy' (show 0<2*x by omega)
  have h₂ := Nat.mul_le_mul_right (8*q) hx'
  exact cross hr.pos hq.pos (by omega) (by omega) hL (by nlinarith)
    (by nlinarith) (by omega) ht'

end A211384GrowthTriple
#print axioms A211384GrowthTriple.join_binary
#print axioms A211384GrowthTriple.binary
