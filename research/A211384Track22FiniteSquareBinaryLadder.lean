import A211384Track22FiniteSquareBinaryChain

/-!
# Odd divisors of a terminal block provide a dense sequence of low rows
-/
namespace A211384Rounding

variable {x y b c n v u k i r d e L : ℕ}

def binaryStep (k i : ℕ) := 2*(k-i)+2*k+3

private theorem step_bounds (k i : ℕ) : 2*k+3≤binaryStep k i ∧ binaryStep k i≤4*k+3 ∧
    ¬2∣binaryStep k i := by unfold binaryStep;omega

private theorem step_gap (hi : i<k)
    (hn : (4*k+3)^2*(L+1)≤n) :
    n/binaryStep k i + L≤n/binaryStep k (i+1) := by
  let d := binaryStep k i
  let e := binaryStep k (i+1)
  have h₁ : 0<d ∧ 0<e ∧ d≤4*k+3 ∧ e≤4*k+3 ∧ d=e+2 := by
    unfold d e binaryStep
    omega
  have h₂ : e*d*(L+1)≤n := by
    rw [Nat.pow_two] at hn
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁.2.2.2.1 h₁.2.2.1)) hn
  have h₃ : e*(L+1)≤n/d := (Nat.le_div_iff_mul_le h₁.1).mpr (by
    rw [Nat.mul_right_comm]
    exact h₂)
  have h₄ := Nat.div_mul_le_self n d
  have h₅ : n/d*d=n/d*e+2*(n/d) := by
    conv => lhs;rhs;rw [h₁.2.2.2.2]
    rw [Nat.mul_add,Nat.mul_comm _ 2]
  change n/d+L≤n/e
  apply (Nat.le_div_iff_mul_le h₁.2.1).mpr
  rw [Nat.add_mul,Nat.mul_comm L e]
  rw [Nat.mul_add,Nat.mul_one] at h₃
  omega

private theorem step_span (hn : (4*k+3)^2≤n) :
    0<n/binaryStep k 0 ∧ n/binaryStep k k≤2*(n/binaryStep k 0) := by
  let d := 4*k+3
  let e := 2*k+3
  have hd : 0<d := by unfold d;omega
  have he : 0<e := by unfold e;omega
  have hh : d*d≤n := by unfold d;rw [←Nat.pow_two];exact hn
  have h₀ := (Nat.le_div_iff_mul_le hd).mpr hh
  have h₁ := Nat.lt_div_mul_add (a:=n) hd
  have h₂ := Nat.div_mul_le_self n e
  have h₃ : 2*(n/d)*e=n/d*d+3*(n/d) := by
    rw [Nat.mul_right_comm, show 2*e=d+3 by unfold d e;omega,Nat.mul_comm (d+3),Nat.mul_add,
      Nat.mul_comm _ 3]
  rw [show binaryStep k 0=d by unfold binaryStep d;omega,
    show binaryStep k k=e by unfold binaryStep e;omega]
  exact ⟨by omega,Nat.le_of_mul_le_mul_right (by omega) he⟩

theorem binary_ladder (h : Prior v) (hn : n≤v) (_hk : 0<k)
    (hh : (4*k+3)^2*(2*binaryGridBox b+1)≤n)
    (hc : ∀ d, 1<d → d≤4*k+3 → ¬2∣d → Q 2 (n/d)≤c) :
    (b+1)^k≤c^(k+1) := by
  have h₀ := Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0<2*binaryGridBox b+1)) hh
  obtain ⟨hx,hu⟩ := step_span h₀
  have h₁ := (step_bounds k k).1
  have h₂ := Nat.mul_le_mul_right (n/binaryStep k k) (by omega : 2≤binaryStep k k)
  have h₃ := Nat.mul_div_le n (binaryStep k k)
  exact h.binary_barrier (fun i=>n/binaryStep k i) hx (by omega) hu
    (fun _ hi=>step_gap hi hh) (fun i _=>hc _ (by have := (step_bounds k i).1;omega)
      (step_bounds k i).2.1 (step_bounds k i).2.2)

end A211384Rounding
#print axioms A211384Rounding.binary_ladder
