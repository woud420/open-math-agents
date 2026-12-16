import A211384EdgeCostExamples
import A211384EdgeSpan

/-!
# A multiplicative bound for a chain of increases

When consecutive values of the quotient are multiples of three, a rise
adds at least three. The term at the doubled index is multiplied by at
least c/(c-1) at a jump with new quotient c. A rise above the comparison
level B pays for a smaller multiplier in the remaining jumps.
-/
namespace A211384Universal.Budget
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Edge
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {u v x y j b c t i k m n B A : ℕ}

private theorem compare_pow (h : x≤y) (j : ℕ) :
    y^(j+1) ≤ x^j*y+j*(y-x)*y^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ ≤ (x^j*y+j*(y-x)*y^j)*y := by rw [pow_succ _ (j+1)]; gcongr
      _ = x^(j+1)*y + j*(y-x)*y^(j+1) + (y-x)*x^j*y := by
        have hx : x+(y-x)=y := by omega
        rw [pow_succ,pow_succ y]
        calc
          _ = x^j*y*(x+(y-x)) + j*(y-x)*y^j*y := by rw [hx];ring
          _ = _ := by ring
      _ ≤ x^(j+1)*y + j*(y-x)*y^(j+1) + (y-x)*y^j*y := by gcongr
      _ = _ := by rw [pow_succ y];ring


theorem rise (hu : 3≤u) (hj : 3*(j+1)≤2*u) (hv : u+3≤v) :
    u^(j+1)*u*(v-1)^j ≤ v^(j+1)*(u-1)^(j+1) := by
  let X := v*(u-1)
  let Y := u*(v-1)
  have h₀ : X + (v-u)=Y := by
    unfold X Y
    have h₁ : u-1+1=u := by omega
    have h₂ : v-1+1=v := by omega
    have h₃ : v-u+u=v := by omega
    nlinarith [congrArg (v * ·) h₁,congrArg (u * ·) h₂]
  have h : u*u+(j+1)*(Y-X) ≤ Y := by
    rw [show Y-X=v-u by omega]
    have h₁ : Y+u=u*v := by
      unfold Y
      rw [←Nat.mul_succ,show (v-1).succ=v by omega]
    have h₂ : v-u+u=v := by omega
    nlinarith [Nat.mul_le_mul_right (v-u) hj, Nat.mul_le_mul_left u h₂.le,
      Nat.mul_le_mul_left u (show 3≤v-u by omega),Nat.mul_le_mul_left u h₂.ge]
  have h₂ := Nat.mul_le_mul_right (Y^(j+1)) h
  have h₃ := compare_pow (show X≤Y by omega) (j+1)
  have h₄ := Nat.le_of_mul_le_mul_right (show u*u*Y^j*Y ≤ X^(j+1)*Y from by
    rw [add_mul] at h₂
    rw [pow_succ Y (j+1)] at h₃
    rw [mul_comm (Y^(j+1)) Y] at h₃
    rw [mul_assoc,←pow_succ]
    nlinarith) (show 0<Y by unfold Y; exact Nat.mul_pos (by omega) (by omega))
  rw [pow_succ u,show u^j*u*u*(v-1)^j = u*u*Y^j by unfold Y;rw [mul_pow];ring,←mul_pow]
  exact h₄


/-- Let u be an upper bound on the current quotient. After j more
increases there is a factor of (u/(u−1))^j. This stays true if future
quotients exceed u, since those rises occur in steps of three. -/
theorem one (hu : 3≤u) (hu' : 3∣u) (hv : 3≤v) (hv' : 3∣v)
    (hj : 3*(j+1)≤2*u) (hx : x≤u*y) (h₀ : y≤t)
    (h₁ : x≤(v-1)*t)
    (h₂ : (max u v)^j*(v*t) ≤ (max u v-1)^j*n) :
    u^(j+1)*x ≤ (u-1)^(j+1)*n := by
  rcases le_or_gt v u with h|h
  · rw [max_eq_left h] at h₂
    have h₃ : u*x ≤ (u-1)*(v*t) := by
      calc
        _ ≤ u*((v-1)*t) := Nat.mul_le_mul_left _ h₁
        _ ≤ (u-1)*(v*t) := by
          rw [←mul_assoc,←mul_assoc]
          apply Nat.mul_le_mul_right
          rw [Nat.mul_sub,mul_one,Nat.sub_mul,one_mul]
          omega
    rw [pow_succ u,pow_succ' (u-1),mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left (u^j) h₃).trans (by
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ h₂)
  rw [max_eq_right h.le] at h₂
  have h₃ := rise hu hj (by omega : u+3≤v)
  have h₄ := hx.trans (Nat.mul_le_mul_left _ h₀)
  apply le_trans (Nat.mul_le_mul_left _ h₄)
  apply Nat.le_of_mul_le_mul_right _ (show 0<(v-1)^j by exact pow_pos (by omega) _)
  calc
    _ = u^(j+1)*u*(v-1)^j*t := by ring
    _ ≤ v^(j+1)*(u-1)^(j+1)*t := Nat.mul_le_mul_right _ h₃
    _ = (u-1)^(j+1)*(v^j*(v*t)) := by ring
    _ ≤ (u-1)^(j+1)*((v-1)^j*n) := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring


/-- A chain of prime rises at a fixed scale. -/
def Links (k : ℕ) : ℕ → ℕ → List ℕ → Prop
  | i, z, [] => k*i≤z
  | i, z, t::ts => i<t ∧ 3∣mult k t ∧ mult k (t-1) < mult k t ∧ Links k t z ts

theorem chain {ts : List ℕ} (hu : 3≤u) (hu' : 3∣u)
    (_hk : 2≤k) (hx : a (k*i)≤u*a i)
    (hj : 3*ts.length≤2*u) (hs : Links k i n ts) :
    u^ts.length*a (k*i) ≤ (u-1)^ts.length*a n := by
  induction ts generalizing u i with
  | nil => rw [Links] at hs;simpa using increasing.monotone hs
  | cons s ts ih =>
    rw [Links] at hs
    rw [List.length_cons] at hj ⊢
    obtain ⟨hi,hv,hd,hl⟩ := hs
    have h₁ := (increasing.monotone
      (Nat.mul_le_mul_left k (show i ≤ s-1 by omega))).trans
      (show a (k*(s-1))≤(mult k s-1)*a s from by
        rw [mult_eq]
        exact Nat.mul_le_mul (by omega) (increasing.monotone (Nat.sub_le ..)))
    have h₂ := mult_lower (show 0<s by omega) k
    apply one hu hu' (by omega) hv hj hx (increasing.monotone hi.le) h₁
    rw [←mult_eq]
    exact ih (by omega) (by rcases le_total u (mult k s) with h|h <;>
      [rwa [max_eq_right h];rwa [max_eq_left h]]) (by rw [mult_eq];gcongr;exact le_max_right ..)
      (by omega) hl

end A211384Universal.Budget
#print axioms A211384Universal.Budget.chain
