import A211384UniversalRange

/-!
# Exact lower costs for consecutive prime increases

Compare a term at a doubled index with u times the undoubled term.
For each selected prime, either the new quotient is at most u, earning
a factor u/(u−1), or it is at least u+3. In the second case restart at
level u+3. For a fixed total of r restarts, postponing every factor to
level u+3r gives the lower bound below.
-/
namespace A211384Universal.Budget
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Edge
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {u v x y t i k m z b c j : ℕ} {ts : List ℕ}

def Price (u j c b : ℕ) :=
  ∀ r : ℕ, r ≤ j → c*(u+3*r-1)^(j-r) ≤ b*(u+3*r)^(j-r+1)

theorem Price.up (h : Price u (j+1) c b) :
    Price (u+3) j c b := by
  intro r hr
  simpa only [show u+3*(r+1)=u+3+3*r by omega, Nat.add_sub_add_right] using
    h (r+1) (by omega)

theorem Price.down (hu : 3≤u) (h : Price u (j+1) c b) :
    Price u j (c*(u-1)) (u*b) := by
  intro r hr
  let v := u+3*r
  have h₀ : u ≤ v := by unfold v;omega
  have h₁ := h r (by omega)
  rw [show j+1-r=j-r+1 by omega,pow_succ _ (j-r),pow_succ _ (j-r+1)] at h₁
  change c*((v-1)^(j-r)*(v-1)) ≤ b*(v^(j-r+1)*v) at h₁
  have h₂ : (u-1)*v≤u*(v-1) := by
    rw [Nat.sub_mul,one_mul,Nat.mul_sub,mul_one]
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0<v by omega)
  calc
    _ = c*(v-1)^(j-r)*((u-1)*v) := by unfold v;ring
    _ ≤ c*(v-1)^(j-r)*(u*(v-1)) := Nat.mul_le_mul_left _ h₂
    _ = u*(c*((v-1)^(j-r)*(v-1))) := by ring
    _ ≤ u*(b*(v^(j-r+1)*v)) := Nat.mul_le_mul_left _ h₁
    _ = _ := by unfold v;ring

theorem dynamic (hs : Links 2 i z ts) (hu : 3≤u) (hu' : 3∣u)
    (hx : x ≤ a (2*i)) (hy : x ≤ u*a i) (h : Price u ts.length c b) :
    c*x ≤ u*(b*a z) := by
  induction ts generalizing i x u c b with
  | nil =>
    rw [Links] at hs
    have h₀ : c≤u*b := by simpa [mul_comm] using h 0 (by simp)
    rw [←mul_assoc]
    exact Nat.mul_le_mul h₀ (hx.trans (increasing.monotone hs))
  | cons t ts ih =>
    simp only [Links] at hs
    rw [List.length_cons] at h
    obtain ⟨hi,hv,hd,hs⟩ := hs
    let v := mult 2 t
    have hve : a (2*t)=v*a t := mult_eq 2 t
    rcases le_or_gt v u with hh|hh
    · have h₁ : x ≤ (v-1)*a t := hx.trans ((increasing.monotone
        (show 2*i≤2*(t-1) by omega)).trans (by
          rw [mult_eq]
          exact Nat.mul_le_mul (show mult 2 (t-1)≤v-1 by unfold v;omega)
            (increasing.monotone (Nat.sub_le ..))))
      have h₂ : u*x ≤ (u-1)*a (2*t) := by
        apply (Nat.mul_le_mul_left u h₁).trans
        rw [hve,←mul_assoc,←mul_assoc]
        apply Nat.mul_le_mul_right
        rw [Nat.mul_sub,mul_one,Nat.sub_mul,one_mul]
        omega
      have h₃ : a (2*t) ≤ u*a t := by rw [hve]; exact Nat.mul_le_mul_right _ hh
      have h₄ := ih hs hu hu' le_rfl h₃ (Price.down hu h)
      apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
      calc
        _ = c*(u*x) := by ring
        _ ≤ c*((u-1)*a (2*t)) := Nat.mul_le_mul_left _ h₂
        _ = c*(u-1)*a (2*t) := by ring
        _ ≤ u*(u*b*a z) := h₄
        _ = _ := by ring
    have h₁ : u+3 ≤ v := by unfold v at *;omega
    have h₂ : (u+3)*a t ≤ a (2*t) := by rw [hve];exact Nat.mul_le_mul_right _ h₁
    have h₃ := ih hs (by omega) (by omega) h₂ le_rfl (Price.up h)
    rw [mul_left_comm] at h₃
    have h₄ := Nat.le_of_mul_le_mul_left h₃ (show 0 < u+3 by omega)
    calc
      _ ≤ c*(u*a i) := Nat.mul_le_mul_left _ hy
      _ ≤ c*(u*a t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (increasing.monotone hi.le))
      _ = u*(c*a t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₄

theorem dynamic_floor (hs : Links 2 i z ts) (hu : 3≤u) (hu' : 3∣u)
    (hx : u*a i ≤ a (2*i)) (h : Price u ts.length c b) :
    c*a i ≤ b*a z := by
  have h₁ := dynamic hs hu hu' hx le_rfl h
  rw [mul_left_comm] at h₁
  exact Nat.le_of_mul_le_mul_left h₁ (by omega)

end A211384Universal.Budget
#print axioms A211384Universal.Budget.dynamic
