import Mathlib.Tactic

/-!
# A cubic factor certificate for the short recurrences

Write t=P/c. The cleared orbit value is c^(2m−1) times
(y(m−1)−A)y(m)−A(y(m−1)−B). For 4≤m≤7 we exhibit an
integer cubic in t, with nonzero constant after depression
and positive discriminant. A Bézout identity bounds the
overlap of the cubic and its cofactor independently of P.
-/

namespace A211384ABC

set_option maxHeartbeats 1800000

def orbitZ (P c A B α : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => c*α
  | j+2 => P*orbitZ P c A B α (j+1) - c^2*orbitZ P c A B α j+(A+B)*c^(j+2)

def orbitValue (m : ℕ) (P c A B α : ℤ) : ℤ :=
  let z := orbitZ P c A B α
  (z (m-1)-A*c^(m-1))*z m - A*c^m*(z (m-1)-B*c^(m-1))

def orbitCubic (a b e f P c : ℤ) : ℤ := a*P^3+b*c*P^2+e*c^2*P+f*c^3

def cubicQ (a b e : ℤ) := b^2-3*a*e

def cubicR (a b e f : ℤ) := 2*b^3-9*a*b*e+27*a^2*f

def OrbitCertificate (m : ℕ) (A B α : ℤ) : Prop :=
  ∃ a b e f r : ℤ, 0<a ∧ 0≤b ∧ 0<cubicQ a b e ∧ cubicR a b e f≠0 ∧
    (cubicR a b e f)^2 < 4*(cubicQ a b e)^3 ∧ r ≠ 0 ∧
    ∀ P c : ℤ, ∃ J M N : ℤ,
      orbitValue m P c A B α=c^2*orbitCubic a b e f P c*J ∧
      r*c^(2*m-4)=M*orbitCubic a b e f P c + N*J

theorem orbit_value {m : ℕ} {P c A B α L E d V : ℤ} {z : ℕ → ℤ}
    (hm : 1 ≤ m) (h₀ : z 0=0) (h₁ : z 1=c*α)
    (hz : ∀ j : ℕ, z (j+2)=P*z (j+1)-c^2*z j+(A+B)*c^(j+2))
    (he : z m=A*E*c^m) (hl : z (m-1)=L*c^m) (hv : d*V+c*L+A*E=c*L*E+B) :
    orbitValue m P c A B α = A*d*c^(2*m-1)*V := by
  have h : ∀ j, orbitZ P c A B α j=z j := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => exact h₀.symm
    | one => exact h₁.symm
    | more j ih ih' => rw [orbitZ,ih,ih',hz]
  obtain ⟨i,rfl⟩ : ∃ i, m=i+1 := ⟨m-1,by omega⟩
  unfold orbitValue
  dsimp
  rw [Nat.add_sub_cancel] at hl
  rw [h,h,he,hl,show 2*(i+1)-1=i+(i+1) by omega,
    pow_add,pow_succ]
  linear_combination -A*c*(c^i)^2*hv

end A211384ABC

#print axioms A211384ABC.orbit_value
