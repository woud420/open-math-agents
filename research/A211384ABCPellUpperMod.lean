import Mathlib.Tactic

/-!
# Nonvanishing of two homogeneous forms

Both forms are anisotropic modulo 17. A nontrivial integer zero
would yield one whose coordinates are not both divisible by 17.
-/

namespace A211384ABC.UpperSlope
set_option maxHeartbeats 4000000

def first (d j : ℤ) : ℤ := 162*j^2-774*d*j+420*d^2
def constant (d j : ℤ) : ℤ := 196*d^3-252*d^2*j-1296*d*j^2+729*j^3

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private theorem check₂ (i : ZMod 17) : 162*i^2-774*i+420 ≠ 0 := by
  revert i
  decide

private theorem check₇ (i : ZMod 17) :
    (162*i^2-774*i+420)^3+54*(14+9*i)*(196-252*i-1296*i^2+729*i^3)^2 ≠ 0 := by
  revert i
  decide

private theorem check₀ {d j : ZMod 17} (h :
    (162*j^2-774*d*j+420*d^2) *
    (d*(162*j^2-774*d*j+420*d^2)^3+
      54*(14*d+9*j)*(196*d^3-252*d^2*j-1296*d*j^2+729*j^3)^2)=0)
    (hd : d≠0) : False := by
  rcases mul_eq_zero.mp h with h|h
  · apply check₂ (j/d)
    field_simp
    linear_combination h
  · apply check₇ (j/d)
    field_simp
    linear_combination h

theorem anisotropic {d j : ℕ} (hd : 0<d) :
    first d j * ((d:ℤ)*(first d j)^3+
      54*(14*d+9*j)*(constant d j)^2) ≠ 0 := by
  unfold first constant
  induction d using Nat.strong_induction_on generalizing j with
  | h d ih =>
    intro he
    have h₀ := congrArg (Int.castRingHom (ZMod 17)) he
    simp only [map_zero,map_mul,map_pow,map_add,map_sub,map_natCast,map_ofNat] at h₀
    by_cases h₁ : (d:ZMod 17)=0
    · have h₂ : (j:ZMod 17)=0 := by
        rw [h₁] at h₀
        have checkj : ∀ x : ZMod 17, (162*x^2-774*0*x+420*0^2) *
            (0*(162*x^2-774*0*x+420*0^2)^3+
            54*(14*0+9*x)*(196*0^3-252*0^2*x-1296*0*x^2+729*x^3)^2)=0 → x=0 := by decide
        exact checkj _ h₀
      obtain ⟨j',hj'⟩ := (ZMod.natCast_eq_zero_iff ..).mp h₂
      obtain ⟨d',hd'⟩ := (ZMod.natCast_eq_zero_iff ..).mp h₁
      apply ih d' (by omega) (j:=j') (by omega)
      rw [hj',hd'] at he
      push_cast at he
      linarith only [he]
    exact check₀ h₀ h₁

end A211384ABC.UpperSlope

#print axioms A211384ABC.UpperSlope.anisotropic
