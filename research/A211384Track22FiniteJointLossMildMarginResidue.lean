import A211384Track22FiniteJointLossMildMarginSix

/-!
# The negative of a small offset modulo 47 is a quadratic nonresidue
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_margin_power (hd : 0<d) (hp : ∀ p, IsPrime p → p∣d → p^23%47=1) :
    d^23%47=1 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h : d=1
    · rw [h];decide
    obtain ⟨p,hp',x,rfl⟩ := prime_factor (by omega : 1<d)
    have hx := Nat.pos_of_mul_pos_left hd
    have h₁ := hp p hp' (Nat.dvd_mul_right ..)
    have h₂ := ih x (lt_index hp'.large hx) hx
      (fun p hp' h=>hp p hp' (Nat.dvd_mul_left_of_dvd h _))
    rw [Nat.mul_pow,Nat.mul_mod,h₁,h₂]

theorem joint_margin_residue (ht : d<47*x) (hu : 47*x≤d+3) (hd : 0<d) :
    ∃ p∈jointMarginSet d,p^23%47≠1 := by
  by_contra! hp
  have h : d^23%47=1 := by
    apply joint_margin_power hd
    intro p hq hb
    have hh := hq.large
    by_cases hv : 3<p
    · exact hp p (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime_iff.mp hq,hb,hd.ne'⟩,hv⟩)
    rcases (by omega : p=2 ∨ p=3) with rfl|rfl <;>decide
  rw [Nat.pow_mod] at h
  rcases (by omega : d%47=44 ∨ d%47=45 ∨ d%47=46) with h₁|h₁|h₁ <;>
    rw [h₁] at h <;> norm_num at h

end A211384Rounding
#print axioms A211384Rounding.joint_margin_residue
