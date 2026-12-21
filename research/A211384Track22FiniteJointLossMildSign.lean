import Mathlib.Tactic.NormNum.LegendreSymbol
import A211384Track22FiniteJointLossMildMarginDescent

/-!
# Each negative Jacobi symbol detects a prime at the offset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_sign_detect (hd : 0<d) (hh : jacobiSym d b = -1) :
    ∃ p, IsPrime p ∧ p∣d ∧ jacobiSym p b = -1 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h : d=1
    · rw [h,Nat.cast_one,jacobiSym.one_left] at hh
      omega
    obtain ⟨p,hp,x,rfl⟩ := prime_factor (by omega : 1<d)
    rw [Nat.cast_mul,jacobiSym.mul_left] at hh
    have hx := Nat.pos_of_mul_pos_left hd
    rcases jacobiSym.trichotomy p b with h₀|h₀|h₀
    · rw [h₀,zero_mul] at hh;omega
    · rw [h₀,one_mul] at hh
      obtain ⟨r,hr,ha,hb⟩ := ih x (lt_index hp.large hx) hx hh
      exact ⟨r,hr,Nat.dvd_mul_left_of_dvd ha p,hb⟩
    exact ⟨p,hp,Nat.dvd_mul_right ..,h₀⟩

theorem joint_sign_test (ht : d<m) (hu : m≤d+3) (hd : 0<d)
    (hm : b∣m) (h₁ : jacobiSym (-1) b = -1) (h₂ : jacobiSym 2 b = 1)
    (h₃ : jacobiSym 3 b = 1) :
    ∃ p∈jointMarginSet d,jacobiSym p b = -1 := by
  have h₀ : jacobiSym (-(↑(m-d) : ℤ)) b = -1 := by
    rw [show -(↑(m-d) : ℤ) = (-1)*↑(m-d) by ring,jacobiSym.mul_left,h₁]
    rcases (by omega : m-d=1 ∨ m-d=2 ∨ m-d=3) with h|h|h
    · simp [h,jacobiSym.one_left]
    · norm_num [h,h₂]
    · norm_num [h,h₃]
  have he : jacobiSym d b = -1 := by
    rw [←h₀]
    apply jacobiSym.mod_left'
    have h : (b:ℤ)∣(m:ℤ) := by exact_mod_cast hm
    rw [show -(↑(m-d) : ℤ)=(d:ℤ)-m by omega,Int.sub_emod,Int.emod_eq_zero_of_dvd h,
      sub_zero,Int.emod_emod]
  obtain ⟨p,hp,hx,he'⟩ := joint_sign_detect hd he
  have hp' := hp.large
  have hh : 3<p := by
    by_contra! hy
    rcases (by omega : p=2 ∨ p=3) with rfl|rfl <;>norm_num [h₂,h₃] at he'
  exact ⟨p,Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨prime_iff.mp hp,hx,hd.ne'⟩,hh⟩,he'⟩

end A211384Rounding
#print axioms A211384Rounding.joint_sign_test
