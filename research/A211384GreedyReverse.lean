import A211384GreedyOffsets

/-!
# Working backwards from a prescribed unit step
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


structure Bounds where
  lo : ℕ
  hi : ℕ

def Bounds.contains (I : Bounds) (x : ℕ) := I.lo≤x ∧ x≤I.hi

def up (m v : ℕ) := ((v+(m-1))/m)*m

def down (m v : ℕ) := (v/m)*m

def back (i : ℕ) (I : Bounds) : Bounds :=
  ⟨up (M (i-1)) (I.lo-M i), down (M (i-1)) (I.hi-reserve i)⟩

def rewind (n x : ℕ) : ℕ → Bounds
  | 0 => ⟨x-1,x-1⟩
  | t+1 => back (n-1-t) (rewind n x t)

theorem up_le {v x m : ℕ} (hm : 0<m) (hx : m∣x) : up m v≤x ↔ v≤x := by
  constructor
  · intro h
    have h₀ := Nat.mod_lt (v+(m-1)) hm
    have h₁ := Nat.mod_add_div (v+(m-1)) m
    rw [mul_comm m] at h₁
    unfold up at h
    omega
  intro h
  obtain ⟨k,hk⟩ := hx
  have h₀ : (v+(m-1))/m<k+1 := by
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [Nat.succ_mul,mul_comm k];omega
  rw [up,hk,mul_comm m]
  exact Nat.mul_le_mul_right _ (by omega)

theorem le_down {v x m : ℕ} (_hm : 0<m) (hx : m∣x) : x≤down m v ↔ x≤v := by
  constructor
  · exact fun h => h.trans (Nat.div_mul_le_self ..)
  intro h
  rw [down,←Nat.div_mul_cancel hx]
  exact Nat.mul_le_mul_right _ (Nat.div_le_div_right h)

theorem back_iff {i : ℕ} (hi : 4≤ i) (I : Bounds) :
    (back i I).contains (a (i-1)) ↔
    I.lo≤a (i-1)+M i ∧ a (i-1)+reserve i≤I.hi := by
  have h₀ := modulus_pos (show 3≤ i-1 by omega)
  have h₁ := modulus_dvd (show 3≤ i-1 by omega)
  have h₂ := pos _ (by omega : 0 < i-1)
  rw [Bounds.contains,back]
  simp only [up_le h₀ h₁,le_down h₀ h₁]
  omega

theorem back_step {i : ℕ} (hi : 26≤ i) {I : Bounds} (h : I.contains (a i)) :
    Bad i ∨ (back i I).contains (a (i-1)) := by
  rw [back_iff (by omega)]
  have h₀ := greedy i (by omega)
  have h₁ := increasing (show i-1 < i by omega)
  unfold Bounds.contains at h
  unfold reserve
  split
  · right;omega
  next hc =>
    by_cases he : a i=a (i-1)+1
    · exact .inl ⟨by omega,hc,by omega,by omega,he⟩
    right;omega

#print axioms back_iff
#print axioms back_step
end A211384Greedy
