import A211384GreedyReader
import A211384GreedyRiseEdge

/-!
# A sparse certificate for the inverse at a large jump
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

def Large (x y : ℕ) : Prop :=
  6∣x ∧ (2*y<x → 15120∣x) ∧ ∀ w : ℕ, x*w ≡ 1 [MOD y] → y<170*w ∧ y≤w^2

def Covers (b e : ℕ) : Prop :=
  ∀ d : ℕ, b<d → d≤e → 3*a (d-1)<2*a d → Large (a d) (a (d-1))

def checkStep (b e z : ℕ) : Bool :=
  let y := readTerm b
  let x := readTerm e
  0<b && b<e && e≤5000000 && y != 0 && x != 0 &&
    (2*x≤3*y || (e==b+1 && x%6==0 && (x≤2*y || x%15120==0) &&
      (y.gcd x != 1 || (z<y && y<170*z && y≤z^2 && (x*z)%y==1%y))))

def passes (b e : ℕ) : List (ℕ × ℕ) → Bool
  | [] => b==e
  | (i,z)::xs => checkStep b i z && passes i e xs

theorem join {b i e : ℕ} (h₀ : Covers b i) (h₁ : Covers i e) : Covers b e := by
  intro d hl hu
  rcases le_or_gt d i with h|h
  · exact h₀ _ hl h
  exact h₁ _ h hu

theorem step_sound {b e z : ℕ} (h : checkStep b e z=true) : Covers b e := by
  simp only [checkStep,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨hb,hbe⟩,he⟩,hy⟩,hx⟩,h⟩ := h
  rw [readTerm_eq hb (by omega) hy,readTerm_eq (by omega) he hx] at h
  intro d hl hu hg
  have h₀ := increasing.monotone (show b≤d-1 by omega)
  have h₁ := increasing.monotone hu
  obtain ⟨⟨⟨heq,h₆⟩,h₇⟩,hh⟩ := h.resolve_left (by omega)
  rw [show d=e by omega,show e-1=b by omega]
  refine ⟨Nat.dvd_of_mod_eq_zero h₆,fun ht => Nat.dvd_of_mod_eq_zero (h₇.resolve_left
    (not_le.mpr ht)),?_⟩
  intro w hw
  have h₃ : (a b).gcd (a e)=1 := by
    have h₄ := hw.gcd_eq
    rw [Nat.gcd_one_left,Nat.gcd_comm] at h₄
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_gcd (Nat.gcd_dvd_left (a b) (a e))
      ((Nat.gcd_dvd_right ..).trans (dvd_mul_right (a e) w))).trans
      (dvd_of_eq h₄))
  obtain ⟨⟨⟨hz,hz'⟩,hz''⟩,hmod⟩ := hh.resolve_left (not_not.mpr h₃)
  have h₄ := Nat.ModEq.cancel_left_of_coprime h₃
    (hw.trans (show a e*z ≡ 1 [MOD a b] from hmod).symm)
  have h₅ : z≤w := by
    rcases lt_or_ge w (a b) with h|h
    · exact (h₄.eq_of_lt_of_lt h hz).ge
    omega
  exact ⟨by omega,hz''.trans (Nat.pow_le_pow_left h₅ _)⟩

theorem passes_sound {b e : ℕ} {xs : List (ℕ × ℕ)} (h : passes b e xs=true) :
    Covers b e := by
  induction xs generalizing b with
  | nil =>
    simp only [passes,beq_iff_eq] at h
    intro d hl hu
    omega
  | cons x xs ih =>
    obtain ⟨i,z⟩ := x
    rw [passes,Bool.and_eq_true] at h
    exact join (step_sound h.1) (ih h.2)

end A211384Edge
#print axioms A211384Edge.step_sound
#print axioms A211384Edge.passes_sound
