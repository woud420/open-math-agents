import A211384ShortAmplify

/-!
# No interior multiple when the inherited divisibility covers a row
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {t i j d b : ℕ}

def Blocked (i j d b : ℕ) : Prop :=
  1≤ i ∧ i≤9 ∧ 0<j ∧ j < i ∧ 0<d ∧ d≤2500000 ∧
  b∣655200 ∧ b∣table5 d

theorem block (g : Grid t 9) (ha : 655200∣a (t-1))
    (ht : Blocked i j d b) (hb : mult i t≤b) (hd : d∣i*t-j) : False := by
  obtain ⟨hi,hi',hj,hj',hd₀,hd',hb₀,hb'⟩ := ht
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := Nat.le_mul_of_pos_right i (show 0<t by omega)
  have h₂ := increasing (show i*(t-1) < i*t-j by rw [Nat.mul_sub,mul_one];omega)
  have h₃ := increasing (show i*t-j < i*t by omega)
  have h₄ := OMA.A211384.prime_increment t (by omega) g.2.1
  rw [table_eq _ hd₀ hd'] at hb'
  have h₅ := hb'.trans (term_dvd hd)
  have h₆ := dvd_mul_of_dvd_right (hb₀.trans ha) (mult i t)
  rw [mult_eq i (t-1),g.2.2 i hi hi'] at h₂
  rw [mult_eq i t,h₄,mul_add,mul_one] at h₃
  have h₇ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂) (Nat.dvd_sub h₅ h₆)
  omega

def ShortGrid (t : ℕ) : Prop := Grid t 9 ∧ t%36=1 ∧ 655200∣a (t-1) ∧
    mult 2 t≤6 ∧ mult 3 t≤24 ∧ mult 4 t<40 ∧ mult 9 t≤120

theorem ShortGrid.small (h : ShortGrid t) (hi : i≤9) :
    mult i t ≤ 120 := by
  have h₀ := h.2.2.2.2.2.2
  rcases hi.eq_or_lt with h'|h'
  · rwa [h']
  exact (h.1.lt h').le.trans h₀

end A211384Short
#print axioms A211384Short.block
#print axioms A211384Short.ShortGrid.small
