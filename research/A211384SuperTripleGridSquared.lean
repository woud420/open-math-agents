import A211384SuperTripleGridPartner

/-!
# It suffices to test the squared multipliers 3 and 5 against prime scales
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k D : ℕ}


variable {w X Y Z i j : ℕ}


variable {b c s : ℕ}


variable {a' : ℝ}

variable {α β X' Y' : ℝ}

theorem Tail.good (h : Tail b s) (g : Partner b c s)
    (hb : b.Prime) (hc : c.Prime) (hne : b≠c) (hs : 0<curve b s) : Good b s := by
  let α := curve b s/L b
  have hp : 0<α := div_pos hs (L_pos h.pos)
  have he : curve b s = L b*α := by
    unfold α
    rw [mul_div_cancel₀ _ (L_pos h.pos).ne']
  intro n x hn hx
  constructor
  · have h₁ := h.equal hn 0
    have h₂ := h.equal (Nat.mul_pos hn hx) 0
    rw [pow_zero,one_mul] at h₁ h₂
    rw [mul_assoc,h₁,h₂]
  have h₀ : 2 * row b (s*(n*x)) = row b (s*n) + row b (s*(n*x*x)) := by
    rw [h.exact g (Nat.mul_pos hn hx) hb hc hne he hp,h.exact g hn hb hc hne he hp,
      h.exact g (Nat.mul_pos (Nat.mul_pos hn hx) hx) hb hc hne he hp,
      L_mul (Nat.mul_pos hn hx) hx,L_mul hn hx]
    ring
  unfold curve row
  unfold row at h₀
  simp only [mul_comm,mul_left_comm] at h₀ ⊢
  exact le_of_eq (by linarith only [h₀])

structure Axis (b D : ℕ) : Prop where
  rise : ∀ d x, D≤d → 0<d → 0<x → curve b d ≤ curve b (d*x)

theorem Axis.of_primes (h : ∀ d x, D≤d → 0<d → x.Prime → Third b b x d 1)
    (hb : 0<b) : Axis b D := by
  constructor
  intro d x hd hd' hx
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h₀ : x=1
    · simp [h₀]
    obtain ⟨p,hp,y,rfl⟩ := Nat.exists_prime_and_dvd h₀
    have hy := Nat.pos_of_mul_pos_left hx
    have h₁ : y<p*y := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hy
    have h₂ := ih y h₁ hy
    have h₃ := h _ _ (hd.trans (Nat.le_mul_of_pos_right _ hy)) (Nat.mul_pos hd' hy) hp
    rw [mul_comm p,←mul_assoc]
    exact h₂.trans (curve_le h₃ hb hp.pos (Nat.mul_pos hd' hy))

theorem Axis.tail (g : Axis b D) (hb : 1<b) (hs : 0<s) (hd : D≤s)
    (hf : ∀ i, curve b (b^i*s) = curve b s) : Tail b s := by
  have hb' : 0<b := by omega
  refine ⟨hb,hs,hf,?_,?_⟩
  · intro x hx i
    exact g.rise _ _ (hd.trans (Nat.le_mul_of_pos_left _ (by positivity))) (by positivity) hx
  intro x hx i
  rw [show b^(i+1)*s*x=b^i*s*x*b by ring]
  exact g.rise _ _ (hd.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
    (Nat.le_mul_of_pos_right _ hx))) (by positivity) hb'

theorem Axis.partner (g : Axis c D) (hb : 0<b) (hs : 0<s) (hd : D≤s) : Partner b c s := by
  intro n hn
  rw [mul_comm b]
  exact g.rise _ _ (hd.trans (Nat.le_mul_of_pos_right _ hn)) (Nat.mul_pos hs hn) hb

theorem Axis.rigid (g : Axis 3 D) (h : Rigid) :
    ∃ s, D≤s ∧ 0<curve 3 s ∧ Tail 3 s := by
  obtain ⟨i,c,hc,he⟩ := h
  have h₀ (j : ℕ) (hj : i≤j) : curve 3 (3^j) = L c := by
    unfold curve
    rw [←pow_succ',row_log (by decide) (by positivity),row_log (by decide) (by positivity),
      he j hj,L_mul (by omega) (Grid_Q_pos _),add_sub_cancel_right]
  have hd : D≤3^(i+D) :=
    (show D≤ i+D by omega).trans (Nat.lt_pow_self (by decide : 1<3)).le
  refine ⟨3^(i+D),hd,?_,g.tail (by decide) (by positivity) hd ?_⟩
  · rw [h₀ _ (by omega)]
    exact L_pos hc
  intro j
  rw [←pow_add,h₀ _ (by omega),h₀ _ (by omega)]

theorem cannot_be_rigid (g : Axis 3 D) (h : Axis 5 D)
    (hv : ∀ j, D≤5^j → V j ≤ V (j+1)) : ¬Rigid := by
  intro hr
  obtain ⟨s,hs,hs',h₃⟩ := g.rigid hr
  have h₄ : ∀ j, D≤j → V j ≤ V (j+1) :=
    fun j hj => hv j (hj.trans (Nat.lt_pow_self (by decide : 1<5)).le)
  have h₅ : ∀ j, D≤j → H j ≤ H (j+1) := by
    intro j hj
    unfold H
    rw [pow_succ]
    exact h.rise _ _ (hj.trans (Nat.lt_pow_self (by decide : 1<5)).le) (by positivity) (by decide)
  obtain ⟨j,hj,hp,he⟩ := Fifth_tail h₃ D h₄ h₅
  have hd := hj.trans (Nat.lt_pow_self (by decide : 1<5)).le
  have h₆ : Tail 5 (5^j) := h.tail (by decide) (by positivity) hd
    (fun i => by rw [←pow_add];exact he i)
  have g₃ := h₃.good (h.partner (by decide) h₃.start hs) (by decide) (by decide) (by decide) hs'
  have g₅ := h₆.good (g.partner (by decide) h₆.start hd) (by decide) (by decide) (by decide) hp
  exact incompatible h₃ h₆ g₃ g₅ hs' hp

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.cannot_be_rigid
