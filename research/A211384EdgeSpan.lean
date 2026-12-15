import A211384EdgeAP

/-!
# Counting forced jumps at primes in a fixed progression
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

open A211384Global.Lucas
variable {m t i j : ℕ}

theorem forced_increase (ht : 3 ≤ t) (hp : t.Prime)
    (hr : t%432=257) (hu : mult 2 t ≤ 120) :
    a (2*(t-1)) + a t < a (2*t) := by
  have h₀ := OMA.A211384.prime_increment t ht hp
  have h₁ := (show 120∣a 32 by decide +kernel).trans
    (term_dvd (show 32∣2*(t-1) by omega))
  have h₂ := (show 120∣a 27 by decide +kernel).trans
    (term_dvd (show 27∣2*t-1 by omega))
  have h₃ := increasing (show 2*(t-1)<2*t-1 by omega)
  have h₄ := increasing (show 2*t-1<2*t by omega)
  have h₅ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₃) (Nat.dvd_sub h₂ h₁)
  have h₆ : mult 2 (t-1) < mult 2 t := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (a (t-1)) h
    rw [←mult_eq 2 (t-1)] at h'
    rw [mult_eq 2 t,h₀,mul_add,mul_one] at h₄
    omega
  have h₇ := Nat.mul_le_mul_right (a (t-1)) (show mult 2 (t-1)+1 ≤ mult 2 t by omega)
  have h₈ := mult_lower hp.pos 2
  rw [add_mul,one_mul,←mult_eq 2 (t-1)] at h₇
  rw [mult_eq 2 t,h₀,mul_add,mul_one]
  omega

def sample (j b q : ℕ) : Witness := (2^j*q+1,b,j+23,[(2,j),(q,1)])

def span (i j : ℕ) : List Witness → Bool
  | [] => decide (i ≤ j)
  | w::ws => valid w && decide (i < w.1 ∧ w.1%432=257) && span w.1 j ws

theorem span_bound {ws : List Witness} (_hm : 13 ≤ m) (hi : m ≤ i)
    (hv : a (2*j) ≤ 120*a m) (hc : span i j ws=true) :
    a (2*i) + ws.length*a m ≤ a (2*j) := by
  induction ws generalizing i with
  | nil =>
    have := of_decide_eq_true (show decide (i ≤ j)=true from hc)
    simpa using increasing.monotone (show 2*i ≤ 2*j by omega)
  | cons w ws ih =>
    rw [span,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hp,hl,hr⟩,hh⟩ := hc
    have h₀ := ih (by omega : m ≤ w.1) hh
    have h₁ := increasing (show m < w.1 by omega)
    have h₂ := increasing.monotone (show 2*i ≤ 2*(w.1-1) by omega)
    have h₃ := Nat.le_of_mul_le_mul_right (show mult 2 w.1*a w.1 ≤ 120*a w.1 from by
      rw [←mult_eq]
      omega) (pos _ (by omega))
    have := forced_increase (by omega) (valid_prime hp) hr h₃
    rw [List.length_cons,add_mul,one_mul]
    omega

def Rows (lo hi : ℕ) : List (ℕ × List Witness) → Bool
  | [] => decide (hi ≤ lo)
  | (k,ws)::rs => decide (40 ≤ ws.length) && span (k-1) (2*lo-1) ws && Rows k hi rs

def Wide (m : ℕ) := 120*a m < a (2*(2*m-1)) ∨ a (2*m) + 40*a m ≤ a (2*(2*m-1))

theorem rows_sound {lo hi : ℕ} {L : List (ℕ × List Witness)}
    (hc : Rows lo hi L=true) (hl : lo ≤ m) (hu : m < hi) (hm : 13 ≤ m) : Wide m := by
  induction L generalizing lo with
  | nil => have := of_decide_eq_true (show decide (hi ≤ lo)=true from hc); omega
  | cons v L ih =>
    obtain ⟨k,ws⟩ := v
    rw [Rows,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hlen,hc⟩,htail⟩ := hc
    by_cases hk : k ≤ m
    · exact ih htail hk
    rcases lt_or_ge (120*a m) (a (2*(2*m-1))) with h|h
    · exact .inl h
    right
    have h₀ := increasing.monotone (show 2*(2*lo-1) ≤ 2*(2*m-1) by omega)
    have h₁ := increasing.monotone (show 2*m ≤ 2*(k-1) by omega)
    exact (add_le_add h₁ (Nat.mul_le_mul_right (a m) hlen)).trans
      ((span_bound hm (by omega) (h₀.trans h) hc).trans h₀)

theorem wide_bound (hm : 13 ≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (h : Wide m) :
    81 ≤ mult 2 m ∧ 84 ≤ mult 3 m := by
  have h₁ : 80 < mult 2 m := by
    by_contra! h'
    have h₂ := Nat.mul_le_mul_right (a m) h'
    rw [←mult_eq] at h₂
    unfold Wide at h
    rw [mult_eq 2 (2*m-1),hw] at h
    omega
  obtain ⟨_,_,_⟩ := triple_between hm ha hw
  omega

end A211384Edge
#print axioms A211384Edge.forced_increase
#print axioms A211384Edge.rows_sound
#print axioms A211384Edge.wide_bound
