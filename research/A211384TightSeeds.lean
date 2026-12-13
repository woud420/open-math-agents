import A211384Super

/-!
# Effective starting values for an elementary power bound

For each starting index we only need an lcm of terms at small
divisors. The kernel evaluates the greedy recurrence through 361.
-/

namespace A211384Product
open SuperGrowth OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private def seed (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => if d%(i+1)=0 then Nat.lcm (a (i+1)) (seed d i) else seed d i

private theorem seed_dvd (d i : ℕ) : seed d i ∣ a d := by
  induction i with
  | zero => exact one_dvd _
  | succ i ih =>
    rw [seed]
    split
    · exact Nat.lcm_dvd (term_dvd (Nat.dvd_of_mod_eq_zero (by assumption))) ih
    exact ih

private def certificate : ℕ → List ℕ → Bool
  | _,[] => true
  | d,e::ds => decide (0<e ∧ e^17 < seed d 361 ^ 5) && certificate e ds

private theorem sound {d n : ℕ} {ds : List ℕ} (hc : certificate d ds=true)
    (hd : 0<d) (hn : d ≤ n) (hu : ∃ x∈ds, n≤x) : n^17 < (a n)^5 := by
  induction ds generalizing d with
  | nil => simp at hu
  | cons e es ih =>
    rw [certificate,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases le_or_gt n e with h|h
    · have h₀ := Nat.le_of_dvd (hd.trans_le (increasing.id_le d)) (seed_dvd d 361)
      exact ((Nat.pow_le_pow_left h _).trans_lt hc.1.2).trans_le (Nat.pow_le_pow_left
        (h₀.trans (increasing.monotone hn)) _)
    apply ih hc.2 hc.1.1 h.le
    obtain ⟨x,hx,hx'⟩ := hu
    exact ⟨x,(List.mem_cons.mp hx).resolve_left (by omega),hx'⟩

private theorem checked : certificate 945
    [1260,1890,6380,46189,6235515,79324064820,9908757118260,10^18] = true :=
  by decide +kernel

theorem initial {n : ℕ} (hn : 945≤n) (hu : n≤10^18) : n^17 < (a n)^5 := by
  apply sound checked (by norm_num) hn
  exact ⟨10^18,by simp,hu⟩

end A211384Product
#print axioms A211384Product.initial
