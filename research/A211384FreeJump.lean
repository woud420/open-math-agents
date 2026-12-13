import A211384Progression

/-!
# Compression at a large intervening modulus for a prime square

If j follows the prefix through b, the term at j is a multiple of M(j)
with a multiplier in an explicit short interval. If M(j) exceeds the
prefix envelope at j−1, the multiplier is exactly one. Subsequent steps
can be tested starting at that multiple. All moduli through p²−1 are
determined by the prefix if p²−1 ≤ 2b.

The reverse recurrence transports strict upper bounds exactly, so it
also tests whether an interval at j can reach a proposed predecessor.
There are no prime-power assumptions on any term.
-/

namespace A211384FreeJump
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 900000

def replay (m : ℕ → ℕ) (j v : ℕ) : ℕ → ℕ
  | 0 => v
  | i+1 =>
    let M := m (j+i+1)
    (replay m j v i / M + 1) * M

def rewind (m : ℕ → ℕ) (j : ℕ) : ℕ → ℕ → ℕ
  | 0, w => w
  | i+1, w =>
    let M := m (j+i+1)
    rewind m j i ((w-1) / M * M)

theorem prefix_modulus {b k : ℕ} {f : ℕ → ℕ} (hf : ∀ i ≤ b, f i = a i)
    (hk : k ≤ 2*b) : k.properDivisors.lcm f = modulus k := by
  unfold modulus
  apply Finset.lcm_congr rfl
  intro i hi
  apply hf
  obtain ⟨⟨u,hu⟩,hlt⟩ := Nat.mem_properDivisors.mp hi
  have hu2 : 2 ≤ u := by
    by_contra! h
    interval_cases u <;> simp_all
  have := Nat.mul_le_mul_left i hu2
  omega

theorem replay_eq {j : ℕ} (hj : 2 ≤ j) (t : ℕ) :
    replay modulus j (a j) t = a (j+t) := by
  induction t with
  | zero => rfl
  | succ i ih =>
    rw [show j+(i+1) = j+i+1 by omega, replay, ih, recurrence (j+i+1) (by omega),
      Nat.add_sub_cancel]
    rfl

theorem multiplier {b j : ℕ} (hb : 2 ≤ b) (hl : b < j) :
    ∃ z : ℕ, (a b + (j-1-b)) / modulus j < z ∧
      z ≤ envelope b (j-1-b) / modulus j + 1 ∧ a j = z * modulus j := by
  have hlo : a b + (j-1-b) ≤ a (j-1) := by
    have h := increasing.add_le_nat (j-1-b) b
    rwa [show (j-1-b)+b=j-1 by omega, add_comm _ (a b)] at h
  have hhi := envelope_bound b (j-1-b) hb
  rw [show b+(j-1-b)=j-1 by omega] at hhi
  exact ⟨a (j-1) / modulus j + 1,
    Nat.lt_succ_of_le (Nat.div_le_div_right hlo),
    Nat.succ_le_succ (Nat.div_le_div_right hhi),recurrence j (by omega)⟩

theorem candidates {p b j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hb : 2 ≤ b) (hl : b < j) (hj : j ≤ p^2-1)
    (hu : a (p^2) = a (p^2-1)+1) :
    ∃ z : ℕ, (a b + (j-1-b)) / modulus j < z ∧
      z ≤ envelope b (j-1-b) / modulus j + 1 ∧
      a p ∣ replay modulus j (z * modulus j) (p^2-1-j)+1 := by
  obtain ⟨z,hlz,huz,hz⟩ := multiplier hb hl
  refine ⟨z,hlz,huz,?_⟩
  rw [← hz,replay_eq (by omega),Nat.add_sub_of_le hj]
  have h := unit_iff_prime_power (k:=1) hp (by nlinarith : 3 ≤ p^2)
  rw [pow_one] at h
  exact h.mp hu

theorem dominant {b j : ℕ} (hb : 2 ≤ b) (hl : b < j)
    (hm : envelope b (j-1-b) < modulus j) : a j = modulus j := by
  obtain ⟨z,hlz,huz,hz⟩ := multiplier hb hl
  rw [Nat.div_eq_of_lt hm] at huz
  have hz0 := Nat.zero_lt_of_lt hlz
  rw [hz,show z = 1 by omega,one_mul]

theorem dominant_iff {p b j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hb : 2 ≤ b) (hl : b < j) (hj : j ≤ p^2-1)
    (hm : envelope b (j-1-b) < modulus j) :
    a (p^2) = a (p^2-1)+1 ↔
      a p ∣ replay modulus j (modulus j) (p^2-1-j)+1 := by
  have h := unit_iff_prime_power (k:=1) hp (by nlinarith : 3 ≤ p^2)
  rw [pow_one] at h
  have he := replay_eq (by omega : 2 ≤ j) (p^2-1-j)
  rw [dominant hb hl hm,Nat.add_sub_of_le hj] at he
  rwa [he]

private theorem round_lt {m : ℕ} (hm : 0 < m) (v w : ℕ) :
    (v / m + 1) * m < w ↔ v < (w-1) / m * m := by
  rw [← Nat.div_lt_iff_lt_mul hm, show v / m < (w - 1) / m ↔ v / m + 1 ≤ (w - 1) / m by omega,
    Nat.le_div_iff_mul_le hm]
  have : 0 < (v / m + 1) * m := by positivity
  omega

theorem adjunction (m : ℕ → ℕ) (j v t w : ℕ)
    (hm : ∀ i < t, 0 < m (j+i+1)) :
    replay m j v t < w ↔ v < rewind m j t w := by
  induction t generalizing w with
  | zero => rfl
  | succ i ih =>
    simp only [replay, rewind, round_lt (hm i (by omega))]
    exact ih _ (fun i hi => hm i (by omega))


theorem replay_eq_iff (m : ℕ → ℕ) (j v t w : ℕ)
    (hm : ∀ i < t, 0 < m (j+i+1)) :
    replay m j v t = w ↔
      rewind m j t w ≤ v ∧ v < rewind m j t (w+1) := by
  rw [← not_lt,← adjunction m j v t w hm,← adjunction m j v t (w+1) hm]
  omega

private theorem mod_pos (n : ℕ) : 0 < modulus n := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  exact fun d hd => (positive _ (Nat.pos_of_mem_properDivisors hd)).ne'

theorem reverse_candidate {p b j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hb : 2 ≤ b) (hl : b < j) (hj : j ≤ p^2-1)
    (hu : a (p^2) = a (p^2-1)+1) :
    ∃ H z : ℕ, 0 < H ∧ (a b + (j-1-b)) / modulus j < z ∧
      z ≤ envelope b (j-1-b) / modulus j + 1 ∧
      let B := a (p-1) * (a p * H + 1)
      rewind modulus j (p^2-1-j) B ≤ z * modulus j ∧
      z * modulus j < rewind modulus j (p^2-1-j) (B+1) := by
  obtain ⟨L,r,hL,_,hB,_,_⟩ := A211384SquareInterval.decomposition hp hp3 hu
  obtain ⟨z,hlz,huz,hz⟩ := multiplier hb hl
  refine ⟨L+r, z, by omega, hlz, huz, ?_⟩
  refine (replay_eq_iff _ _ _ _ _ (fun _ _ => mod_pos _)).mp ?_
  rw [← hz, replay_eq (by omega), Nat.add_sub_of_le hj, hB]

end A211384FreeJump
