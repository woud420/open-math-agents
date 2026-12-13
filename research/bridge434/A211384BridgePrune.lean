import A211384Bridge
import A211384ABCTwo

/-!
# Pruning small primes and prescribed exceptions from the abc estimate

Write A = a(p²). A low-multiplicity prime product larger than A^(1/100)
still exceeds A^(1/200) after deleting primes ≤ (log₄ A)/400 and all
prime divisors of any Z ≤ A^(1/400). In particular, Z may include p(p²−1)
and any additional factor of polynomial size.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 A211384LowMass A211384Research Filter Finset

set_option maxHeartbeats 1400000
set_option exponentiation.threshold 500

def cutoff (A : ℕ) := Nat.log (4^400) A

def remaining (A B S k Z : ℕ) := survivors (A*B) S k (cutoff A) Z

theorem cutoff_le {A : ℕ} (ha : 0 < A) : (4^cutoff A)^400 ≤ A := by
  rw [← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_log_le_self _ ha.ne'

theorem below {A r : ℕ} (hr : cutoff A < r) : A < 4^(400*r) := by
  have hb : 1 < (4:ℕ)^400 := Nat.one_lt_pow (by decide) (by decide)
  rw [pow_mul]
  exact (Nat.lt_pow_succ_log_self hb A).trans_le (Nat.pow_le_pow_right (by omega) hr)

theorem prune {A B S k Z : ℕ} (ha : 0 < A) (hs : 0 < S) (hz : 0 < Z)
    (hz' : Z^400 ≤ A) (h : A < mass (A*B) S k ^ 100) :
    A < (∏ r ∈ remaining A B S k Z, r)^200 := by
  by_contra! hh
  let R := ∏ r ∈ remaining A B S k Z, r
  have ht : (4 ^ cutoff A * Z) ^ 200 ≤ A := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,mul_pow,sq A]
    exact Nat.mul_le_mul (cutoff_le ha) hz'
  have hi : (4 ^ cutoff A * Z * R) ^ 100 ≤ A := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,mul_pow,sq A]
    exact Nat.mul_le_mul ht hh
  exact (lt_irrefl R) (survivor_bound hs hz h hi)

theorem large_or_many {A B S k Z m : ℕ} (ha : 0 < A) (hs : 0 < S) (hz : 0 < Z)
    (hz' : Z^400 ≤ A) (h : A < mass (A*B) S k ^ 100) :
    m < (remaining A B S k Z).card ∨ ∃ r ∈ remaining A B S k Z, A < r^(200*m) := by
  by_contra! hh
  have ht := prune ha hs hz hz' h
  let I := remaining A B S k Z
  have hm : I.Nonempty := by
    by_contra he
    change A < (∏ r ∈ I, r)^200 at ht
    rw [not_nonempty_iff_eq_empty.mp he,prod_empty,one_pow] at ht
    omega
  obtain ⟨r,hr,hmax⟩ := exists_max_image I id hm
  have hp := (mem hs (mem_filter.mp hr).1).1.pos
  have hi := prod_le_pow_card I (fun i => i) r hmax
  have hj := Nat.pow_le_pow_left (hi.trans (Nat.pow_le_pow_right hp hh.1)) 200
  rw [← pow_mul,mul_comm m 200] at hj
  exact ht.not_ge (hj.trans (hh.2 r hr))

theorem threshold (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, (p^D)^400 ≤ a (p^2) := by
  filter_upwards [SuperGrowth.superpolynomial (D*400),eventually_ge_atTop 1] with p h hp
  rw [← pow_mul]
  exact h.le.trans (A211384ABC.increasing.monotone (by nlinarith))

def indices (p : ℕ) := p*(p^2-1)

theorem indices_pos {p : ℕ} (h : 3 ≤ p) : 0 < indices p := by
  exact Nat.mul_pos (by omega) (Nat.sub_pos_of_lt (by nlinarith))

theorem indices_le (p : ℕ) : indices p ≤ p^3 := by
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem both (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let A := a (p^2)
      let B := a (p^2-1)
      ∀ Z : ℕ, 0 < Z → Z ≤ p^D →
        (A < (∏ r ∈ remaining A B (a p*a (p-1)) 6 (indices p * Z), r)^200) ∧
        (A < (∏ r ∈ remaining A B (a p) 2 (indices p * Z), r)^200) := by
  filter_upwards [eventual_mass,A211384ABC.eventually_two,threshold (3+D),
    eventually_ge_atTop 3] with p h₁ h₂ h₃ hp3 hp hu A B Z hz hz'
  have ha : 0 < A := positive _ (pow_pos hp.pos 2)
  have hs := positive _ hp.pos
  have ht := positive (p-1) (by omega)
  have h₄ := Nat.mul_pos (indices_pos hp3) hz
  have h₅ : (indices p * Z)^400 ≤ A := by
    rw [pow_add] at h₃
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul (indices_le p) hz') _).trans h₃
  exact ⟨prune ha (Nat.mul_pos hs ht) h₄ h₅ (h₁ hp hu).2,prune ha hs h₄ h₅ (h₂ hp hu)⟩

theorem square_alternatives (m : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let A := a (p^2)
      let B := a (p^2-1)
      let s := remaining A B (a p*a (p-1)) 6 (indices p)
      m < s.card ∨ ∃ r ∈ s, A < r^(200*m) := by
  filter_upwards [eventual_mass,threshold 3,eventually_ge_atTop 3] with p hm ht hp3 hp hu
  have hs := Nat.mul_pos (positive p hp.pos) (positive (p-1) (by omega))
  exact large_or_many (positive _ (pow_pos hp.pos 2)) hs (indices_pos hp3)
    ((Nat.pow_le_pow_left (indices_le p) _).trans ht) (hm hp hu).2

end A211384Bridge
