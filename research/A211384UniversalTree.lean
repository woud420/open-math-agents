import A211384EdgeUnaligned

/-!
# Checking all admissible factorizations of a half index

If Q₂(2m) = 2 and a(2m) is odd, every divisor s of m has a(2s)
odd and 4 ∤ a(4s). We check these tests at single primes and all
products of two primes, with repeats included. The recursive check
follows a nondecreasing prime factorization. It may stop on a divisor
only when the chosen stopping condition is hereditary under multiples.
-/

namespace A211384Universal
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384GreedyTable.Fifth A211384Edge
set_option maxRecDepth 48000
set_option maxHeartbeats 8000000

def viable (s : ℕ) : Bool :=
  if 0 < s ∧ s ≤ 625000 then table5 (2*s)%2 != 0 && table5 (4*s)%4 != 0
  else true

def support : List ℕ :=
  [5,53,61,103,167,173,181,191,241,251,271,317,359,373,401,431,433,439,449,
    457,467,491,523,557,563,569,577,601,619,631,641,643,647,673,677,709,727,
    733,761,773]

theorem support_ok : ((List.range 827).all fun p =>
    !A211384GreedyTable.prime p || !viable p || support.contains p)=true := by
  decide +kernel

variable {m s i j t : ℕ}

theorem viable_of_dvd (ha : ¬2∣a (2*m)) (hv : mult 2 (2*m)=2)
    (hd : s∣m) : viable s=true := by
  unfold viable
  split
  next h =>
    have h₁ := term_dvd (Nat.mul_dvd_mul_left 2 hd)
    have h₂ := term_dvd (Nat.mul_dvd_mul_left 4 hd)
    rw [show 4*m=2*(2*m) by omega, mult_eq 2 (2*m), hv] at h₂
    have h₃ : ¬2∣a (2*s) := fun h => ha (h.trans h₁)
    have h₄ : ¬4∣a (4*s) := fun h => (show ¬4∣2*a (2*m) by omega) (h.trans h₂)
    rw [table_eq _ (by omega) (by omega),table_eq _ (by omega) (by omega)]
    simp only [Bool.and_eq_true,bne_iff_ne]
    omega
  rfl

theorem mem_support (ha : ¬2∣a (2*m)) (hv : mult 2 (2*m)=2)
    (hs : Smooth 826 m) (hp : s.Prime) (hd : s∣m) : s∈support := by
  have h := hs s hp hd
  have h₁ := List.all_eq_true.mp support_ok s (List.mem_range.mpr (by omega))
  rw [(A211384GreedyTable.prime_iff (by omega)).mpr hp, viable_of_dvd ha hv hd] at h₁
  simpa using h₁

def tree (stop allowed : ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | t+1,x,ps => stop x ||
      (allowed x && ps.all fun p =>
        tree stop allowed t (x*p) (ps.filter fun q => decide (p≤q) && viable (p*q)))

theorem tree_sound {stop allowed : ℕ → Bool} {ps : List ℕ}
    (h : tree stop allowed t i ps=true) (hm : i*j=m) (hj : 0<j)
    (hs : ∀ d, d∣m → stop d=false)
    (hf : ∀ p : ℕ, p.Prime → p∣j → p∈ps)
    (hv : ∀ d, d∣m → viable d=true) : allowed m=true := by
  induction t generalizing ps i j with
  | zero => simp [tree] at h
  | succ t ih =>
    rw [tree, hs i ⟨j,hm.symm⟩,Bool.false_or,Bool.and_eq_true] at h
    by_cases he : j=1
    · rw [←hm,he,mul_one]; exact h.1
    let p := j.minFac
    have hp : p.Prime := Nat.minFac_prime he
    have hd : p∣j := Nat.minFac_dvd j
    obtain ⟨r,hr⟩ := hd
    have hr' : 0<r := Nat.pos_of_mul_pos_left (by omega : 0<p*r)
    have h₁ := List.all_eq_true.mp h.2 p (hf p hp ⟨r,hr⟩)
    refine ih h₁ (by rw [mul_assoc,←hr,hm]) hr' ?_
    intro q hq hq'
    have hd' : q∣j := hq'.trans (hr.symm ▸ dvd_mul_left r p)
    refine List.mem_filter.mpr ⟨hf q hq hd',(Bool.and_eq_true _ _).mpr
      ⟨decide_eq_true (Nat.minFac_le_of_dvd hq.two_le hd'),hv _ ?_⟩⟩
    rw [←hm,hr]
    exact (Nat.mul_dvd_mul_left _ hq').trans (dvd_mul_left ..)

end A211384Universal
#print axioms A211384Universal.tree_sound
#print axioms A211384Universal.mem_support
