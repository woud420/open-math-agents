import A211384LowPrime

/-!
# Large low-multiplicity primes, individually or collectively

After deleting every prime through n and every prime dividing a chosen Z,
the surviving product exceeds B^m provided (4^n Z B^m)^100 ≤ A.
Hence there is a prime above B or more than m distinct surviving primes.
-/

namespace A211384LowMass
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research Finset

set_option maxHeartbeats 1200000

def survivors (T S k n Z : ℕ) :=
  (light T S k).filter (fun r => n < r ∧ ¬r ∣ Z)

theorem survivor_bound {A T S k n Z V : ℕ} (hs : 0 < S) (hz : 0 < Z)
    (h : A < mass T S k ^ 100) (hn : (4^n*Z*V)^100 ≤ A) :
    V < ∏ r ∈ survivors T S k n Z, r := by
  let s := survivors T S k n Z
  have hpos : 0 < ∏ r ∈ s, r :=
    prod_pos (fun _ hr => (mem hs (mem_filter.mp hr).1).1.pos)
  have hd : mass T S k ∣ primorial n*Z*(∏ r ∈ s, r) := by
    apply mass_dvd
    intro r hr
    have hp := (mem hs hr).1
    by_cases h₀ : r ≤ n
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr h₀) _) _
    by_cases h₁ : r ∣ Z
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₁ _) _
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => i)
      (show r ∈ s from mem_filter.mpr ⟨hr,by omega,h₁⟩)) _
  by_contra! hlo
  have hm := (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (primorial_pos n) hz) hpos) hd).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (primorial_le_four_pow n)) hlo)
  exact h.not_ge ((Nat.pow_le_pow_left hm _).trans hn)

theorem alternatives {A T S k n Z B m : ℕ} (hs : 0 < S) (hz : 0 < Z) (hb : 0 < B)
    (h : A < mass T S k ^ 100) (hn : (4^n*Z*B^m)^100 ≤ A) :
    m < (survivors T S k n Z).card ∨ ∃ r ∈ survivors T S k n Z, B < r := by
  by_contra! hno
  have hi := survivor_bound hs hz h hn
  have hlo := Finset.prod_le_pow_card (survivors T S k n Z) (fun i => i) B hno.2
  exact hi.not_ge (hlo.trans (Nat.pow_le_pow_right hb hno.1))

theorem concentration_one {A T S k n Z m : ℕ} (hs : 0 < S) (hz : 0 < Z)
    (h : A < mass T S k ^ 100)
    (hn : (4^n*Z)^100 ≤ A) (hm : (survivors T S k n Z).card ≤ m) :
    ∃ r ∈ survivors T S k n Z, A < (4^n*Z*r^m)^100 := by
  let s := survivors T S k n Z
  have h₀ := survivor_bound hs hz h (n:=n) (V:=1) (by rwa [mul_one])
  have hne : s.Nonempty := by
    by_contra h'
    have he := Finset.not_nonempty_iff_eq_empty.mp h'
    change 1 < ∏ r ∈ s, r at h₀
    rw [he,Finset.prod_empty] at h₀
    exact h₀.false
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image s id hne
  refine ⟨r,hr,?_⟩
  by_contra! h'
  have hp := (mem hs (mem_filter.mp hr).1).1.pos
  have hi := survivor_bound hs hz h h'
  have hlo := Finset.prod_le_pow_card s (fun i => i) r hmax
  exact hi.not_ge (hlo.trans (Nat.pow_le_pow_right hp hm))

theorem all_small {p U k n Z B m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a (p^2) = a p*U)
    (h : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) k ^ 100)
    (hz : 0 < Z) (hb : 0 < B)
    (hn : (4^n*Z*B^m)^100 ≤ a (p^2))
    (hu : ∀ r : ℕ, r.Prime → r ∣ U → ¬r ∣ Z → r ≤ B)
    (hd : ∀ d ∈ eligible p, round d ≤ B) :
    m < (survivors (a (p^2)*a (p^2-1)) (a p*a (p-1)) k n Z).card := by
  have hs := Nat.mul_pos (positive p hp.pos) (positive (p-1) (by omega))
  rcases alternatives hs hz hb h hn with h'|⟨r,hr,hlt⟩
  · exact h'
  obtain ⟨hr',_,hrz⟩ := mem_filter.mp hr
  obtain ⟨hpr,hrv,hro,_⟩ := mem hs hr'
  rcases hpr.dvd_mul.mp hrv with h₀|h₀
  · rw [ha] at h₀
    exact (hlt.not_ge (hu r hpr ((hpr.dvd_mul.mp h₀).resolve_left
      (fun h => hro (dvd_mul_of_dvd_left h _))) hrz)).elim
  obtain ⟨d,hd₀,hdiv,_⟩ := first hp hp3 hpr h₀ (fun h => hro (dvd_mul_of_dvd_right h _))
  exact (hlt.not_ge ((Nat.le_of_dvd (show 0 < round d from Nat.succ_pos _) hdiv).trans
    (hd d hd₀))).elim

end A211384LowMass
