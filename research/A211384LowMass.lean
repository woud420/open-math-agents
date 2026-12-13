import A211384LowHalf

/-!
# Locating the low-multiplicity primes of a square step

A prime of AB outside XY belongs either to the quotient A/X or to B.
The latter primes enter at a first index d dividing N=p²−1. They already
divide the rounding multiplier at d, and miss every earlier term at a
divisor of N. These first occurrences give disjoint prime sets.
-/

namespace A211384LowMass
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research Finset

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

def light (T S k : ℕ) : Finset ℕ :=
  (T.primeFactors \ S.primeFactors).filter fun r => T.factorization r ≤ k

def mass (T S k : ℕ) : ℕ := ∏ r ∈ light T S k, r

def round (d : ℕ) := a (d-1) / modulus d + 1

def before (N d : ℕ) := (N.divisors.filter (· < d)).lcm a

def eligible (p : ℕ) :=
  (p^2-1).divisors.filter (fun d => 3 ≤ d ∧ ¬ d ∣ p-1)

theorem mass_pos (T S k : ℕ) : 0 < mass T S k :=
  prod_pos fun _ hr => (Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp hr).1).1).pos

theorem mass_dvd {T S k Z : ℕ} (h : ∀ r ∈ light T S k, r ∣ Z) : mass T S k ∣ Z := by
  by_cases hz : Z=0
  · rw [hz]; exact dvd_zero _
  apply dvd_trans _ (Nat.prod_primeFactors_dvd Z)
  apply Finset.prod_dvd_prod_of_subset
  intro r hr
  exact Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp hr).1).1,h r hr,hz⟩

theorem mass_self (T S k : ℕ) : mass T S k ∣ T := by
  apply mass_dvd
  exact fun _ hr => Nat.dvd_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp hr).1).1

theorem mem {r T S k : ℕ} (hs : 0 < S) (hr : r ∈ light T S k) :
    r.Prime ∧ r ∣ T ∧ ¬ r ∣ S ∧ T.factorization r ≤ k := by
  obtain ⟨hr,hk⟩ := mem_filter.mp hr
  obtain ⟨hr,hout⟩ := mem_sdiff.mp hr
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  exact ⟨hp,hd,fun h => hout (Nat.mem_primeFactors.mpr ⟨hp,h,hs.ne'⟩),hk⟩

theorem inherit {r T U S k : ℕ} (ht : 0 < T) (hu : U ∣ T) (hr : r.Prime)
    (hd : r ∣ U) (ho : ¬r ∣ S) (hk : T.factorization r ≤ k) :
    r ∣ mass U S k := by
  have hu' := Nat.pos_of_dvd_of_pos hu ht
  have hm : U.factorization ≤ T.factorization :=
    (Nat.factorization_le_iff_dvd hu'.ne' ht.ne').mpr hu
  have h : r ∈ light U S k := by
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,hu'.ne'⟩,?_⟩,
      (hm r).trans hk⟩
    exact fun h => ho (Nat.dvd_of_mem_primeFactors h)
  exact dvd_prod_of_mem (fun i => i) h

theorem of_lcm {r : ℕ} (hr : r.Prime) {s : Finset ℕ} (h : r ∣ s.lcm a) :
    ∃ i ∈ s, r ∣ a i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty] at h
    exact (hr.not_dvd_one h).elim
  | @insert i s hi ih =>
    rw [Finset.lcm_insert] at h
    change r ∣ Nat.lcm (a i) (s.lcm a) at h
    rcases hr.dvd_lcm.mp h with h|h
    · exact ⟨i,mem_insert_self ..,h⟩
    obtain ⟨j,hj,hd⟩ := ih h
    exact ⟨j,mem_insert_of_mem hj,hd⟩

theorem earlier {N d : ℕ} (hd : d ∈ N.divisors) : modulus d ∣ before N d := by
  unfold modulus before
  apply Finset.lcm_dvd
  intro j hj
  obtain ⟨h₀,h₁⟩ := Nat.mem_properDivisors.mp hj
  obtain ⟨hd₀,hn⟩ := Nat.mem_divisors.mp hd
  exact Finset.dvd_lcm (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h₀.trans hd₀,hn⟩,h₁⟩)

theorem first {r p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hr : r.Prime) (hd : r ∣ a (p^2-1)) (ho : ¬r ∣ a (p-1)) :
    ∃ d ∈ eligible p, r ∣ round d ∧ ¬ r ∣ before (p^2-1) d := by
  let N := p^2-1
  have hn : 0 < N := by
    unfold N
    have : 9 ≤ p^2 := by nlinarith
    omega
  let s := N.divisors.filter (fun i => r ∣ a i)
  have hs : s.Nonempty := ⟨N,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩,hd⟩⟩
  obtain ⟨d,hmem,hmin⟩ := Finset.exists_min_image s id hs
  obtain ⟨hd',hdv⟩ := mem_filter.mp hmem
  have hpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd').1 hn
  have hnd : ¬d ∣ p-1 := fun h => ho (hdv.trans (term_dvd h))
  have h₃ : 3 ≤ d := by
    obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
    by_contra! hl
    obtain rfl|rfl : d=1 ∨ d=2 := by omega
    · exact hnd (one_dvd _)
    exact hnd ⟨u,by omega⟩
  have hne : ¬r ∣ before N d := by
    intro h
    obtain ⟨j,hj,hdiv⟩ := of_lcm hr h
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hj
    exact h₁.not_ge (hmin j (mem_filter.mpr ⟨h₀,hdiv⟩))
  refine ⟨d,mem_filter.mpr ⟨hd',h₃,hnd⟩,?_,hne⟩
  rw [recurrence d h₃] at hdv
  exact (hr.dvd_mul.mp hdv).resolve_right (fun h => hne (h.trans (earlier hd')))


def contribution (p d k : ℕ) :=
  mass (round d) (a p*a (p-1)*before (p^2-1) d) k

theorem round_dvd {d : ℕ} (hd : 3 ≤ d) : round d ∣ a d := by
  rw [recurrence d hd]
  exact dvd_mul_right ..

theorem before_pos (N d : ℕ) : 0 < before N d := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro i hi
  have hh := Nat.mem_divisors.mp (mem_filter.mp hi).1
  exact (positive i (Nat.pos_of_dvd_of_pos hh.1 (Nat.pos_of_ne_zero hh.2))).ne'

theorem disjoint {p d e k : ℕ} (hp : 3 ≤ p)
    (hd : d ∈ eligible p) (hlt : d < e) :
    (contribution p d k).Coprime (contribution p e k) := by
  apply Nat.coprime_of_dvd
  intro r hr hr₁ hr₂
  have hk : r ∈ light (round e) (a p*a (p-1)*before (p^2-1) e) k := by
    have hr₃ := Nat.mem_primeFactors.mpr ⟨hr,hr₂,(mass_pos _ _ _).ne'⟩
    unfold contribution mass at hr₃
    rw [Nat.primeFactors_prod (s:=light (round e) (a p*a (p-1)*before (p^2-1) e) k) (fun _ h =>
      Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp h).1).1)] at hr₃
    exact hr₃
  have hx := positive p (by omega)
  have hy := positive (p-1) (by omega)
  have hne := (mem (Nat.mul_pos (Nat.mul_pos hx hy) (before_pos _ _)) hk).2.2.1
  obtain ⟨hd',hd₃,_⟩ := mem_filter.mp hd
  apply hne
  apply dvd_mul_of_dvd_right
  exact ((hr₁.trans (mass_self _ _ _)).trans (round_dvd hd₃)).trans
    (Finset.dvd_lcm (mem_filter.mpr ⟨hd',hlt⟩))

theorem from_predecessor {p T r k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ht : 0 < T) (hb : a (p^2-1) ∣ T)
    (hr : r.Prime) (hd : r ∣ a (p^2-1)) (ho : ¬r ∣ a p*a (p-1))
    (hk : T.factorization r ≤ k) :
    r ∣ ∏ d ∈ eligible p, contribution p d k := by
  obtain ⟨d,h₁,h₂,h₃⟩ := first hp hp3 hr hd (fun h => ho (dvd_mul_of_dvd_right h _))
  obtain ⟨hd₀,hd₃,_⟩ := mem_filter.mp h₁
  have hd' := ((round_dvd hd₃).trans (term_dvd (Nat.mem_divisors.mp hd₀).1)).trans hb
  have hm : r ∣ contribution p d k :=
    inherit ht hd' hr h₂ (fun h => h₃ ((hr.dvd_mul.mp h).resolve_left ho)) hk
  exact hm.trans (dvd_prod_of_mem (fun i => contribution p i k) h₁)

theorem partition {p U k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a (p^2) = a p*U) :
    mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) k ∣
      mass U (a p*a (p-1)) k * ∏ d ∈ eligible p, contribution p d k := by
  have hx := positive p hp.pos
  have hy := positive (p-1) (by omega)
  have hp₂ : 9 ≤ p^2 := by nlinarith
  have hpos := Nat.mul_pos (positive (p^2) (by omega)) (positive (p^2-1) (by omega))
  apply mass_dvd
  intro r hr
  obtain ⟨hr',hd,ho,hk⟩ := mem (Nat.mul_pos hx hy) hr
  rcases hr'.dvd_mul.mp hd with h|h
  · have hu : r ∣ U := by
      rw [ha] at h
      exact (hr'.dvd_mul.mp h).resolve_left (fun h' => ho (dvd_mul_of_dvd_left h' _))
    have hd' : U ∣ a (p^2)*a (p^2-1) := by rw [ha]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
    exact dvd_mul_of_dvd_left (inherit hpos hd' hr' hu ho hk) _
  exact dvd_mul_of_dvd_right (from_predecessor hp hp3 hpos (dvd_mul_left ..) hr' h ho hk) _

theorem mass_bound {p U k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : a (p^2) = a p*U)
    (h : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) k ^ 100) :
    a (p^2) < (mass U (a p*a (p-1)) k * ∏ d ∈ eligible p, contribution p d k)^100 := by
  have h₁ : 0 < ∏ d ∈ eligible p, contribution p d k := prod_pos (fun _ _ => mass_pos _ _ _)
  exact h.trans_le (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos (mass_pos _ _ _) h₁)
    (partition hp hp3 ha)) _)

end A211384LowMass
