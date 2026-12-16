import A211384SuperTripleSeven

/-!
# Uniform cost after cancellation of singleton factors
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Uniform

def singles (p q r : ℕ) := a p*a q*a r

def overlap (p q r : ℕ) := ((a p).gcd (a q)).gcd (a r)

def pairs (p q r : ℕ) := a (p*q)*a (p*r)*a (q*r)

theorem singles_pos (hp : 0<p) (hq : 0<q) (hr : 0<r) : 0<singles p q r :=
  Nat.mul_pos (Nat.mul_pos (apos hp) (apos hq)) (apos hr)

theorem overlap_pos (hp : 0<p) (q r : ℕ) : 0<overlap p q r :=
  Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (apos hp))

theorem pairs_pos (hp : 0<p) (hq : 0<q) (hr : 0<r) : 0<pairs p q r :=
  Nat.mul_pos (Nat.mul_pos (apos (Nat.mul_pos hp hq)) (apos (Nat.mul_pos hp hr)))
    (apos (Nat.mul_pos hq hr))

theorem reserve (p q r : ℕ) :
    ((a p).gcd (a q)).lcm (a r) ∣ (a (p*r)).gcd (a (q*r)) :=
  Nat.lcm_dvd (Nat.dvd_gcd
    ((Nat.gcd_dvd_left ..).trans (term_dvd (dvd_mul_right ..)))
    ((Nat.gcd_dvd_right ..).trans (term_dvd (dvd_mul_right ..))))
    (Nat.dvd_gcd (term_dvd (dvd_mul_left ..)) (term_dvd (dvd_mul_left ..)))

theorem maximal (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    M (p*q*r) ∣ (a (p*q)).lcm ((a (p*r)).lcm (a (q*r))) := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨⟨m,hm⟩,hl⟩ := Nat.mem_properDivisors.mp hd
  have hm₀ : m≠1 := by rintro rfl;omega
  obtain ⟨t,ht,u,hu⟩ := Nat.exists_prime_and_dvd hm₀
  have h : p*q*r=t*(d*u) := by rw [hm,hu];ring
  have ht' : t ∣ p*q*r := ⟨_,h⟩
  rcases ht.dvd_mul.mp ht' with h₀|h₀
  · rcases ht.dvd_mul.mp h₀ with h₀|h₀
    · have he := (Nat.prime_dvd_prime_iff_eq ht hp).mp h₀
      rw [he,mul_assoc p] at h
      have hd' : d ∣ q*r := ⟨u,Nat.eq_of_mul_eq_mul_left hp.pos h⟩
      exact ((term_dvd hd').trans (Nat.dvd_lcm_right ..)).trans (Nat.dvd_lcm_right ..)
    have he := (Nat.prime_dvd_prime_iff_eq ht hq).mp h₀
    rw [he,mul_comm p q,mul_assoc q] at h
    have hd' : d ∣ p*r := ⟨u,Nat.eq_of_mul_eq_mul_left hq.pos h⟩
    exact ((term_dvd hd').trans (Nat.dvd_lcm_left ..)).trans (Nat.dvd_lcm_right ..)
  have he := (Nat.prime_dvd_prime_iff_eq ht hr).mp h₀
  rw [he,mul_comm (p*q) r] at h
  have hd' : d ∣ p*q := ⟨u,Nat.eq_of_mul_eq_mul_left hr.pos h⟩
  exact (term_dvd hd').trans (Nat.dvd_lcm_left ..)


theorem total (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    M (p*q*r)*singles p q r ∣ pairs p q r*overlap p q r := by
  let L := (a (p*r)).lcm (a (q*r))
  let g := (a p).gcd (a q)
  have h₀ : (a p).lcm (a q) ∣ (a (p*q)).gcd L := by
    apply Nat.dvd_gcd
    · exact Nat.lcm_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..))
    exact Nat.lcm_dvd ((term_dvd (dvd_mul_right ..)).trans (Nat.dvd_lcm_left ..))
      ((term_dvd (dvd_mul_right ..)).trans (Nat.dvd_lcm_right ..))
  have h := Nat.mul_dvd_mul (Nat.mul_dvd_mul h₀ (maximal hp hq hr))
    (Nat.mul_dvd_mul_right (reserve p q r) (overlap p q r))
  rw [Nat.gcd_mul_lcm (a (p*q)) L,
      mul_comm ((a (p*r)).gcd (a (q*r))),mul_assoc (a (p*q)) L,
      mul_left_comm _ (overlap p q r),mul_comm L ((a (p*r)).gcd (a (q*r))),
      Nat.gcd_mul_lcm (a (p*r)) (a (q*r))] at h
  convert h using 1
  · have hh : g.lcm (a r)*overlap p q r=g*a r := by
      rw [mul_comm];exact Nat.gcd_mul_lcm g (a r)
    rw [hh]
    unfold singles
    have hg : g*((a p).lcm (a q))=a p*a q := Nat.gcd_mul_lcm ..
    rw [←hg]
    ring
  unfold pairs
  ring

/-- The least integer c with M(pqr) S ≤ c P. -/
def cost (p q r : ℕ) := (M (p*q*r)*singles p q r-1)/pairs p q r+1

theorem cost_pos (p q r : ℕ) : 0<cost p q r := Nat.succ_pos _

theorem cost_le (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    cost p q r ≤ overlap p q r := by
  have h := Nat.le_of_dvd (Nat.mul_pos (pairs_pos hp.pos hq.pos hr.pos) (overlap_pos hp.pos q r))
    (total hp hq hr)
  have h' := Nat.mul_pos (pairs_pos hp.pos hq.pos hr.pos) (overlap_pos hp.pos q r)
  apply Nat.succ_le_of_lt
  apply (Nat.div_lt_iff_lt_mul (pairs_pos hp.pos hq.pos hr.pos)).mpr
  rw [mul_comm (overlap p q r)]
  omega

theorem cost_upper (hp : 0<p) (hq : 0<q) (hr : 0<r) :
    M (p*q*r)*singles p q r ≤ cost p q r*pairs p q r := by
  have h := Nat.lt_mul_div_succ (M (p*q*r)*singles p q r-1) (pairs_pos hp hq hr)
  rw [mul_comm (pairs p q r)] at h
  unfold cost
  omega

theorem paid (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ha : a (2*(p*q*r)) ≤ G*M (p*q*r)) :
    a (2*(p*q*r))*singles p q r ≤ G*cost p q r*pairs p q r := by
  have h := cost_upper hp.pos hq.pos hr.pos
  exact (Nat.mul_le_mul_right _ ha).trans (by
    rw [mul_assoc G]
    exact (Nat.mul_le_mul_left _ h).trans_eq (by ring))

end Uniform

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.total
#print axioms SuperGrowth.Triple.Uniform.cost_le
#print axioms SuperGrowth.Triple.Uniform.paid
