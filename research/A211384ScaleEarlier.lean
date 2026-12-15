import A211384ScaleDefect
import A211384ScaleBalance
import A211384ScaleThree

/-!
# Locating a preceding large increment without alignment

Suppose p is an odd prime and d<p is at least three. If the increment G
at d is at least two and a(dp)G≤a(p)a(d), then the first failure of
a(ip)≥a(i)a(p) occurs strictly before d. At that i the two deficits
u=a(i)−a(ip)/a(p), b=a(i)−a(i(p−1))/a(p−1) satisfy
1≤u<b<a(i)−a(i−1), and a(i) divides u b. In particular the increment
there exceeds the square root of a(i) and every prime power in a(i).

Applied to unaligned descent, the smaller index i must exist whenever
the common predecessor modulus excludes the large-product alternative.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {d p h C : ℕ}

def Defect (i p : ℕ) : Prop :=
  let u := a i-mult i p
  let b := a i-mult i (p-1)
  let g := a i-a (i-1)
  2 ≤ i ∧ a (i-1)≤mult (i-1) p ∧ 0<u ∧ u<b ∧ b<g ∧ a i∣u*b ∧
    a i<g^2 ∧ ∀ q j, q.Prime → q^j∣a i → q^j<g

theorem earlier_defect (hd : 3≤d) (hp : 3≤p) (hp' : p.Prime) (hl : d<p)
    (hh : 2≤a d-a (d-1)) (hg : mult d p*(a d-a (d-1))≤a d) :
    ∃ i, i < d ∧ Defect i p := by
  have h₀ := (Nat.mul_le_mul_left (mult d p) hh).trans hg
  rw [mul_two] at h₀
  have h₁ := mult_lower hp'.pos d
  have h₂ := product_step (by omega : 2≤d) hp hp' hl (by omega)
  have h₃ := predecessor_order (by omega : 2≤d) hl.le
  have h₄ := Nat.mul_le_mul_right (a d-a (d-1)) (by omega : 2≤mult d p)
  have h₅ := increasing (by omega : d-1<d)
  have h₆ : mult (d-1) p < a (d-1) := by omega
  obtain ⟨i,hi,hi',hs,ha,_⟩ := defect_source (by omega : 0<d-1) hp hp' (by omega) h₆
  obtain ⟨hu,hb,hg',hv,_⟩ := first_defect hi hp hp' (by omega) hs ha
  have h₇ := Nat.le_of_dvd (Nat.mul_pos hu (hu.trans hb)) hv
  refine ⟨i,by omega,hi,ha,hu,hb,hg',hv,?_,fun q j hq hj =>
    first_power hi hp hp' (by omega) hs ha hq hj⟩
  rw [sq]
  exact h₇.trans_lt ((Nat.mul_lt_mul_of_pos_right hb (hu.trans hb)).trans
    (Nat.mul_self_lt_mul_self_iff.mpr hg'))

theorem unaligned_source (hu : Bad (d*p)) (hd : 26≤d) (hc : ¬d.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hl : d<p) (hmin : ¬Earlier (d*p))
    (hy : h∣a (d-1)) (hz : h∣a (p-1)) (hn : h∣a (d*p-1))
    (hc' : 0<C) (hv : a d∣C*mult d p)
    (hs : C*mult d p*(a d-a (d-1))<a d*(C+h)) :
    2*(a d-a (d-1))^2<a d ∧
      (d+1<p → 3*a d≤mult d p*(a p-a d) ∧ 3*(a d-a (d-1))≤a p-a d) ∧
      ∃ i, i < d ∧ Defect i p := by
  have h₀ := (offset_split hu (by omega) hp hp' hy hz hn hc' hv).resolve_right hs.not_ge
  have h₁ : 2≤a d-a (d-1) := by
    have := increasing (by omega : d-1<d)
    by_contra! h
    have h₂ : d<d*p := by
      simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (by omega : 0<d)
    exact hmin ⟨d,h₂,by omega,hc,by omega,by omega,by omega⟩
  refine ⟨?_,fun h => three_multiples (by omega) hp hp' h h₁ h₀,
    earlier_defect (by omega) hp hp' hl h₁ h₀⟩
  obtain ⟨h₂,_,h₃⟩ := row_bound hp hp' (by omega : 2≤d) hl h₁ h₀
  exact (Nat.mul_le_mul_right _ h₂).trans_lt h₃

end A211384Global
#print axioms A211384Global.unaligned_source
