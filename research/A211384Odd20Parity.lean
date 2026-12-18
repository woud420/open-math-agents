import A211384Odd20Core
import A211384AP19Verified
import A211384Dual18Both
import A211384Dual18Outcome

namespace A211384Odd20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}

open A211384Short.Triple (singles overlap singles_pos overlap_pos)

/-- The deficit is the sum of the two smaller pair valuations less
the sum of the two larger singleton valuations, with ties counted. -/
theorem defect_val (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (t : ℕ) :
    (defect p q r).factorization t + max (val (p*q) t) (max (val (p*r) t) (val (q*r) t)) +
      (val p t + val q t + val r t) =
    val (p*q) t + val (p*r) t + val (q*r) t + min (min (val p t) (val q t)) (val r t) := by
  have hs := singles_pos hp.pos hq.pos hr.pos
  have hm := modulus_pos (show 3≤p*q*r by
    have := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le;omega)
  have hp₀ := pos p hp.pos
  have hq₀ := pos q hq.pos
  have hr₀ := pos r hr.pos
  have hpq := pos _ (Nat.mul_pos hp.pos hq.pos)
  have hpr := pos _ (Nat.mul_pos hp.pos hr.pos)
  have hqr := pos _ (Nat.mul_pos hq.pos hr.pos)
  have h := congrArg (fun x : ℕ => x.factorization t) (defect_eq hp hq hr)
  rw [Nat.factorization_mul (Nat.mul_pos hm hs).ne' (defect_pos hp hq hr).ne',
    Nat.factorization_mul hm.ne' hs.ne',
    Nat.factorization_mul (A211384Short.Triple.pairs_pos hp.pos hq.pos hr.pos).ne'
      (overlap_pos hp.pos q r).ne',
    singles,A211384Short.Triple.pairs,A211384Short.Triple.overlap,A211384OddTriple.triple_lcm hp hq hr,
    Nat.factorization_lcm (Nat.lcm_pos hpr hqr).ne' hpq.ne',
    Nat.factorization_lcm hpr.ne' hqr.ne',Nat.factorization_mul (Nat.mul_pos hp₀ hq₀).ne' hr₀.ne',
    Nat.factorization_mul hp₀.ne' hq₀.ne',
    Nat.factorization_mul (Nat.mul_pos hpq hpr).ne' hqr.ne',Nat.factorization_mul hpq.ne' hpr.ne',
    Nat.factorization_gcd (Nat.gcd_pos_of_pos_left _ hp₀).ne' hr₀.ne',
    Nat.factorization_gcd hp₀.ne' hq₀.ne'] at h
  simp only [Finsupp.add_apply,Finsupp.inf_apply,Finsupp.sup_apply] at h
  unfold val
  omega

theorem parity_transfer (hx : 0<x) (hy : 0<y) (hd : x∣y)
    (he : 2∣mult 2 x) (ho : ¬2∣mult 2 y) : val x 2 < val y 2 := by
  have ht := val_le (Nat.mul_pos (by decide : 0<2) hx) (Nat.mul_pos (by decide : 0<2) hy)
    (Nat.mul_dvd_mul_left 2 hd) 2
  have h₁ := (by decide : 0<2).trans_le (mult_lower hx 2)
  have h₂ := (by decide : 0<2).trans_le (mult_lower hy 2)
  have h₃ := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) h₁.ne').mp he
  unfold val at ht ⊢
  rw [mult_eq 2 x,mult_eq 2 y,Nat.factorization_mul h₁.ne' (pos _ hx).ne',
    Nat.factorization_mul h₂.ne' (pos _ hy).ne',Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ho] at ht
  omega

theorem ladder_binary (h : Ladder (q*r) (p*r) (p*q))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp' : 2∣mult 2 p) (hr' : 2∣mult 2 r) :
    2∣weight (p*r) ∧ 4∣weight (p*q) ∨ 2∣weight (p*r) ∧ val p 2 < val q 2 := by
  have hy := Nat.mul_pos hp.pos hr.pos
  have h₁ := parity_transfer hp.pos hy (dvd_mul_right ..) hp' (by rw [h.qy];decide)
  have h₂ := parity_transfer hr.pos hy (dvd_mul_left ..) hr' (by rw [h.qy];decide)
  have h₃ := at_weight hp hr hp.pos hr.pos (dvd_refl _) (dvd_refl _) h₁ h₂
  by_cases hq' : val p 2 < val q 2
  · exact .inr ⟨h₃,hq'⟩
  refine .inl ⟨h₃,?_⟩
  have hv : 3≤p*q := by have := Nat.mul_le_mul hp.two_le hq.two_le;omega
  have h₄ := (Nat.factorization_le_iff_dvd (modulus_pos hv).ne'
    (Nat.lcm_pos (pos _ hp.pos) (pos _ hq.pos)).ne').mpr (semi_upper hp hq) 2
  rw [Nat.factorization_lcm (pos _ hp.pos).ne' (pos _ hq.pos).ne',Finsupp.sup_apply] at h₄
  have h₅ := h.two
  unfold val at hq' h₁ h₅
  rw [←weight_eq hv,Nat.factorization_mul (modulus_pos hv).ne' (weight_pos hv).ne',
    Finsupp.add_apply] at h₅
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) (weight_pos hv).ne').mpr (by omega)

theorem binary_defect (h : Ladder (q*r) (p*r) (p*q))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp' : 2∣mult 2 p) (hr' : 2∣mult 2 r) :
    2∣defect p q r ∧ (4∣defect p q r ∨ max (val p 2) (val r 2) < val q 2) := by
  have hy := Nat.mul_pos hp.pos hr.pos
  have h₁ := parity_transfer hp.pos hy (dvd_mul_right ..) hp' (by rw [h.qy];decide)
  have h₂ := parity_transfer hr.pos hy (dvd_mul_left ..) hr' (by rw [h.qy];decide)
  have h₃ := val_le hq.pos (Nat.mul_pos hq.pos hr.pos) (dvd_mul_right ..) 2
  have h₄ := defect_val hp hq hr 2
  have h₅ := h.two
  constructor
  · exact (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1)
      (defect_pos hp hq hr).ne').mpr (by omega)
  apply or_iff_not_imp_right.mpr
  intro hq'
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2)
    (defect_pos hp hq hr).ne').mpr (by omega)
theorem strict_charge (h : Ladder (q*r) (p*r) (p*q))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp' : 3≤p) (hq' : 3≤q) (hr' : 3≤r)
    (hep : 2∣mult 2 p) (her : 2∣mult 2 r) :
    18∣weight (p*r) ∧ 18∣defect p q r ∧
      (36∣defect p q r ∨ max (val p 2) (val r 2) < val q 2) ∧
      (12∣weight (p*q) ∨ val p 2 < val q 2) := by
  obtain ⟨_,hw,hv⟩ := h.weights hp hq hr hp' hq' hr'
  have h₀ := h.nine hp hq hr hp' hq' hr'
  obtain ⟨h₁,h₂⟩ := binary_defect h hp hq hr hep her
  have h₃ := ladder_binary h hp hq hr hep her
  have h₄ := (by decide : Nat.Coprime 2 9).mul_dvd_of_dvd_of_dvd (h₃.elim And.left And.left) hw
  refine ⟨h₄,(by decide : Nat.Coprime 2 9).mul_dvd_of_dvd_of_dvd h₁ h₀,
    h₂.imp_left (fun hh => (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd hh h₀),?_⟩
  rcases h₃ with ⟨_,hh⟩|⟨_,hh⟩
  · exact .inl ((by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd hh
      ((by decide : 3∣6).trans hv))
  exact .inr hh

theorem six_pair (hp : p.Prime) (hr : r.Prime)
    (hf : A211384Jump17.Failure 2 8 4 d) (he : ¬BinaryLoss (2*d)) (hp' : 8≤p) (hr' : 8≤r)
    (hl : p*r<d) (hu : mult 2 (p*r)=5) :
    mult 2 p=6 ∧ mult 2 r=6 := by
  have hh := binary_prime_pair hf hp hr hp' hr' hl he (by omega)
  omega

def oddCharge (p q r : ℕ) := Nat.lcm (if val q 2 ≤ max (val p 2) (val r 2) then 36 else 18)
  (jointCharge p q r)


theorem necessary (h : Ladder (q*r) (p*r) (p*q))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp' : 8≤p) (hq' : 3≤q) (hr' : 8≤r)
    (hf : A211384Jump17.Failure 2 8 4 (p*q*r)) (he : ¬BinaryLoss (2*(p*q*r)))
    (hv : mult 2 (p*q*r)=2) (ha : a (p*q*r)=M (p*q*r)) :
    2*p^2*singles p q r*oddCharge p q r < a (p*q)*a (p*r)*g3 p q r := by
  have hd : p*r<p*q*r := by
    rw [mul_right_comm]
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt (Nat.mul_pos hp.pos hr.pos)
  obtain ⟨h₁,h₂⟩ := six_pair hp hr hf he hp' hr' hd h.qy
  obtain ⟨_,h₃,h₄,_⟩ := strict_charge h hp hq hr (by omega) hq' (by omega)
    (by omega) (by omega)
  have hb : oddCharge p q r ∣ defect p q r := by
    apply Nat.lcm_dvd _ (h.joint hp hq hr (by omega) hq' (by omega))
    split
    · exact h₄.resolve_right (by omega)
    exact h₃
  exact A211384Bit19.weighted A211384AP19.six hp hq hr hv ha hb

theorem binary_class (hq : q.Prime) (hq' : 5≤q) (ha : 2∣a q) : q%12=11 := by
  have h₀ := OMA.A211384.prime_increment q (by omega) hq
  have h₁ : ¬3∣q-1 := by
    intro h
    have := (show 2∣a 3 by decide).trans (term_dvd h)
    omega
  have h₂ : ¬4∣q-1 := by
    intro h
    have := (show 2∣a 4 by decide).trans (term_dvd h)
    omega
  have h₃ : ¬3∣q := fun h => ((Nat.dvd_prime hq).mp h).elim (by omega) (by omega)
  have h₄ := hq.eq_two_or_odd
  have h₅ : (q%12)%3=2 := by
    rw [Nat.mod_mod_of_dvd _ (show 3∣12 by decide)]
    omega
  have h₆ : (q%12)%4=3 := by
    rw [Nat.mod_mod_of_dvd _ (show 4∣12 by decide)]
    omega
  have h₇ := Nat.mod_lt q (show 0<12 by decide)
  generalize q%12=x at h₅ h₆ h₇ ⊢
  interval_cases x <;> omega

theorem earlier_or_class (h : Ladder (q*r) (p*r) (p*q))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp' : 8≤p) (hq' : 5≤q) (hr' : 8≤r)
    (hf : A211384Jump17.Failure 2 8 4 (p*q*r)) (he : ¬BinaryLoss (2*(p*q*r))) :
    (36∣defect p q r ∧ 12∣weight (p*q) ∧ mult 2 (p*q-1)≤6) ∨
    (q%12=11 ∧ 2∣a q ∧ val p 2 < val q 2) := by
  have hd : p*r<p*q*r := by
    rw [mul_right_comm]
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt (Nat.mul_pos hp.pos hr.pos)
  obtain ⟨h₁,h₂⟩ := six_pair hp hr hf he hp' hr' hd h.qy
  obtain ⟨_,_,h₃,h₄⟩ := strict_charge h hp hq hr (by omega) (by omega) (by omega)
    (by omega) (by omega)
  by_cases hu : val p 2 < val q 2
  · have hq₀ : 2∣a q := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1)
      (pos _ hq.pos).ne').mpr (show 1≤val q 2 by omega)
    exact .inr ⟨binary_class hq hq' hq₀,hq₀,hu⟩
  have hh := h₄.resolve_right hu
  exact .inl ⟨h₃.resolve_right (by omega),hh,Nat.le_of_lt_succ
    (prior_cap (by have := Nat.mul_le_mul hp' hq';omega) hh (by decide) h.qv (by decide))⟩
end A211384Odd20
#print axioms A211384Odd20.strict_charge
#print axioms A211384Odd20.necessary
#print axioms A211384Odd20.earlier_or_class
