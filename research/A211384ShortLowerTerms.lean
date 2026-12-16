import A211384ShortEveryCut

/-!
# An explicit descent test entirely on smaller factors
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q m j b : ℕ}

/-- Remove the overlap with the other row, then the factors covered by
the doubling quotient at the smaller index. -/
def residual (p q x j : ℕ) : ℕ :=
  missing (missing (mult p x) (mult q x)) (missing (mult 2 (p*x)) 4 ^ j)

def lowerTerms (p m j : ℕ) : ℕ :=
  (m.primeFactors.erase p).lcm (fun q => residual p q (m/q) j)

theorem lower_pos (hp : p.Prime) (hm : 0 < m) (j : ℕ) : 0<lowerTerms p m j := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro q hq
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2
  have hx := Nat.div_pos (Nat.le_of_dvd hm hd) hq.pos
  exact (missing_pos _ (missing_pos _ (hp.pos.trans_le (mult_lower hx p)))).ne'

theorem lower_cut (hp : p.Prime) (hm : 0 < m) (j : ℕ) :
    Cut p 2 m 2 2 (lowerTerms p m j) := by
  intro q hq hne
  have h₀ : residual p q (m/q) j ∣ lowerTerms p m j :=
    Finset.dvd_lcm (f:=fun q => residual p q (m/q) j) (Finset.mem_erase.mpr ⟨hne,hq⟩)
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have hx := Nat.div_pos (Nat.le_of_dvd hm hd) hq.pos
  have hy := hp.pos.trans_le (mult_lower hx p)
  have h₁ := (lift_iff (missing_pos (mult q (m/q)) hy)).mpr h₀
  have h₂ := (lift_iff hy).mpr h₁
  refine ⟨j,?_⟩
  have h₃ := Nat.mul_dvd_mul_right h₂ (a (m/q))
  rw [←mult_eq p] at h₃
  calc
    _ ∣ _ := h₃
    _ = mult q (m/q)*a (m/q)*lowerTerms p m j*missing (mult 2 (p*(m/q))) (2*2)^j := by
      norm_num
      ring
    _ = _ := by rw [←mult_eq q,Nat.mul_div_cancel' hd]

theorem lower_descent (hp : p.Prime) (hd : 8 ≤ p*m) (hv : mult 2 (p*m)=2)
    (hw : 2 < mult 2 (p*m-1)) (hl : lowerTerms p m j ≤ p^2) : Earlier (2*(p*m)) := by
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<p*m)
  exact every_cut (lower_cut hp hm j) hp (by omega) (lower_pos hp hm j) hl hv
    (drop_two hd hv hw).2.1

theorem lower_necessary (hp : p.Prime) (hd : 8 ≤ p*m) (hv : mult 2 (p*m)=2)
    (hw : 2 < mult 2 (p*m-1)) (he : ¬Earlier (2*(p*m))) (j : ℕ) :
    p^2 < lowerTerms p m j :=
  lt_of_not_ge fun hl => he (lower_descent hp hd hv hw hl)

end A211384Short
#print axioms A211384Short.lower_pos
#print axioms A211384Short.lower_cut
#print axioms A211384Short.lower_descent
#print axioms A211384Short.lower_necessary
