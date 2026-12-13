import A211384FreeCommon
import A211384FreeResidue

/-!
# Outside prime powers in the normalized predecessor

At a unit step p², let X=a(p), Y=a(p−1), B=a(p²−1) and V=B/Y.
If r is outside XY and divides B, remove its entire power r^e from V.
The quotient must still account for every divisor of p+1, with at most
e+1 choices per divisor of the quotient. A second restriction comes
from writing a(p+1) as a product with the part of r^e that it contains.
-/

namespace A211384LowPredecessor
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

theorem count {p V : ℕ} (hp : 3 ≤ p)
    (hb : a (p^2-1) = a (p-1)*V) :
    (p+1).divisors.card ≤ V.divisors.card := by
  have hy := positive _ (show 0 < p-1 by omega)
  have hind : (p+1)*(p-1)=p^2-1 := by simpa using (Nat.pow_two_sub_pow_two p 1).symm
  have hpos : V ≠ 0 := by
    have ht := positive _ (show 0 < p^2-1 by rw [← hind]; exact Nat.mul_pos (by omega) (by omega))
    rw [hb] at ht
    exact (Nat.pos_of_mul_pos_left ht).ne'
  choose f hf using fun n : ℕ => term_dvd (dvd_mul_left (p-1) n)
  have hmono : StrictMono f := by
    intro i j hij
    apply Nat.lt_of_mul_lt_mul_left (a := a (p-1))
    rw [← hf,← hf]
    exact increasing (Nat.mul_lt_mul_of_pos_right hij (by omega))
  apply Finset.card_le_card_of_injOn f _ hmono.injective.injOn
  intro d hd
  refine Nat.mem_divisors.mpr ⟨?_,hpos⟩
  apply Nat.dvd_of_mul_dvd_mul_left hy
  rw [← hf,← hb,← hind]
  exact term_dvd (Nat.mul_dvd_mul (Nat.mem_divisors.mp hd).1 dvd_rfl)

theorem extract {p r V : ℕ} (hp : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hb : a (p^2-1) = a (p-1)*V)
    (hr : r.Prime) (ho : ¬ r ∣ a p*a (p-1)) (hd : r ∣ a (p^2-1)) :
    let e := (a (p^2)*a (p^2-1)).factorization r
    ∃ t : ℕ, 0 < e ∧ V = r^e*t ∧ ¬ r ∣ t ∧
      (p+1).divisors.card ≤ (e+1)*t.divisors.card := by
  intro e
  have hy := positive _ (show 0 < p-1 by omega)
  have hbp : 0 < a (p^2-1) := positive _ (show 0 < p^2-1 by
    have : 9 ≤ p^2 := by nlinarith
    omega)
  have hv := Nat.pos_of_mul_pos_left (hb ▸ hbp : 0 < a (p-1)*V)
  have hay : ¬r ∣ a (p-1) := fun h => ho (dvd_mul_of_dvd_right h _)
  have haa : ¬r ∣ a (p^2) := by
    rw [hu, Nat.dvd_add_right hd]
    exact hr.not_dvd_one
  have he : e = V.factorization r := by
    unfold e
    rw [Nat.factorization_mul (by omega) hbp.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd haa,hb,Nat.factorization_mul hy.ne' hv.ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hay,zero_add,zero_add]
  have h₁ : 0 < e := by
    rw [he]
    apply hr.factorization_pos_of_dvd hv.ne'
    rw [hb] at hd
    exact (hr.dvd_mul.mp hd).resolve_left hay
  obtain ⟨t,ht⟩ := (hr.pow_dvd_iff_le_factorization hv.ne').mpr he.le
  have h₂ : ¬r ∣ t := by
    intro h
    have h₃ : r^(e+1) ∣ V := by rw [ht,pow_succ]; exact Nat.mul_dvd_mul dvd_rfl h
    have := (hr.pow_dvd_iff_le_factorization hv.ne').mp h₃
    omega
  refine ⟨t,h₁,ht,h₂,(count hp hb).trans ?_⟩
  rw [ht,((hr.coprime_iff_not_dvd.mpr h₂).pow_left e).card_divisors_mul,
    Nat.divisors_prime_pow hr, Finset.card_map, Finset.card_range]

/-- Every earlier quotient from an index dividing p²−1 is constrained,
including quotients from their least common multiple. -/
theorem gap {r t e V u : ℕ} (hr : r.Prime) (hv : V = r^e*t) (hu : u ∣ V) :
    u ∣ t ∨ (r ∣ u ∧ V ∣ u^e*t) := by
  by_cases h : r ∣ u
  · exact Or.inr ⟨h, by rw [hv]; exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd h e) dvd_rfl⟩
  left
  rw [hv] at hu
  exact ((hr.coprime_iff_not_dvd.mpr h).symm.pow_right e).dvd_of_dvd_mul_left hu

theorem six {p r V : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hb : a (p^2-1) = a (p-1)*V)
    (hr : r.Prime) (ho : ¬ r ∣ a p*a (p-1)) (hd : r ∣ a (p^2-1))
    (hm : (a (p^2)*a (p^2-1)).factorization r ≤ 6) :
    ∃ t : ℕ, V = r^((a (p^2)*a (p^2-1)).factorization r)*t ∧ ¬ r ∣ t ∧
      (p+1).divisors.card ≤ 7*t.divisors.card ∧
      216 ∣ a (p-1)*t ∧
      ∀ d : ℕ, d ∣ p^2-1 →
        let u := a d / Nat.gcd (a d) (a (p-1))
        u ∣ t ∨ (r ∣ u ∧ V ∣ u^6*t) := by
  obtain ⟨t,_,ht,ht',hc⟩ := extract (by omega) hu hb hr ho hd
  obtain ⟨L,w,_,_,hb',_,_⟩ := A211384SquareInterval.decomposition hp (by omega) hu
  obtain ⟨hy,h216,_⟩ := A211384FreeResidue.forced hp hp5 hb'
  refine ⟨t,ht,ht',hc.trans (Nat.mul_le_mul_right _ (by omega)),?_,?_⟩
  · have hn : ¬r ∣ 6 := fun h => ho (dvd_mul_of_dvd_right (h.trans hy) _)
    have hcop : Nat.Coprime 216 r := (hr.coprime_iff_not_dvd.mpr hn).symm.pow_left 3
    rw [hb,ht,mul_left_comm] at h216
    exact (hcop.pow_right _).dvd_of_dvd_mul_left h216
  intro d hd' u
  have hv : V = a p*(L+w)+1 := Nat.eq_of_mul_eq_mul_left (positive _ (by omega)) (hb.symm.trans hb')
  have hu' : u ∣ V := by
    rw [hv]
    exact (A211384SquareInterval.earlier (by omega) hd' hb').1
  rcases gap hr ht hu' with h|⟨h,h'⟩
  · exact Or.inl h
  exact Or.inr ⟨h,h'.trans (Nat.mul_dvd_mul (pow_dvd_pow _ hm) dvd_rfl)⟩

end A211384LowPredecessor
