import A211384Track22FiniteRungStretch

/-!
# Splitting the base at an arbitrary prime divisor and cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def rungBand (x v : Nat) := x.primeFactors.filter (fun s=>v<s)

def rungLoss (x r v : Nat) := ∏ s∈rungBand x v,Q r (x/s)

def RungPanel (x v h m : Nat) := ∃ l, ScalePacket x v h l ∧ m<l.card

theorem rung_band_width (he : ¬RungPanel x v t m) :
    ScaleWidth t (rungBand x v) m := by
  intro i hi
  let e := (rungBand x v).filter (fun j=>i≤j ∧ j<t*i)
  apply Nat.le_of_not_lt
  intro hh
  apply he
  refine ⟨e,⟨?_,?_⟩,hh⟩
  · intro j hj
    obtain ⟨hj,hv⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hj).1
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hj
    exact ⟨⟨prime_iff.mpr hp,hd⟩,hv⟩
  intro u hu w hw
  exact Nat.lt_of_lt_of_le (Finset.mem_filter.mp hu).2.2
    (Nat.mul_le_mul_left _ (Finset.mem_filter.mp hw).2.1)

theorem rung_band_positive (hp : 0<r) : 0<rungLoss x r v :=
  Finset.prod_pos (fun _ hs=>q_pos hp (tie_mass_div (Finset.mem_filter.mp hs).1).1)

theorem rung_band_cover (hp : IsPrime r) (hx : 0<x)
    (ha : a (r*x)=modulus (r*x))
    (hb : ∀ s∈x.primeFactors,s≤v → s≠r → a (r*(x/s))∣b*a x) :
    Q r x ∣ b*rungLoss x r v := by
  have hv := hp.large
  apply Nat.dvd_of_mul_dvd_mul_right (positive hx)
  rw [quot,ha]
  by_contra! he
  obtain ⟨s,i,hs,hi,hu⟩ := missing_modulus he
  apply hu
  have hs' := hs.large
  by_cases ht : s=r
  · subst s
    rw [←Nat.mul_left_cancel (by omega : 0<r) hi]
    exact Nat.dvd_mul_left ..
  obtain ⟨j,hj⟩ := (hs.coprime_of_not_dvd (fun hd=>ht
    ((hp.factors s hd).resolve_left (by omega)))).dvd_of_dvd_mul_left
    (show s∣r*x from ⟨i,hi⟩)
  have hf : s∈x.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_iff.mp hs,⟨j,hj⟩,by omega⟩
  have hu : x/s=j := by rw [hj,Nat.mul_div_cancel_left _ (by omega)]
  have he : i=r*(x/s) := Nat.mul_left_cancel (by omega : 0<s) (by
    rw [hu,←hi,hj,Nat.mul_left_comm])
  rw [he]
  by_cases hl : v<s
  · have hm := Finset.dvd_prod_of_mem (fun d=>Q r (x/d))
      (show s∈rungBand x v from Finset.mem_filter.mpr ⟨hf,hl⟩)
    rw [←quot]
    exact Nat.mul_dvd_mul (Nat.dvd_mul_left_of_dvd hm _)
      (divides (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hf).2.1))
  rw [Nat.mul_right_comm]
  exact Nat.dvd_mul_right_of_dvd (hb _ hf (by omega) ht) _

end A211384Rounding
#print axioms A211384Rounding.rung_band_width
#print axioms A211384Rounding.rung_band_positive
#print axioms A211384Rounding.rung_band_cover
