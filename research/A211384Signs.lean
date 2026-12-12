import A211384Jump

/-!
# The two signs at an odd exponent of A211384

The divisors of 2^j−1 have residues 1 and 7 modulo 8, and those of
2^j+1 have residues 1 and 3. For prime j, removing the factor 3 also
leaves a congruence modulo 2j on each side. When 8 divides a(b−1) both
sides of the multiplier at 2b must contribute a nontrivial factor.
-/

namespace A211384Signs
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

private theorem square {j q : ℕ} (ho : Odd j) {a : ZMod q} (h : a^j = 1) :
    IsSquare a := by
  obtain ⟨i,rfl⟩ := ho
  rw [isSquare_iff_exists_sq]
  refine ⟨a^(i+1), ?_⟩
  rw [← pow_mul,show (i+1)*2=2*i+1+1 by omega,pow_succ,h,one_mul]

theorem minus {j x : ℕ} (ho : Odd j) (hd : x ∣ 2^j-1) :
    x%8=1 ∨ x%8=7 := by
  have hj := ho.pos
  have hh := Nat.one_lt_two_pow hj.ne'
  induction x using Nat.recOnMul with
  | zero => simp only [zero_dvd_iff] at hd; omega
  | one => decide
  | mul a b ha hb =>
    rw [Nat.mul_mod]
    rcases ha ((dvd_mul_right ..).trans hd) with h|h <;>
      rcases hb ((dvd_mul_left ..).trans hd) with h'|h' <;> rw [h,h'] <;> decide
  | prime q hq =>
    have : Fact q.Prime := ⟨hq⟩
    have h2 := dvd_pow_self 2 hj.ne'
    have hn : q ≠ 2 := by rintro rfl; omega
    apply (ZMod.exists_sq_eq_two_iff hn).mp
    apply square ho
    have hm := (Nat.modEq_iff_dvd' hh.le).mpr hd
    simpa using ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hm).symm

theorem plus {j x : ℕ} (ho : Odd j) (hd : x ∣ 2^j+1) :
    x%8=1 ∨ x%8=3 := by
  have hh := Nat.one_lt_two_pow ho.pos.ne'
  induction x using Nat.recOnMul with
  | zero => simp only [zero_dvd_iff] at hd; omega
  | one => decide
  | mul a b ha hb =>
    rw [Nat.mul_mod]
    rcases ha ((dvd_mul_right ..).trans hd) with h|h <;>
      rcases hb ((dvd_mul_left ..).trans hd) with h'|h' <;> rw [h,h'] <;> decide
  | prime q hq =>
    have : Fact q.Prime := ⟨hq⟩
    have h2 := dvd_pow_self 2 ho.pos.ne'
    have hn : q ≠ 2 := by rintro rfl; omega
    apply (ZMod.exists_sq_eq_neg_two_iff hn).mp
    apply square ho
    rw [ho.neg_pow]
    have ha : (2:ZMod q)^j+1 = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff (2^j+1) q).mpr hd
    exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left ha)

theorem split {k j : ℕ} (ho : Odd j) (hd : k ∣ 4^j-1) (h7 : k%8=7) (h3 : 3 ∣ k) :
    ∃ x z : ℕ, k=3*x*z ∧ x ∣ 2^j-1 ∧ 3*z ∣ 2^j+1 ∧ x%8=7 ∧ z%8=3 := by
  have hprod : 4^j-1 = (2^j-1)*(2^j+1) := by
    rw [show (4:ℕ) = 2*2 by decide, mul_pow, Nat.sub_mul, Nat.mul_add,
      Nat.mul_one, Nat.one_mul]
    omega
  rw [hprod] at hd
  obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
  have h3y : 3 ∣ y := by
    rcases Nat.prime_three.dvd_mul.mp h3 with h|h
    · have hh := h.trans hx
      obtain ⟨i,rfl⟩ := ho
      have ht : 2^(2*i+1)%3 = 2 := by
        rw [pow_succ,pow_mul]
        norm_num [Nat.mul_mod,Nat.pow_mod]
      have hv := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow (n:=2*i+1))).mpr hh
      change 1%3 = 2^(2*i+1)%3 at hv
      omega
    exact h
  have hm := minus ho hx
  have hp := plus ho hy
  obtain ⟨z,rfl⟩ := h3y
  rw [Nat.mul_mod] at h7
  rcases hm with h|h <;> rcases hp with h'|h' <;> rw [h,h'] at h7 <;>
    first | contradiction | exact ⟨x,z,by ring,hx,hy,h,by omega⟩

private theorem double_residue {x j : ℕ} (hj : j.Prime) (h5 : 5 ≤ j)
    (hd : x ∣ 4^j-1) (hc : ¬ 3 ∣ x) : 1 ≡ x [MOD 2*j] := by
  have h2 : ¬ 2 ∣ x := by
    intro he
    have := he.trans hd
    have := (by decide : 2 ∣ 4).trans (dvd_pow_self 4 hj.ne_zero)
    have hp : 1 ≤ (4:ℕ)^j := Nat.one_le_pow _ _ (by decide)
    omega
  apply (Nat.modEq_and_modEq_iff_modEq_mul
    (Nat.coprime_two_left.mpr (hj.odd_of_ne_two (by omega)))).mp
  refine ⟨by unfold Nat.ModEq; omega,?_⟩
  apply A211384PrimeExponent.forced_residue (k:=1) (s:=1) hj (by decide)
  · simpa using hd
  exact (Nat.prime_three.coprime_iff_not_dvd.mpr hc).symm

private theorem simple_three {j : ℕ} (hj : j.Prime) (h5 : 5 ≤ j) : ¬ 9 ∣ 4^j-1 := by
  have h : ¬ 3 ∣ j := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hj).mp hd
    omega
  intro hd
  have hh := (Nat.modEq_iff_dvd' (Nat.one_le_pow j 4 (by decide))).mpr hd
  have hm : 4^j ≡ 4^(j%3) [MOD 9] := by
    calc
      _ = 4^(3*(j/3)+j%3) := by rw [Nat.div_add_mod]
      _ = (4^3)^(j/3)*4^(j%3) := by rw [pow_add,pow_mul]
      _ ≡ 1^(j/3)*4^(j%3) [MOD 9] := ((by decide : 4^3 ≡ 1 [MOD 9]).pow _).mul_right _
      _ = _ := by simp
  have ha := hh.trans hm
  rcases (show j%3=1 ∨ j%3=2 by omega) with ht|ht <;> rw [ht] at ha <;> revert ha <;> decide

theorem size {k j : ℕ} (hj : j.Prime) (h5 : 5 ≤ j)
    (hd : k ∣ 4^j-1) (h7 : k%8=7) (h3 : 3 ∣ k) :
    3*(2*j+1)*(6*j+1) ≤ k := by
  obtain ⟨x,z,rfl,hx,hz,h7',h3'⟩ := split (hj.odd_of_ne_two (by omega)) hd h7 h3
  have hx3 : ¬ 3 ∣ x := by
    intro ht
    exact simple_three hj h5 ((dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl 3) ht) z).trans hd)
  have hz3 : ¬ 3 ∣ z := by
    intro ht
    rw [mul_right_comm] at hd
    exact simple_three hj h5 ((dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl 3) ht) x).trans hd)
  have xd := double_residue hj h5 (((dvd_mul_left x 3).trans (dvd_mul_right _ z)).trans hd) hx3
  have zd := double_residue hj h5 ((dvd_mul_left z _).trans hd) hz3
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ x by omega)).mp xd
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ z by omega)).mp zd
  have hv1 : 1 ≤ v := by by_contra! h; rw [show v=0 by omega,mul_zero] at hv; omega
  have hw1 : 1 ≤ w := by by_contra! h; rw [show w=0 by omega,mul_zero] at hw; omega
  have hlarge : 3 ≤ v ∨ 3 ≤ w := by
    by_contra! hh
    obtain ⟨i,hi⟩ := hj.odd_of_ne_two (by omega)
    rcases (show v=1 ∨ v=2 by omega) with h|h <;> rw [h] at hv <;>
      rcases (show w=1 ∨ w=2 by omega) with hh|hh <;> rw [hh] at hw <;> omega
  have xv := Nat.mul_le_mul_left (2*j) hv1
  have zw := Nat.mul_le_mul_left (2*j) hw1
  rcases hlarge with h|h
  · have h' := Nat.mul_le_mul_left (2*j) h
    rw [mul_right_comm]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  · have h' := Nat.mul_le_mul_left (2*j) h
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

/-- A prime exponent and an earlier term divisible by eight force a
quadratic lower bound on the multiplier at p−1. -/
theorem pair {p b j k : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hj : a p = 4^j) (hj' : j.Prime)
    (hk : a (p-1) = k*a b) (h8 : 8 ∣ a (b-1)) :
    3*(2*j+1)*(6*j+1) ≤ k ∧
    3*(2*j+1)*(6*j+1)*a b ≤ A211384Research.envelope b b := by
  have hr := (A211384Research.candidate hp (by omega) he hj).2.1
  have hl := A211384Floor.exponent hp hr hj
  have hu := OMA.A211384.prime_increment p (by omega) hp
  have hv := OMA.A211384.prime_increment b hb3 hb
  have hd : k ∣ 4^j-1 := by rw [← hj,hu,Nat.add_sub_cancel,hk]; exact dvd_mul_right ..
  have h3 : 3 ∣ k := by
    have h6 := (A211384Layers.prime_cofactor hp hb hb3 he hj hk hj' (by omega)).2.1
    exact (h6.dvd_iff (show 3 ∣ 6*j from dvd_mul_of_dvd_left (by decide) _)).mpr dvd_rfl
  have h7 : k%8=7 := by
    have h16 : 16 ∣ 4^j := Nat.pow_dvd_pow 4 (show 2 ≤ j by omega)
    rw [← hj,hu,hk,hv,mul_add,mul_one] at h16
    have := dvd_mul_of_dvd_right h8 k
    omega
  have hs := size hj' (by omega) hd h7 h3
  have hm := A211384Research.envelope_bound b b (by omega)
  rw [show b+b=p-1 by omega,hk] at hm
  exact ⟨hs,(Nat.mul_le_mul_right _ hs).trans hm⟩

end A211384Signs
