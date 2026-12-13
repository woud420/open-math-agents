import A211384BridgeBilateral

/-!
# Tracing the six copies of a new predecessor prime

The valuation of the LCM is a maximum. Following a maximizing
proper divisor at each step finds a single divisibility chain
accounting for every copy. At each marked step the rounding
multiplier alone supplies the recorded positive exponent.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
open A211384Research Finset
set_option maxHeartbeats 1800000

theorem lcm_attained {s : Finset ℕ} {r : ℕ}
    (hp : ∀ i ∈ s, 0 < a i) :
    (s.lcm a).factorization r = 0 ∨
    ∃ i ∈ s, (s.lcm a).factorization r = (a i).factorization r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp' : ∀ j ∈ s, 0 < a j := fun j hj => hp j (mem_insert_of_mem hj)
    have hs : s.lcm a ≠ 0 := by
      rw [Ne,Finset.lcm_eq_zero_iff]
      rintro ⟨j,hj,h⟩
      exact (hp' j hj).ne' h
    rw [Finset.lcm_insert]
    change (Nat.lcm (a i) (s.lcm a)).factorization r = 0 ∨
      ∃ j ∈ insert i s, (Nat.lcm (a i) (s.lcm a)).factorization r = (a j).factorization r
    rw [Nat.factorization_lcm (hp i (mem_insert_self ..)).ne' hs,Finsupp.sup_apply]
    rcases le_total ((s.lcm a).factorization r) ((a i).factorization r) with h|h
    · exact .inr ⟨i,mem_insert_self ..,sup_eq_left.mpr h⟩
    rw [sup_eq_right.mpr h]
    rcases ih hp' with h'|⟨j,hj,h'⟩
    · exact .inl h'
    · exact .inr ⟨j,mem_insert_of_mem hj,h'⟩

def copies (r d : ℕ) := (A211384LowMass.round d).factorization r

def Record (N r : ℕ) (s : Finset ℕ) : Prop :=
  (∀ d ∈ s, 3 ≤ d ∧ d ∣ N ∧ 0 < copies r d) ∧
  (∀ d ∈ s, ∀ e ∈ s, d < e → d ∣ e)

theorem record {N r : ℕ} (hn : 0<N) (hr : r.Prime) (ht : r ≠ 3) :
    ∃ s : Finset ℕ, Record N r s ∧ ∑ d ∈ s, copies r d = (a N).factorization r := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
  by_cases h : 3 ≤ N
  · have hz (i : ℕ) (hi : i ∈ N.properDivisors) : 0<a i :=
      pos i (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hi).1 hn)
    have hm : modulus N ≠ 0 := by
      rw [modulus,Ne,Finset.lcm_eq_zero_iff]
      rintro ⟨j,hj,hh⟩
      exact (hz j hj).ne' hh
    have he : (a N).factorization r = copies r N + (modulus N).factorization r := by
      rw [show a N = A211384LowMass.round N * modulus N from recurrence N h,
        Nat.factorization_mul (show A211384LowMass.round N ≠ 0 from Nat.succ_ne_zero _) hm,Finsupp.add_apply]
      rfl
    have h₁ : ∃ s : Finset ℕ, Record N r s ∧ (∀ i ∈ s, i<N) ∧
        ∑ d ∈ s, copies r d = (modulus N).factorization r := by
      rcases lcm_attained (r:=r) hz with h₀|⟨i,hi,h₀⟩
      · exact ⟨∅,by simp [Record],by simp,by rw [sum_empty];exact h₀.symm⟩
      obtain ⟨hd,hi'⟩ := Nat.mem_properDivisors.mp hi
      obtain ⟨s,⟨hs,hc⟩,he'⟩ := ih i hi' (Nat.pos_of_dvd_of_pos hd hn)
      refine ⟨s,⟨?_,hc⟩,?_,he'.trans h₀.symm⟩
      · intro d hd'
        obtain ⟨h₂,h₃,h₄⟩ := hs d hd'
        exact ⟨h₂,h₃.trans hd,h₄⟩
      · intro j hj
        exact (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd hn) (hs j hj).2.1).trans_lt hi'
    obtain ⟨s,hs,hlt,hsum⟩ := h₁
    by_cases hc : copies r N=0
    · exact ⟨s,hs,by rw [he,hc,zero_add,hsum]⟩
    have hne : N ∉ s := fun h => (lt_irrefl _ (hlt _ h))
    refine ⟨insert N s,⟨?_,?_⟩,by rw [sum_insert hne,hsum,he]⟩
    · intro d hd
      rcases mem_insert.mp hd with rfl|hd'
      · exact ⟨h,dvd_refl _,Nat.pos_of_ne_zero hc⟩
      · exact hs.1 d hd'
    · intro d hd e he' hde
      rcases mem_insert.mp he' with rfl|he''
      · exact (hs.1 d ((mem_insert.mp hd).resolve_left (ne_of_lt hde))).2.1
      rcases mem_insert.mp hd with rfl|hd'
      · exact ((hlt e he'').not_ge hde.le).elim
      · exact hs.2 d hd' e he'' hde
  · refine ⟨∅,by simp [Record],?_⟩
    rw [sum_empty]
    symm
    apply Nat.factorization_eq_zero_of_not_dvd
    interval_cases N
    · exact hr.not_dvd_one
    · exact fun h => ht ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h)

theorem chain {p r : ℕ} (hp : p.Prime) (hp₀ : 3 ≤ p)
    (hu : a (p^2)=a (p^2-1)+1)
    (hr : r.Prime) (hd : r ∣ a (p^2-1)) (ho : ¬r ∣ a (p-1))
    (he : (a (p^2)*a (p^2-1)).factorization r = 6) :
    ∃ s : Finset ℕ, Record (p^2-1) r s ∧ s ⊆ A211384LowMass.eligible p ∧
      (∑ d ∈ s, copies r d) = 6 ∧
      (∀ d ∈ s, (r^copies r d-1)*modulus d ≤ a (d-1)) ∧
      ∀ d ∈ s, ∀ e ∈ s, d<e → 2*d ≤ e := by
  have h₀ : 0<p^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt (by decide))
  have h₂ : 2 ∣ p-1 := by
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
    omega
  have ht : r ≠ 3 := fun h => ho (h.symm ▸
    (show 3 ∣ a (p-1) from (show 3 ∣ a 2 by decide).trans (term_dvd h₂)))
  have ha : ¬r ∣ a (p^2) := by
    rw [hu]
    exact fun h => hr.not_dvd_one ((Nat.dvd_add_right hd).mp h)
  rw [Nat.factorization_mul (pos _ (pow_pos hp.pos 2)).ne' (pos _ h₀).ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd ha,zero_add] at he
  obtain ⟨s,hs,h⟩ := record h₀ hr ht
  refine ⟨s,hs,?_,h.trans he,?_,?_⟩
  · intro d hmem
    obtain ⟨hd₀,hdiv,hpos⟩ := hs.1 d hmem
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv,h₀.ne'⟩,hd₀,?_⟩
    intro hdp
    have hr₀ : r ∣ A211384LowMass.round d := by
      by_contra hn
      rw [copies,Nat.factorization_eq_zero_of_not_dvd hn] at hpos
      omega
    exact ho (hr₀.trans ((A211384LowMass.round_dvd hd₀).trans (term_dvd hdp)))
  · intro d _
    have hz : 0 < A211384LowMass.round d := Nat.succ_pos _
    have h₁ := Nat.le_of_dvd hz (show r^copies r d ∣ A211384LowMass.round d from
      (hr.pow_dvd_iff_le_factorization hz.ne').mpr le_rfl)
    unfold A211384LowMass.round at h₁
    exact (Nat.mul_le_mul_right _ (Nat.sub_le_iff_le_add.mpr h₁)).trans
      (Nat.div_mul_le_self _ _)
  · intro d hd e he hlt
    obtain ⟨k,hk⟩ := hs.2 d hd e he hlt
    have hk' : 2≤k := by
      by_contra! hn
      interval_cases k <;> simp_all only [mul_zero,mul_one] <;> omega
    rw [hk,mul_comm 2]
    exact Nat.mul_le_mul_left d hk'

#print axioms record
#print axioms chain

end A211384Bridge
