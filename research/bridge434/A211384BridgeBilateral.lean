import A211384BridgeEarly
import A211384ABCBilateral

/-!
# New primes of exact multiplicity six on both sides

A large product occurs separately in each adjacent term. On the
predecessor side the prime must enter at a definite rounding step.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 A211384ABC A211384Research Filter Finset
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 30000

private theorem select_six {T S H U Z n : ℕ} (hs : 0<S) (hz : 0<Z)
    (hm : H^46 < sixthProduct T S U ^ 100) (hn : (4^n*Z)^100 ≤ H^46) :
    ∃ r : ℕ, n < r ∧ r.Prime ∧ ¬ r ∣ S ∧ ¬ r ∣ Z ∧ r ∣ U ∧ T.factorization r = 6 := by
  by_contra! hno
  have hd : sixthProduct T S U ∣ primorial n * Z := by
    apply dvd_trans _ (Nat.prod_primeFactors_dvd _)
    apply Finset.prod_dvd_prod_of_subset
    intro r hr
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hr
    have hp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp h₁).1
    have ho : ¬r ∣ S := fun h => (mem_sdiff.mp h₁).2 (Nat.mem_primeFactors.mpr ⟨hp,h,hs.ne'⟩)
    refine Nat.mem_primeFactors.mpr ⟨hp,?_,(Nat.mul_pos (primorial_pos n) hz).ne'⟩
    by_cases h₀ : r ≤ n
    · exact dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr h₀) _
    by_cases h₄ : r ∣ Z
    · exact dvd_mul_of_dvd_right h₄ _
    exact (hno r (by omega) hp ho h₄ h₂ h₃).elim
  have hb := (Nat.le_of_dvd (Nat.mul_pos (primorial_pos n) hz) hd).trans
    (Nat.mul_le_mul_right _ (primorial_le_four_pow n))
  exact hm.not_ge ((Nat.pow_le_pow_left hb _).trans hn)

theorem bilateral_source :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      let X := a p
      let Y := a (p-1)
      let A := a (p^2)
      let B := a (p^2-1)
      ∀ H : ℕ, A = X*(Y*H+1) →
        A < mass (A*B) (X*Y) 5 ^ 20000 ∨
        (H^46 < sixthProduct (A*B) (X*Y) (Y*H+1)^100 ∧
         H^46 < sixthProduct (A*B) (X*Y) (X*H+1)^100 ∧
         ∀ n Z : ℕ, 0<Z → (4^n*Z)^100 ≤ H^46 →
           ∃ r s : ℕ, n < r ∧ n < s ∧ r.Prime ∧ s.Prime ∧ r ≠ s ∧
             ¬r ∣ X*Y ∧ ¬s ∣ X*Y ∧ ¬r ∣ Z ∧ ¬s ∣ Z ∧
             (A*B).factorization r = 6 ∧ (A*B).factorization s = 6 ∧
             r ∣ Y*H+1 ∧ s ∣ X*H+1 ∧
             ∃ d ∈ A211384LowMass.eligible p,
               s ∣ A211384LowMass.round d ∧ ¬s ∣ A211384LowMass.before (p^2-1) d ∧
               n * modulus d ≤ a (d-1)) := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [early,
    h.eventually (eventually_ge_atTop (heightThreshold (1/20000) : ℝ)),
    h.eventually (eventually_ge_atTop (50000*L 2)),eventually_ge_atTop 3]
    with p he ht hl hp₀ hp hu X Y A B H ha
  by_cases hm : A < mass (A*B) (X*Y) 5 ^ 20000
  · exact Or.inl hm
  obtain ⟨_,_,_,_,_,hw⟩ := ((he hp hu H ha).resolve_left hm).twist
  have hx : X = Y+1 := OMA.A211384.prime_increment p hp₀ hp
  have hy : 0 < Y := pos _ (by omega)
  have hX : 0 < X := pos _ hp.pos
  have hb : B = Y*(X*H+1) := by
    apply Nat.add_right_cancel (m:=1)
    calc
      B+1 = A := hu.symm
      _ = Y*(X*H+1)+1 := by rw [ha,hx];ring
  have h₀ : L p ≤ L X := lmono hp.pos (increasing.id_le p)
  obtain ⟨h₁,h₂⟩ := bilateral hx hy hw.hh ha hb (ht.trans h₀) (hl.trans h₀) hm
  refine .inr ⟨h₁,h₂,?_⟩
  intro n Z hz hn
  obtain ⟨r,hr,hpr,hr₁,hr₂,hr₃,hr₄⟩ := select_six (Nat.mul_pos hX hy) hz h₁ hn
  obtain ⟨s,hs,hps,hs₁,hs₂,hs₃,hs₄⟩ := select_six (Nat.mul_pos hX hy) hz h₂ hn
  have hA : r ∣ A := by rw [ha];exact dvd_mul_of_dvd_right hr₃ _
  have hB : s ∣ B := by rw [hb];exact dvd_mul_of_dvd_right hs₃ _
  have hrs : r ≠ s := by
    rintro rfl
    rw [show A=B+1 from hu] at hA
    exact hpr.not_dvd_one ((Nat.dvd_add_right hB).mp hA)
  obtain ⟨d,hd,h₃,h₄⟩ := A211384LowMass.first hp hp₀ hps hB
    (fun h => hs₁ (dvd_mul_of_dvd_right h _))
  refine ⟨r,s,hr,hs,hpr,hps,hrs,hr₁,hs₁,hr₂,hs₂,hr₄,hs₄,hr₃,hs₃,d,hd,h₃,h₄,?_⟩
  have h₅ := Nat.le_of_dvd (show 0 < A211384LowMass.round d from Nat.succ_pos _) h₃
  unfold A211384LowMass.round at h₅
  exact (Nat.mul_le_mul_right _ (Nat.le_of_succ_le_succ (hs.trans_le h₅))).trans
    (Nat.div_mul_le_self _ _)

#print axioms bilateral_source

end A211384Bridge
