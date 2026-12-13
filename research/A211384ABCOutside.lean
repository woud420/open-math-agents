import A211384ABCFresh

/-!
# A prime of bounded multiplicity outside the earlier pair

Combine the modulus 216 with the two applications of abc. If X is not
1 modulo 54, the exceptional exact square disappears. In that case,
for large p a prime outside XY occurs in AB with exponent at most 15.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

private theorem cubic {Y H q : ℕ} (hq : 0 < q)
    (h : q ∣ Y*((Y+1)*H+1)) (hc : q ∣ Y^3) :
    H+1 ≡ Y [MOD q / q.gcd Y] := by
  apply Nat.ModEq.cancel_left_div_gcd hq
  have h₀ := (dvd_mul_of_dvd_right h Y).modEq_zero_nat
  have h₁ := (dvd_mul_of_dvd_left hc H).modEq_zero_nat
  have h₂ : Y*(Y*((Y+1)*H+1)) + Y*(H+1) =
      Y^3*H + Y*((Y+1)*H+1) + Y*Y := by ring
  exact Nat.ModEq.add_left_cancel (h₀.trans (h₁.add h.modEq_zero_nat).symm)
    (by rw [h₂])

private theorem twenty_four {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    24 ∣ p^2-1 := by
  have h2 : ¬ 2 ∣ p := by
    intro hh
    rcases (Nat.dvd_prime hp).mp hh with h|h <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro hh
    rcases (Nat.dvd_prime hp).mp hh with h|h <;> omega
  have table : ∀ i : Fin 24, ¬ 2 ∣ i.val → ¬ 3 ∣ i.val → i.val^2 % 24 = 1 := by decide
  have ht : p^2 % 24 = 1 := by
    rw [Nat.pow_mod]
    exact table ⟨p%24, by omega⟩ (by change ¬ 2 ∣ p%24; omega)
      (by change ¬ 3 ∣ p%24; omega)
  omega

private theorem forced {p H : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1)) :
    6 ∣ a (p-1) ∧ 216 ∣ a (p^2-1) ∧
    H+2 ≡ a p [MOD 216 / Nat.gcd 216 (a (p-1))] := by
  have ht : 216 ∣ a (p^2-1) :=
    (show 216 ∣ a 24 by decide +kernel).trans (term_dvd (twenty_four hp hp5))
  have hx := OMA.A211384.prime_increment p (by omega) hp
  have he : 2 ∣ p-1 := by
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
    omega
  have h3 := (show 3 ∣ a 2 by decide).trans (term_dvd he)
  have h2 : 2 ∣ a (p-1) := by
    have ht' := (show 2 ∣ 216 by decide).trans ht
    rw [hb] at ht'
    rcases Nat.prime_two.dvd_mul.mp ht' with h|h
    · exact h
    by_contra hn
    have h' := dvd_mul_of_dvd_left (show 2 ∣ a p by omega) H
    omega
  have h6 : 6 ∣ a (p-1) := by omega
  refine ⟨h6,ht,?_⟩
  rw [hb,hx] at ht
  have hc := cubic (by decide : 0 < 216) ht (by
    simpa using pow_dvd_pow_of_dvd h6 3)
  rw [hx,show H+2=H+1+1 by omega]
  exact hc.add (Nat.ModEq.refl 1)

theorem residues {p H : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1)) :
    (a p % 54 = 1 ∨ H % 3 = 2) ∧
    (a p % 8 = 1 ∨ Odd H) ∧
    (H % 6 = 0 ∨ H % 6 = 4 → a p % 216 = 1) := by
  obtain ⟨h6,ht,_⟩ := forced hp hp5 hb
  have hx := OMA.A211384.prime_increment p (by omega) hp
  rw [hb] at ht
  have hh : a p*H+1 ≡ H+1 [MOD 6] := by
    have hm : a p ≡ 1 [MOD 6] := by rw [hx]; exact h6.modEq_zero_nat.add (Nat.ModEq.refl 1)
    simpa using (hm.mul_right H).add (Nat.ModEq.refl 1)
  have h3 : a p % 54 = 1 ∨ H % 3 = 2 := by
    by_cases hh' : 3 ∣ H+1
    · right; omega
    have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr
      (fun h => hh' ((hh.dvd_iff (by decide : 3 ∣ 6)).mp h))).pow_left 3
    have h27 : 27 ∣ a (p-1) := hc.dvd_of_dvd_mul_right
      ((show 3^3 ∣ 216 by decide).trans ht)
    left; omega
  have h2 : a p % 8 = 1 ∨ Odd H := by
    by_cases hh' : 2 ∣ H+1
    · right; rw [Nat.odd_iff]; omega
    have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hh' ((hh.dvd_iff (by decide : 2 ∣ 6)).mp h))).pow_left 3
    have h8 : 8 ∣ a (p-1) := hc.dvd_of_dvd_mul_right
      ((show 2^3 ∣ 216 by decide).trans ht)
    left; omega
  refine ⟨h3,h2,?_⟩
  rw [Nat.odd_iff] at h2
  omega

open Finset

def outside (T S : ℕ) : Finset ℕ := T.primeFactors \ S.primeFactors

theorem gain_eq {A B X Y : ℕ} (ht : 0 < A*B) (hd : X*Y ∣ A*B) :
    gain A B X Y = L (∏ r ∈ outside (A*B) (X*Y), r) := by
  have hs := Nat.pos_of_dvd_of_pos hd ht
  let N := ∏ r ∈ outside (A*B) (X*Y), r
  have he : N * radical (X*Y) = radical (A*B) :=
    Finset.prod_sdiff (f:=id) (Nat.primeFactors_mono hd ht.ne')
  have hn := Nat.pos_of_mul_pos_right (show 0 < N * radical (X*Y) by rw [he]; exact rad_pos ht)
  unfold gain
  rw [← he,lmul hn (rad_pos hs),add_sub_cancel_right]

theorem small_multiplicity {A B X Y : ℕ} (hb : 0 < B) (ha : A = B+1)
    (hd : X*Y ∣ A*B) (hg : L A < 8 * gain A B X Y) :
    ∃ r : ℕ, r.Prime ∧ ¬ r ∣ X*Y ∧ 0 < (A*B).factorization r ∧
      (A*B).factorization r ≤ 15 := by
  have ha₀ : 0 < A := by omega
  have ht := Nat.mul_pos ha₀ hb
  have hs := Nat.pos_of_dvd_of_pos hd ht
  rw [gain_eq ht hd] at hg
  let T := outside (A*B) (X*Y)
  let N := ∏ r ∈ T, r
  have hT : T ⊆ (A*B).primeFactors := sdiff_subset
  have hp (r : ℕ) (hr : r ∈ T) := Nat.prime_of_mem_primeFactors (hT hr)
  have hn : 0 < N := prod_pos (fun r hr => (hp r hr).pos)
  by_contra! h
  have hlo : N^16 ≤ A*B := by
    have he : ∏ r ∈ (A*B).primeFactors, r^((A*B).factorization r) = A*B :=
      Nat.prod_factorization_pow_eq_self ht.ne'
    unfold N
    rw [← Finset.prod_pow]
    calc
      _ ≤ ∏ r ∈ T, r^((A*B).factorization r) := by
        refine prod_le_prod ?_
        intro r hr
        have hne : ¬ r ∣ X*Y := fun hd' =>
          (mem_sdiff.mp hr).2 (Nat.mem_primeFactors.mpr ⟨hp r hr,hd',hs.ne'⟩)
        have hf := (hp r hr).factorization_pos_of_dvd ht.ne' (Nat.dvd_of_mem_primeFactors (hT hr))
        exact Nat.pow_le_pow_right (hp r hr).pos (h r (hp r hr) hne hf)
      _ ≤ ∏ r ∈ (A*B).primeFactors, r^((A*B).factorization r) := by
        apply prod_le_prod_of_subset_of_one_le hT
        intro r hr _
        exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hr).pos
      _ = _ := he
  have hl := lmono (pow_pos hn 16) hlo
  rw [lpow,lmul ha₀ hb] at hl
  norm_num at hl
  change L A < 8*L N at hg
  linarith only [hg,hl,lmono hb (show B ≤ A by omega)]

open Filter in
theorem eventually_outside :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      a p % 54 ≠ 1 →
      ∃ H : ℕ, H % 3 = 2 ∧ a (p^2) = a p*(a (p-1)*H+1) ∧
        ∃ r : ℕ, r.Prime ∧ ¬ r ∣ a p*a (p-1) ∧
          0 < (a (p^2)*a (p^2-1)).factorization r ∧
          (a (p^2)*a (p^2-1)).factorization r ≤ 15 := by
  filter_upwards [eventually_square,eventually_ge_atTop 5] with p h hp5 hp hu hn
  have hp3 : 3 ≤ p := by omega
  obtain ⟨H,hH,ha,hb⟩ := split_square hp hp3 hu
  have hh := (residues hp hp5 hb).1.resolve_left hn
  have hx := OMA.A211384.prime_increment _ hp3 hp
  have hn' : a (p^2) ≠ (a p)^2 := by
    rw [ha,sq (a p)]
    intro he
    have h₀ := Nat.eq_of_mul_eq_mul_left (pos _ hp.pos) he
    have h₁ := Nat.mul_le_mul_left (a (p-1)) (show 2 ≤ H by omega)
    have h₂ := pos (p-1) (by omega)
    omega
  have hp2 : 1 < p^2 := by nlinarith
  refine ⟨H,hh,ha,small_multiplicity (pos _ (by omega : 0 < p^2-1)) hu ?_ ((h hp hu).resolve_left hn')⟩
  rw [ha,hb]
  exact Nat.mul_dvd_mul (dvd_mul_right ..) (dvd_mul_right ..)

end A211384ABC
