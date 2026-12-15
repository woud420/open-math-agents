import A211384EdgePairCheck

/-!
# A prime factor above 772 in the prime-predecessor case
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Drop
open A211384GreedyTable.Fifth
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000

theorem passes_all {m s : ℕ} (hm : 13≤ m) (hp : (2*m-1).Prime)
    (ha : a (2*m)=2*a (2*m-1)+1) (hw : mult 2 (2*m-1)=3)
    (hv : mult 2 (2*m)=2) (hs : s∣m) (hl : s≤625000) :
    factor_passes s=true := by
  have h₀ := Nat.pos_of_dvd_of_pos hs (show 0< m by omega)
  obtain ⟨h₁,_,h₂,_⟩ := prime_restriction hm hp ha hw hv hs
  have h₃ := term_dvd (Nat.mul_dvd_mul_left 4 hs)
  rw [show 4*m=2*(2*m) by omega,mult_eq 2 (2*m),hv] at h₃
  have h₄ : ¬4∣a (4*s) := fun h => (show ¬4∣2*a (2*m) by omega) (h.trans h₃)
  rw [factor_passes,table_eq _ (by omega) (by omega), table_eq _ (by omega) (by omega)]
  simp only [Bool.and_eq_true,bne_iff_ne]
  omega

theorem product_ok {p q : ℕ} (hp : p∈candidates) (hq : q∈candidates)
    (hpq : factor_passes (p*q)=true) :
    p*q=295679 ∨ p*q=324851 ∨ p*q=358151 := by
  have h₀ := List.all_eq_true.mp (List.all_eq_true.mp small_products p hp) q hq
  simpa [hpq,or_assoc] using h₀

theorem product_set {p q : ℕ} (hp : p∈candidates) (hq : q∈candidates)
    (hpq : factor_passes (p*q)=true) :
    (p=457 ∧ q=647) ∨ (p=647 ∧ q=457) ∨ (p=563 ∧ q=577) ∨ (p=577 ∧ q=563) ∨ (p=557 ∧ q=643) ∨ (p=643 ∧ q=557) := by
  have h : (candidates.all fun p => candidates.all fun q =>
      (!(p*q==295679 || p*q==324851 || p*q==358151) || (p==457 && q==647) ||
       (p==647 && q==457) || (p==563 && q==577) || (p==577 && q==563) || (p==557 && q==643) || (p==643 && q==557)))=true :=
    by decide +kernel
  have h₀ := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  rcases product_ok hp hq hpq with h₁|h₁|h₁ <;>
    simp only [h₁,beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true] at h₀ <;>
    norm_num at h₀ <;> tauto

theorem prime_large {m : ℕ} (hm : 14≤ m) (hp : (2*m-1).Prime)
    (ha : a (2*m)=2*a (2*m-1)+1) (hM : a (2*m)=M (2*m))
    (hw : mult 2 (2*m-1)=3) (hv : mult 2 (2*m)=2) : Large 772 m := by
  apply large_iff.mpr
  intro h
  have h₀ (p : ℕ) (hr : p.Prime) (hd : p∣m) : p∈candidates :=
    small_primes ⟨p,Nat.lt_succ_of_le (h p hr hd)⟩ hr (passes_all (by omega) hp ha hw hv hd
      ((h p hr hd).trans (by decide)))
  have h₁ (p q : ℕ) (hr : p.Prime) (hr' : q.Prime) (hd : p*q∣m) :
      (p=457 ∧ q=647) ∨ (p=647 ∧ q=457) ∨ (p=563 ∧ q=577) ∨ (p=577 ∧ q=563) ∨ (p=557 ∧ q=643) ∨ (p=643 ∧ q=557) := by
    have hp' := (dvd_mul_right p q).trans hd
    have hq' := (dvd_mul_left q p).trans hd
    exact product_set (h₀ p hr hp') (h₀ q hr' hq') (passes_all (by omega) hp ha hw hv hd
      ((Nat.mul_le_mul (h p hr hp') (h q hr' hq')).trans (by decide)))
  obtain ⟨p,hr,s,hs⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
  have hs' : s≠1 := by
    rintro rfl
    rw [mul_one] at hs
    exact power_pair (i:=1) (j:=1) hm hr hp (by simpa) (pow_one _).symm ha hM
  obtain ⟨q,hr',t,ht⟩ := Nat.exists_prime_and_dvd hs'
  have h₂ : m=p*q*t := by rw [hs,ht,mul_assoc]
  have h₃ := h₁ p q hr hr' (by rw [h₂];exact dvd_mul_right ..)
  by_cases h₄ : t=1
  · rw [h₄,mul_one] at h₂
    have h₅ := (prime_nine (by omega) hp ha hw).1
    rcases h₃ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  obtain ⟨r,hr'',u,hu⟩ := Nat.exists_prime_and_dvd h₄
  have h₅ := h₁ p r hr hr'' (by rw [h₂,hu];exact ⟨q*u,by ring⟩)
  have h₆ := h₁ q r hr' hr'' (by rw [h₂,hu];exact ⟨p*u,by ring⟩)
  omega

#print axioms prime_large
end A211384Edge
