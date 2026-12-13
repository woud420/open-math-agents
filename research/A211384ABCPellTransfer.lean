import A211384ABCPell

/-!
# Moving the simple-prime estimate into the original predecessor

For FJ = cʲ D V', every prime of F outside gcd(F,J) has the same
multiplicity in FJ as in F. At multiplicity one it therefore divides
either cD or the simple-prime part of V'. No loss proportional to
the exponent j is needed.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Finset

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 70000

private theorem transfer_mem {T r k : ℕ} :
    r ∈ light T 1 k ↔ r ∈ T.primeFactors ∧ T.factorization r ≤ k := by
  simp [light,outside]

theorem transfer_mass {F J c D W : ℕ} (hf : 0<F) (hj : 0<J) (hc : 0<c) (hd : 0<D)
    (hw : 0<W) {j : ℕ} (he : c^j*D*W=F*J) (k : ℕ) :
    mass F 1 k ∣ mass W 1 k * (c*D*F.gcd J) := by
  let s := light F 1 k
  let t := s.filter fun r => r ∣ c*D*F.gcd J
  have ht := Nat.mul_pos (Nat.mul_pos hc hd) (Nat.gcd_pos_of_pos_left J hf)
  have h₀ : t ⊆ (c*D*F.gcd J).primeFactors := by
    intro r hr
    obtain ⟨hr',hr''⟩ := mem_filter.mp hr
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors (transfer_mem.mp hr').1,hr'',ht.ne'⟩
  have h₁ : s \ t ⊆ light W 1 k := by
    intro r hr
    obtain ⟨hr',hr''⟩ := mem_sdiff.mp hr
    have hn : ¬r ∣ c*D*F.gcd J := fun h => hr'' (mem_filter.mpr ⟨hr',h⟩)
    obtain ⟨hpr,hk⟩ := transfer_mem.mp hr'
    obtain ⟨hp,hdiv,_⟩ := Nat.mem_primeFactors.mp hpr
    have hn₁ : ¬r ∣ J := fun h => hn (dvd_mul_of_dvd_right (Nat.dvd_gcd hdiv h) _)
    have hn₂ : ¬r ∣ c^j*D := by
      intro h
      apply hn
      apply dvd_mul_of_dvd_left
      rcases hp.dvd_mul.mp h with hc'|hd'
      · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hc') _
      exact dvd_mul_of_dvd_right hd' _
    have h₂ : r ∣ W := (hp.dvd_mul.mp (show r ∣ c^j*D*W by
      rw [he]; exact dvd_mul_of_dvd_left hdiv J)).resolve_left hn₂
    have h₃ := congrArg (fun n : ℕ => n.factorization r) he
    rw [Nat.factorization_mul (Nat.mul_pos (pow_pos hc _) hd).ne' hw.ne',
      Nat.factorization_mul hf.ne' hj.ne',Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn₁,Nat.factorization_eq_zero_of_not_dvd hn₂,
      zero_add,add_zero] at h₃
    exact transfer_mem.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,h₂,hw.ne'⟩,h₃.le.trans hk⟩
  have h₂ : mass F 1 k = (∏ r ∈ s \ t, r)*(∏ r ∈ t, r) :=
    (prod_sdiff (f:=id) (show t ⊆ s from filter_subset ..)).symm
  rw [h₂]
  exact Nat.mul_dvd_mul (prod_dvd_prod_of_subset _ _ id h₁)
    ((prod_dvd_prod_of_subset _ _ id h₀).trans (Nat.prod_primeFactors_dvd _))

theorem pell_transfer {X Y H A B W F J D U V G N P : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (hh : 2≤H) (hw : W=X*H+1)
    (ha : A=X*(Y*H+1)) (hb : B=Y*W)
    (hf : 0<F) (hj : 0<J) (hd : 0<D)
    (he : D*W=F*J) (hfj : F.gcd J ≤ P^4)
    (hd' : D≤P^4) (hh' : H≤P)
    (hu : 0<U) (hv : 0<V) (hn : 0<N) (hg : 0<G)
    (hpell : U*F^2+N = V*G^2)
    (hu' : U ≤ P^4) (hv' : V ≤ P^4) (hn' : N ≤ P^4)
    (ht : 2*(heightThreshold (1/1000) : ℝ) ≤ L (V*G^2)) :
    F^996 ≤ mass (A*B) (X*Y) 1 ^ 1000 * P^34000 := by
  have hw₀ : 0<W := by omega
  have h₀ := (pell_estimate hu hv hn hf hg hpell hu' hv' hn' ht).2
  have h₁ := transfer_mass hf hj (by decide : 0 < 1) hd hw₀ (j:=0) (by simpa using he) 1
  rw [one_mul] at h₁
  have h₂ := h₁.trans (Nat.mul_dvd_mul (mass_v_sharp hx hy hw ha hb 1) dvd_rfl)
  have h₃ := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (mass_pos ..) (Nat.succ_pos H))
    (Nat.mul_pos hd (Nat.gcd_pos_of_pos_left J hf))) h₂
  have h₄ : H+1 ≤ P^2 := by nlinarith
  have h₅ := h₃.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₄)
    (Nat.mul_le_mul hd' hfj))
  have h₆ : mass F 1 1 ≤ mass (A*B) (X*Y) 1 * P^10 := by
    convert h₅ using 1
    ring
  apply h₀.trans
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₆ 1000)).trans
  rw [mul_pow,← pow_mul,mul_assoc,← pow_add]

end A211384ABC

#print axioms A211384ABC.transfer_mass
#print axioms A211384ABC.pell_transfer
