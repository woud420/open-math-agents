import A211384Track22FiniteTieFreeTwo

/-!
# A near product of two prime powers at the least prime forces descent
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_large_cofactor (c k m : Nat) :
    ∃ w, ∀ n p x u v y, Prior n → TieLeast p (p*x) → w≤p*x → p*x≤2*u →
      5*(p*x)≤6*v → v<n → a u*a v<c*(p*x)^k*modulus (p*x) →
      0<y → y^8≤p*x → ∀ r s i j z, IsPrime r → IsPrime s →
        K p x=r^i*(s^j*z) → (p*x)^m*a y<z := by
  obtain ⟨w,hw⟩ := tie_early_quotient c k m
  refine ⟨w+1,?_⟩
  intro n p x u v y h hp hd hu hv hn hc hy he r s i j z hr hs hz
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<p*x)
  have hk := pitch_pos hp.1.large hx
  have hz' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (by rw [←hz];exact hk : 0<r^i*(s^j*z)))
  by_contra! ht
  have hh := hw n p x u v z y h hp (by omega) hu hv hn hc hy he hz' ht
  obtain ⟨t,k,ht,hh,hg,hd,hn⟩ := tie_excluded_two hk hz' hh r s
  exact hn (tie_reduce_prime ht hr hs hh hg hd hz)

theorem tie_large_cofactor_descent (m : Nat) :
    ∃ w, ∀ p q d, Peak p q d → w≤d → ¬Nat.Prime d →
      (test p q d).oneSided (a (d-1)+2) → a (d-1)<2*(slots p q d+1) →
      ∀ r x y s t i j z, d=r*x → TieLeast r d → 0<y → y^8≤d →
        IsPrime s → IsPrime t → Q r x=s^i*(t^j*z) → z≤d^m*a y →
        FailedComposite p q d ∧ Earlier (p*q*d) := by
  obtain ⟨w,hw⟩ := tie_large_cofactor 1 0 m
  refine ⟨w+27,?_⟩
  intro p q d h hd hc hs hh r x y s t i j z he hr hy hv ht hu hz hg
  have hn := Nat.le_mul_of_pos_left d (Nat.mul_pos
    (by have := h.pair.left.large;omega : 0<p) (by have := h.pair.right.large;omega : 0<q))
  apply h.test_descent (by omega) hc
  intro hf
  have ht' := h.modulus_square_high (by omega) hs hf hh
  obtain ⟨ha,_,_⟩ := h.step_resets (by omega) (by omega) hs hf
  subst d
  rw [reset_quotient ha] at hz
  apply Nat.not_lt_of_ge hg
  apply hw _ r x (r*x-1) (r*x-1) y h.before hr (by omega) (by omega) (by omega)
    (by omega) _ hy hv s t i j z ht hu hz
  simpa [Nat.pow_two] using ht'

end A211384Rounding
#print axioms A211384Rounding.tie_large_cofactor
#print axioms A211384Rounding.tie_large_cofactor_descent
