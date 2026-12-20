import A211384Track22FiniteTieSliceCrossResult

/-!
# The uniform triple obstruction at every high-slot peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_mod_triple_uniform (b c k : Nat) (hb : 3≤b) :
    ∃ w, ∀ n d u v, Prior n → w≤d → d≤2*u → 5*d≤6*v → v<n → (d-1≤v ∨ 2∣d) →
      a u*a v<c*d^k*modulus d → TieModTriple d b := by
  let j := (Nat.factorial b).log2+1
  obtain ⟨w,hw⟩ := ratio_four_uniform c k
  obtain ⟨t,ht⟩ := tie_gap_uniform (c*Nat.factorial b) (k+j)
  refine ⟨w+t+2,?_⟩
  intro n d u v h hd hu hv hn he hc
  have hs := hw n d u v h (by omega) hu hv hn hc
  have hr := ht n d h (by omega)
  obtain ⟨p,x,rfl,hp⟩ := tie_least_exists (by omega : 1<d)
  have hp' := hp.1.large
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<p*x)
  have h₁ := tie_chain_power hx (Nat.le_of_lt (Nat.lt_log2_self (n:=Nat.factorial b)))
  have h₂ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left x (by omega : 0<p)) j
  have h₃ := Nat.le_trans h₁ (Nat.mul_le_mul_left _ h₂)
  have h₄ := Nat.mul_le_mul_left (c*(p*x)^k) h₃
  rw [show c*(p*x)^k*(Nat.factorial b*(p*x)^j)=c*Nat.factorial b*(p*x)^(k+j)
    by rw [Nat.pow_add (p*x) k j];ac_rfl] at h₄
  obtain ⟨l,hl⟩ := tie_mod_minimal_exists hx p (Nat.factorial b)

  have he' : p*x-1≤v ∨ p=2 := by
    rcases he with he|he
    · exact .inl he
    have := hp.2 _ ⟨twoPrime,he⟩
    omega
  exact hl.triple hp hx hb (hl.third hp hx hs hu hv hn h (hr.weaken h₄)
    (Nat.factorial_pos _) hc he')

theorem tie_mod_triple_descent (b : Nat) (hb : 3≤b) :
    ∃ w, ∀ p q x, Peak p q x → w≤x → ¬Nat.Prime x →
      (test p q x).oneSided (a (x-1)+2) →
      a (x-1)<2*(slots p q x+1) → ¬TieModTriple x b →
      FailedComposite p q x ∧ Earlier (p*q*x) := by
  obtain ⟨w,hw⟩ := tie_mod_triple_uniform b 1 0 hb
  refine ⟨w+27,?_⟩
  intro p q x h hx hc hs hh he
  have hn := Nat.le_mul_of_pos_left x (Nat.mul_pos
    (by have := h.pair.left.large;omega : 0<p) (by have := h.pair.right.large;omega : 0<q))
  apply h.test_descent (by omega) hc
  intro hf
  have ht := h.modulus_square_high (by omega) hs hf hh
  apply he
  apply hw _ x (x-1) (x-1) h.before (by omega) (by omega) (by omega) (by omega)
  · exact .inl (Nat.le_refl _)
  simpa [Nat.pow_two] using ht

end A211384Rounding
#print axioms A211384Rounding.tie_mod_triple_uniform
#print axioms A211384Rounding.tie_mod_triple_descent
