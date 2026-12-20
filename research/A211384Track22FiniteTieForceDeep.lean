import A211384Track22FiniteTieForceUniform

/-!
# The source index, its multiplier and its quotient all grow without a support condition
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieDeep (d b w : Nat) :=
  ∃ p x i, d=p*x ∧ TieLeast p d ∧ TieLargeMod p x b i ∧
    w<Q p i ∧ x≤(3*i)^12 ∧ d≤(3*i)^24 ∧ ¬a (p*i)∣tieCommon p x*a x

theorem tie_deep_uniform (b c k w : Nat) (hb : 3≤b) :
    ∃ r, ∀ n d u v, Prior n → r≤d → d≤2*u → 5*d≤6*v → v<n →
      a u*a v<c*d^k*modulus d → TieDeep d b w := by
  obtain ⟨r,hr⟩ := tie_force_uniform (Nat.factorial b) c k (Nat.factorial_pos _)
  obtain ⟨s,hs⟩ := uniform_quotients w
  refine ⟨r+((3*(s+1))^12)^2+2,?_⟩
  intro n d u v h hd hu hv hn hc
  obtain ⟨p,x,rfl,hp⟩ := tie_least_exists (by omega : 1<d)
  obtain ⟨i,hi,he,hg⟩ := hr n p x u v h hp (by omega) hu hv hn hc
  obtain ⟨j,hj,hj'⟩ := hi.delete
  obtain ⟨t,ht,ht',hh⟩ := hj
  have hl := hp.2 t ⟨ht,Nat.dvd_mul_left_of_dvd ⟨j,hh⟩ _⟩
  have hx : 0<x := Nat.pos_of_mul_pos_left (by omega : 0<p*x)
  have hp' := hp.1.large
  have hm := Nat.le_mul_of_pos_right t (Nat.pos_of_mul_pos_left (by omega : 0<t*j))
  have ha := Nat.mul_le_mul (by omega : p≤(3*i)^12) he
  rw [←Nat.pow_add] at ha
  have hi' : s+1< i := by
    by_contra! hi'
    have hh' := Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hi') 24
    rw [←Nat.pow_mul,show 12*2=24 by decide] at hd
    exact Nat.not_lt_of_ge (Nat.le_trans ha hh') (by omega)
  have hv' := hi.contributes hp' (by omega) hh hj' hb (by omega)
  have ht := hv'.2.2.1
  have hh' := Nat.mul_le_mul_right i hp'
  have hs' := Nat.mul_le_mul_right x hp'
  exact ⟨p,x,i,rfl,hp,hv',hs n _ _ h hp' (by omega) (by omega),he,ha,hg⟩

theorem tie_deep_descent (b w : Nat) (hb : 3≤b) :
    ∃ r, ∀ p q d, Peak p q d → r≤d → ¬Nat.Prime d →
      (test p q d).oneSided (a (d-1)+2) → a (d-1)<2*(slots p q d+1) →
      ¬TieDeep d b w → FailedComposite p q d ∧ Earlier (p*q*d) := by
  obtain ⟨r,hr⟩ := tie_deep_uniform b 1 0 w hb
  refine ⟨r+27,?_⟩
  intro p q d h hd hc hs hh he
  have hn := Nat.le_mul_of_pos_left d (Nat.mul_pos
    (by have := h.pair.left.large;omega : 0<p) (by have := h.pair.right.large;omega : 0<q))
  apply h.test_descent (by omega) hc
  intro hf
  have ht := h.modulus_square_high (by omega) hs hf hh
  apply he
  apply hr _ d (d-1) (d-1) h.before (by omega) (by omega) (by omega) (by omega)
  simpa [Nat.pow_two] using ht

end A211384Rounding
#print axioms A211384Rounding.tie_deep_uniform
#print axioms A211384Rounding.tie_deep_descent
