import A211384Track22ActualShiftMain

/-!
# A second crossing at an eligible proper divisor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem replay_exit (hb : Prior (p*y)) (hp : IsPrime p) (hz : 1 < z)
    (hc : c ≤ Q p z) (hx : 3*z ≤ x) (hy : x < y) (hl : Q p x < c) :
    ∃ j, z < j ∧ Exit p x c j ∧ x < j + (if p=2 then 2 else 1)*z ∧
      ∀ u : ℕ, 0 < u → (p ≠ 2 ∨ ¬2 ∣ u) → p*(u*z) ≤ j →
        a (u*z) < a j-a (j-1) ∧ a (u*z) < modulus j := by
  obtain ⟨j,hj,g⟩ := exists_exit hz (by omega : z ≤ x) hc hl
  have hp' := hp.large
  have hv : Prior (p*x) := fun a b t i l r =>
    hb a b t i l (r.trans (Nat.mul_lt_mul_of_pos_left hy (by omega)))
  refine ⟨j,hj,g,g.bound hv hp hz hc hx,?_⟩
  intro u hu ho ht
  have hw := lt_index hp' (Nat.mul_pos hu (by omega : 0 < z))
  have hh := g.upto
  exact shifted_cost (by omega) (by omega) g.high (g.low _ le_rfl hh) ht
    (hc.trans (hb.scale hp hz hu ho (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))))

theorem Exit.replay (h : Exit p y c i) (hb : Prior (p*y)) (hp : IsPrime p)
    (hz : 1 < z) (hc : c ≤ Q p z) (hx : 3*z ≤ x)
    (hv : 1 < v) (ho : p ≠ 2 ∨ ¬2 ∣ v) (hi : i ≤ v*x) (hy : v*x < y)
    (hu : 0 < u) (hr : p ≠ 2 ∨ ¬2 ∣ u)
    (ht : p*(u*z) + (if p=2 then 2 else 1)*z ≤ x) :
    ∃ j, z < j ∧ Exit p x c j ∧ x < j + (if p=2 then 2 else 1)*z ∧
      a (u*z) < a j-a (j-1) ∧ a (u*z) < modulus j ∧ ¬j.Prime := by
  have hd := h.project hb hp (by omega : 1 < x) (by omega : 0 < v) ho hi hy
  obtain ⟨j,hj,g,he,hh⟩ := replay_exit hb hp hz hc hx
    ((lt_index hv (show 0 < x by omega)).trans hy) hd
  obtain ⟨hw,hm⟩ := hh _ hu hr (by omega)
  refine ⟨j,hj,g,he,hw,hm,?_⟩
  intro hl
  have := prime_step (prime_iff.mpr hl) (by omega)
  have := positive (Nat.mul_pos hu (by omega : 0 < z))
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.replay_exit
#print axioms A211384Rounding.LastFall.Exit.replay
