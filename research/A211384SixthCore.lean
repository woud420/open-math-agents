import A211384SixthGrowth

/-!
# Growth of the sixth-power-free parts

Under the same subspace hypothesis, small twists cannot have all
their prime factors of multiplicity not divisible by six in a fixed
finite set. This strengthens simple growth of the residual product.
-/

namespace A211384Sixth
open Filter Finset
set_option maxHeartbeats 2200000

def core (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p^(n.factorization p % 6)

def exceptional (n : ℕ) := n.primeFactors.filter (fun p => ¬6 ∣ n.factorization p)

theorem core_eq {n : ℕ} (hn : 0<n) :
    ∃ u : ℕ, 0<u ∧ 0<core n ∧ n=core n*u^6 := by
  let u := ∏ p ∈ n.primeFactors, p^(n.factorization p / 6)
  have h : n=core n*u^6 := by
    unfold core u
    rw [←Finset.prod_pow,←Finset.prod_mul_distrib]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
    apply Finset.prod_congr rfl
    intro p hp
    rw [←pow_mul,←pow_add,mul_comm (n.factorization p / 6),Nat.mod_add_div]
  have h₀ : 0<core n*u^6 := by rwa [←h]
  refine ⟨u,?_,Nat.pos_of_mul_pos_right h₀,h⟩
  exact Nat.pos_of_ne_zero (by
    intro he
    rw [he] at h₀
    simp at h₀)

theorem core_bound {n : ℕ} (s : Finset ℕ) (h : exceptional n ⊆ s) :
    core n ≤ (∏ p ∈ s, (p+1))^5 := by
  have he : core n = ∏ p ∈ exceptional n, p^(n.factorization p%6) := by
    symm
    apply Finset.prod_subset (filter_subset _ _)
    intro p hp hq
    have h₀ : 6 ∣ n.factorization p := by
      by_contra hn
      exact hq (mem_filter.mpr ⟨hp,hn⟩)
    rw [Nat.mod_eq_zero_of_dvd h₀,pow_zero]
  rw [he]
  calc
    _ ≤ ∏ p ∈ exceptional n, (p+1)^5 := by
      apply Finset.prod_le_prod'
      intro p hp
      exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ ∏ p ∈ s, (p+1)^5 := by
      apply Finset.prod_le_prod_of_subset_of_one_le' h
      intro p hp hq
      exact Nat.one_le_pow _ _ (by omega)
    _ = _ := Finset.prod_pow _ _ _

theorem extracted {A B H X D L c f : ℕ} (ha : 0<A) (hb : 0<B)
    (hs : ∀ t : ℕ, A*B≠t^2) (ht : ∀ t : ℕ, A^2*B≠t^3)
    (p : Critical A B H X D L c f) :
    0<core A ∧ 0<core B ∧
    (∀ t : ℕ, core A*core B≠t^2) ∧ (∀ t : ℕ, core A^2*core B≠t^3) ∧
    ∃ u v, Critical (core A) (core B) H X D L u v := by
  obtain ⟨u,hu,ha',hA⟩ := core_eq ha
  obtain ⟨v,hv,hb',hB⟩ := core_eq hb
  refine ⟨ha',hb',?_,?_,?_⟩
  · intro t he
    apply hs (t*u^3*v^3)
    rw [hA,hB,mul_pow,mul_pow,←he]
    ring
  · intro t he
    apply ht (t*u^4*v^2)
    rw [hA,hB,mul_pow (t*u^4),mul_pow t,←he]
    ring
  have hu' : core A*(u*c)^6=A*c^6 := by rw [mul_pow,←mul_assoc,←hA]
  have hv' : core B*(v*f)^6=B*f^6 := by rw [mul_pow,←mul_assoc,←hB]
  exact ⟨u*c,v*f,Nat.mul_pos hu p.hc,Nat.mul_pos hv p.hf,p.hd,p.hl,
    by rw [hu',hv'];exact p.h₁,by rw [hu',hv'];exact p.h₂,
    by rw [hu',hv'];exact p.h₃,p.hD,p.hX,by rw [hu'];exact p.he⟩


private theorem exclude_fixed (hS : SubspaceEight) (a b : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ X D L c f, 0<a → 0<b →
      (∀ t : ℕ, a*b≠t^2) → (∀ t : ℕ, a^2*b≠t^3) →
      ¬ Critical a b H X D L c f := by
  by_cases h : (0<a ∧ 0<b) ∧ (∀ t : ℕ, a*b≠t^2) ∧ (∀ t : ℕ, a^2*b≠t^3)
  · obtain ⟨K,hK⟩ := bounded_of_subspace hS h.1.1 h.1.2 h.2.1 h.2.2
    filter_upwards [eventually_gt_atTop K] with H hh
    intro X D L c f _ _ _ _ p
    exact hh.not_ge (hK H X D L c f p)
  filter_upwards with H
  intro X D L c f ha hb hs ht _
  exact h ⟨⟨ha,hb⟩,hs,ht⟩

theorem unbounded_core (hS : SubspaceEight) (K : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ A B X D L c f, 0<A → 0<B →
      (∀ t : ℕ, A*B≠t^2) → (∀ t : ℕ, A^2*B≠t^3) →
      Critical A B H X D L c f → K<core A ∨ K<core B := by
  have h := (eventually_all_finset (Finset.range (K+1))).mpr (fun a _ =>
    (eventually_all_finset (Finset.range (K+1))).mpr (fun b _ => exclude_fixed hS a b))
  filter_upwards [h] with H hh
  intro A B X D L c f ha hb hs ht p
  obtain ⟨ha',hb',hs',ht',u,v,hp⟩ := extracted ha hb hs ht p
  by_contra! hn
  exact hh (core A) (Finset.mem_range.mpr (by omega))
    (core B) (Finset.mem_range.mpr (by omega)) X D L u v ha' hb' hs' ht' hp

theorem prime_escape (hS : SubspaceEight) (s : Finset ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ A B X D L c f, 0<A → 0<B →
      (∀ t : ℕ, A*B≠t^2) → (∀ t : ℕ, A^2*B≠t^3) →
      Critical A B H X D L c f →
      ∃ q : ℕ, q.Prime ∧ q ∉ s ∧
        (¬6 ∣ A.factorization q ∨ ¬6 ∣ B.factorization q) := by
  filter_upwards [unbounded_core hS ((∏ p ∈ s, (p+1))^5)] with H h
  intro A B X D L c f ha hb hs ht p
  obtain h₁|h₁ := h A B X D L c f ha hb hs ht p
  · have h₂ : ¬ exceptional A ⊆ s := fun h => h₁.not_ge (core_bound s h)
    obtain ⟨q,hq,hq'⟩ := Finset.not_subset.mp h₂
    obtain ⟨hp,he⟩ := mem_filter.mp hq
    exact ⟨q,Nat.prime_of_mem_primeFactors hp,hq',Or.inl he⟩
  have h₂ : ¬ exceptional B ⊆ s := fun h => h₁.not_ge (core_bound s h)
  obtain ⟨q,hq,hq'⟩ := Finset.not_subset.mp h₂
  obtain ⟨hp,he⟩ := mem_filter.mp hq
  exact ⟨q,Nat.prime_of_mem_primeFactors hp,hq',Or.inr he⟩

end A211384Sixth
