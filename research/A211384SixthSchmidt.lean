import A211384SixthVector

/-!
# Reduction of the fixed-twist obstruction to Schmidt's theorem

SubspaceEight is an explicit input to the results below. It is the
eight-variable archimedean subspace theorem with exponent 1/280.
This file does not supply a proof of that input.
-/

namespace A211384Sixth
open Filter Topology
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 10000

/-- A fixed-dimensional, fixed-exponent case of the subspace theorem.
The coordinatewise test is equivalent to using the max norm. -/
def SubspaceEight : Prop :=
  ∀ M : Matrix (Fin 8) (Fin 8) ℝ,
    M.det ≠ 0 → (∀ i j, IsAlgebraic ℚ (M i j)) →
    ∃ S : Finset (Fin 8 → ℚ),
      (∀ v ∈ S, v ≠ 0) ∧
      ∀ z : Fin 8 → ℤ, z ≠ 0 →
        (∀ j, (formProduct M z)^280*|(z j:ℝ)| < 1) →
        ∃ v ∈ S, linearValue v z=0

structure Critical (A B H X D L c f : ℕ) : Prop where
  hc : 0<c
  hf : 0<f
  hd : 0<D
  hl : D≤L
  h₁ : A*c^6+2*D=B*f^6+H*L
  h₂ : A*c^6+B*f^6+H*D=H^2*L
  h₃ : B*f^6 ≤ A*c^6
  hD : D^100 ≤ H
  hX : X^32 ≤ H^100
  he : A*c^6 ≤ 2*D*X

variable {A B H X D L c f : ℕ}

private theorem coordinate_bound (ha : 0<A) (hb : 0<B) (hh : 4≤H)
    (p : Critical A B H X D L c f) (j : Fin 8) :
    |(coordinates c f L j : ℝ)| ≤ (H:ℝ)^6 := by
  have hp : 0<H := by omega
  have hx : X ≤ H^4 := by
    apply (Nat.pow_left_strictMono (by decide : 32≠0)).le_iff_le.mp
    rw [←pow_mul]
    exact p.hX.trans (Nat.pow_le_pow_right hp (by decide))
  have hd := (Nat.le_self_pow (by decide : 100≠0) D).trans p.hD
  have hk : 2*(A*c^6) ≤ H^6 := by
    calc
      _ ≤ 2*(2*D*X) := Nat.mul_le_mul_left 2 p.he
      _ ≤ 2*(2*H*H^4) := by gcongr
      _ = 4*H^5 := by ring
      _ ≤ H*H^5 := Nat.mul_le_mul_right _ hh
      _ = _ := by ring
  have hc : c ≤ H := (Nat.pow_left_strictMono (by decide : 6≠0)).le_iff_le.mp
    ((Nat.le_mul_of_pos_left _ ha).trans (by omega))
  have hf : f ≤ H := (Nat.pow_left_strictMono (by decide : 6≠0)).le_iff_le.mp
    ((Nat.le_mul_of_pos_left _ hb).trans (p.h₃.trans (by omega)))
  have hl : L ≤ H^6 := by
    have h₁ := p.h₂
    have h₂ := p.h₃
    have h₃ := Nat.mul_le_mul_left H hd
    have h₅ := Nat.pow_le_pow_right hp (by decide : 2≤6)
    have h₆ := Nat.mul_le_mul_right L (show 2≤H^2 by nlinarith)
    nlinarith only [h₁,h₂,h₃,h₅,h₆,hk]
  unfold coordinates
  split
  · push_cast
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hl
  push_cast
  rw [abs_of_nonneg (by positivity)]
  have h₁ : j.val+(6-j.val)=6 := by omega
  have h₂ := Nat.mul_le_mul (Nat.pow_le_pow_left hc j.val) (Nat.pow_le_pow_left hf (6-j.val))
  rw [←pow_add,h₁] at h₂
  exact_mod_cast h₂

private theorem test (ha : 0<A) (hb : 0<B) (hh : 2^2000 ≤ H)
    {α : ℝ} (hα : 0<α) (hα' : α^6=(B:ℝ)/A)
    (p : Critical A B H X D L c f) (j : Fin 8) :
    (formProduct (forms A α) (coordinates c f L))^280*
      |(coordinates c f L j:ℝ)| < 1 := by
  have hg : 4≤H := (by decide : 4≤(2:ℕ)^2000).trans hh
  have hH : 1<(H:ℝ) := by exact_mod_cast (by omega : 1<H)
  have h := product_bound ha hb p.hc p.hf hh p.hd hα hα' p.h₁ p.h₂ p.h₃ p.hD p.hX p.he
  have h₁ := pow_le_pow_left₀ (by positivity) h 7
  rw [mul_pow,←pow_mul,one_pow] at h₁
  rw [forms_value]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (coordinate_bound ha hb hg p j)
    (by positivity))
  apply lt_of_mul_lt_mul_left _ (by positivity : 0≤(H:ℝ))
  rw [mul_left_comm _ (_^280),←pow_succ',mul_one]
  exact h₁.trans_lt hH


theorem bounded_of_subspace (hS : SubspaceEight)
    (ha : 0<A) (hb : 0<B)
    (h₂ : ∀ t : ℕ, A*B≠t^2) (h₃ : ∀ t : ℕ, A^2*B≠t^3) :
    ∃ K : ℕ, ∀ H X D L c f, Critical A B H X D L c f → H≤K := by
  by_contra! hn
  choose H X D L c f h using hn
  have ht : Tendsto H atTop atTop :=
    tendsto_atTop_mono (fun i => (h i).2.le) tendsto_id
  obtain ⟨α,hα,hα'⟩ : ∃ α : ℝ, 0<α ∧ α^6=(B:ℝ)/A := by
    let b := (B:ℝ)/A
    have hb' : 0<b := by unfold b;positivity
    refine ⟨b^((6:ℝ)⁻¹),by positivity,?_⟩
    simpa using Real.rpow_inv_natCast_pow hb'.le (by decide : 6 ≠ 0)
  obtain ⟨S,h₀,h₁⟩ := hS (forms A α) (by rw [forms_det];norm_num)
    (forms_algebraic hα')
  have hs : ∀ᶠ i in atTop, 0<c i ∧ 0<f i ∧ 0<L i ∧ D i≤L i ∧
      A*(c i)^6+2*D i=B*(f i)^6+H i*L i ∧
      A*(c i)^6+B*(f i)^6+H i*D i=(H i)^2*L i := by
    filter_upwards with i
    have p := (h i).1
    exact ⟨p.hc,p.hf,p.hd.trans_le p.hl,p.hl,p.h₁,p.h₂⟩
  have h₄ : ∀ᶠ i in atTop, ∀ v ∈ S,
      linearValue v (coordinates (c i) (f i) (L i)) ≠ 0 := by
    apply (eventually_all_finset S).mpr
    intro v hv
    exact avoid_vector ha hb h₂ h₃ hα hα' ht hs v (h₀ v hv)
  obtain ⟨i,hi,hj⟩ := (h₄.and (ht.eventually (eventually_ge_atTop (2^2000)))).exists
  have p := (h i).1
  have hz : coordinates (c i) (f i) (L i) ≠ 0 := by
    intro hz
    have hl := p.hd.trans_le p.hl
    have he := congrFun hz (Fin.last 7)
    simp [coordinates,hl.ne'] at he
  obtain ⟨v,hv,he⟩ := h₁ _ hz (test ha hb hj hα hα' p)
  exact hi v hv he

end A211384Sixth
