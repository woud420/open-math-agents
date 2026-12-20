import A211384Track22FiniteTieFreeMany

/-!
# A support-dependent lower bound for every marked origin and its power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieFarTriple (d b w : Nat) :=
  ∃ (p x : Nat) (l : List Nat) (f t : Nat → Nat),
  d=p*x ∧ TieLeast p d ∧ TieThird p l ∧
  (∀ i∈l, Removed p x i ∧ f i∣i ∧ IsPrime (t i) ∧ t i∣multiplier (p*f i) ∧
    w<p*f i ∧ ∃ j, a w<t i^j ∧ t i^j∣tieAt p x (f i) ∧
      t i^j∣Q p (f i) ∧ t i^j∣K p x) ∧
  (∀ i∈l, ∀ j∈l, i≠j →
    TieLargeMod p x b (f i) ∧ ¬f i∣j ∧ ¬f i∣f j ∧ t i≠t j ∧
    ∀ k, (x/j)^k∣x → (x/j)^k∣f i)

theorem TiePriced.far (h : TiePriced (p*x) b (K p x).primeFactors (fun _=>a w))
    (hp : TieLeast p (p*x)) (hx : 0<x) : TieFarTriple (p*x) b w := by
  obtain ⟨q,y,l,f,t,he,hq,ht,hh,hs⟩ := h
  have := hp.unique hq (Nat.dvd_mul_right ..) ⟨y,he⟩
  subst q
  have hp' := hp.1.large
  have := Nat.mul_left_cancel (by omega : 0<p) he
  subst y
  refine ⟨p,x,l,f,t,rfl,hp,ht,?_,hs⟩
  intro i hi
  obtain ⟨hv,hu,hr,hk,j,hj,hd,he,hm⟩ := hh i hi
  have ht := (Nat.pow_dvd_pow (t i) (show 1≤j by omega))
  rw [Nat.pow_one] at ht
  have h₁ := hm (Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,Nat.dvd_trans ht he,
    (pitch_pos hp' hx).ne'⟩)
  have hf := Nat.dvd_trans hu hv.dvd
  have hf' := Nat.pos_of_dvd_of_pos hf hx
  have hv' := positive (Nat.mul_pos (by omega : 0<p) hf')
  have h₂ := Nat.le_of_dvd hv' (Nat.dvd_trans hd (residual_dvd ..))
  have h₃ : w<p*f i := Nat.lt_of_not_ge (fun h₄=>
    Nat.not_lt_of_ge (Nat.le_trans h₂ (term_mono h₄)) h₁)
  refine ⟨hv,hu,hr,hk,h₃,j,h₁,hd,Nat.dvd_trans hd ?_,he⟩
  apply (residual_spec hv').mpr
  rw [←quot]
  exact Nat.mul_dvd_mul_left _ (divides hf)

theorem tie_far_uniform (b c k : Nat) (hb : 3≤b) :
    ∃ r, ∀ n p x u v w, Prior n → TieLeast p (p*x) → r≤p*x →
      p*x≤2*u → 5*(p*x)≤6*v → v<n → a u*a v<c*(p*x)^k*modulus (p*x) →
      0<w → (6*w)^(8*(K p x).primeFactors.card)≤p*x → TieFarTriple (p*x) b w := by
  obtain ⟨r,hr⟩ := tie_dense_early_uniform b c k hb
  refine ⟨r+1,?_⟩
  intro n p x u v w h hp hd hu hv hn hc hw he
  exact (hr n _ u v w _ h (by omega) hu hv hn hc hw he
    (fun _ ht=>prime_iff.mpr (Nat.mem_primeFactors.mp ht).1)).far hp
      (Nat.pos_of_mul_pos_left (by omega : 0<p*x))

end A211384Rounding
#print axioms A211384Rounding.TiePriced.far
#print axioms A211384Rounding.tie_far_uniform
