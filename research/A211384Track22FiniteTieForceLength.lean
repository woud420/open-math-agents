import A211384Track22FiniteTieForceTwo

/-!
# At least three deletions survive after removing all sublinear sources
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_force_length (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 1<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hv : 5*(p*x)≤6*v) (hn : v<n)
    (he : ∀ y, y<n → x≤(2*p+1)^8*y → (c*b^(x.log2+1))^2≤a y)
    (hb : 0<b) (hc : a u*a v<c*modulus (p*x))
    {l : List Nat} (hl : TieFree p x b (tieBudget p x m 8) l) : 3≤l.length := by
  have hp' := hp.1.large
  have hx' : 0<x := by omega
  by_contra! ht
  obtain ⟨y,hy,hyn,h₁,h₂⟩ := h.tie_two_offsets hp hx' hs hu hv hn hl.sorted hl.deleted (by omega)
  have h₃ := h.tie_budget_scale hp.1 hx hs h₁ hyn m
  have h₄ := he y hyn h₁
  have h₅ := Nat.le_trans (Nat.pow_le_pow_right (tie_reservoir_pos
    (by omega : 0<p) hx' m 8) (by decide : 2≤4)) h₃
  have h₆ : c*b^(x.log2+1)*tieBudget p x m 8≤a y := by
    have h₇ := Nat.mul_le_mul h₄ h₅
    rw [←Nat.mul_pow,←Nat.pow_two] at h₇
    exact Nat.le_of_not_lt (fun hs=>Nat.not_lt_of_ge h₇ (Nat.pow_lt_pow_left hs (by decide)))
  have h₇ := Nat.mul_le_mul_left (a x) (Nat.mul_le_mul_left (fee p l) h₆)
  have h₈ := hl.pay hp.1 hx' hb (tie_reservoir_pos (by omega) hx' m 8)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ h₈)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₇ h₂))) hc

theorem tie_force_length_uniform (p b c k : Nat) (hb : 0<b) :
    ∃ w, ∀ n x u v m, Prior n → TieLeast p (p*x) → w≤x → p*x≤2*u →
      5*(p*x)≤6*v → v<n → a u*a v<c*(p*x)^k*modulus (p*x) →
      ∀ l, TieFree p x b (tieBudget p x m 8) l → 3≤l.length := by
  obtain ⟨w,hw⟩ := ratio_four_uniform c k
  obtain ⟨r,hr⟩ := tie_force_scale_uniform p b (c*p^k) k
  refine ⟨w+r+2,?_⟩
  intro n x u v m h hp hx hu hv hn hc l hl
  have hp' := hp.1.large
  have hd := Nat.le_mul_of_pos_left x (by omega : 0<p)
  have hs := hw n _ u v h (by omega) hu hv hn hc
  apply h.tie_force_length hp (by omega) hs hu hv hn _ hb hc hl
  intro y hy he
  rw [Nat.mul_pow p x,←Nat.mul_assoc c]
  exact hr n x y h (by omega) hy he

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_force_length
#print axioms A211384Rounding.tie_force_length_uniform
