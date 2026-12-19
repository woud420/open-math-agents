import A211384Track22Three

/-!
# Consequences of arbitrarily large tripling quotients under weak comparisons
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def TripleGrowth := ∀ b, ∃ t, ∀ y, t≤y → b<Q 3 y

theorem TripleGrowth.index (h : TripleGrowth) (b : Nat) :
    ∃ t, ∀ y, t≤y → b*a y<a (3*y) := by
  obtain ⟨t,ht⟩ := h b
  refine ⟨t+1,?_⟩
  intro y hy
  have hh := Nat.mul_lt_mul_of_pos_right (ht y (by omega)) (positive (by omega : 0<y))
  rw [quot] at hh
  exact hh

theorem TripleGrowth.triple (h : TripleGrowth) (ht : 2≤t) (hk : 11≤b) :
    ∃ w, ∀ n x, Prior n → Lower n 2 t b → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y, x-4<y ∧ y≤x ∧ Q 2 y=b ∧ b<Q 2 (y-1) ∧
        a y≤b*modulus y ∧ ∃ p q r, 1<p ∧ 1<q ∧ 1<r ∧ y=p*(q*r) := by
  obtain ⟨j,hj⟩ := h ((b*b)*(b*b))
  obtain ⟨i,hi⟩ := h.index (b*(b*a t))
  refine ⟨44+b+5*j+t*i+t,?_⟩
  intro n x hp hf hx hl hc
  have hg (q) (h₁ : x-4<t*q) (_ : q≤x) : b*(b*a t)*a q<a (3*q) := by
    apply hi q
    apply Nat.le_of_not_lt
    intro hh
    have := Nat.mul_le_mul_left t (Nat.le_of_lt hh)
    omega
  obtain ⟨y,hy,hy',hw,hv,hm,hq⟩ := hp.three_factors (by omega) hl hc
    (hj (x/5) (by omega)) (by omega) hk ht hf hg
  have := hf y (by omega) (by omega)
  exact ⟨y,hy,hy',by omega,hv,hm,hq⟩

end A211384Rounding
#print axioms A211384Rounding.TripleGrowth.index
#print axioms A211384Rounding.TripleGrowth.triple
