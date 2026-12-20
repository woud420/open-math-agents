import A211384Track22FiniteTieSupplyRoot

/-!
# A stretched exponential lower bound forces a stretched exponential deep multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieExp (p x s i : Nat) :=
  ∃ w, x≤(4*(w+1))^(s*(s+1)) ∧ TieStrong p x (2^w) s i

theorem Prior.tie_supply_growth (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 1<x) (hs : SmallFour (p*x)) (hu : x≤u) (hv : x≤v) (hn : v<n)
    (hc : a u*a v<modulus (p*x))
    (hs' : 0<s) (hg : (tieOffset p (s+1) 2)^((s+2)*(s+1))<x)
    (hf : x≤(a v).log2^s) : ∃ i, TieExp p x s i := by
  have he : ∃ w, x≤(4*w)^(s*(s+1)) :=
    ⟨x,Nat.le_trans (by omega : x≤4*x) (Nat.le_self_pow (by positivity) _)⟩
  obtain ⟨w,hw,ht⟩ := least_of_exists he
  have hw' : 0<w := by
    by_contra! hh
    rw [show w=0 by omega,Nat.mul_zero,Nat.zero_pow (by positivity)] at hw
    omega
  obtain ⟨j,hj,ht⟩ := tie_supply_large_root hx hs'
    (Nat.lt_of_not_ge (ht (w-1) (by omega))) hf
  have ha : (1*(2^(w-1))^j)^2≤a v := by
    rw [Nat.one_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.mul_assoc,Nat.mul_comm (w-1) j]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) ht)
      (Nat.log2_self_le (positive (by omega)).ne')
  obtain ⟨i,hi⟩ := h.tie_supply_exact hp hx hs hu hv hn (by rwa [Nat.one_mul]) hj
    (Nat.two_pow_pos _) hg ha
  exact ⟨i,w-1,by rwa [Nat.sub_add_cancel hw'],hi⟩

theorem tie_supply_growth_descent (r s : Nat) (hs' : 0<s) :
    ∃ w, ∀ p q x, Peak p q (r*x) → TieLeast r (r*x) → w≤x → ¬Nat.Prime (r*x) →
      (test p q (r*x)).oneSided (a (r*x-1)+2) →
      a (r*x-1)<2*(slots p q (r*x)+1) → x≤(a (r*x-1)).log2^s →
      (∀ i, ¬TieExp r x s i) → FailedComposite p q (r*x) ∧ Earlier (p*q*(r*x)) := by
  obtain ⟨w,hw⟩ := ratio_four_uniform 1 0
  refine ⟨w+(tieOffset r (s+1) 2)^((s+2)*(s+1))+27,?_⟩
  intro p q x h hr hx hc hs hh he hn'
  have hr' := hr.1.large
  have hu := Nat.mul_le_mul_right x hr'
  have hn := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos
    (by have := h.pair.left.large;omega : 0<p) (by have := h.pair.right.large;omega : 0<q))
  apply h.test_descent (by omega) hc
  intro hf
  have ht := h.modulus_square_high (by omega) hs hf hh
  rw [Nat.pow_two] at ht
  have hb := hw _ (r*x) (r*x-1) (r*x-1) h.before (by omega)
    (by omega) (by omega) (by omega) (by simpa using ht)
  obtain ⟨i,hi⟩ := h.before.tie_supply_growth hr (by omega) hb
    (by omega) (by omega) (by omega) ht hs' (by omega) he
  exact hn' i hi

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_supply_growth
#print axioms A211384Rounding.tie_supply_growth_descent
