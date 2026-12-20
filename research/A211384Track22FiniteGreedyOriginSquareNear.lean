import A211384Track22FiniteGreedyOriginSquareGrid

/-!
# A large shared factor at one near strict rise for arbitrary exponents of index primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_grid_strong (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (hc : 0<c) (hb : 0<b) (he : (2*c)^4≤a (z-1))
    (hb' : ((b^(z.log2+1))^2)^4≤a (z-1)) (ho : z.primeFactors.card≤s) :
    ∃ i∈originLayer z (originRadius p s),a (z-1)<originDiagonal p z c b i^(8*originBoxes p s) := by
  by_contra! he'
  have h₁ := h.origin_diagonal_grid hz hs hf hh hn hc hb he hb' ho
  rw [originDiagonalGrid,←Finset.prod_pow] at h₁
  apply Nat.not_lt_of_ge (origin_product_capacity
    (origin_layer_count (by omega) ho _) (positive (by omega)) _) h₁
  intro i hi
  rw [←Nat.pow_mul,←Nat.mul_assoc]
  exact he' i hi

def OriginGridRise (p z c b s : Nat) :=
  ∃ i x, 1< i ∧ a (z-1)<x^(8*originBoxes p s) ∧
    OriginSideBill p p z c b (s*s) i x ∧
    x∣residual (requirement p p z) (c*b) ∧
    x∣residual (lossDiv p p i) (c*b) ∧ Q p i<Q p (p*i)

theorem Peak.origin_grid_rise (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (hc : 0<c) (hb : 0<b) (he : (2*c)^4≤a (z-1))
    (hb' : ((b^(z.log2+1))^2)^4≤a (z-1)) (ho : z.primeFactors.card≤s)
    (hr : originRadius p (s*s)≤z) : OriginGridRise p z c b s := by
  obtain ⟨i,hi,hx⟩ := h.origin_grid_strong hz hs hf hh hn hc hb he hb' ho
  have hp := h.pair.left.large
  have hp' := Nat.zero_lt_of_lt hp
  have hz' := Nat.zero_lt_of_lt h.base
  have hi' := origin_layer_row hz' hi
  have h₀ := origin_factor_large (positive (by omega)) hx
  have hl : 1< i := by
    have hv := hi'.1
    have hu := origin_layer_near hp' hz' ho hi
    by_contra! ht
    rw [show i=1 by omega,Nat.div_one] at hu
    omega
  obtain ⟨hu,hv⟩ := origin_diagonal_dvd_both hp' hi'.1 z c b
  exact ⟨i,_,hl,hx,origin_layer_bill hp' hz' ho hi h₀ hv,
    Nat.dvd_trans hv (origin_extra_required hp hp' hi' c _),hu,h.origin_strict_loss hi' hl h₀ hu⟩

theorem Peak.origin_grid_rise_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (hc : 0<c) (he : (2*c)^4≤a (z-1)) (ho : z.primeFactors.card≤s)
    (hr : originRadius p (s*s)≤z) (hv : ¬OriginGridRise p z c 1 s) :
    FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.test_descent (by omega) hn (fun hf=>hv
    (h.origin_grid_rise hz hs hf hh hn hc (by decide) he (by
      simp only [one_pow]
      exact positive (by omega)) ho hr))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_grid_rise_descent
