import A211384SuperTripleChain

/-!
# A positive proportion of earlier decreases with both scales at most five

For sufficiently large p, one interval works for every subset of its
integer base points. On at least a 1/log₃(3p) fraction of the selected
points, a common multiplier 3^i 5^j and a common pair of primes at
most five exhibit the decreases. There is no condition on steps.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Narrow
open Finset

theorem smooth_forces :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ B G : ℕ, ∀ᶠ r : ℕ in atTop, r.Prime →
      a (2*(2*p*r)) ≤ G*M (2*p*r) → CellLoss factors p r B := by
  filter_upwards [eventually_ge_atTop 10,smooth_cell (by decide : 1≤39) (by decide),
    smooth_cell (by decide : 1≤27) (by decide),smooth_cell (by decide : 1≤210) (by decide),
    smooth_cell (by decide : 1≤111) (by decide),smooth_cell (by decide : 1≤60) (by decide)] with
      p hp hu hv hj hk hl hq B G
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  obtain ⟨j,hj⟩ := hj
  obtain ⟨k,hk⟩ := hk
  obtain ⟨l,hl⟩ := hl
  let C := G*a (2*p)
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (above_two (B^3*(B^3*C^2)^3) 9 4 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop m] with r h hr ha
  have hc := cost Nat.prime_two hq hr ha
  rw [show 2*(2*p*r)=4*(p*r) by ring] at hc
  exact cell_forces three hp hr.pos hc (hm (2*r) (by omega)) hu hv hj hk hl

def Dense (p r B : ℕ) : Prop :=
  ∃ x i, x.Prime ∧ x≤5 ∧ 67*r ≤ i ∧
    ∀ s : Finset ℕ, (∀ d∈s, i ≤ 100*d ∧ 100*d ≤ i+r) →
      ∃ y z, (y=3 ∨ y=5) ∧ factors z ∧ y*z≤3*p ∧
      ∃ t : Finset ℕ, t⊆s ∧ s.card ≤ Nat.log 3 (3*p)*t.card ∧
      ∀ d∈t, x*y*(z*d)<4*(p*r) ∧ B*Q x (y*(z*d)) < Q x (z*d)

theorem extract (hb : 0<B)
    (h : CellLoss factors p r (B^Nat.log 3 (3*p))) : Dense p r B := by
  obtain ⟨x,y,u,hx,⟨i,j,rfl⟩,hx',hy,hy',hu,h⟩ := h
  have hn : 0 < i+j := by
    by_contra! h₀
    rw [show i=0 by omega,show j=0 by omega] at hy
    norm_num at hy
  have hl : i+j ≤ Nat.log 3 (3*p) := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)).trans hy'
  refine ⟨x,u,hx,hx',hu,?_⟩
  intro s hs
  have he (d : ℕ) (hd : d∈s) : B^(i+j)*Q x (base i (i+j)*d)<Q x d := by
    rw [finish]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb hl)).trans_lt
      (h d (hs d hd).1 (hs d hd).2).2
  obtain ⟨k,hk,t,ht,ht',h₁⟩ := many_links hn s he
  have h₂ : scale i k*base i k ≤ 3^i*5^j := by
    rw [←shift,←finish]
    exact base_monotone i (mem_range.mp hk)
  refine ⟨scale i k,base i k,by unfold scale;split <;> simp,⟨_,_,rfl⟩,
    h₂.trans hy',t,ht,ht'.trans (Nat.mul_le_mul_right _ hl),?_⟩
  intro d hd
  refine ⟨?_,h₁ d hd⟩
  rw [show x*scale i k*(base i k*d) = x*(scale i k*base i k)*d by ring]
  exact (Nat.mul_le_mul_right d (Nat.mul_le_mul_left x h₂)).trans_lt
    (h d (hs d (ht hd)).1 (hs d (ht hd)).2).1

theorem dense :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ B G : ℕ, 0<B → ∀ᶠ r : ℕ in atTop, r.Prime →
      a (2*(2*p*r)) ≤ G*M (2*p*r) → Dense p r B := by
  filter_upwards [smooth_forces] with p h hp B G hb
  filter_upwards [h hp (B^Nat.log 3 (3*p)) G] with r h' hr ha
  exact extract hb (h' hr ha)

theorem dense_drop :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ B : ℕ, 0<B → ∀ᶠ r : ℕ in atTop, r.Prime →
      Q 2 (2*p*r)=2 → 2 < Q 2 (2*p*r-1) → Dense p r B := by
  filter_upwards [dense] with p h hp B hb
  filter_upwards [h hp B 4 hb] with r h' hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul Nat.prime_two.two_le hp.two_le) hr.two_le
  exact h' hr (two_m (by omega) hv hw)

theorem count (h : Dense p r B) :
    ∃ x y z, x.Prime ∧ x≤5 ∧ (y=3 ∨ y=5) ∧ factors z ∧ y*z≤3*p ∧
      ∃ t : Finset ℕ, r/100 ≤ Nat.log 3 (3*p)*t.card ∧
        ∀ d∈t, 67*r ≤ 100*d ∧ x*y*(z*d)<4*(p*r) ∧ B*Q x (y*(z*d)) < Q x (z*d) := by
  obtain ⟨x,i,hx,hx',hi,h⟩ := h
  let s := Icc ((i+99)/100) ((i+r)/100)
  have hs (d : ℕ) (hd : d∈s) : i ≤ 100*d ∧ 100*d ≤ i+r := by
    have := mem_Icc.mp hd
    omega
  obtain ⟨y,z,hy,hz,hyz,t,ht,h₀,h₁⟩ := h s hs
  have h₂ : r/100 ≤ s.card := by unfold s;rw [Nat.card_Icc];omega
  exact ⟨x,y,z,hx,hx',hy,hz,hyz,t,h₂.trans h₀,
    fun d hd => ⟨hi.trans (hs d (ht hd)).1,h₁ d hd⟩⟩

end Narrow
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Narrow.count
#print axioms SuperGrowth.Triple.Narrow.dense
#print axioms SuperGrowth.Triple.Narrow.dense_drop
