import A211384Track22RecoverMarkSelect

/-!
# Paired large increments and a required tripling recovery
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

structure MarkPair (n z s t : ℕ) : Prop where
  adjacent : s+1=2*t
  span : 8*z ≤ 9*s ∧ s < z
  lower : Q 2 z ≤ Q 3 s
  fall : Q 3 s < Q 3 (s-1)
  small : Q 3 (s-1) < 2*Q 2 z
  step : a (s-1) < Q 3 s*(a s-a (s-1))
  half : a (t-1) < Q 3 s*(a t-a (t-1))
  charge : multiplier s ≤ Q 3 s ∧ multiplier t ≤ Q 3 s
  recover : ∀ v, 2*s-2 ≤ v → 3*v < n → Q 3 (s-1) < Q 3 v ∧
    (¬ Earlier n → Q 3 (s-1) < bothBounds n 3 s (Q 3 s) (v-s))

theorem mark_multiplier (hi : 3 ≤ i) (h : a (i-1) < k*(a i-a (i-1))) :
    multiplier i ≤ k := by
  rw [Nat.mul_sub] at h
  apply multiplier_less hi
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem SlowLoss.pair (h : SlowLoss n z q) (hp : p.Prime) (hc : p%9=7)
    (hl : (2*z+2)/3 < p) (hr : 4*p+2 ≤ 3*z) (hf : markClear p) :
    MarkPair n z (markS p) (markT p) := by
  let s := markS p
  let t := markT p
  have hz := h.high
  have hu := h.wide
  have hn := h.first.binary.1
  have hs : 3*s+1=4*p := by unfold s markS;omega
  have ht : 3*t=2*p+1 := by unfold t markT;omega
  have hv := h.first.slow_base h.prime (by omega) (by omega) h.drop
  have hw := term_mono hl.le
  have hh := term_mono (by omega : s ≤ z)
  obtain ⟨ha,hb,he⟩ := mark_half hp (by omega) hc hs ht (by omega) le_rfl hf.1 hf.2
  have hg := h.first.lower_odd (by decide : 3 ≤ 3) (by omega : 2 < s-1)
    (by omega : 2*(s-1) ≤ q) (by omega)
  have hm := (h.first.slow_charge h.prime (by omega) (by omega) h.drop).2.2.2.2
  have hx := (term_mono (by omega : 2*z ≤ 3*s))
  have hlow : Q 2 z ≤ Q 3 s := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0 < z))
    rw [quot]
    exact hx.trans ((quot 3 s).ge.trans (Nat.mul_le_mul_left _ hh))
  change MarkPair n z s t
  refine ⟨by omega,⟨by omega,by omega⟩,hlow,ha,by omega,hb,he,
    ⟨mark_multiplier (by omega) hb,mark_multiplier (by omega) he⟩,?_⟩
  intro v hj hk
  have hy := h.first.lower_odd (by decide : 3 ≤ 3) (by omega : 2 < s-1)
    (by omega : 2*(s-1) ≤ v) hk
  refine ⟨hy,?_⟩
  intro he'
  have := (bothBounds_upper (by decide : 1 < 3) (by omega : 3 ≤ s)
    (le_refl (Q 3 s)) he' (v-s)).1
  rw [Nat.add_sub_of_le (by omega : s ≤ v)] at this
  exact hy.trans this

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.mark_multiplier
#print axioms A211384Rounding.LastFall.SlowLoss.pair
