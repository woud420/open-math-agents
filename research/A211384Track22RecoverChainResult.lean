import A211384Track22RecoverChainDepth

/-!
# A positive fraction of primes support simultaneous composite chains
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

structure ChainJump (u i : ℕ) : Prop where
  high : 3 ≤ i
  composite : ¬ i.Prime
  large : a (i-1) < u*(a i-a (i-1))
  charge : multiplier i ≤ u

theorem MarkPair.ancestors (h : MarkPair n z s t) (hl : SlowLoss n z q)
    (hu : s+3 ≤ z) (hz : 16*(11786^19+1)^2 ≤ z)
    (hm : s ∉ chainMiss z k) (hk : (2^k)^2 ≤ z) (hc : Q 2 z ≤ z^2)
    (hj : j ≤ k) : ChainJump (Q 3 s) (chainAt s j) := by
  have hz' := hl.high
  have hn := hl.first.floor
  obtain ⟨he,hg⟩ := chain_large h.span.1 (by omega) hk hj
  have hf := h.transfers (by omega) hu hm hk hj
  have ht := h.small
  have hv := h.fall
  have hh := chainAt_down s (Nat.zero_le j)
  rw [show chainAt s 0 = s by unfold chainAt;rw [pow_zero,Nat.div_one];have := h.span;omega] at hh
  exact ⟨he,chain_not_prime hl.first.prior he (by omega) hz hg hf (by omega),
    hf,mark_multiplier he hf⟩

theorem chain_positive {m C : ℕ} (e : ℕ) (hm : 0 < m) (hr : 9 ∣ m)
    (hc : c%9=7) (hg : c.Coprime m) (hC : 0 < C) :
    ∀ᶠ z : ℕ in atTop, ∀ n q, SlowLoss n z q → Q 2 z ≤ C*z →
      ∃ T ⊆ apBand m c z, z < 240*m.totient*#T*(Nat.log 2 z+1) ∧
        ∀ p ∈ T, MarkPair n z (markS p) (markT p) ∧
          ∀ j ≤ chainDepth e z, ChainJump (Q 3 (markS p)) (chainAt (markS p) j) := by
  let B := 120*m.totient
  filter_upwards [mark_positive hm hr hc hg hC,depth_cap e (4*C*(40*B)^2),
    depth_cap e 1,eventually_ge_atTop (16*(11786^19+1)^2),eventually_ge_atTop C]
    with z hp hk hh hz hz'
  intro n q h hu
  obtain ⟨S,hs,hs',ha⟩ := hp n q h hu
  have ht : Q 2 z ≤ z^2 := hu.trans (by rw [sq];exact Nat.mul_le_mul_right _ hz')
  have he : (2^chainDepth e z)^2 ≤ z := (Nat.le_mul_of_pos_left _ (by positivity)).trans hh
  have hr' := h.chain_price hu ht hk
  obtain ⟨T,ht',hl,hm'⟩ := chain_prune z (chainDepth e z) S
  refine ⟨T,ht'.trans hs,?_,?_⟩
  · have hb : 240*m.totient=2*B := by unfold B;ring
    have hv := Nat.mul_le_mul_right (Nat.log 2 z+1) (Nat.mul_le_mul_left (2*B) hl)
    rw [Nat.mul_add (2*B) #T,Nat.add_mul] at hv
    have hh' : 2*z < 2*B*#S*(Nat.log 2 z+1) := by
      rw [Nat.mul_assoc 2,Nat.mul_assoc 2]
      exact Nat.mul_lt_mul_of_pos_left hs' (by decide)
    rw [hb]
    omega
  intro p hi
  have hf := ha p (ht' hi)
  have hx := ap_quarter ((by decide : 120 ≤ 6630).trans h.high) (hs (ht' hi))
  exact ⟨hf,fun _ hj => hf.ancestors h hx hz (hm' p hi) he ht hj⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.MarkPair.ancestors
#print axioms A211384Rounding.LastFall.chain_positive
