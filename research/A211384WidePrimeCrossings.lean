import A211384WidePrimeSources

/-!
# Many adjacent prime steps cross the final interval

Of the ≥(1/2−o(1))p indices qt found by the binomial argument, discard
q≤Bp and the first p/B indices for fixed B. Every surviving multiple
has both (q−1)t and qt in the interval. The count remains at least
(1/2−ε)p by choosing B large enough.
-/

namespace A211384Wide
open Filter Finset
set_option maxHeartbeats 1800000

def crosses (p B : ℕ) :=
  ((targets p) \ Ico (p*(p-1)) (p*(p-1)+p/B)) \
    ((B*p).primesLE.image fun q => q*((p^2-1)/q))

theorem crosses_card {p B : ℕ} (hp : 2≤p) :
    #(bigPrimes p) ≤ #(crosses p B) + p/B + (B*p).primeCounting := by
  let L := Ico (p*(p-1)) (p*(p-1)+p/B)
  let R := ((B*p).primesLE.image fun q => q*((p^2-1)/q))
  have h₀ : targets p ⊆ crosses p B ∪ L ∪ R := by
    intro n hn
    by_cases hR : n∈R
    · exact mem_union_right _ hR
    apply mem_union_left
    by_cases hL : n∈L
    · exact mem_union_right _ hL
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hn,hL⟩,hR⟩)
  rw [←targets_card hp]
  apply (card_le_card h₀).trans
  apply (card_union_le ..).trans
  have h₁ : #L=p/B := by unfold L;rw [Nat.card_Ico,Nat.add_sub_cancel_left]
  apply Nat.add_le_add
  · exact (card_union_le ..).trans (by rw [h₁])
  rw [←Nat.primesLE_card_eq_primeCounting]
  exact card_image_le

theorem cross_pair {p B n : ℕ} (hp : 2≤p) (hB : 0<B) (hn : n∈crosses p B) :
    ∃ q t : ℕ, p<q ∧ B*p<q ∧ q.Prime ∧ 0<t ∧ t<p ∧ B*t<p ∧
      n=q*t ∧ p*(p-1)≤(q-1)*t ∧ q*t<p^2 := by
  obtain ⟨hn,hR⟩ := mem_sdiff.mp hn
  obtain ⟨hn,hL⟩ := mem_sdiff.mp hn
  obtain ⟨hl,hu,q,t,hq,hq',ht,ht',rfl⟩ := target_prime hp hn
  have h₀ : B*p<q := by
    by_contra! h
    exact hR (mem_image.mpr ⟨q,Nat.mem_primesLE.mpr ⟨h,hq'⟩,
      by rw [target_index hq hl hu]⟩)
  have h₁ : B*t<p := by
    have h₂ := (Nat.mul_lt_mul_of_pos_right h₀ ht).trans hu
    rw [sq,mul_right_comm B] at h₂
    exact Nat.lt_of_mul_lt_mul_right h₂
  refine ⟨q,t,hq,h₀,hq',ht,ht',h₁,rfl,?_,hu⟩
  have h₂ := (Nat.le_div_iff_mul_le hB).mpr (show t*B≤p by rw [mul_comm];omega)
  rw [mem_Ico] at hL
  rw [Nat.sub_mul,one_mul]
  omega

theorem crosses_many (ε : ℝ) (he : 0<ε) :
    ∃ B : ℕ, 0<B ∧ ∀ᶠ p : ℕ in atTop, (1/2-ε)*(p:ℝ)≤#(crosses p B) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (3/ε)
  have hB' : 0<(B:ℝ) := lt_trans (by positivity) hB
  have hb : 0<B := by exact_mod_cast hB'
  rw [div_lt_iff₀ he] at hB
  refine ⟨B,hb,?_⟩
  have h₀ : Tendsto (fun p : ℕ => ((B*p:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun p => Nat.le_mul_of_pos_left p hb) tendsto_id)
  filter_upwards [eventually_ge_atTop 3,big_prime_many (ε/3) (by positivity),
    h₀.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1)),
    (Real.tendsto_log_atTop.comp h₀).eventually
      (eventually_ge_atTop (3*(Real.log 4+1)*B/ε))] with p hp hm hc hl
  rw [Nat.floor_natCast] at hc
  change 3*(Real.log 4+1)*B/ε≤Real.log (↑(B*p:ℕ)) at hl
  rw [div_le_iff₀ he] at hl
  have hl' : 0<Real.log (↑(B*p:ℕ)) :=
    Real.log_pos (by exact_mod_cast (show 1<B*p from
      lt_of_lt_of_le (by omega : 1<p) (Nat.le_mul_of_pos_left _ hb)))
  rw [le_div_iff₀ hl',Nat.cast_mul] at hc
  rw [Nat.cast_mul] at hl hl'
  have h₁ : 3*↑(B*p).primeCounting≤ε*(p:ℝ) := by
    apply le_of_mul_le_mul_right _ hl'
    linarith only [hc,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg p)]
  have h₂ : 3*↑(p/B:ℕ)≤ε*(p:ℝ) := by
    have h₃ : ↑(p/B:ℕ)*(B:ℝ)≤p := by exact_mod_cast Nat.div_mul_le_self p B
    linarith only [mul_le_mul_of_nonneg_right h₃ he.le,
      mul_le_mul_of_nonneg_left hB.le (Nat.cast_nonneg (p/B))]
  have h₃ := crosses_card (B:=B) (by omega : 2≤p)
  have h₄ : (#(bigPrimes p):ℝ) ≤ #(crosses p B)+↑(p/B:ℕ)+↑(B*p).primeCounting :=
    by exact_mod_cast h₃
  linarith only [hm,h₁,h₂,h₄]

#print axioms cross_pair
#print axioms crosses_many
end A211384Wide
