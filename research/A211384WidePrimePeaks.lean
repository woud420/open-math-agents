import A211384WidePrimePeak

/-!
# A positive proportion of large individual rounding contributions

For every ε>0, all sufficiently large p satisfying the radical condition
have at least (1/2−ε)p late divisors d>pR with contributions above
A^(1/(4L)), where R can be a sufficiently small fixed power of p
and L can be the ceiling of (4+2 log p)/ε. Each d divides a different
term index n in the last p positions, so these divisors are distinct.
-/

namespace A211384Wide
open A211384ABC Filter Finset A211384Research
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384LowMass (round before)
set_option maxHeartbeats 2100000

theorem concentrated_peaks (ε : ℝ) (hε : 0<ε) :
    ∃ J : ℕ, 0<J ∧ ∀ᶠ p : ℕ in atTop, concentrated p →
      ∀ R L : ℕ, 1<R → R^J≤p →
      4+2*Real.log p≤ε*L →
      ∃ S⊆targets p, (1/2-ε)*(p:ℝ)≤#S ∧
        ∀ n∈S, ∃ d∈n.divisors, p*R<d ∧ a (p^2)<firstMass n (p*R) d^(4*L) := by
  obtain ⟨J,hJ,h⟩ := concentrated_distance (ε/2) (by positivity)
  refine ⟨J,hJ,?_⟩
  filter_upwards [eventually_ge_atTop 3,h] with p hp h hc R L hR hR' hL
  obtain ⟨S,hS,h₀,h₁⟩ := h hc R hR hR'
  let b := p*(p-1)
  let T := (Ico b (b+p)).filter fun n => L<#(early n p)
  have hb : 0<b := Nat.mul_pos (by omega) (by omega)
  have h₂ : (#T:ℝ)*L≤p*(2+Real.log p) := by
    have h₃ := early_count hb (by omega : 1≤p)
    rw [←nsmul_eq_mul,←sum_const]
    apply le_trans _ h₃
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun n => L<#(early n p)) _)
      (fun _ _ _ => Nat.cast_nonneg _))
    apply sum_le_sum
    intro n hn
    exact_mod_cast (mem_filter.mp hn).2.le
  have h₃ := Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast (show 1≤p by omega))
  have h₄ : (0:ℝ)<L := pos_of_mul_pos_right (show 0<ε*L by linarith) hε.le
  have h₅ : (#T:ℝ)≤ε/2*p := by
    apply le_of_mul_le_mul_right _ h₄
    linarith only [h₂,mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg p)]
  refine ⟨S \ T,sdiff_subset.trans hS,?_,?_⟩
  · have h₆ : #S≤#(S \ T)+#T := by
      apply le_trans _ (card_union_le ..)
      apply card_le_card
      intro n hn
      by_cases ht : n∈T
      · exact mem_union_right _ ht
      exact mem_union_left _ (mem_sdiff.mpr ⟨hn,ht⟩)
    have h₇ : (#S:ℝ)≤#(S \ T)+(#T:ℝ) := by exact_mod_cast h₆
    linarith only [h₀,h₅,h₇]
  intro n hn
  obtain ⟨hn,h₆⟩ := mem_sdiff.mp hn
  obtain ⟨hl,hu,_⟩ := target_prime (by omega) (hS hn)
  have h₇ : #(early n p)≤L := by
    have h₈ : b+p=p^2 := by
      unfold b
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),sq]
    exact le_of_not_gt (fun h' => h₆ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,by omega⟩,h'⟩))
  exact peak (by omega) (by omega) (hb.trans_le hl) hu h₇ (h₁ n hn)
    (pos _ (by positivity))

theorem many_peaks (ε : ℝ) (hε : 0<ε) :
    ∃ J : ℕ, 0<J ∧ ∀ᶠ p : ℕ in atTop, ∀ e R L : ℕ,
      21≤e → a (p^2)=a p^e → window p≤a p → 1<R → R^J≤p →
      4+2*Real.log p≤ε*L →
      ∃ S⊆targets p, (1/2-ε)*(p:ℝ)≤#S ∧
        ∀ n∈S, ∃ d∈n.divisors, p*R<d ∧ a (p^2)<firstMass n (p*R) d^(4*L) := by
  obtain ⟨J,hJ,h⟩ := concentrated_peaks ε hε
  refine ⟨J,hJ,?_⟩
  filter_upwards [eventually_ge_atTop 1,h] with p hp h e R L he ha hw hR hR' hL
  exact h (concentration_power hp he ha hw) R L hR hR' hL

#print axioms concentrated_peaks
#print axioms many_peaks
end A211384Wide
