import A211384Track22FiniteSpanGridThinPower

/-!
# Small prime factors must be sparse compared with all larger primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {e : Finset Nat}

theorem Peak.span_thin_choose (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*B^8≤q) (hb : 6≤B)
    (he : ∀ p∈e, Factor z p ∧ 2<p ∧ p≤t) (hk : 0<k) (hv : t^k≤B^2) :
    e.card.choose k≤90*(spanTailSet z B).card := by
  obtain ⟨f,hc,hp⟩ := A211384Rounding.span_grid_choose (e:=e)
    (fun p hp=>⟨(he _ hp).1,(he _ hp).2.1⟩)
    (fun p hp=>⟨by have := he p hp;omega,by rw [Nat.mul_one];exact (he _ hp).2.2⟩ :
      ∀ p∈e,1≤p ∧ p≤t*1) hk
  rw [←hc]
  refine Nat.le_trans (Finset.card_le_card ?_) (h.span_thin_power hz hs hf hh hd hq hb).1
  intro r hr
  obtain ⟨ho,_,hu⟩ := hp r hr
  rw [Nat.one_pow,Nat.mul_one] at hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ho⟩

def spanHeadSet (z B : Nat) := z.primeFactors.filter (fun r=>r≤B ∧ 2<r)

theorem span_head_tail (z B : Nat) :
    z.primeFactors.card ≤ (spanHeadSet z B).card + (spanTailSet z B).card + 1 := by
  have hu : z.primeFactors ⊆ insert 2 (spanHeadSet z B ∪ spanTailSet z B) := by
    intro r hr
    have hh := (Nat.mem_primeFactors.mp hr).1.two_le
    apply Finset.mem_insert.mpr
    by_cases h₀ : r=2
    · exact .inl h₀
    right
    apply Finset.mem_union.mpr
    exact (le_or_gt r B).imp
      (fun hl=>Finset.mem_filter.mpr ⟨hr,hl,by omega⟩)
      (fun hl=>Finset.mem_filter.mpr ⟨hr,hl,by omega⟩)
  exact Nat.le_trans (Nat.le_trans (Finset.card_le_card hu) (Finset.card_insert_le ..))
    (Nat.add_le_add_right (Finset.card_union_le ..) _)

theorem Peak.span_thin_square (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*B^8≤q) (hb : 6≤B) :
    (spanHeadSet z B).card^2≤180*(spanTailSet z B).card+(spanHeadSet z B).card ∧
    (z.primeFactors.card-((spanTailSet z B).card+2))^2≤180*(spanTailSet z B).card := by
  have h₀ : (spanHeadSet z B).card.choose 2≤90*(spanTailSet z B).card := by
    apply h.span_thin_choose hz hs hf hh hd hq hb _ (by decide : 0<2) (Nat.le_refl _)
    intro r hr
    obtain ⟨hr,hl,hr'⟩ := Finset.mem_filter.mp hr
    obtain ⟨hp,hr,_⟩ := Nat.mem_primeFactors.mp hr
    exact ⟨⟨prime_iff.mpr hp,hr⟩,hr',hl⟩
  have h₂ := span_head_tail z B
  have h₃ : (spanHeadSet z B).card*(spanHeadSet z B).card=
      2*(spanHeadSet z B).card.choose 2+(spanHeadSet z B).card := by
    let n := (spanHeadSet z B).card
    have h₄ : n*(n-1) = 2*(n.choose 2) := by
      rw [Nat.choose_two_right]
      apply Eq.symm
      apply Nat.mul_div_cancel'
      rcases Nat.even_or_odd n with hn|hn
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp hn) _
      exact dvd_mul_of_dvd_right (by obtain ⟨u,hu⟩ := hn;omega) _
    rw [Nat.mul_sub,Nat.mul_one] at h₄
    have h₅ : n≤n*n := by nlinarith
    change n*n=2*(n.choose 2)+n
    omega
  rw [Nat.pow_two]
  refine ⟨by omega,?_⟩
  apply Nat.le_trans (Nat.pow_le_pow_left
    (by omega : z.primeFactors.card-((spanTailSet z B).card+2)≤(spanHeadSet z B).card-1) 2)
  have h₄ := Nat.mul_le_mul_right ((spanHeadSet z B).card-1)
    (Nat.sub_le (spanHeadSet z B).card 1)
  rw [Nat.pow_two]
  by_cases hu : (spanHeadSet z B).card=0
  · simp [hu]
  have h₅ := Nat.mul_sub (spanHeadSet z B).card (spanHeadSet z B).card 1
  rw [Nat.mul_one] at h₅
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.span_thin_choose
#print axioms A211384Rounding.Peak.span_thin_square
