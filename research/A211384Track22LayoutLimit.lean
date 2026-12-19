import A211384Track22LayoutCombine

/-!
# Consequences of the four deletion cost bound for all large factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option exponentiation.threshold 130000

theorem AboveTwo.layout_limit (hg : AboveTwo) (hc : LayoutCost) (b c : Nat) :
    ∃ t, ∀ n y, OddBand n b y → AllOver t y → c*modulus y<a y := by
  obtain ⟨u,hu⟩ := hg.five_only b c
  obtain ⟨v,hv⟩ := hg.five_rules (b+c)
  obtain ⟨w,hw⟩ := hg.triples.high ((b+c)^120000)
  obtain ⟨l,hl⟩ := log2_threshold 1000000100
  refine ⟨u+v+w+l+10^10,?_⟩
  intro n y h ht
  apply Nat.lt_of_not_ge
  intro hm
  obtain ⟨he,p,q,r,s,i,hf⟩ := hu n y h (fun p hp => by have := ht p hp;omega) hm
  have hp := ht p ⟨hf.primes.1,by rw [hf.product];exact Nat.dvd_mul_right ..⟩
  have hb : OddBand n (b+c) y :=
    ⟨h.before,⟨h.low.1,h.low.2.1,Nat.le_trans h.low.2.2 (by omega)⟩,h.odd⟩
  have hh := hv n y hb (fun p hp => by have := ht p hp;omega) he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf.order
  have := Nat.le_mul_of_pos_right q
    (Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) (by omega : 0<i)))
  obtain ⟨d,hd⟩ := high_exists (by omega : 1<q*(r*(s*i)))
  exact Nat.not_le_of_lt (hw _ _ (by omega) hd) (hh.bound_high hf hc
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega))) hd (hl _ (by omega)) (by omega))

theorem AboveTwo.layout_four (hg : AboveTwo) (hc : LayoutCost) (b : Nat) :
    ∃ t, ∀ n x l, OddBand n b x → PrimesOver l t → l.prod∣x → l.length≤4 := by
  obtain ⟨u,hu⟩ := hg.five_product b
  obtain ⟨v,hv⟩ := hg.layout_limit hc b b
  refine ⟨u+v+6,?_⟩
  intro n x l h hs hd
  obtain ⟨hh,hf⟩ := hu n x l h (fun p hp => ⟨(hs p hp).1,Nat.le_trans (by omega) (hs p hp).2⟩) hd
  apply Nat.le_of_not_lt
  intro he
  obtain ⟨_,hm,p,_,_,_,hp,_⟩ := hf (by omega)
  have hx := h.low.1
  have hp' := hp.prime.large
  have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd (by omega : 0<x)) hp.dvd
  exact Nat.not_le_of_lt (hv n l.prod ⟨h.before,h.part hd (by omega),
    fun hh => h.odd (Nat.dvd_trans hh hd)⟩ (fun r hr =>
    Nat.le_trans (by omega) (hs r (hs.mem hr.prime hr.dvd)).2)) hm

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.layout_limit
#print axioms A211384Rounding.AboveTwo.layout_four
