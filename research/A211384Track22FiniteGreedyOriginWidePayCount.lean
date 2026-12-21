import A211384Track22FiniteGreedyOriginWidePaySeparate

/-!
# A binomial lower bound for large tall multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

def originPaySet (n z v u : Nat) :=
  n.properDivisors.filter fun d=>z≤d ∧ ¬d∣u ∧ v<multiplier d

theorem OriginFace.count (o : OriginFace n x c K) (h : Prior n) (hn : 0<n)
    (hz : 1<z) (hl : n<2^k*z) (hi : i<K.card)
    (hb : 0<b) (hv : 0<v)
    (hc : (a (z-1)*v^k)^(residual (Q (n/x) x) b).primeFactors.card*b≤c)
    (hm : m*(residual (Q (n/x) x) b).primeFactors.card< i) :
    K.card.choose i≤(K.card-(m+1)).choose (i-(m+1))*
      (originPaySet n z v x).card := by
  classical
  let L := K.powersetCard i
  have h₁ : ∀ S∈L,∃ d∈originPaySet n z v x,d∣originFaceIndex x S ∧
      ∃ T⊆S,m<T.card ∧ ∀ r∈T,¬d∣originFaceIndex x (S.erase r) := by
    intro S hs
    obtain ⟨hs,hc'⟩ := Finset.mem_powersetCard.mp hs
    have hs' : S⊂K := ⟨hs,fun h=>Nat.not_le_of_gt (by omega : S.card<K.card)
      (Finset.card_le_card h)⟩
    obtain ⟨t,ht,w,d,hw,hw',hd,h₃,h₄,h₅⟩ := o.sites (m:=m) h hn hz hl hs' hb hv hc (by omega)
    have h₆ := Nat.dvd_trans h₄ (o.dvd hs)
    have h₇ := lt_of_le_of_lt (Nat.le_of_dvd (o.pos hs) h₄) (o.strict hn hs')
    obtain ⟨T,hT,hc'',he⟩ := h₅
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0<T.card by omega)
    have h₈ : ¬d∣x := fun h=>he _ hr (Nat.dvd_trans h (Nat.dvd_mul_left ..))
    exact ⟨d,Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨h₆,h₇⟩,hd,h₈,
      lt_of_lt_of_le hw' (Nat.le_of_dvd (mul_pos_of_step (by omega)) h₃)⟩,
      h₄,T,hT,hc'',he⟩
  choose! f hf using h₁
  have h₂ : L.image f⊆originPaySet n z v x := by
    intro d hd
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hd
    exact (hf _ hs).1
  rw [←Finset.card_powersetCard]
  apply le_trans _ (Nat.mul_le_mul_left _ (Finset.card_le_card h₂))
  apply Finset.card_le_mul_card_image
  intro d hd
  obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨_,h₃,T,hT,hc',he⟩ := hf _ hs
  obtain ⟨V,hV,hV'⟩ := Finset.exists_subset_card_eq hc'
  have h₄ := (Finset.mem_powersetCard.mp hs).1
  apply origin_pay_fiber _ ((hV.trans hT).trans h₄) hV'
  intro U hu
  obtain ⟨hu,he'⟩ := Finset.mem_filter.mp hu
  obtain ⟨h₅,h₆⟩ := Finset.mem_powersetCard.mp hu
  refine ⟨h₅,h₆,?_⟩
  intro r hr
  exact o.separate h₄ h₅ (hT (hV hr)) h₃ (he _ (hV hr))
    (by rw [←he'];exact (hf _ hu).2.1)

end A211384Rounding
#print axioms A211384Rounding.OriginFace.count
