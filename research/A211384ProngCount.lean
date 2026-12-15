import A211384ProngSlopes

/-!
# Counting close nested pairs and separated points

Divide the primes by their quotient difference and the interval of
length L containing them. Every member of a group except its last
has a later nested crossing whose slopes determine the member.
-/

namespace A211384Prong
open Finset
set_option maxHeartbeats 2000000

theorem slope_count {p H L : ℕ} (hp : 3≤p) (hL : 0<L)
    (S : Finset ℕ) (k g : ℕ→ℕ)
    (hS : ∀ t∈S, p<t ∧ t≤2*p ∧ p*(p-1)≤k t*t ∧ k t*t<p^2 ∧ 1≤g t ∧ g t≤H)
    (hdis : ∀ t∈S, ∀ r∈S, t<r → g t=g r →
      k r*r<k t*t ∧ (k t+1)*(t-1)<(k r+1)*(r-1)) :
    S.card≤(p/L+1)*H+7*L^2 := by
  classical
  let f (t : ℕ) := ((t-p)/L,g t)
  let A := S.filter (fun t => ∃ r∈S, t<r ∧ f t=f r)
  let B := S \ A
  have hB : B.card≤(p/L+1)*H := by
    have h₀ : ∀ t∈B, f t∈range (p/L+1) ×ˢ Icc 1 H := by
      intro t ht
      obtain ⟨ht',_⟩ := mem_sdiff.mp ht
      obtain ⟨_,h₁,_,_,h₂,h₃⟩ := hS t ht'
      have h₄ : (t-p)/L≤p/L := Nat.div_le_div_right (show t-p≤p by omega)
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h₄),mem_Icc.mpr ⟨h₂,h₃⟩⟩
    have h₁ : Set.InjOn f B := by
      intro t ht r hr h
      obtain ⟨ht',ht''⟩ := mem_sdiff.mp ht
      obtain ⟨hr',hr''⟩ := mem_sdiff.mp hr
      rcases lt_trichotomy t r with h'|h'|h'
      · exact (ht'' (mem_filter.mpr ⟨ht',r,hr',h',h⟩)).elim
      · exact h'
      exact (hr'' (mem_filter.mpr ⟨hr',t,ht',h',h.symm⟩)).elim
    have := card_le_card_of_injOn f h₀ h₁
    rwa [card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel] at this
  have hA : A.card≤7*L^2 := by
    have h₀ : ∀ t∈A, ∃ r∈S, t<r ∧ r-t<L ∧ g t=g r := by
      intro t ht
      obtain ⟨ht',r,hr,htr,h⟩ := mem_filter.mp ht
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      have h₃ := Nat.div_add_mod (t-p) L
      have h₄ := Nat.div_add_mod (r-p) L
      have h₅ := Nat.mod_lt (r-p) hL
      have h₆ := (hS t ht').1
      rw [h₁] at h₃
      exact ⟨r,hr,htr,by omega,h₂⟩
    choose! R hR using h₀
    let code (t : ℕ) := ((R t-t,k t-k (R t)),t%7)
    have h₁ : ∀ t∈A, code t∈(range L ×ˢ range L) ×ˢ range 7 := by
      intro t ht
      obtain ⟨hr,htr,hL',he⟩ := hR t ht
      have ht' := (mem_filter.mp ht).1
      obtain ⟨h₂,h₃⟩ := hdis t ht' (R t) hr htr he
      obtain ⟨_,h₄,h₅,h₆,_⟩ := hS (R t) hr
      have h₇ := (slopes hp (hS t ht').1 htr h₄ h₅ h₆ h₂ h₃).2.1
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr hL',mem_range.mpr
        (h₇.trans_lt hL')⟩,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    have h₂ (t : ℕ) (ht : t∈A) (u : ℕ) (hu : u∈A) (h : code t=code u) (htu : t≤u) :
        t=u := by
      obtain ⟨hr,htr,_,he⟩ := hR t ht
      obtain ⟨hv,huv,_,he'⟩ := hR u hu
      have ht' := (mem_filter.mp ht).1
      have hu' := (mem_filter.mp hu).1
      obtain ⟨h₂,h₃⟩ := hdis t ht' (R t) hr htr he
      obtain ⟨h₂',h₃'⟩ := hdis u hu' (R u) hv huv he'
      obtain ⟨_,h₄,h₅,h₆,_⟩ := hS (R t) hr
      obtain ⟨_,h₄',h₅',h₆',_⟩ := hS (R u) hv
      obtain ⟨hh,hm⟩ := Prod.mk.inj h
      obtain ⟨ha,hb⟩ := Prod.mk.inj hh
      exact slopes_inj hp (hS t ht').1 htr h₄ h₅ h₆ h₂ h₃ (hS u hu').1 huv
        h₄' h₅' h₆' h₂' h₃' ha hb hm htu
    have h₃ : Set.InjOn code A := by
      intro t ht u hu h
      rcases le_total t u with h'|h'
      · exact h₂ t ht u hu h h'
      exact (h₂ u hu t ht h.symm h').symm
    have := card_le_card_of_injOn code h₁ h₃
    rwa [card_product,card_product,card_range,card_range,mul_comm (L*L),←sq] at this
  have h₀ : B.card+A.card=S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

#print axioms slope_count
end A211384Prong
