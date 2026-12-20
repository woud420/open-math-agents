import A211384Track22FiniteSpanGridSplit

/-!
# Moving the entire cost above the gap below one earlier index
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

def spanGridCost (k : Nat) := 2*2^k+3^k

theorem Prior.span_grid_group (h : Prior n) {b : Nat} (hp : IsPrime p)
    (hb : (p=2 ∧ 2*2^k≤b) ∨ (p≠2 ∧ p^k≤b)) (hl : l.Pairwise (· > ·)) (ht : l.length≤k)
    (hx : 1<x) (hy : x≤y) (hn : y<n)
    (hd : ∀ d∈l, x≤d ∧ b*d≤y) :
    fee p l*a x ≤ a y := by
  have hr : fee p l = fee p l.reverse := by rw [fee,fee,List.map_reverse,List.prod_reverse]
  rw [hr]
  have ho := List.pairwise_reverse.mpr (show List.Pairwise (fun u v=>v<u) l from hl)
  have hd' : ∀ d∈l.reverse, x≤d := fun _ hh=>(hd _ (List.mem_reverse.mp hh)).1
  rcases hb with ⟨rfl,hb⟩|⟨he,hb⟩
  · have hs : ∀ d∈l.reverse, 2*(2^(0+l.reverse.length)-1)*d≤y := by
      intro d hh
      apply Nat.le_trans _ (hd _ (List.mem_reverse.mp hh)).2
      apply Nat.mul_le_mul_right
      rw [List.length_reverse,Nat.zero_add]
      have h₁ := Nat.pow_le_pow_right (by decide : 0<2) ht
      omega
    rcases h.grid_collect ho hx hd' hn hs with hm|hm
    · rwa [show gridStep 0=1 by decide,Nat.one_mul] at hm
    rw [hm,fee_nil,Nat.one_mul]
    exact term_mono hy
  have hs : ∀ d∈l.reverse, p^l.reverse.length*(1*d)≤y := by
    intro d hh
    rw [Nat.one_mul,List.length_reverse]
    exact Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.pow_le_pow_right (by have := hp.large;omega : 0<p) ht) hb))
        (hd _ (List.mem_reverse.mp hh)).2
  rcases h.grid_odd hp he ho hx (by decide : 0<1) hd' hn hs with hm|hm
  · rwa [Nat.one_mul] at hm
  rw [hm,fee_nil,Nat.one_mul]
  exact term_mono hy


theorem Prior.span_grid_cut (h : Prior n) {z B : Nat} (hz : 0<z) (hx : 0<x)
    (ht : 1<t) (hl : z≤t^k) (hb : t≤B) (hs : SpanVacant z (spanGridCost k) B)
    (hh : l.Pairwise (· > ·)) (hf : ∀ i∈l, ∃ p, Factor z p ∧ x=p*i)
    (hy : 1<y) (hu : y≤x) (he : ∀ i∈l,y≤ i) (hn : x<n) (hp : p=2 ∨ p=3) :
    ∃ l' : List Nat, l'⊆l ∧ l'.Pairwise (· > ·) ∧ SpanSet z x B l' ∧
      ∃ m,y≤m ∧ m≤x ∧ (∀ i∈l', m≤ i) ∧ fee p l*a y≤fee p l'*a m := by
  obtain ⟨front,tail,rfl,hm,h₁,h₂⟩ := span_grid_split hz hx ht hl hb hs hh hf
  obtain ⟨ho,ho',_⟩ := List.pairwise_append.mp hh
  have ha : ∀ i∈tail, y≤ i := fun _ hi=>he _ (List.mem_append.mpr (.inr hi))
  let m := max y (x/B)
  have h₃ : ∀ i∈front, m≤ i := by
    intro i hi
    obtain ⟨r,fr,hr,hi'⟩ := hm i hi
    have h₀ := fr.prime.large
    have h₄ : x/B≤x/r := Nat.div_le_div_left hr (by omega)
    have h₅ : x/r=i := by rw [hi',Nat.mul_div_cancel_left _ (by omega)]
    have := he _ (List.mem_append.mpr (.inl hi))
    unfold m
    omega
  have h₄ : ∀ i∈tail, y≤ i ∧ spanGridCost k*i≤m :=
    fun i hi=>⟨ha _ hi,Nat.le_trans (h₂ _ hi) (le_max_right _ _)⟩
  have hp' : IsPrime p := hp.elim (fun e=>e.symm ▸ twoPrime) (fun e=>e.symm ▸ threePrime)
  have h₅ : (p=2 ∧ 2*2^k≤spanGridCost k) ∨ (p≠2 ∧ p^k≤spanGridCost k) := by
    unfold spanGridCost
    rcases hp with rfl|rfl
    · exact .inl ⟨rfl,Nat.le_add_right ..⟩
    exact .inr ⟨by decide,Nat.le_add_left ..⟩
  have h₆ := Nat.div_le_self x B
  have hn' : m≤x := by unfold m;omega
  refine ⟨front,fun _ hi=>List.mem_append.mpr (.inl hi),ho,hm,
    m,le_max_left _ _,hn',h₃,?_⟩
  rw [span_fee_append,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (h.span_grid_group hp' h₅ ho' h₁ hy (le_max_left _ _)
    (by omega) h₄)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_grid_group
#print axioms A211384Rounding.Prior.span_grid_cut
