import A211384Track22FiniteSpanGroupEvenFront

/-!
# Unboundedly many binary deletion groups at even bases
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_group_even (h : Prior n) (hx : 2≤x) (hn : 2*x≤n)
    (hc : ¬IsPrime x) (hm : a (2*x)=modulus (2*x))
    (he : ¬105∣x) (ht : ¬SpanFourDense 14 (2*x)) :
    Q 2 x * a 2≤a (2*x-1) := by
  obtain ⟨l,ho,hl⟩ := span_removals (p:=2) (by omega : 0<x)
  have hj := deletion_bound twoPrime (by omega : 0<x) hl
    (by rw [Nat.one_mul];exact Nat.le_of_eq hm : a (2*x)≤1*modulus (2*x))
  rw [Nat.one_mul] at hj
  have hd : SpanFourSet x x l := by
    intro d hk
    obtain ⟨p,hp,hp',hp''⟩ := (hl _).mp hk
    have := hp.large
    exact ⟨p,⟨hp,d,hp''⟩,by omega,hp''⟩
  have ha : ∀ i∈l, 1< i := by
    intro i hi
    obtain ⟨p,fp,_,ep⟩ := hd _ hi
    have := Nat.pos_of_mul_pos_left (by omega : 0<p*i)
    have : i≠1 := by intro hh;rw [hh,Nat.mul_one] at ep;exact hc (ep.symm ▸ fp.prime)
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ hj)
  cases l with
  | nil => rw [fee_nil,Nat.one_mul];exact term_mono (by omega)
  | cons d l =>
    obtain ⟨p,fp,hp,ep⟩ := hd d (.head _)
    have hp' : 3≤p := hp
    have hd' := ha d (.head _)
    have := Nat.mul_le_mul_right d hp'
    have hd'₁ : SpanFourSet (2*x) x (d::l) := by
      intro i hi
      obtain ⟨r,hr,hr',er⟩ := hd i hi
      exact ⟨r,⟨hr.prime,Nat.dvd_mul_left_of_dvd hr.dvd _⟩,hr',er⟩
    apply h.span_break_full twoPrime (.inl ⟨rfl,by decide⟩)
      (hd'₁.breaks (by omega) ht) ho hd' (by omega) (fun _ hi=>ha _ (.tail _ hi))
    intro front hv hs hw u _ hu hu'
    exact h.span_group_even_front hn ep fp hp hd' he
      hv (List.pairwise_cons.mpr ⟨fun _ hi=>(List.pairwise_cons.mp ho).1 _ (hs hi),hw⟩)
      (fun _ hi=>hd.tail _ (hs hi)) hu hu'
      (fun _ hi=>ha _ (.tail _ (hs hi)))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_group_even
