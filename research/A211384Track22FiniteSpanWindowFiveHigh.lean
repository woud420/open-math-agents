import A211384Track22FiniteSpanWindowFiveEven

/-!
# All even peaks outside four small divisibility families
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_five_even_high (h : Prior n) (hx : 2≤x) (hn : 2*x≤n)
    (hc : ¬IsPrime x) (hm : a (2*x)=modulus (2*x))
    (hb : a (2*(2*x))=modulus (2*(2*x))) (he : ¬SpanFirstFour x)
    (ht : ¬SpanFiveWindow 20736 (2*x)) :
    8*a (2*(2*x))≤a (2*x-1)^3 := by
  obtain ⟨l,ho,hl⟩ := span_removals (p:=2) (by omega : 0<x)
  have hj := span_five_double (by omega) hl hm hb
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
  apply Nat.le_trans (Nat.mul_le_mul (by decide : 8≤3*a 2) hj)
  cases l with
  | nil =>
    rw [fee_nil,Nat.one_mul,Nat.pow_succ,Nat.pow_two]
    have h₁ := term_mono (by omega : 2≤2*x-1)
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_trans (by decide : 3≤a 2) h₁) h₁)
      (term_mono (by omega))
  | cons d l =>
    obtain ⟨p,fp,hp,ep⟩ := hd d (.head _)
    have hp' : 3≤p := hp
    have hd' := ha d (.head _)
    have := Nat.mul_le_mul_right d hp'
    have hd'₁ : SpanFourSet (2*x) x (d::l) := by
      intro i hi
      obtain ⟨r,hr,hr',er⟩ := hd i hi
      exact ⟨r,⟨hr.prime,Nat.dvd_mul_left_of_dvd hr.dvd _⟩,hr',er⟩
    rw [fee_cons,show 3*a 2*(Q 4 d*fee 4 l*a x)=(3*a x*Q 4 d)*(fee 4 l*a 2) by ac_rfl]
    apply h.span_five_window_full (by decide : 0<4) (.inl ⟨rfl,rfl⟩)
      (hd'₁.five_skip (by omega) ht) ho hd' (by omega) (fun _ hi=>ha _ (.tail _ hi))
    intro front hv hs hw u hvv hu hu'
    exact h.span_window_five_even hn ep fp hp hd' he
      hv (List.pairwise_cons.mpr ⟨fun _ hi=>(List.pairwise_cons.mp ho).1 _ (hs hi),hw⟩)
      (fun _ hi=>hd.tail _ (hs hi)) hvv hu hu'

end A211384Rounding
#print axioms A211384Rounding.Prior.span_five_even_high
