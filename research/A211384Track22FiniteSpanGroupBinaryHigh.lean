import A211384Track22FiniteSpanGroupBinaryFront

/-!
# Forcing four nearby primes when the least odd prime is at least eleven
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

def SpanAbove (x k : Nat) := ∀ p, Factor x p → 2<p → k≤p

theorem Prior.span_group_high (h : Prior n) (hx : 26≤x) (hn : x<n)
    (hc : ¬IsPrime x) (hm : a (2*x)=modulus (2*x))
    (he : SpanAbove x 11) (ht : ¬SpanFourDense 14 x) :
    Q 2 x * a 2≤a (x-1) := by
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
    have hp' := he p fp hp
    have hd' := ha d (.head _)
    have := Nat.mul_le_mul_right d hp'
    apply h.span_break_full twoPrime (.inl ⟨rfl,by decide⟩)
      (hd.breaks (by omega) ht) ho hd' (by omega) (fun _ hi=>ha _ (.tail _ hi))
    intro front hv hs hw u _ hu hu'
    exact h.span_group_binary_front (by omega) hn fp.prime hp' ep hd'
      hv (List.pairwise_cons.mpr ⟨fun _ hi=>(List.pairwise_cons.mp ho).1 _ (hs hi),hw⟩)
      (fun _ hi=>hd.tail _ (hs hi)) hu hu'

end A211384Rounding
#print axioms A211384Rounding.Prior.span_group_high
