import A211384Track22FiniteSpanProjectShift

/-!
# A binary drop with large other prime requires a factor of three
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat} {l : Finset Nat}

theorem SpanFriend.select (h : SpanFriend z p r) (hp : 5≤p) (hr : 5≤r) :
    ∃ t u, SpanFriend z t u ∧ SpanShiftable t := by
  have h₁ := lane_small_prime h.1.prime (by omega)
  have h₂ := lane_small_prime h.2.1.prime (by omega)
  have h₃ := h.2.2.2.2.1
  have h₄ := h.2.2.2.2.2.1
  have h₅ := h.2.2.2.2.2.2
  by_cases hh : 7≤p ∧ p≠13
  · exact ⟨p,r,h,span_project_shiftable h.1.prime hh.1 hh.2⟩
  exact ⟨r,p,h.symm,span_project_shiftable h.2.1.prime (by omega) (by omega)⟩

theorem SpanCeiling.shift (h : SpanCeiling z 2) (hp : Prior n) (hn : z≤n)
    (hz : 27≤z) (hl : SpanSheet z l) (hh : SpanFriend z p r)
    (hs : SpanShiftable p) (ht : ¬3∣z) (he : a (2*z)=modulus (2*z)) :
    Q 2 z*7≤a (z-1) := by
  obtain ⟨i,hi⟩ := hh.1.dvd
  have hp' := hh.2.2.1
  have hi' := (hl.1 _).mpr ⟨p,hh.1.prime,by omega,hi⟩
  have hi'' := (hl.2 _ hi').1
  obtain ⟨m,hm,ho,hm',hm''⟩ := hs
  have h₁ := Nat.mul_le_mul_right i hm'
  have h₂ := Nat.mul_lt_mul_of_pos_right hm'' (by omega : 0< i)
  rw [Nat.mul_assoc,←hi,Nat.mul_assoc] at h₁
  rw [Nat.mul_assoc,←hi] at h₂
  have h₃ := hp.scale twoPrime (by omega : 1< i) hm (.inr ho) (by omega)
  have h₄ : ∀ j∈l.erase i,j≥6 ∧ 2*j≤m*i := by
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).2
    obtain ⟨s,fs,hs,hj''⟩ := (hl.1 _).mp hj'
    have hs' : s≠3 := by intro h;subst s;exact ht ⟨j,hj''⟩
    have hs'' := fs.large
    have hs''' := lane_small_prime fs (by omega)
    have := Nat.mul_le_mul_right j (by omega : 5≤s)
    exact ⟨(hl.2 _ hj').1,by omega⟩
  have h₅ := Nat.le_trans (Nat.mul_le_mul_left _ (by decide : 7≤a 6))
    (span_project_chain h₄ (h.without hh hz hl hi) (by omega))
  apply Nat.le_trans (Nat.mul_le_mul_right _ (hl.quot hz he))
  rw [←Finset.mul_prod_erase _ _ hi',Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul h₃ h₅) (by rw [quot];exact term_mono (by omega))

theorem SpanDrop.third (h : SpanDrop q z (a (z-1))) (hq : 8*z≤q)
    (hs : SmallFour z) (he : a (2*z)=modulus (2*z))
    (hh : a (z-1)<2*(Q 2 z+1)) : 3∣z := by
  have hz := h.2.1
  obtain ⟨l,hl⟩ := span_project_sheet hz hs
  obtain ⟨p,r,hf,hr⟩ := hl.close hz he hh
  by_contra ht
  have hp : p≠3 := by intro e;subst p;exact ht hf.1.dvd
  have hp' := hf.2.2.1
  have hp'' := lane_small_prime hf.1.prime (by omega)
  obtain ⟨s,t,hs',het⟩ := hf.select (by omega) (by omega)
  have hn := Nat.le_mul_of_pos_left z (by omega : 0<2*q)
  have := (h.ceiling hq hs he).shift h.1.before hn hz hl hs' het ht he
  have := above (by omega : 1<z-1)
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanFriend.select
#print axioms A211384Rounding.SpanCeiling.shift
#print axioms A211384Rounding.SpanDrop.third
