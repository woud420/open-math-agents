import A211384Track22FiniteScaleRemainder

/-!
# Recovering the prime divisors from overlapping intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ScalePacket (z w p : Nat) (e : Finset Nat) :=
  (∀ r∈e, Factor z r ∧ w<r) ∧ (∀ r∈e, ∀ s∈e,r<p*s)

theorem scale_packet {l : Finset Nat} (hz : 0<z) (h : TieLeast w (w*z))
    (hm : ∀ i∈l, Removed w z i)
    (hl : ¬ScaleWidth p l k) :
    ∃ e, ScalePacket z w p e ∧ k<e.card := by
  classical
  unfold ScaleWidth at hl
  push Not at hl
  obtain ⟨i,hi,hs⟩ := hl
  let m := l.filter (fun j=>i≤j ∧ j<p*i)
  let f := fun j => z/j
  have hm : ∀ j∈m, Factor z (f j) ∧ w<f j ∧ z=f j*j ∧ i≤j ∧ j<p*i := by
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    obtain ⟨r,hr,hr',he⟩ := hm _ hj
    have h₁ : f j=r := by unfold f;rw [he,Nat.mul_div_cancel _ (Nat.pos_of_dvd_of_pos (hm _ hj).dvd hz)]
    rw [h₁]
    have ht := h.2 r ⟨hr,Nat.dvd_mul_left_of_dvd (show r∣z from ⟨j,he⟩) w⟩
    exact ⟨⟨hr,j,he⟩,by omega,he,hj'⟩
  have hf : Set.InjOn f m := by
    intro s hs t ht he
    obtain ⟨_,_,hs',_⟩ := hm s hs
    obtain ⟨_,ht',ht'',_⟩ := hm t ht
    exact Nat.mul_left_cancel (by omega : 0<f t) (by rw [←ht'',←he,←hs'])
  refine ⟨m.image f,⟨?_,?_⟩,by rw [Finset.card_image_of_injOn hf];exact hs⟩
  · intro r hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(hm j hj).1,(hm j hj).2.1⟩
  intro r hr s hs
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨_,_,hu',hu'',_⟩ := hm u hu
  obtain ⟨_,hv',hv'',_,hv'''⟩ := hm v hv
  have ht := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hv''' (Nat.mul_le_mul_left _ hu'') : v<p*u) (by omega : 0<f v)
  apply Nat.lt_of_mul_lt_mul_right (a:=u)
  rw [←hu',Nat.mul_assoc]
  rw [Nat.mul_left_comm (f v) p,← hv''] at ht
  exact ht

end A211384Rounding
#print axioms A211384Rounding.scale_packet
