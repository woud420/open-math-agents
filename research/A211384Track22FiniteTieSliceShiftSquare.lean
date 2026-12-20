import A211384Track22FiniteTieSliceShiftResult

/-!
# At a square obstruction the two-deletion exception is exactly three and five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TieThird (p : Nat) (l : List Nat) :=
  ∃ d∈l, ∃ i∈l, ∃ j∈l, j< i ∧ i<d ∧ i<p*j ∧ d<p*(tieStride p*i)

theorem tie_square_contact (hp : IsPrime p) (hx : 0<x) (hi : Removed p x i)
    (hj : Removed p x j) (hr : ∀ r, Factor (p*x) r → p≤r)
    (hh : j< i) (he : i<p*j) (ht : p*x-1<p*(tieStride p*i)) :
    p=2 ∧ x=3*i ∧ x=5*j := by
  obtain ⟨r,fr,hr',er⟩ := hi
  obtain ⟨s,fs,_,es⟩ := hj
  have hp' := hp.large
  have h₁ := hr r ⟨fr,Nat.dvd_mul_left_of_dvd ⟨i,er⟩ _⟩
  have h₂ := span_remove_lt hx er es hh
  have h₃ : r≤tieStride p := by
    by_contra! hu
    have hv := Nat.mul_lt_mul_of_pos_right hu (Nat.pos_of_mul_pos_left (by omega : 0<r*i))
    have hw := Nat.mul_lt_mul_of_pos_left hv (by omega : 0<p)
    rw [←er] at hw
    omega
  unfold tieStride at h₃
  split at h₃
  · rw [show p=2 by assumption] at he
    have ht : s<6 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=j)
      rw [←es,er,show r=3 by omega]
      omega
    have := lane_small_prime fs (by omega)
    rw [show r=3 by omega] at er
    rw [show s=5 by omega] at es
    omega
  omega

theorem TieModContact.square (h : TieModContact d (d-1) b) (hd : 0<d) :
    ∃ p x l, d=p*x ∧ TieLeast p d ∧
        (TieThird p l ∨ p=2 ∧ ∃ i∈l, ∃ j∈l, x=3*i ∧ x=5*j) ∧
        (∀ i∈l, Removed p x i ∧ ∃ u, u∣i ∧ TieLargeMod p x b u) := by
  obtain ⟨p,x,l,f,rfl,hp,ht,h₁,h₂⟩ := h
  have hx := Nat.pos_of_mul_pos_left hd
  have hh : ∃ i∈l, ∃ j∈l, j< i := by
    rcases ht with ⟨i,hi,j,hj,hv,_⟩|⟨_,_,i,hi,j,hj,hv,_⟩ <;>
      exact ⟨i,hi,j,hj,hv⟩
  obtain ⟨i,hi,j,hj,hji⟩ := hh
  refine ⟨p,x,l,rfl,hp,?_,?_⟩
  · rcases ht with ⟨u,hu,v,hv,h₃,h₄,h₅⟩|ht
    · obtain ⟨hp',he,hf⟩ := tie_square_contact hp.1 hx (h₁ u hu).1 (h₁ v hv).1
        hp.2 h₃ h₄ h₅
      exact .inr ⟨hp',u,hu,v,hv,he,hf⟩
    exact .inl ht
  intro k hk
  refine ⟨(h₁ k hk).1,f k,(h₁ k hk).2,?_⟩
  by_cases he : k=i
  · exact (h₂ _ hk _ hj (by omega)).1
  exact (h₂ _ hk _ hi he).1

end A211384Rounding
#print axioms A211384Rounding.tie_square_contact
#print axioms A211384Rounding.TieModContact.square
