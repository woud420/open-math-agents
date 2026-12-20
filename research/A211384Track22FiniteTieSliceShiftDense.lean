import A211384Track22FiniteTieSliceShift

/-!
# A shifted obstruction involves two or three mutually exclusive active divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def TieContact (p w : Nat) (l : List Nat) :=
  (∃ i∈l, ∃ j∈l, j< i ∧ i<p*j ∧ w<p*(tieStride p*i)) ∨
  (∃ d∈l, ∃ i∈l, ∃ j∈l, j< i ∧ i<d ∧ i<p*j ∧ d<p*(tieStride p*i))

theorem tie_remove_order (hx : 0<x) (ho : l.Pairwise (· > ·))
    (hl : ∀ d∈l, Removed p x d) :
    l.Pairwise (fun i j=>j< i ∧ p*x≤p*j*i) := by
  induction l with
  | nil => exact .nil
  | cons d l ih =>
    obtain ⟨hd,ho⟩ := List.pairwise_cons.mp ho
    obtain ⟨he,hl⟩ := List.forall_mem_cons.mp hl
    exact List.pairwise_cons.mpr ⟨fun i hi=>⟨hd i hi,tie_gap_pair hx he (hl i hi)
      (hd i hi)⟩,ih ho hl⟩

theorem TieModMinimal.contact (h : TieModMinimal p x b l) (hp : TieLeast p (p*x))
    (hx : 0<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hw : 5*(p*x)≤6*w)
    (hn : w<n) (hh : Prior n) (hg : TieGap n (p*x) (c*b^(x.log2+1)))
    (hb : 0<b) (hc : a u*a w<c*modulus (p*x)) :
    TieContact p w l := by
  have hp' := hp.1.large
  have hv := Nat.mul_le_mul_right x hp'
  have hw' : p*x≤w^6 := by
    have ht := Nat.mul_le_mul_left w (by omega : 2≤w)
    have hk := Nat.pow_le_pow_right (by omega : 0<w) (by decide : 2≤6)
    rw [Nat.pow_two] at hk
    omega
  by_contra! he
  have ho := tie_remove_order hx h.sorted h.deleted
  have ht := fun d hd=>hp.fit hs hx (h.deleted d hd) hw
  have h₁ : TieAllow p w l := ⟨fun d hd=>(ht d hd).2.1,fun i hi j hj hv hu=>
    Nat.le_of_not_lt (fun he'=>he (.inl ⟨i,hi,j,hj,hv,hu,he'⟩))⟩
  have h₂ : TieSparse p l := fun d hd i hi j hj hv hu hh=>
    Nat.le_of_not_lt (fun he'=>he (.inr ⟨d,hd,i,hi,j,hj,hv,hu,hh,he'⟩))
  have h₃ := hg.overlap hh hp.1 hn hw' (fun d hd=>⟨(ht d hd).1,(ht d hd).2.2⟩) ho h₂ h₁
  have h₄ := Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left _ (h.pay hp.1 hx hb))
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul
    (term_mono (by omega : x≤u)) h₃)) h₄

end A211384Rounding
#print axioms A211384Rounding.tie_remove_order
#print axioms A211384Rounding.TieModMinimal.contact
