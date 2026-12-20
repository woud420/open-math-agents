import A211384Track22FiniteReturnSlice

/-!
# Four selected rows can pay a square jump only at the factors 2, 3, 5, 7
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.return_old_four (h : Prior n) {l : List Nat} (hp : IsPrime p) (hx : 1<x)
    (hn : p*x≤n) (hc : ¬IsPrime x) (ho : l.Pairwise (· > ·))
    (he : ∀ i∈l,ReturnOld p x i) (hl : l.length≤3)
    (hu : a (p*x-1)^2<3*(fee p l*a x)) :
    ∃ w, p=2 ∧ x=105*w ∧ l=[35*w,21*w,15*w] := by
  have hh := hp.large
  have hx' := hx
  have hx := Nat.zero_lt_of_lt hx
  have hv := lt_index hh hx
  have hi : 2≤p*x-1 := by omega
  have h₀ : a (p*x-1)^2<fee p l*a 2*a x := by
    rw [show a 2=3 by decide,Nat.mul_comm _ 3,Nat.mul_assoc];exact hu
  have ht : 3≤l.length := by
    by_contra! hb
    apply Nat.not_lt_of_ge _ h₀
    rw [Nat.pow_two]
    apply Nat.mul_le_mul _ (term_mono (by omega : x≤p*x-1))
    cases l with
    | nil => rw [fee_nil,Nat.one_mul];exact term_mono hi
    | cons i l =>
      obtain ⟨h₁,h₂⟩ := (he i (.head _)).idx hx hc
      rcases l with _|⟨j,l⟩
      · rw [fee_cons,fee_nil,Nat.mul_one]
        exact le_trans (Nat.mul_le_mul_left _ (term_mono h₁)) (by
          rw [quot];exact term_mono (by omega))
      have hj := he j (.tail _ (.head _))
      have hw := h.return_old_pair hp hx hn hc (he i (.head _)) hj
        ((List.pairwise_cons.mp ho).1 j (.head _))
      rw [show l=[] from List.eq_nil_of_length_eq_zero
        (by simp only [List.length_cons] at hb;omega),fee_cons,fee_cons,fee_nil,Nat.mul_one]
      exact le_trans (Nat.mul_le_mul_left _ (term_mono (hj.idx hx hc).1)) hw
  obtain ⟨i,j,d,e,_,_,_,hij,hjd,_,_,rfl⟩ := delete_three_left ho
    (fun i hi=>(he i hi).removed) ht
  have he' : e=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hl;omega)
  have hi := he i (.head _)
  have hj := he j (.tail _ (.head _))
  have hd := he d (.tail _ (.tail _ (.head _)))
  obtain ⟨r,s,t,w,hr,hs',ht',h₁,h₂,h₃,hw,hx',hi',hj',hd'⟩ :=
    hi.three hj hd hx hij hjd
  have hu₂ := (hd.idx hx hc).1
  rw [he',fee_cons,fee_cons,fee_cons,fee_nil,Nat.mul_one,←Nat.mul_assoc (Q p i)] at h₀
  by_cases hp' : p=2
  · subst p
    by_cases hh : 11≤t
    · have hi := h.span_even_front_three hn (by omega : 1< i) (by omega : 1<j)
        hr hs' h₁ h₂ h₃ (by rw [hi',hx']) (by rw [hj',hx'];ac_rfl)
        (by rw [hd',hx'];ac_rfl) hjd hij hh
      rw [Nat.pow_two] at h₀
      exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul
        (le_trans (Nat.mul_le_mul_left _ (term_mono hu₂)) hi)
        (term_mono (by omega : x≤2*x-1))) h₀)
    have := lane_small_prime hs' (by omega)
    have := lane_small_prime ht' (by omega)
    have hr₂ := odd_prime_not_even hr (by omega)
    obtain ⟨rfl,rfl,rfl⟩ : r=3 ∧ s=5 ∧ t=7 := by omega
    exact ⟨w,rfl,by omega,by rw [he',show 35*w=i by omega,show 21*w=j by omega,
      show 15*w=d by omega]⟩
  have hh := h.span_fee_high hp hr hs' ht' hw (by omega) h₁ h₂ h₃
    (congrArg (p*·) hx') hn
  unfold spanFee at hh
  rw [←hx',←hi',←hj',←hd'] at hh
  exact False.elim (Nat.not_lt_of_ge (le_trans (le_of_eq (by ac_rfl)) (le_trans
    (Nat.mul_le_mul_right _ (term_mono hu₂)) hh)) h₀)

end A211384Rounding
#print axioms A211384Rounding.Prior.return_old_four
