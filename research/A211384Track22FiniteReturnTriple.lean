import A211384Track22FiniteReturnLeast

/-!
# Three distinct prime contributors force a binary base divisible by 210
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieLeast.return_three (ht : TieLeast p (p*x)) (h : Prior n)
    (hx : 0<x) (hn : p*x≤n) (hs : SmallFour (p*x))
    (ha : a (p*x)=modulus (p*x)) (hd : s∣Q p x)
    (hh : s.primeFactors.card≤3) (hu : a (p*x-1)^2<b*(s*a x)) (hb : b≤a p) :
    ∃ w,0<w ∧ p=2 ∧ x=105*w ∧ s∣Q 2 (35*w)*Q 2 (21*w)*Q 2 (15*w) := by
  obtain ⟨l,ho,he,hl,hvd⟩ := return_list ht.1 hx ha hd
  have hi := ht.1.large
  have hv' := lt_index hi hx
  have hh : p<p*x := by
    obtain ⟨a,b,c,t,h₁,_,_,ht',_,_,_⟩ := hs
    have hu : 0<p*x := by omega
    have hp := Nat.le_of_dvd hu ht'.dvd
    have hp' := ht.2 a h₁
    omega
  have hj₂ := Nat.le_of_dvd (fee_pos (by omega) hx he) hvd
  have hu' := Nat.lt_of_lt_of_le hu (Nat.mul_le_mul hb (Nat.mul_le_mul_right _ hj₂))
  by_cases hv : l.length≤2
  · have hl' := h.least_delete_pairs ht hx hn hs ho he
      (fun i hi=>ht.large hs hx (he i hi)) hh (k:=1) (by omega)
    rw [Nat.pow_one,Nat.pow_one] at hl'
    rw [Nat.pow_two,Nat.mul_left_comm,←Nat.mul_assoc] at hu'
    exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul hl'
      (term_mono (by omega : x≤p*x-1))) hu')
  obtain ⟨i,j,d,e,hi,hj,hd,hij,hjd,_,_,rfl⟩ := delete_three_left ho he (by omega)
  have he' : e=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hl;omega)
  obtain ⟨r,s,t,w,hr,hs',ht',h₁,h₂,h₃,hw,hx',hi',hj',hd'⟩ :=
    delete_triple ht hx hi hj hd hij hjd
  have hu₀ := ht.large hs hx hi
  have hu₁ := ht.large hs hx hj
  have hu₂ := ht.large hs hx hd
  rw [he',fee_cons,fee_cons,fee_cons,fee_nil,Nat.mul_one,←Nat.mul_assoc (Q p i)] at hu' hvd
  by_cases hp : p=2
  · subst p
    by_cases hh : 11≤t
    · have hi := h.span_even_front_three hn (by omega : 1< i) (by omega : 1<j)
        hr hs' h₁ h₂ h₃ (by rw [hi',hx']) (by rw [hj',hx'];ac_rfl)
        (by rw [hd',hx'];ac_rfl) hjd hij hh
      rw [Nat.pow_two,Nat.mul_left_comm,←Nat.mul_assoc] at hu'
      exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul
        (le_trans (Nat.mul_le_mul_left _ (term_mono hu₂)) hi)
        (term_mono (by omega : x≤2*x-1))) hu')
    have := lane_small_prime hs' (by omega)
    have := lane_small_prime ht' (by omega)
    have hr₂ := odd_prime_not_even hr (by omega)
    obtain ⟨rfl,rfl,rfl⟩ : r=3 ∧ s=5 ∧ t=7 := by omega
    exact ⟨w,hw,rfl,by omega,by rwa [show 35*w=i by omega,show 21*w=j by omega,
      show 15*w=d by omega]⟩
  have hh := h.span_fee_high ht.1 hr hs' ht' hw (by omega) h₁ h₂ h₃
    (congrArg (p*·) hx') hn
  unfold spanFee at hh
  rw [←hx',←hi',←hj',←hd'] at hh
  exact False.elim (Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_right _
    (term_mono hu₂)) hh) hu')

end A211384Rounding
#print axioms A211384Rounding.TieLeast.return_three
