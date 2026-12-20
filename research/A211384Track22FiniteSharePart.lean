import A211384Track22FiniteShareRigid
import A211384Track22OriginPart

/-!
# Which prime power a proper divisor of either source can provide
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ShareOrigins.part (h : ShareOrigins x b r s i j u v)
    (hx : 0<x) (hu : a (x-1)<c*residual (Q 2 x) b) :
    let y := residual (residual (Q 2 x) b) (Q 2 j)
    0<y ∧ y∣Q 2 i ∧ (∀ t, IsPrime t → t∣y → t=r) ∧
      a (x-1)<c*y*Q 2 j := by
  have hi : i∣x := ⟨u,h.source.base.trans (Nat.mul_comm ..)⟩
  have hj : j∣x := ⟨v,h.other.base.trans (Nat.mul_comm ..)⟩
  have hf := h.cover (l:=[i,j]) ⟨i,.head _,Nat.dvd_refl _⟩ ⟨j,.tail _ (.head _),Nat.dvd_refl _⟩
  have hv := hf.pay (by decide) hx (by simpa using And.intro hi hj)
  rw [fee_cons,fee_cons,fee_nil,Nat.mul_one] at hv
  have hp := q_pos (by decide : 0<2) hx
  have ht := (residual_spec hp).mpr hv
  have ha := Nat.pos_of_dvd_of_pos (residual_dvd (Q 2 x) b) hp
  have hb := Nat.pos_of_dvd_of_pos (residual_dvd _ (Q 2 j)) ha
  refine ⟨hb,(residual_spec ha).mpr ht,?_,?_⟩
  · intro t hr hd
    have hw := Nat.dvd_trans hd (residual_dvd ..)
    have hs : t≠s := by
      rintro rfl
      rw [←residual_cancel hp,Nat.mul_comm b] at hd
      exact h.other.tie_missing (by decide) hr hj hd (Nat.dvd_refl _)
    by_contra he
    exact h.few ⟨t,r,s,hr,h.first,h.second,he,hs,h.different,hw,h.left,h.right⟩
  rw [Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ (Nat.le_of_dvd
    (Nat.mul_pos hb (q_pos (by decide) h.other.positive)) ((residual_spec ha).mp (Nat.dvd_refl _))))

theorem share_inner_price (h : Prior n) (ht : 0<t) (hn : 15*t≤n)
    (hi : i=3*t ∧ j=5*t ∨ i=5*t ∧ j=3*t)
    (hp : IsPrime p) (hp' : p≠2) (he : i=p*d)
    (hc : c≤a (t/2)) : c*(Q 2 j*Q 2 d)≤a (15*t-1) := by
  have hd := Nat.pos_of_mul_pos_left (by omega : 0<p*d)
  have hv := hp.large
  have ha := Nat.mul_le_mul_right d (by omega : 3≤p)
  by_cases hh : d≤t
  · have h₁ := h.origin_fit (by omega : 3*t<n) hd hh hc
    have h₂ := Nat.le_trans h₁ (term_mono (by omega : 3*t≤j))
    rw [Nat.mul_comm c,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h₂) (by rw [quot];exact term_mono (by omega))
  have hl : p=3 := by
    have := odd_prime_not_even hp (by omega)
    by_contra hl
    have := Nat.mul_le_mul_right d (by omega : 5≤p)
    omega
  subst p
  obtain ⟨w,hw⟩ : 3∣t := by omega
  rw [show j=9*w by omega,show d=5*w by omega,show 15*t=45*w by omega]
  exact h.origin_ninth (by omega) (by omega) (Nat.le_trans hc (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.ShareOrigins.part
#print axioms A211384Rounding.share_inner_price
