import A211384Track22OffsetLEvenSeparate

/-!
# A square transfer at the top of every odd ratio except five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_even_multiple (hp : 3≤p) (ho : ¬2∣p) (he : p≠5) :
    ∃ m, 0<m ∧ p≤4*m ∧ 3*m≤p := by
  by_cases hl : p≤7
  · by_cases hh : p=3
    · exact ⟨1,by decide,by omega,by omega⟩
    exact ⟨2,by decide,by omega,by omega⟩
  exact ⟨p/3,by omega,by omega,by omega⟩

theorem OffsetEven.top (h : OffsetEven n b x) (hd : Removed 2 x d)
    (ht : 20≤d) (hs : OffsetRise b d) (he : ¬5∣x) :
    Q 2 d*Q 2 d≤b^5*Q 2 x := by
  obtain ⟨ha,hn⟩ := h.removed hd
  obtain ⟨p,hp,ho,hx⟩ := hd
  have hh := hp.large
  obtain ⟨m,hm,h₁,h₂⟩ := offset_even_multiple (by omega : 3≤p)
    (odd_prime_not_even hp (by omega)) (fun hf => he (hf ▸ (show p∣x from ⟨d,hx⟩)))
  have h₃ := Nat.mul_le_mul_right d h₁
  have h₄ := Nat.mul_le_mul_right d h₂
  rw [Nat.mul_assoc] at h₃ h₄
  have h₅ := h.below
  have ht' := h.pos
  have h₆ : 3*(m*(4*d))≤4*x := by rw [Nat.mul_left_comm m];omega
  have h₇ : x≤m*(4*d) := by rw [Nat.mul_left_comm];omega
  have hi := h.before.even_low_square ht hn ha.low hs
  have hv := h.before.scale threePrime (by omega : 1<4*d) hm (.inl (by decide)) (by omega)
  have hr := Nat.mul_le_mul hv (term_mono h₇)
  rw [quot] at hr
  have hc := Nat.mul_le_mul_right (a (2*x)) h.low
  rw [quot,←quot 2 x,←Nat.mul_assoc b,show 2*(2*x)=4*x by omega] at hc
  have hu := Nat.le_of_mul_le_mul_right (Nat.le_trans hr (Nat.le_trans
    (term_mono h₆) hc)) (positive ht')
  rw [←Nat.pow_two,Nat.pow_succ b 4,Nat.mul_assoc]
  exact Nat.le_trans hi (Nat.mul_le_mul_left _ hu)

theorem AboveTwo.offset_even_links (hg : AboveTwo) (b : Nat) :
    ∃ D, 1≤D ∧ ∀ n x, OffsetEven n b x → ¬5∣x →
      (¬∃ p q k, IsPrime p ∧ IsPrime q ∧ k≤5 ∧ x=p*(q*k)) →
      (∀ d, Removed 2 x d → 20≤d → OffsetRise b d) → Links 2 x D := by
  obtain ⟨u,hu⟩ := hg.offset_even_side b
  let c := a (2*(u+20))
  refine ⟨b^5+c*c+1,by omega,?_⟩
  intro n x h he ha hs d y hd hy hl
  have hh := Nat.pos_of_dvd_of_pos hd.dvd h.pos
  by_cases hv : d<u+20
  · have hv' := bounded_transfer (p:=2) hh (by omega : d≤u+20)
    have h₁ := Nat.mul_le_mul hv' hv'
    have h₂ := Nat.le_mul_of_pos_right (b^5+c*c+1)
      (q_pos (by decide : 0<2) (by omega : 0<y))
    unfold c at *
    omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right (Q 2 y) (by omega : b^5≤b^5+c*c+1))
  rcases hy with hy|rfl
  · exact hu n x d y h hd hy (by omega) hl (by
      intro r hr hn hr'
      have h₀ := hr.large
      omega) ha (hs y hy (by omega))
  exact h.top hd (by omega) (hs d hd (by omega)) he

end A211384Rounding
#print axioms A211384Rounding.offset_even_multiple
#print axioms A211384Rounding.OffsetEven.top
#print axioms A211384Rounding.AboveTwo.offset_even_links
