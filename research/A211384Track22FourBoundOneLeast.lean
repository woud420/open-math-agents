import A211384Track22FourBoundOneCombined

/-!
# An absolute bound on the least prime with one unbounded factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem AboveTwo.single_least (hg : AboveTwo) (b c K t : Nat) :
    ∃ w, ∀ n p A, OddBand n b (p*A) → IsPrime p → (∀ q, Factor (p*A) q → p≤q) →
      a (p*A)≤c*modulus (p*A) → w≤p*A → (p*A)%3=1 →
      (∀ d, d∣p*A → t≤d → d<p*A → d%3=1 → Q 2 (d-1)≤b) →
      (∃ r z, IsPrime r ∧ p*A=r*z ∧ z≤K) → p.log2<100000000000 := by
  obtain ⟨i,hi⟩ := hg.many_layout_least b c (K+10^10)
  obtain ⟨j,hj⟩ := hg.mixed_spread b
  obtain ⟨k,hk⟩ := hg.triples.isolated b
  obtain ⟨u,hu⟩ := hg.large_no_reset b c
  let w := k+t+100
  let L := K+u+2*w
  refine ⟨i+j+L*K+1,?_⟩
  rintro n p A h hp hlo hm hA h₁ h₂ ⟨s,z,hs,he,hz⟩
  have hp' : p≤u := by
    apply Nat.le_of_not_gt
    intro hu'
    exact Nat.not_lt_of_ge hm (hu _ _ h (fun q hq=>Nat.le_trans (Nat.le_of_lt hu') (hlo q hq)))
  have ht : L<s := by
    apply Nat.lt_of_not_ge
    intro hl
    have := Nat.mul_le_mul hl hz
    omega
  have hv : u<s ∧ K<s ∧ 2*w≤s := by unfold L at ht;omega
  have hd : s∣A := factor_of_other ⟨hs,z,he⟩ rfl hp (by omega)
  have hh : ¬s*s∣A := by
    intro hh'
    have h₃ : s*s∣s*z := by rw [←he];exact Nat.dvd_mul_left_of_dvd hh' p
    have h₄ := Nat.dvd_of_mul_dvd_mul_left (by have := hs.large;omega : 0<s) h₃
    have h₅ := Nat.pos_of_mul_pos_left (show 0<s*z by rw [←he];have := h.low.1;omega)
    have := Nat.le_of_dvd h₅ h₄
    omega
  by_cases hl : 17≤p
  · have f : SingleRow n b p A w s :=
      ⟨h,hp,hlo,hl,h₁,hj n _ h (by omega),by unfold w;omega,
        fun x y hx=>hk _ _ _ h.before (by unfold w at hx;omega),
        fun d hd hv=>h₂ d hd (by unfold w at hv;omega),hv.2.2,hd,hs,hh,by omega⟩
    apply hi n p A h hp hlo hm (by omega)
    intro l ho hr C hc
    apply f.layout (List.pairwise_reverse.mpr ho) _ hc
    intro d hh
    obtain ⟨hd,ht⟩ := (hr d).mp (List.mem_reverse.mp hh)
    exact ⟨hd,f.saved he hd (by omega),by omega⟩
  have hp'' := hp.large
  have h₃ := Nat.log2_self_le (by omega : p≠0)
  apply Nat.lt_of_not_ge
  intro he
  have := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : 5≤p.log2)
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.single_least
