import A211384ProngSix

/-!
# At a least counterexample, a drop at twice a prime leaves a short list of gaps
-/
namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem limited {r N : ℕ} (hr : r.Prime) (hl : 14≤r)
    (hv : mult 2 (2*r)=2) (hw : 2 < mult 2 (2*r-1))
    (hN : 4*r<N) (hmin : ¬Earlier N) :
    let x := a (2*r-1)-a (2*(r-1))
    let y := a (4*r-1)-a (4*r-2)
    let z := a (4*r)-a (4*r-1)
    mult 2 r=6 ∧ (mult 2 (r-1)≤3 ∨
      (mult 2 (r-1)=4 ∧ r%3=1 ∧ z=4 ∧
        ((x=1 ∧ (2*r-1).Prime ∧ y=5) ∨ (x=2 ∧ y=2)))) := by
  intro x y z
  obtain ⟨hK,hL,_⟩ := twice_prime hr (by omega) hv hw
  have hk : mult 2 r=6 :=
    hK.resolve_left (fun h => hmin (third_earlier hr hl hv hw h hN))
  refine ⟨hk,?_⟩
  rcases le_or_gt (mult 2 (r-1)) 3 with h|h
  · exact .inl h
  have he : mult 2 (r-1)=4 := by omega
  obtain ⟨_,hx,hy,hz,ht,hs,hu,hd⟩ := four_six hr hl hv hw hk he
  have h₀ : ¬3∣r := fun hd => ((Nat.dvd_prime hr).mp hd).elim (by omega) (by omega)
  have h₁ : r=3*(r/3)+1 := by
    by_contra! hh
    have hh' : r=3*(r/3)+2 := by omega
    have := hu ⟨2*(r/3)+1,by omega⟩
    omega
  have h₂ : 3∣4*r-1 := ⟨4*(r/3)+1,by omega⟩
  have h₃ := hd h₂
  have h₄ : y≠1 := by
    intro hh
    refine hmin ⟨4*r-1,by omega,by omega,?_,by omega,by omega,?_⟩
    · intro hp
      exact ((Nat.dvd_prime hp).mp h₂).elim (by omega) (by omega)
    rw [show 4*r-1-1=4*r-2 by omega]
    unfold y at hh
    omega
  refine .inr ⟨he,by omega,by unfold y at h₄;unfold z;omega,?_⟩
  by_cases hh : x=1
  · refine .inl ⟨hh,?_,?_⟩
    · by_contra! h'
      refine hmin ⟨2*r-1,by omega,by omega,h',by omega,by omega,?_⟩
      rw [show 2*r-1-1=2*(r-1) by omega]
      unfold x at hh
      omega
    unfold x at hh
    unfold y at *
    omega
  unfold x at hh
  unfold y at *
  unfold x
  omega

#print axioms limited
end A211384Prong
