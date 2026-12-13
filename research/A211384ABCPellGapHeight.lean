import A211384ABCPellGapNorm
import A211384ABCPellGapCert
import A211384ABCPellBound
import A211384ABCPellBaseDepth
import A211384BoxPellBase

/-!
# Mass estimates for normalized half-index orbits

At depths m≥8 the estimates are uniform in H and j. The finitely
many shorter depths have a common estimate for each fixed bound
on the pair (H,j).
-/

namespace A211384ABC
open Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 70000

private theorem gap_finite (C : ℕ) :
    ∀ᶠ P : ℕ in atTop, ∀ H ∈ Finset.Icc 2 C, ∀ j ∈ Finset.Icc 1 C,
      ∀ m ∈ Finset.Icc 3 7, ∀ α ∈ ({H*j^2,H*j^2+j*(H+1)} : Finset ℕ),
      let A := H*j^2
      let B := A+j*(H+1)
      let c := H*j
      ((α=A ∧ m≤6) ∨ (α=B ∧ m≤7)) →
        ∀ V X Y S T : ℕ,
          X=Y+1 → 0<Y → V=X*H+1 → S=X*(Y*H+1) → T=Y*V → S≤P^33 →
          orbitValue m P c A B α=(A:ℤ)*j*c^(2*m-1)*V →
          S < mass (S*T) (X*Y) 1 ^ 44 := by
  apply (eventually_all_finset _).mpr
  intro H hh
  apply (eventually_all_finset _).mpr
  intro j hj
  apply (eventually_all_finset _).mpr
  intro m hm
  apply (eventually_all_finset _).mpr
  intro α _
  by_cases hα : (α=H*j^2 ∧ m≤6) ∨ (α=H*j^2+j*(H+1) ∧ m≤7)
  · obtain ⟨hh,_⟩ := Finset.mem_Icc.mp hh
    obtain ⟨hj,_⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hm,_⟩ := Finset.mem_Icc.mp hm
    have hc := gap_short_certificate hh hj rfl rfl hm hα
    filter_upwards [certified_eventual (H:=H) (c:=H*j) (by positivity)
      (by positivity) hj hm hc] with P h _ _ _ _
    exact h
  exact Eventually.of_forall fun _ h => (hα h).elim

theorem gap_height (C : ℕ) :
    ∀ᶠ P : ℕ in atTop, ∀ H j m X Y S T : ℕ,
      2 ≤ H → 0 < j → 3 ≤ m → (100*(H*j))^(100*m)<P →
      (heightThreshold (1/1000) : ℝ) ≤ L P →
      ScaledOrbit H j P m X → 0<Y → X=Y+1 → S=X*(Y*H+1) → T=Y*(X*H+1) →
      (m≤7 ∧ (C<H ∨ C<j)) ∨
        S < mass (S*T) (X*Y) 1 ^ 145 := by
  filter_upwards [gap_finite C] with P h H j m X Y S T hh hj hm hp ht' hr hy hx hs ht
  obtain ⟨A,B,c,α,J,L,z,ha,hb,hc,hα,h₀,h₁,hz,hJ,hL,hv,hx'⟩ := hr
  rw [←hc] at hp
  have hc₁ : H ≤ c := by rw [hc]; exact Nat.le_mul_of_pos_right _ hj
  have hc₂ : j ≤ c := by rw [hc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hc₀ : 2≤c := by omega
  have ha₀ : 0<A := by rw [ha]; positivity
  have hab : A<B := by rw [hb]; exact Nat.lt_add_of_pos_right (by positivity)
  have hb' : B≤4*c^2 := by
    have h₁ : A=c*j := by rw [hc,ha]; ring
    rw [hb,h₁]
    nlinarith [Nat.mul_le_mul hc₂ (show H+1≤2*c by omega)]
  have h₂ : (H+1)^100 ≤ P :=
    ((Nat.pow_le_pow_left (by omega : H+1 ≤ 100*c) 100).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 100≤100*m))).trans hp.le
  have hp₁ : 2^100 ≤ P := (Nat.pow_le_pow_left (by omega : 2 ≤ H+1) _).trans h₂
  have hX := scaled_height hc₀ ha₀ hab hb' hα hm hp h₀ h₁ hz hJ hL hx'
  by_cases h' : (α=A ∧ m≤6) ∨ (α=B ∧ m≤7)
  · by_cases h'' : C<H ∨ C<j
    · exact .inl ⟨by omega,h''⟩
    have hp₀ : H≤P := (show H≤100*c by omega).trans
      ((Nat.le_self_pow (by omega : 100*m≠0) _).trans hp.le)
    have hS : S≤P^33 := by
      have h₁ := hX.trans (Nat.pow_le_pow_right (show 0<P by omega) (by omega : 2*m+2≤16))
      have h₂ : Y*H+1 ≤ X*H := by rw [hx,add_mul,one_mul]; omega
      rw [hs]
      exact (Nat.mul_le_mul h₁ (h₂.trans (Nat.mul_le_mul h₁ hp₀))).trans
        (by rw [← pow_succ,← pow_add])
    have he := orbit_value_scaled (by omega : 1 ≤ m) h₀ h₁ hz hJ hL
      (show (A:ℤ)*(j*↑(X*H+1)+(c:ℤ)*L+J)=c*(L:ℤ)*J+A*(B:ℤ) by exact_mod_cast hv)
    have hf := h H (Finset.mem_Icc.mpr ⟨hh,by omega⟩) j (Finset.mem_Icc.mpr ⟨hj,by omega⟩)
      m (Finset.mem_Icc.mpr ⟨hm,by omega⟩) α (by rw [← ha,← hb]; simp; omega)
    subst B A c
    exact .inr ((hf h' _ _ _ _ _ hx hy rfl hs ht hS he).trans_le
      (Nat.pow_le_pow_right (mass_pos ..) (by decide)))
  obtain ⟨D,I,F,G,U,N,w,hD,hI,hF,hG,hU,hN,hw,hwu,hwn,hpl,hfac,_,hpu,_,hg',hf,hD',huw,hf'⟩ :=
    A211384BoxPell.base_factors_scaled hc₀ ha₀ hab hb' hα hm hp h₀ h₁ hz hJ hL hv
      (Nat.succ_pos _) hj hc₂ (by rw [ha,hc]; ring) hb hc hh
  right
  rcases hα with ha' | hb''
  · exact base_depth hx hy hh hs ht hF hI hD hfac hg' hD' h₂ hU hN hG hpl hw hwu hwn
      huw hpu hp₁ ht' (hf' ha') hX (by omega)
  exact base_depth hx hy hh hs ht hF hI hD hfac hg' hD' h₂ hU hN hG hpl hw hwu hwn
    huw hpu hp₁ ht' hf hX (by omega)

end A211384ABC

#print axioms A211384ABC.gap_height
