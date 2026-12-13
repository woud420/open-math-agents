import A211384ABCPellFive
import A211384ABCPellSmall
import A211384ABCPellBound

/-!
# Simple prime factors at every bounded-H stopping root

For a fixed bound C on H, combine the finitely many certificates for
depths 4 to 7. The deeper roots are already covered by Pell descent.
-/

namespace A211384ABC
open Filter

set_option maxHeartbeats 2000000

private def Fits (H d m α P : ℕ) : Prop :=
  let A := H*d^2
  let B := A+d*(H+1)
  let c := H*d
  ((α=A ∧ m≤6) ∨ (α=B ∧ m≤7)) →
    ∀ V X Y S T : ℕ,
      X=Y+1 → 0<Y → V=X*H+1 → S=X*(Y*H+1) → T=Y*V → S≤P^33 →
      orbitValue m P c A B α=(A:ℤ)*d*c^(2*m-1)*V →
      S < mass (S*T) (X*Y) 1 ^ 44

private theorem fits_all (C : ℕ) :
    ∀ᶠ P : ℕ in atTop, ∀ H ∈ Finset.Icc 2 C, ∀ d ∈ Finset.Icc 1 2,
      ∀ m ∈ Finset.Icc 4 7, ∀ α ∈ ({H*d^2,H*d^2+d*(H+1)} : Finset ℕ),
        Fits H d m α P := by
  apply (eventually_all_finset _).mpr
  intro H hh
  apply (eventually_all_finset _).mpr
  intro d hd
  apply (eventually_all_finset _).mpr
  intro m hm
  apply (eventually_all_finset _).mpr
  intro α _
  by_cases hα : (α=H*d^2 ∧ m≤6) ∨ (α=H*d^2+d*(H+1) ∧ m≤7)
  · obtain ⟨hh,_⟩ := Finset.mem_Icc.mp hh
    obtain ⟨hd,hd'⟩ := Finset.mem_Icc.mp hd
    obtain ⟨hm,_⟩ := Finset.mem_Icc.mp hm
    have hc := short_certificate hh hd hd' rfl rfl hm hα
    filter_upwards [certified_eventual (H:=H) (c:=H*d) (by positivity)
      (by positivity) hd (by omega) hc] with P h _
    exact h
  exact Eventually.of_forall fun _ h => (hα h).elim

theorem short_uniform (C : ℕ) :
    ∀ᶠ P : ℕ in atTop, ∀ H m E K L X Y S T : ℕ,
      2 ≤ H → H ≤ C → 4 ≤ m → (200*H)^(100*m)<P →
      ShortOrbit E K L H P m →
      0<Y → X=Y+1 → Y=K*(E-1) → S=X*(Y*H+1) → T=Y*(X*H+1) →
      S < mass (S*T) (X*Y) 1 ^ 44 := by
  filter_upwards [fits_all C] with P h H m E K L X Y S T hh hh' hm hp hr hy hx hk hs ht
  obtain ⟨d,A,B,c,α,z,hd,hd',hl,ha,hb,hc,hα,h₀,h₁,hz,hE,hL⟩ := hr
  have he₀ : 0<E := by
    have := Nat.pos_of_mul_pos_left (show 0<K*(E-1) by omega)
    omega
  have hx' : X=K*(E-1)+1 := by omega
  have hi := stopping_identity hx' he₀ hl ha hb hc
  have hc₀ : 2≤c := (hh.trans (Nat.le_mul_of_pos_right H hd)).trans hc.symm.le
  have hc' : c ≤ 2*H := by rw [hc,mul_comm H]; gcongr
  have hp' : (100*c)^(100*m)<P := (Nat.pow_le_pow_left (show 100*c ≤ 200*H by omega) _).trans_lt hp
  have hp₀ : H≤P := (show H≤200*H by omega).trans
    ((Nat.le_self_pow (by omega : 100*m≠0) _).trans hp.le)
  have ha₀ : 0<A := by rw [ha]; positivity
  have hab : A<B := by rw [hb]; exact Nat.lt_add_of_pos_right (by positivity)
  have hb' : B≤4*c := by
    rw [hc,hb,ha]
    rcases show d=1 ∨ d=2 by omega with rfl|rfl <;> nlinarith
  have hX := orbit_upper hc₀ ha₀ hab hb' (by omega : α=A ∨ α=B)
    (by omega : 3 ≤ m) hp' h₀ h₁ hz hE hL hx' (by omega)
  have hS : S≤P^33 := by
    have h₁ := hX.trans (Nat.pow_le_pow_right (show 0<P by omega) (by omega : 2*m+2≤16))
    have h₂ : Y*H+1 ≤ X*H := by rw [hx,add_mul,one_mul]; omega
    rw [hs]
    exact (Nat.mul_le_mul h₁ (h₂.trans (Nat.mul_le_mul h₁ hp₀))).trans
      (by rw [← pow_succ,← pow_add])
  have hv' := orbit_value (by omega : 1 ≤ m) h₀ h₁ hz hE hL
    (show (d:ℤ)*(↑(X*H+1))+c*L+A*E=c*L*E+B by exact_mod_cast hi)
  have ht' := h H (Finset.mem_Icc.mpr ⟨hh,hh'⟩) d (Finset.mem_Icc.mpr ⟨hd,hd'⟩)
    m (Finset.mem_Icc.mpr ⟨hm,by omega⟩) α (by rw [← ha,← hb]; simp; omega)
  subst B A c
  exact ht' hα _ _ _ _ _ hx hy rfl hs ht hS hv'

end A211384ABC

#print axioms A211384ABC.short_uniform
