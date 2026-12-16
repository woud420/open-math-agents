import A211384SuperTripleGridExact

/-!
# Integer-valued scalar multiples of a power on all positive integers
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k D : ℕ}


variable {w X Y Z i j : ℕ}


variable {b c s : ℕ}


variable {a' : ℝ}

noncomputable def Δ (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => g
  | n+1 => fun x => Δ g n (x+1) - Δ g n x

theorem Δ_mul (c : ℝ) (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    Δ (fun y => c*g y) n x = c * Δ g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Δ,ih,mul_sub]

theorem Δ_deriv {g g' : ℝ → ℝ} (hg : ∀ x : ℝ, 0<x → HasDerivAt g (g' x) x)
    (n : ℕ) {x : ℝ} (hx : 0<x) : HasDerivAt (Δ g n) (Δ g' n x) x := by
  induction n generalizing x with
  | zero => exact hg x hx
  | succ n ih =>
    have h₀ := (ih (show 0<x+1 by linarith)).comp x ((hasDerivAt_id' x).add_const 1)
    simp only [mul_one,Function.comp_def] at h₀
    exact h₀.sub (ih hx)

theorem Δ_intermediate (p : ℝ) (n : ℕ) (hp : (n:ℝ)<p+1) :
    ∃ c : ℝ, 0<c ∧ ∀ x : ℝ, 0<x → ∃ y : ℝ, x≤y ∧
      Δ (fun z => z^p) n x = c*y^(p-(n:ℝ)) := by
  induction n generalizing p with
  | zero => exact ⟨1,by norm_num,fun x _ => ⟨x,le_rfl,by simp [Δ]⟩⟩
  | succ n ih =>
    push_cast at hp
    have hp' : 0<p := by have := Nat.cast_nonneg (α:=ℝ) n;linarith
    obtain ⟨c,hc,h⟩ := ih (p-1) (by linarith)
    refine ⟨p*c,mul_pos hp' hc,fun x hx => ?_⟩
    have hd : ∀ t, 0<t → HasDerivAt (Δ (fun z => z^p) n)
        (Δ (fun z => p*z^(p-1)) n t) t :=
      fun t ht => Δ_deriv (fun v hv => Real.hasDerivAt_rpow_const (.inl hv.ne')) _ ht
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (Δ (fun z => z^p) n)
      (Δ (fun z => p*z^(p-1)) n) (by linarith : x<x+1)
      (fun t ht => (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (hx.trans ht.1))
    rw [add_sub_cancel_left,div_one,Δ_mul _ (fun z => z^(p-1))] at he
    obtain ⟨y,hy,he'⟩ := h t (hx.trans ht.1)
    refine ⟨y,ht.1.le.trans hy,?_⟩
    simp only [Δ]
    rw [←he,he',Nat.cast_succ,show p-1-n=p-((n:ℝ)+1) by ring,mul_assoc]

theorem Δ_integral {g : ℝ → ℝ} {A : ℕ} (h : ∀ x : ℕ, 0<x → ∃ y : ℕ, y=A*g x)
    (n x : ℕ) (hx : 0<x) : ∃ y : ℤ, (y:ℝ)=A*Δ g n x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨y,hy⟩ := h x hx
    exact ⟨y,by simpa [Δ] using hy⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih (x+1) (by omega)
    obtain ⟨v,hv⟩ := ih x hx
    exact ⟨u-v,by rw [Δ,Int.cast_sub,hu,hv,mul_sub,Nat.cast_succ]⟩


theorem force_integral {p : ℝ} {A : ℕ} (ha : 0<A) (hp : 0<p)
    (h : ∀ x : ℕ, 0<x → ∃ y : ℕ, y=A*(x:ℝ)^p) : ∃ n : ℕ, p=n := by
  by_contra! hs
  let n := ⌊p⌋₊ + 1
  have hn : p<n := by simpa [n] using Nat.lt_floor_add_one p
  have hn' : (n:ℝ)<p+1 := by
    have h₀ := lt_of_le_of_ne (Nat.floor_le hp.le) (hs ⌊p⌋₊).symm
    unfold n
    push_cast
    linarith
  obtain ⟨c,hc,h₀⟩ := Δ_intermediate p n hn'
  have hd := sub_pos.mpr hn
  have hA : 0<(A:ℝ)*c := by positivity
  obtain ⟨x,hx⟩ := exists_nat_gt (Real.exp (Real.log (A*c) / (n-p)))
  have hx' : (0:ℝ)<x := (Real.exp_pos _).trans hx
  have hx₀ : 0<x := by exact_mod_cast hx'
  obtain ⟨z,hz⟩ := Δ_integral (g:=fun t => t^p) h n x hx₀
  obtain ⟨y,hy,hy'⟩ := h₀ x hx'
  have hy₀ := hx'.trans_le hy
  rw [hy',←mul_assoc,show p-n = -((n:ℝ)-p) by ring,Real.rpow_neg hy₀.le,
    ←div_eq_mul_inv] at hz
  have hv := (Real.log_lt_log (Real.exp_pos _) hx).trans_le (Real.log_le_log hx' hy)
  rw [Real.log_exp] at hv
  have hu : (A:ℝ)*c<y^((n:ℝ)-p) := by
    rw [Real.rpow_def_of_pos hy₀]
    exact (Real.log_lt_iff_lt_exp hA).mp ((div_lt_iff₀ hd).mp hv)
  have hp' := hA.trans hu
  have hz₀ : (0:ℝ)<z := hz.symm ▸ div_pos hA hp'
  have hz₁ : (z:ℝ)<1 := hz.symm ▸ (div_lt_one hp').mpr hu
  have : (0:ℤ)<z := by exact_mod_cast hz₀
  have : z<(1:ℤ) := by exact_mod_cast hz₁
  omega

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.Δ_intermediate
#print axioms SuperGrowth.Triple.Uniform.Grid.Δ_integral
#print axioms SuperGrowth.Triple.Uniform.Grid.force_integral
