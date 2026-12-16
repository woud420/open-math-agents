import A211384SuperTripleGridRatios

/-!
# Smooth triples with prescribed powers of three in the factors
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


theorem scaled_cell {s : ℕ} (hs : 1≤s) (hs' : s≤300) :
    ∃ T : ℕ, ∀ p u : ℕ, 0<u → u*T≤p →
      ∃ x, factors x ∧ (s-1)*p ≤ 100*(u*x) ∧ 100*(u*x) ≤ (s+1)*p := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp (smooth_cell hs hs')
  refine ⟨t+300,fun p u hu hp => ?_⟩
  have h₀ : t+300≤p/u := (Nat.le_div_iff_mul_le hu).mpr (by rwa [mul_comm])
  obtain ⟨x,hx,hl,hr⟩ := ht (p/u) (by omega)
  have h₁ := Nat.mul_le_mul_left u hl
  have h₂ := Nat.mul_le_mul_left u hr
  have h₃ := Nat.div_add_mod p u
  have h₄ := Nat.mod_lt p hu
  have h₅ : s*(p%u)≤p := calc
    _ ≤ (t+300)*u := Nat.mul_le_mul (by omega) h₄.le
    _ ≤ p := by rwa [mul_comm]
  have h₆ := congrArg (fun n => s*n) h₃
  have h₇ := congrArg (fun n => (s+1)*n) h₃
  refine ⟨x,hx,?_,?_⟩
  · rw [Nat.sub_mul,one_mul]
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith only [h₁,h₅,h₆]
  nlinarith only [h₂,h₇,Nat.zero_le ((s+1)*(p%u))]

theorem adapted :
    ∃ T : ℕ, ∀ p q r u v : ℕ, 0<p → 0<q → 0<r → 0<u → 0<v → q≤r → u*T≤p → v*T≤q →
      ∃ x y z, factors x ∧ factors y ∧ factors z ∧ Adapt p q r (u*x) (v*y) (v*z) := by
  obtain ⟨a,ha⟩ := scaled_cell (by decide : 1≤121) (by decide)
  obtain ⟨b,hb⟩ := scaled_cell (by decide : 1≤91) (by decide)
  refine ⟨a+b,fun p q r u v hp hq hr hu hv hqr hl hl' => ?_⟩
  obtain ⟨x,hx,hlx,hux⟩ := ha p u hu ((Nat.mul_le_mul_left _ (by omega : a≤a+b)).trans hl)
  obtain ⟨y,hy,hly,huy⟩ := ha q v hv ((Nat.mul_le_mul_left _ (by omega : a≤a+b)).trans hl')
  obtain ⟨z,hz,hlz,huz⟩ := hb r v hv
    ((Nat.mul_le_mul_left _ (by omega : b≤a+b)).trans (hl'.trans hqr))
  refine ⟨x,y,z,hx,hy,hz,⟨Nat.mul_pos hu hx.pos,Nat.mul_pos hv hy.pos,Nat.mul_pos hv hz.pos,
    by omega,by omega,by omega,?_,?_,?_,?_⟩⟩
  · nlinarith only [Nat.mul_le_mul hlx hly,Nat.zero_le (p*q)]
  · nlinarith only [Nat.mul_le_mul hlx hlz,Nat.zero_le (p*r)]
  · nlinarith only [Nat.mul_le_mul hly hlz,Nat.zero_le (q*r)]
  nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul hux huy) huz,Nat.mul_pos (Nat.mul_pos hp hq) hr]

theorem Profile.receipt (h : Profile (2*(p*q*r)) D) (hD : 0<D) (hg : 0<G)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ha : a (2*(p*q*r)) ≤ G*M (p*q*r))
    (hx : factors x) (hy : factors y) (hz : factors z)
    (hw : Adapt p q r (3^m*x) (3^(10*k)*y) (3^(10*k)*z))
    (hf : L G + 3*allowance D ≤ R (13*k)) :
    f q - (R (13*k) + f (2*p) + f (2*q)) ≤ E (3^m) (3^(10*k)) (3^(10*k)) 1 := by
  have h₁ := h.restrict hD (pf m) (pf (10*k)) (pf (10*k)) hx hy hz hw.top
  have h₂ := apos (Nat.mul_pos (by decide : 0<2) hp.pos)
  have h₃ := apos (Nat.mul_pos (by decide : 0<2) hq.pos)
  have h₄ := E_lower (mulFactors (pf m) hx) (mulFactors (pf (10*k)) hy)
    (mulFactors (pf (10*k)) hz) (Nat.mul_pos (Nat.mul_pos hg h₂) h₃) hq.pos
      (hw.pay hp hq hr ha)
  rw [L_mul (Nat.mul_pos hg h₂) h₃,L_mul hg h₂] at h₄
  unfold f at h₄ ⊢
  linarith only [h₁,h₄,hf]

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.adapted
#print axioms SuperGrowth.Triple.Uniform.Grid.Profile.receipt
