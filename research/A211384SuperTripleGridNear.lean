import A211384SuperTripleGridReflect

/-!
# A near-cubic bound across an entire interval of powers of three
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

theorem Profile.payment (h : Profile (2*(p*q*r)) D) (hD : 0<D) (hg : 0<G)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ha : a (2*(p*q*r)) ≤ G*M (p*q*r))
    (hx : factors x) (hy : factors y) (hz : factors z)
    (hw : Adapt p q r (3^m*x) (3^k*y) (3^k*z))
    (hf : L G + 3*allowance D ≤ R (2*k)) :
    f q - (R (2*k) + f (2*p) + f (2*q)) ≤ E (3^m) (3^k) (3^k) 1 := by
  have h₁ := h.restrict hD (pf m) (pf k) (pf k) hx hy hz hw.top
  have h₂ := apos (Nat.mul_pos (by decide : 0<2) hp.pos)
  have h₃ := apos (Nat.mul_pos (by decide : 0<2) hq.pos)
  have h₄ := E_lower (mulFactors (pf m) hx) (mulFactors (pf k) hy)
    (mulFactors (pf k) hz) (Nat.mul_pos (Nat.mul_pos hg h₂) h₃) hq.pos
      (hw.pay hp hq hr ha)
  rw [L_mul (Nat.mul_pos hg h₂) h₃,L_mul hg h₂] at h₄
  unfold f at h₄ ⊢
  linarith only [h₁,h₄,hf]


variable {A H : ℕ}

theorem squeeze {a b : ℝ} (ha : 0≤a) (hm : 1≤m) (hl : (3*A+1)*H≤m)
    (h : (m:ℝ)*(b-3*a) ≤ H*b) :
    A*b ≤ (3*(A:ℝ)+1)*a := by
  by_cases he : b≤3*a
  · nlinarith only [ha,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) A)]
  have hl' : (3*(A:ℝ)+1)*H≤m := by exact_mod_cast hl
  by_cases hh : H=0
  · rw [hh,Nat.cast_zero,zero_mul] at h
    exact False.elim ((mul_pos (by positivity : (0:ℝ)<m) (sub_pos.mpr (lt_of_not_ge he))).not_ge h)
  have h' := (mul_le_mul_of_nonneg_right hl' (by linarith : 0≤b-3*a)).trans h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<H)
  linarith only [h']

theorem Profile.cubic (h : Profile N D) (hD : 0<D) (hd : D≤3^t) (hs : R t ≤ R (t+1))
    (hi : t≤ m) (him : 0<m) (hl : m≤k) (hk : H≤k)
    (ht : 3^(2*k+m)<N) (hp : 2*p≤3^(m+H)) (hp' : 0<p)
    (hq : 3^k≤q) (hq' : 2*q≤3^(k+H)) (hA : (3*A+1)*(4*H+2)≤m)
    (he : f q - (R (2*k) + f (2*p) + f (2*q)) ≤ E (3^m) (3^k) (3^k) 1) :
    A*R (2*k) ≤ (3*(A:ℝ)+1)*R k := by
  have upper : ∀ w, t≤w → w≤2*k → R w ≤ R (2*k) :=
    fun w hw hw' => h.compare hd hs hw hw' ((Nat.pow_le_pow_right (by decide)
      (by omega : 2*k+1≤2*k+m)).trans_lt ht)
  have gp := gap_hi (i:=m) (k:=2*k) H fun w hw hw' => upper w (by omega) (by omega)
  have gq := gap_hi (i:=k) (k:=2*k) H fun w hw hw' => upper w (by omega) (by omega)
  have gp' : f (2*p) ≤ F (m+H) := f_mono (by positivity) hp
  have gq' : F k ≤ f q := f_mono (by positivity) hq
  have gq'' : f (2*q) ≤ F (k+H) := f_mono (by
    have : 0<q := lt_of_lt_of_le (by positivity) hq
    positivity) hq'
  have h₁ := h.reflected hD hd hs (hi.trans hl) hl him ht
  apply squeeze (R_nn _) him hA
  push_cast
  linarith only [gp,gq,gp',gq',gq'',he,h₁]

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.Profile.cubic
