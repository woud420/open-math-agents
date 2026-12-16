import A211384SuperTripleGridSlopes

/-!
# The cost bound implies a restriction at two powers of three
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


theorem gap_hi (m : ℕ) (h : ∀ j, i≤j → j< i+m → R j ≤ R k) :
    F (i+m) - F i ≤ m * R k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₀ := ih (fun j hj hj' => h j hj (by omega))
    have h₁ := h (i+m) (by omega) (by omega)
    unfold R at *
    rw [← Nat.add_assoc,Nat.cast_succ]
    linarith only [h₀,h₁]

theorem gap_lo (m : ℕ) (h : ∀ j, i≤j → j< i+m → R k ≤ R j) :
    m * R k ≤ F (i+m) - F i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₀ := ih (fun j hj hj' => h j hj (by omega))
    have h₁ := h (i+m) (by omega) (by omega)
    unfold R at *
    rw [← Nat.add_assoc,Nat.cast_succ]
    linarith only [h₀,h₁]

theorem E_pow (m k : ℕ) : E (3^m) (3^(10*k)) (3^(10*k)) 1 =
    2*(F (10*k+m) - F (10*k)) - (F (20*k+m) - F (20*k)) - F m := by
  have hf : f 1=0 := by rw [f,show a 1=1 by decide];simp [L]
  simp only [E,←pow_add,mul_one,hf]
  rw [show m+10*k+10*k=20*k+m by omega,show m+10*k=10*k+m by omega,
    show 10*k+10*k=20*k by omega]
  unfold F
  ring

theorem Profile.ratios (h : Profile N D) (hd : D≤3^t) (hs : R t ≤ R (t+1))
    (hi : t≤ m) (him : 0<m) (hl : m≤k) (hk : 13≤k)
    (ht : 3^(20*k+m)<N) (hp : 2*p≤3^(13*m)) (hp' : 0<p)
    (hq : 3^j≤q) (hq' : 2*q≤3^(j+2)) (hj : 12*k≤j) (hj' : j<12*k+12)
    (he : f q - (R (13*k) + f (2*p) + f (2*q)) ≤ E (3^m) (3^(10*k)) (3^(10*k)) 1) :
    R (20*k) ≤ 17*R (13*k) := by
  have upper : ∀ w, t≤w → w≤13*k → R w ≤ R (13*k) :=
    fun w hw hw' => h.compare hd hs hw hw' ((Nat.pow_le_pow_right (by decide)
      (by omega : 13*k+1≤20*k+m)).trans_lt ht)
  have lower : ∀ w, 20*k≤w → w<20*k+m → R (20*k) ≤ R w :=
    fun w hw hw' => h.compare hd hs (by omega) hw ((Nat.pow_le_pow_right (by decide)
      (by omega : w+1≤20*k+m)).trans_lt ht)
  have gp := gap_hi (i:=m) (k:=13*k) (12*m) fun w hw hw' => upper w (by omega) (by omega)
  have gq := gap_hi (i:=j) (k:=13*k) 2 fun w hw hw' => upper w (by omega) (by omega)
  have gh := gap_hi (i:=10*k) (k:=13*k) m fun w hw hw' => upper w (by omega) (by omega)
  have gl := gap_lo (i:=20*k) (k:=20*k) m lower
  have gp' : f (2*p) ≤ F (m+12*m) := f_mono (by positivity) (by
    rwa [show m+12*m=13*m by omega])
  have gq' : F j ≤ f q := f_mono (by positivity) hq
  have gq'' : f (2*q) ≤ F (j+2) := f_mono (by
    have : 0<q := lt_of_lt_of_le (by positivity) hq
    positivity) hq'
  rw [E_pow] at he
  push_cast at gp gq
  have hm : (1:ℝ)≤m := by exact_mod_cast him
  have hv := mul_le_mul_of_nonneg_right hm (R_nn (13*k))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<m)
  linarith only [gp,gq,gh,gl,gp',gq',gq'',he,hv]

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.Profile.ratios
