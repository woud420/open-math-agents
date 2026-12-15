import A211384ScaleRapid

/-!
# Width of the two earlier intervals

The first rapid rise at i<y≤x has height greater than (k+1)P,
for every k≤x−t with (y−1)k≤x. Indeed, the multipliers at the
k+1 indices x−k,…,x in row i are strictly increasing and exceed
the multiplier at x in row i−1.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {x y n t i z P k : ℕ}

theorem span_growth (ht : 0<t) (hl : t<x) (hi : 0 < i)
    (hd : a x-a t≤P) (hs : mult i x*P<a i) :
    mult i t+(x-t)≤mult i x := by
  induction x with
  | zero => omega
  | succ x ih =>
    have h₀ := increasing.monotone (show t≤x by omega)
    have h₁ := gap_step (show x<x+1 by omega) hi
      ((Nat.mul_le_mul_left _ (show a (x+1)-a x≤P by omega)).trans_lt hs)
    rcases eq_or_lt_of_le (show t≤x by omega) with h|h
    · rw [h];omega
    have h₂ := (Nat.mul_le_mul_right P h₁.le).trans_lt hs
    have h₃ := increasing (show x<x+1 by omega)
    have h₄ := ih h (by omega) h₂
    omega

theorem FastRise.span (h : FastRise i x P)
    (ht : 0<t) (hl : t<x) (hd : a x-a t≤P)
    (hk : 0<k) (hk' : k≤x-t) (ho : i*k≤x) :
    (k+1)*P<a i-a (i-1) := by
  obtain ⟨hi,ha,hs,_⟩ := h
  have h₀ := increasing.monotone (show t≤x-k by omega)
  have h₁ := span_growth (show 0<x-k by omega) (show x-k<x by omega)
    (by omega) (show a x-a (x-k)≤P by omega) hs
  have h₂ := gap_order (show 0<x-k by omega) (show x-k<x by omega) hi
    (by rw [show x-(x-k)=k by omega];exact ho)
  rw [show x-(x-k)=k by omega] at h₁
  have h₃ := Nat.mul_le_mul_right P (show mult (i-1) x+(k+1)≤mult i x by omega)
  rw [add_mul] at h₃
  omega

theorem earlier_span (ht : 0<t) (hl : t<x) (hz : z<y) (hy : 2≤y)
    (ho : y≤x) (hxy : x*y≤n) (hg : 1<(a x-a t)*(a y-a z))
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y) :
    ∃ i, 2 ≤ i ∧ i<y ∧ ∀ k, 0<k → k≤x-t → i*k≤x →
      (k+1)*((a x-a t)*(a y-a z))<a i-a (i-1) := by
  obtain ⟨i,hi,h⟩ := fast_source ht hl hz hy ho hxy hg hs
  exact ⟨i,h.1,hi,fun _ hk hk' hs' => h.span ht hl
    (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt (increasing hz))) hk hk' hs'⟩

end A211384Global
#print axioms A211384Global.earlier_span
