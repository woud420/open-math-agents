import A211384Track22OffsetLScale

open Nat Finset Real
open scoped BigOperators
namespace OffsetSieve
noncomputable section

theorem log_large {B : ℕ} (h : 10000000000≤B) : 10 ≤ Real.log B := by
  have hh : 1/2 ≤ Real.log (2:ℝ) := by
    have := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by positivity)
    rw [Real.log_inv] at this
    linarith
  have hb : (2:ℝ)^20 ≤ B := by exact_mod_cast (by omega : (2:ℕ)^20 ≤ B)
  have he := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at he
  norm_num at he
  linarith

theorem rough {M B : ℕ} (hM : 1<M) (hm : M≤B) (hb : 10000000000≤B) :
    ∃ n < (B^100000)^3, 1<n ∧ M∣n-1 ∧ ∀ p, p.Prime → p∣n → B^100000 < p := by
  let P := (primesLE (B^100000)).filter (fun p => M.Coprime p)
  have h : Good M P := by
    intro p hp
    obtain ⟨hh,hc⟩ := mem_filter.mp hp
    exact ⟨(mem_primesLE.mp hh).2,hc⟩
  obtain ⟨n,hn,hn',he,hh⟩ := h.sift_numeric hM hm hb (log_large hb) (filter_subset ..)
  have hd : M∣n-1 := (Nat.modEq_iff_dvd' hn'.le).mp he.symm
  refine ⟨n,mem_range.mp hn,hn',hd,?_⟩
  intro p hp hv
  have hc : M.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hx
    have hi := Nat.dvd_sub hv (dvd_trans hx hd)
    rw [show n-(n-1)=1 by omega] at hi
    exact hp.ne_one (Nat.dvd_one.mp hi)
  exact Nat.lt_of_not_ge fun ha => hh p (mem_filter.mpr
    ⟨mem_primesLE.mpr ⟨ha,hp⟩,hc⟩) hv

end
end OffsetSieve
#print axioms OffsetSieve.rough
