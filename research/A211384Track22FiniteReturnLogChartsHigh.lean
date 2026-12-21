import A211384Track22FiniteReturnLogCharts

/-!
# Prime tables for least prime from 512 to 4095
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open Finset
theorem return_ramp_offset (i b : Nat) (T : Finset Nat)
    (h : ∀ y∈range (b-2^i), Nat.Prime (2^i+y) → (2^i+y)∈T) :
    ∀ y∈range b, Nat.Prime y → 2^i<y → y∈T := by
  intro y hy hp hh
  rw [mem_range] at hy
  have he : 2^i+(y-2^i)=y := by omega
  have hv := h (y-2^i) (mem_range.mpr (by omega))
  rw [he] at hv
  exact hv hp

set_option maxHeartbeats 5000000 in
theorem return_ramp_9 :
    ReturnRampTable 9 5 587 6 55 {521,523,541,547,557,563,569,571,577,587} := by
  unfold ReturnRampTable ReturnRamp returnGain
  refine ⟨by decide +kernel,return_ramp_offset _ _ _ (by decide +kernel),by decide +kernel⟩

set_option maxHeartbeats 5000000 in
theorem return_ramp_10 :
    ReturnRampTable 10 5 1091 11 111 {1031,1033,1039,1049,1051,1061,1063,1069,1087,1091} := by
  unfold ReturnRampTable ReturnRamp returnGain
  refine ⟨by decide +kernel,return_ramp_offset _ _ _ (by decide +kernel),by decide +kernel⟩

set_option maxHeartbeats 5000000 in
theorem return_ramp_11 :
    ReturnRampTable 11 5 2089 35 386 {2053,2063,2069,2081,2083,2087,2089} := by
  unfold ReturnRampTable ReturnRamp returnGain
  refine ⟨by decide +kernel,return_ramp_offset _ _ _ (by decide +kernel),by decide +kernel⟩

end A211384Rounding
#print axioms A211384Rounding.return_ramp_offset
#print axioms A211384Rounding.return_ramp_9
#print axioms A211384Rounding.return_ramp_10
#print axioms A211384Rounding.return_ramp_11
