import A211384Track22FiniteReturnLogRungPrice

/-!
# A finite prime table and an unbounded remainder
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open Finset

def returnGain (u : Nat) := 452-65*u

def ReturnRamp (i u m j : Nat) :=
  147+41*m+65*(i*m) ≤ 65*i+58*j+returnGain u*((i*m-7*i-8)/12)

def ReturnRampTable (i u b p r : Nat) (T : Finset Nat) :=
  (∀ y∈T, 0<y ∧ y≤b) ∧
  (∀ y∈range b, Nat.Prime y → 2^i<y → y∈T) ∧
  (∀ m∈range T.card, ∃ d∈T,
    (T.filter (· ≤ d)).card=m+1 ∧
    ReturnRamp i u m (Nat.log 2 (∏ y∈T.filter (· ≤ d), y))) ∧
  0<T.card ∧ 0<p ∧ 2^r≤b^p ∧
  12*58*r+p*(returnGain u*i) ≥ 12*p*(41+65*i) ∧
  12*(147+41*(T.card-1)+65*(i*(T.card-1)))+returnGain u*(7*i+19)+12*58 ≤
    12*(65*i+58*Nat.log 2 (∏ y∈T, y))+returnGain u*(i*(T.card-1))

theorem ReturnRamp.mono (h : ReturnRamp i u m j) (hj : j≤k) :
    ReturnRamp i u m k := by
  unfold ReturnRamp at *
  omega

theorem ReturnRampTable.finite {S T : Finset Nat} (h : ReturnRampTable i u b p r T)
    (hs : ∀ y∈S, Nat.Prime y ∧ 2^i<y) (hm : m+1=S.card) (hl : m<T.card) :
    ReturnRamp i u m (Nat.log 2 (∏ y∈S, y)) := by
  obtain ⟨d,hd,ha,hb⟩ := h.2.2.1 m (mem_range.mpr hl)
  apply hb.mono
  have ht := return_log_tail (u:=d) (S:=S) (T:=T.filter (· ≤ d))
    (fun _ hh=>(mem_filter.mp hh).2) (by
      intro y hy hh
      have hv := (h.1 _ hd).2
      exact Nat.le_of_not_lt fun hw=>hh (mem_filter.mpr
        ⟨h.2.1 _ (mem_range.mpr (by omega)) (hs y hy).1 (hs y hy).2,hw.le⟩))
  rw [ha,hm] at ht
  have hd' := (h.1 _ hd).1
  exact Nat.log_mono_right (Nat.le_of_mul_le_mul_left ht (Nat.pow_pos hd'))

end A211384Rounding
#print axioms A211384Rounding.ReturnRamp.mono
#print axioms A211384Rounding.ReturnRampTable.finite
