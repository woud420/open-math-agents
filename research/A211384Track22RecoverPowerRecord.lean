import A211384Track22RecoverPowerSize

/-!
# An unconditional fixed power bound for the running maximum of doubling quotients
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset
variable {L : ℕ}

def powerCut (k L : ℕ) := 4120+(k+2^(3*L/4+2))
def powerGain (k L : ℕ) := k-2^(3*L/4+2)-8*L

theorem PowerWindow.plan (h : PowerWindow k L) :
    PowerPlan k 4120 (2^(3*L/4+2)) (2^4097) (2^(8*L)) (2^(2097152*L))
      (2^(2^(3*L/4))) (4194304*L) (2^(L/4)) (2^26) (2^(L/2)) := by
  have hl := h.low
  have hv := h.large
  have hh := power_size h.low (m:=4120) (by decide)
  have h₀ : 0 < 2 := by decide
  have hstart {s : ℕ} (hs : 4 ≤ s) : 12 ≤ 2^s :=
    (show 12 ≤ 2^4 by decide).trans (Nat.pow_le_pow_right h₀ hs)
  have hcut {i j : ℕ} (hi : i ≤ j) : 2^i ≤ 2^j := Nat.pow_le_pow_right h₀ hi
  exact ⟨by omega,hstart (by decide : 4 ≤ 4097),
    Nat.pow_le_pow_right h₀ (by omega : 1 ≤ 8*L),by decide,Nat.two_pow_pos _,
    hcut (by decide : 4097 ≤ 4120+1),
    power_supply (i:=4097) (n:=4120) (by decide) (by decide) (by decide),
    h.weight,Nat.pow_le_pow_right h₀ (by omega),power_tilt hl,
    power_subsets hl rfl h.weight,hh,h.period hh.le,h.price hh.le,Nat.two_pow_pos _⟩

theorem PowerWindow.margin (h : PowerWindow k L) :
    64*powerCut k L ≤ 65*k ∧ 63*k ≤ 64*powerGain k L ∧ 4121 ≤ powerGain k L := by
  have hl := h.low
  have hr := h.room
  unfold powerCut powerGain
  omega

theorem PowerWindow.breaks (h : PowerWindow k L) (hc : BinaryCap r (2^(powerCut k L))) :
    2^(powerGain k L) < r^(4120+1) := by
  obtain ⟨A,B,ha⟩ := log_anchor_fixed h.low
  have hl := h.low
  have hr := h.room
  exact h.plan.breaks ha (by omega) h.right (by omega) hc

theorem PowerWindow.record (h : PowerWindow k L) :
    ∃ d, 1 < d ∧ d ≤ 2^(powerCut k L) ∧ 2^(powerGain k L) < Q 2 d^(4120+1) := by
  let S := Icc 2 (2^(powerCut k L))
  have hh : S.Nonempty := ⟨2,mem_Icc.mpr ⟨le_rfl,Nat.pow_le_pow_right (by decide : 0 < 2)
    (le_trans (by decide : 1 ≤ 4120) (Nat.le_add_right 4120 _) : 1 ≤ powerCut k L)⟩⟩
  obtain ⟨d,hd,hg⟩ := S.exists_max_image (Q 2) hh
  obtain ⟨hx,hy⟩ := mem_Icc.mp hd
  exact ⟨d,hx,hy,h.breaks (fun i hi hu => hg _ (mem_Icc.mpr ⟨hi,hu⟩))⟩

theorem power_record_window (hk : 2^1024 ≤ k) : PowerWindow k (Nat.log 2 k) := by
  have hx : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos _) hk
  have he {s k : ℕ} (hh : 2^s ≤ k) := Nat.le_log_of_pow_le (by decide : 1 < 2) hh
  exact ⟨he hk,Nat.pow_log_le_self _ hx.ne',
    Nat.lt_pow_succ_log_self (by decide) k⟩

theorem power_record (hk : 2^1024 ≤ k) :
    ∃ d, 1 < d ∧ d ≤ 2^(powerCut k (Nat.log 2 k)) ∧
      2^(powerGain k (Nat.log 2 k)) < Q 2 d^(4120+1) := (power_record_window hk).record

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.PowerWindow.plan
#print axioms A211384Rounding.LastFall.PowerWindow.margin
#print axioms A211384Rounding.LastFall.PowerWindow.breaks
#print axioms A211384Rounding.LastFall.PowerWindow.record
#print axioms A211384Rounding.LastFall.power_record_window
#print axioms A211384Rounding.LastFall.power_record
