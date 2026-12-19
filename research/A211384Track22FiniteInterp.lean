import A211384Track22InterpSideRatio
import A211384Track22FiniteEndThirdDifference

/-!
# Two tests for descent that do not depend on the sizes of the jumps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.test_descent (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hf : ¬(test p q z).fits (a (z-1)+2)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  rw [←show proposal a z 1 z=a (z-1)+2 by unfold proposal next;omega] at hf
  exact ⟨⟨z,1,hz,Nat.le_refl _,hc,one_dvd _,hf⟩,
    composite_from_failure h hz (Nat.le_refl _) hc (one_dvd _) hf⟩

def SideWindows (p q z : Nat) :=
  (3≤p → TopWindow p q z (weight p z)) ∧
  (p=2 → ¬ThreeDistinct z → LossWindow p q z 1 ∧ (2∣z → TopWindow p q z 1))

theorem Peak.side_windows (h : Peak p q z) (hw : Widest p q z)
    (hz : 26≤z) (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) : SideWindows p q z := by
  refine ⟨fun hp=>h.large_window hz hp hs hf,?_⟩
  rintro rfl hc
  exact h.binary_window hw hz hc hs hf

theorem Peak.earlier_windows (h : Peak p q z) (hw : Widest p q z)
    (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (ht : ¬(SideWindows p q z ∧ SideWindows q p z)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent hz hc
  intro hf
  obtain ⟨_,hl,hr⟩ := h.step_resets (by omega) (by omega) hs hf
  exact ht ⟨h.side_windows hw hz hs hf,h.symm.side_windows hw.symm hz (oneSided_swap hs)
    ((h.symm.crossing (by omega)).reset hr hl (by omega))⟩

theorem Peak.earlier_window (h : Peak p q z) (hp : 3≤p)
    (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (ht : ¬TopWindow p q z (weight p z)) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent hz hc fun hf=>ht (h.large_window hz hp hs hf)

end A211384Rounding
#print axioms A211384Rounding.Peak.test_descent
#print axioms A211384Rounding.Peak.side_windows
#print axioms A211384Rounding.Peak.earlier_windows
#print axioms A211384Rounding.Peak.earlier_window
