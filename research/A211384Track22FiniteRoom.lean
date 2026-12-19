import A211384Track22LevelInside
import A211384Track22FiniteLevel

/-!
# An earlier counterexample or a family of low quotients at composite divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.room_earlier (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (ho : p≠2 ∨ ¬2∣z) (hb : 0<b) (hr : ¬RowRoom p q z b)
    (hl : ¬LowDivisor p q z b) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  have hf : ¬(test p q z).fits (proposal a z 1 z) := by
    rw [show proposal a z 1 z=a (z-1)+2 by unfold proposal next;omega]
    exact fun he => hl (h.row_inside (by omega) (fun hi=>hc (prime_iff.mp hi)) ho hb hr
      (by omega) hs he)
  exact ⟨⟨z,1,hz,Nat.le_refl _,hc,one_dvd _,hf⟩,
    composite_from_failure h hz (Nat.le_refl _) hc (one_dvd _) hf⟩

theorem Peak.room_divisor (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) :
    (FailedComposite p q z ∧ Earlier (p*q*z)) ∨
    LowDivisor p q z 1 ∨ LowDivisor q p z 1 := by
  have hn (u v : Nat) : ¬RowRoom u v z 1 := by
    unfold RowRoom
    rw [Nat.one_mul,Nat.sub_self,Nat.zero_mul]
    omega
  by_cases he : (test p q z).fits (a (z-1)+2)
  · right
    rcases h.pair.odd with hp|hq
    · exact .inl (h.row_inside (by omega) (fun hi=>hc (prime_iff.mp hi)) (.inl hp)
        (by decide) (hn _ _) (by omega) hs he)
    obtain ⟨_,hl,hr⟩ := h.step_resets (by omega) (by omega) hs he
    exact .inr (h.symm.row_inside (by omega) (fun hi=>hc (prime_iff.mp hi)) (.inl hq)
      (by decide) (hn _ _) (by omega) (oneSided_swap hs)
      ((h.symm.crossing (by omega)).reset hr hl (by omega)))
  have hf : ¬(test p q z).fits (proposal a z 1 z) := by
    rwa [show proposal a z 1 z=a (z-1)+2 by unfold proposal next;omega]
  exact .inl ⟨⟨z,1,hz,Nat.le_refl _,hc,one_dvd _,hf⟩,
    composite_from_failure h hz (Nat.le_refl _) hc (one_dvd _) hf⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.room_earlier
#print axioms A211384Rounding.Peak.room_divisor
