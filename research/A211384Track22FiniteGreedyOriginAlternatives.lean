import A211384Track22FiniteGreedyOriginNormalized

/-!
# A common power at any side primes with a prescribed denominator or three smooth steps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginPowerAt (p q z b c d : Nat) (P : Nat → Prop) :=
  ∃ i j t n, IsPrime t ∧ 0<n ∧ b<t^n ∧ OriginPlate p q z b c d (t^n) i j ∧ P (t^n)

theorem Peak.origin_true (h : Peak p q z)
    (hx : JointSupply p q z 202752 b (originPaid p q z) d) :
    OriginPowerAt p q z b (originPaid p q z) d (fun w=>w∣lossDiv p q z) := by
  obtain ⟨i,j,t,n,ht,hn,hw,hi⟩ := origin_plate_iff.mp hx
  exact ⟨i,j,t,n,ht,hn,hw,hi,by rw [←h.origin_paid.2.1];exact hi.2.1⟩

theorem Peak.origin_three_choice (h : Peak p q z) (hb : 3≤b)
    (hx : JointSupply p q z 202752 (b*b) c d) :
    OriginPowerAt p q z b c d (OriginEither p q z b) := by
  obtain ⟨i,j,t,n,ht,hn,hw,hi⟩ := origin_plate_iff.mp hx
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  obtain ⟨v,hv,hh,hd,he⟩ := origin_choice hp hq h.base (by omega) ht hw
    (Nat.dvd_trans hi.2.1 (residual_dvd ..))
  exact ⟨i,j,t,v,ht,hv,hh,origin_plate_mono hp hq hb hh hd hi,he⟩

theorem origin_all_sides (b d m u : Nat) (hb : 3≤b) :
    ∃ w, ∀ p q z c, Peak p q z → w≤z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → 0<c → c≤u*z^m →
      OriginPowerAt p q z b c d (OriginEither p q z b) := by
  obtain ⟨w,hw⟩ := joint_origin_eventual (b*b) d m u
    (le_trans hb (Nat.le_mul_of_pos_right _ (by omega : 0<b)))
  exact ⟨w,fun p q z c h hz hs hf hh hc ht=>h.origin_three_choice hb
    (hw p q z c h hz hs hf hh hc ht)⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_true
#print axioms A211384Rounding.Peak.origin_three_choice
#print axioms A211384Rounding.origin_all_sides
