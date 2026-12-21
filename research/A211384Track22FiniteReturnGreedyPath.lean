import A211384Track22FiniteReturnGreedyBand

/-!
# Preserving gaps between admissible quotient values by forward iteration
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- At each previous quotient, use the actual two greedy steps and reject
a decrease. This preserves gaps in the set of possible previous quotients. -/
def returnGreedyTest (f : Nat → Nat) (k : Nat) : Nat → Nat → Nat → Bool
  | 0, _, u => decide (u≤k)
  | w+1, j, u =>
    let v := returnNextQuot f (j+1) u
    decide (u≤v ∧ v≤k) && returnGreedyTest f k w (j+1) v

theorem return_greedy_test {f : Nat → Nat} (hj : 2≤j)
    (hf : ∀ d, 1≤d → d≤j+w → f d=a d)
    (hs : ∀ i, j≤ i → i<j+w → Q 2 i≤Q 2 (i+1))
    (hk : ∀ i, j≤ i → i≤j+w → Q 2 i≤k) :
    returnGreedyTest f k w j (Q 2 j)=true := by
  induction w generalizing j with
  | zero => exact decide_eq_true (hk j (by omega) (by omega))
  | succ w ih =>
    rw [returnGreedyTest]
    rw [show Q 2 j=Q 2 (j+1-1) by simp,return_next_quot (by omega)
      (show ∀ d, 1≤d → d≤j+1 → f d=a d from fun d hd hv=>hf _ hd (by omega))]
    rw [Bool.and_eq_true,decide_eq_true_iff]
    exact ⟨⟨hs j (by omega) (by omega),hk _ (by omega) (by omega)⟩,
      ih (by omega) (fun d hd hh=>hf _ hd (by omega))
        (fun i hi hh=>hs _ (by omega) (by omega)) (fun i hi hh=>hk _ (by omega) (by omega))⟩

def ReturnGreedyPath (f : Nat → Nat) (q z u : Nat) : Prop :=
  0<u ∧ u≤packCeiling z ∧ returnPrefixPitch f (q*(z-1))∣u ∧
    f (2*q)∣u*f (q*(z-1)) ∧ f (2*(z-1))∣u*f (q*(z-1)) ∧
    returnGreedyTest f (packCeiling z) (q-1) (q*(z-1)) u=true

theorem Peak.return_greedy_path (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z)
    {f : Nat → Nat} (hp : ∀ d, 1≤d → d<q*z → f d=a d) :
    ReturnGreedyPath f q z (Q 2 (q*(z-1))) := by
  have hv := h.pair.right.large
  have ho := h.pair.odd
  have hh := Nat.mul_le_mul_left q hz
  have ht := Nat.mul_le_mul_right z (show 3≤q by omega)
  have hx : q*(z-1)+q=q*z := by rw [Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (by omega)]
  have hq (i : Nat) (hi : q*(z-1)≤ i) (hu : i<q*z) : Q 2 i≤packCeiling z :=
    h.pack_fan_le hz hb hs hf (by omega) (by decide : ¬2∣1) (by omega) (by omega)
  refine ⟨q_pos (by decide) (by omega),hq _ (by omega) (by omega),?_,?_,?_,?_⟩
  · rw [return_prefix_pitch (by omega)
      (show ∀ d, 1≤d → d≤q*(z-1) → f d=a d from fun d hd hl=>hp _ hd (by omega))]
    exact pitch_dvd (by decide) (by omega)
  · rw [hp _ (by omega) (by omega),hp _ (by omega) (by omega),quot]
    exact divides (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_right ..))
  · rw [hp _ (by omega) (by omega),hp _ (by omega) (by omega),quot]
    exact divides (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..))
  exact return_greedy_test (by omega) (fun d hd hl=>hp _ hd (by omega))
    (fun i hi hl=>h.return_slope_order hz hb hs hf he hi (by omega) (by omega))
    (fun i hi hl=>hq _ hi (by omega))

end A211384Rounding
#print axioms A211384Rounding.return_greedy_test
#print axioms A211384Rounding.Peak.return_greedy_path
