import A211384Track22FiniteGreedyOriginTollMass

/-!
# Exact four-term contests capture both repeated and distinct prime directions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginTillSet (p q z d k : Nat) (l : Finset Nat) :=
  l⊆primeRows z ∧ 2≤l.card ∧
    OriginQuadMin (originLeaf p) (originLeaf q) (originLeaf (p*q)) (originLeaf 1)
      (originWeight z d k) 1 d l

theorem origin_leaf_exact_pos (hp : 0<p) (hl : ∀ j∈l,0<j) :
    0<l.lcm (originLeaf p) :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun _ hj=>(positive (Nat.mul_pos hp (hl _ hj))).ne'))

theorem Peak.origin_till_quad (h : Peak p q z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hd : 0<d) (hw : d^(primeRows z).card*z^k≤d*slots p q z) :
    ∃ l,OriginTillSet p q z d k l := by
  have hz' := Nat.zero_lt_of_lt h.base
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  obtain ⟨ha,hb,hc⟩ := h.step_resets (by omega) (by omega) hs hf
  have hv : OriginQuad (originLeaf p) (originLeaf q)
      (originLeaf (p*q)) (originLeaf 1) (originWeight z d k) 1 d (primeRows z) := by
    have hh : (primeRows z).lcm (originLeaf 1)∣a z := by
      apply Finset.lcm_dvd
      intro j hj
      rw [originLeaf,Nat.one_mul]
      exact divides ((prime_rows_iff hz').mp hj).1.2.2
    have hu := Nat.mul_lt_mul_of_pos_right (coface_price hq.large hp.large hz').1
      (Nat.mul_pos (positive hz') (positive (Nat.mul_pos hq' hz')))
    rw [slots_swap,←Nat.mul_assoc (Q p z),quot] at hu
    have ht := Nat.le_of_dvd (Nat.mul_pos (pitch_pos hp.large (Nat.mul_pos hq' hz'))
      (positive (Nat.mul_pos hq' hz'))) (origin_crown_bound hp hq h.base ha hb hc)
    rw [OriginQuad,Nat.one_mul,←origin_term_recover hp h.base ha hb,←origin_term_recover hq h.base ha hc]
    apply lt_of_le_of_lt (Nat.mul_le_mul (le_trans (origin_all_weight hz' d k) hw)
      (Nat.mul_le_mul ht (Nat.le_of_dvd (positive hz') hh)))
    convert Nat.mul_lt_mul_of_pos_left hu hd using 1 <;> ac_rfl
  obtain ⟨l,hl,ht⟩ := origin_quad_min ((h.origin_caps_nonempty hz hs hf).mono
    (Finset.filter_subset ..)) hv
  refine ⟨l,hl,ht.width ?_,ht⟩
  intro i hi
  have hh := (prime_rows_iff hz').mp (hl hi)
  have hx := rise_cut_large h.base (fun h=>hn (prime_iff.mp h)) hh
  have hu := h.before p q i h.pair hx (Nat.mul_lt_mul_of_pos_left hh.1.2.1 (Nat.mul_pos hp' hq'))
  have hw' := Nat.mul_le_mul_right (a i*a (q*i)) hu
  rw [←Nat.mul_assoc,quot,Nat.mul_left_comm _ (a i),quot,←Nat.mul_assoc p] at hw'
  unfold originLeaf originWeight
  rw [Nat.one_mul,Nat.one_mul,Nat.mul_comm (a (p*q*i))]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right d (Nat.pow_pos (Nat.zero_lt_of_lt hh.2.large))) hw'

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_till_quad
