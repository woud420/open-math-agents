import A211384Track22FiniteSquarePlateauPeak

/-!
# A binary record can miss only a bounded number of multiples in a dyadic block

Although Prior excludes the even-even comparison, every odd
multiple of a record index is still a record. If Q₂(i·m·z) has
dropped below the record, the preceding i·z terms have together
grown by a factor of at least 1+1/r.
-/
namespace A211384Rounding

open Finset
variable {z r w n i j m k d H L x y : ℕ}

def BinaryCap (r w : ℕ) := ∀ d, 1<d → d≤w → Q 2 d≤r

theorem BinaryCap.odd (h : BinaryCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 2 z=r) (hi : 0< i) (ho : ¬2∣i)
    (hw : i*z≤w) (hl : 2*w<n) : Q 2 (i*z)=r := by
  have := Nat.le_mul_of_pos_left z hi
  exact Nat.le_antisymm (h _ (by omega) hw)
    (by rw [←hr];exact hn.row (by decide) hi hz (.inr ho) (by omega))

theorem BinaryCap.miss (h : BinaryCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 2 z=r) (hi : 0< i) (hm : 0<m)
    (hw : (m+1)*(i*z)≤w) (hl : 2*w<n) (he : Q 2 ((m+1)*(i*z))≠r) :
    a (m*(i*z))≤r*(a ((m+1)*(i*z))-a (m*(i*z))) := by
  let y := (m+1)*i
  have h₀ : y*z≤w := by unfold y;rw [Nat.mul_assoc];exact hw
  have h₁ : m*i<y := Nat.mul_lt_mul_of_pos_right (by omega : m<m+1) hi
  have h₂ := Nat.le_mul_of_pos_left i hm
  have h₃ := Nat.mul_le_mul_right z (by omega : m*i≤y-1)
  have h₄ := Nat.mul_le_mul_right z (by omega : y-1≤y)
  have h₅ := Nat.le_mul_of_pos_left z (by omega : 0<y)
  have h₆ := h _ (by omega : 1<y*z) h₀
  have h₇ : Q 2 (y*z)≠r := by unfold y;rw [Nat.mul_assoc];exact he
  have ho : 2∣y := by
    by_contra hu
    exact h₇ (h.odd hn hz hr (by omega) hu h₀ hl)
  have h₈ := h.odd hn hz hr (by omega : 0<y-1) (by omega) (by omega) hl
  have h₉ := Nat.mul_le_mul_right (a (y*z)) (by omega : Q 2 (y*z)+1≤r)
  rw [Nat.add_mul,Nat.one_mul,quot] at h₉
  have h₁₁ := term_mono (Nat.mul_le_mul_left 2 h₄)
  rw [←quot 2 ((y-1)*z),h₈] at h₁₁
  have h₁₂ := Nat.mul_le_mul_left r (term_mono h₃)
  have h₁₃ := term_mono (Nat.le_trans h₃ h₄)
  rw [←Nat.mul_assoc m,←Nat.mul_assoc (m+1),Nat.mul_sub]
  change _≤r*a (y*z)-_
  omega

theorem BinaryCap.miss_count (h : BinaryCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 2 z=r) (hi : 0< i) (hH : 0<H)
    (hw : 2*H*(i*z)≤w) (hl : 2*w<n) :
    ((range H).filter (fun j=>Q 2 ((H+j+1)*(i*z))≠r)).card≤r*r := by
  let f := fun j => a ((H+j)*(i*z))
  let S := (range H).filter (fun j=>Q 2 ((H+j+1)*(i*z))≠r)
  have hf : Monotone f := fun _ _ hh=>term_mono (Nat.mul_le_mul_right _ (by omega))
  have hs : S.card*f 0≤∑ j∈S, r*(f (j+1)-f j) := by
    rw [←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨ht,he⟩ := mem_filter.mp hj
    rw [mem_range] at ht
    have hv := h.miss hn hz hr hi (by omega : 0<H+j)
      (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : H+j+1≤2*H)) hw) hl he
    exact Nat.le_trans (hf (Nat.zero_le j)) hv
  have ht := sum_le_sum_of_subset_of_nonneg (show S⊆range H from filter_subset _ _)
    (f:=fun j=>r*(f (j+1)-f j)) (fun _ _ _=>Nat.zero_le _)
  rw [←mul_sum (range H),sum_range_tsub hf] at ht
  have h₀ := Nat.le_mul_of_pos_left z (Nat.mul_pos hH hi)
  rw [Nat.mul_assoc] at h₀
  rw [Nat.mul_assoc] at hw
  have h₁ := Nat.mul_le_mul_right (a (H*(i*z))) (h (H*(i*z)) (by omega) (by omega))
  rw [quot] at h₁
  have h₂ : f H≤r*f 0 := by unfold f;rw [show H+H=2*H by omega,Nat.mul_assoc];exact h₁
  have h₃ := Nat.mul_le_mul_left r (Nat.le_trans (Nat.sub_le (f H) (f 0)) h₂)
  rw [←Nat.mul_assoc] at h₃
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hs (Nat.le_trans ht h₃))
    (positive (by omega : 0<H*(i*z)))

end A211384Rounding
#print axioms A211384Rounding.BinaryCap.odd
#print axioms A211384Rounding.BinaryCap.miss
#print axioms A211384Rounding.BinaryCap.miss_count
