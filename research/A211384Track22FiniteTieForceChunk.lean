import A211384Track22FiniteTieForceDeep

/-!
# Larger prime deletions increase the number of available quotient shifts
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieThreshold (p k : Nat) := (2*p+1)^k

def tieChunk (w r : Nat) := r^(if r<w then w else 1)

def tieVisible (x w i : Nat) := x.primeFactors.filter
  (fun r=>tieChunk w r∣x ∧ i∣x/tieChunk w r)

def tieHidden (x w i : Nat) := x.primeFactors.filter
  (fun r=>¬(tieChunk w r∣x ∧ i∣x/tieChunk w r))

theorem tie_visible_iff (hi : i∣x) (hr : r∈x.primeFactors) :
    r∈tieVisible x w i ↔ tieChunk w r∣x/i := by
  have hx := (Nat.mem_primeFactors.mp hr).2.2
  have hv := Nat.pos_of_dvd_of_pos hi (by omega : 0<x)
  have ht : 0<tieChunk w r := Nat.pow_pos (Nat.mem_primeFactors.mp hr).1.pos
  constructor
  · intro hs
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hs
    apply Nat.dvd_of_mul_dvd_mul_right hv
    rw [Nat.div_mul_cancel hi]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ hb)
      (by rw [Nat.mul_div_cancel' ha])
  intro hs
  refine Finset.mem_filter.mpr ⟨hr,Nat.dvd_trans hs (Nat.div_dvd_of_dvd hi),?_⟩
  apply Nat.dvd_of_mul_dvd_mul_left ht
  rw [Nat.mul_div_cancel' (Nat.dvd_trans hs (Nat.div_dvd_of_dvd hi))]
  exact Nat.dvd_trans (Nat.mul_dvd_mul_right hs _) (by rw [Nat.div_mul_cancel hi])

theorem tie_hidden_dvd (hi : i∣x) (hr : r∈tieHidden x w i) :
    r^x.factorization r∣w.factorial^w*i := by
  obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hr
  have hh := Nat.mem_primeFactors.mp hs
  have hu : ¬tieChunk w r∣x/i := fun he=>hn
    (Finset.mem_filter.mp ((tie_visible_iff hi hs).mpr he)).2
  have hv : x/i≠0 := by
    have ht := Nat.div_mul_cancel hi
    intro h₁
    rw [h₁,Nat.zero_mul] at ht
    omega
  have ht : (x/i).factorization r < (if r<w then w else 1) :=
    Nat.lt_of_not_ge (fun he=>hu ((hh.1.pow_dvd_iff_le_factorization hv).mpr he))
  have he : r^((x/i).factorization r)∣w.factorial^w := by
    split at ht
    · exact Nat.dvd_trans (Nat.pow_dvd_pow r ht.le) (pow_dvd_pow_of_dvd
        (Nat.dvd_factorial hh.1.pos (by omega)) _)
    rw [show (x/i).factorization r=0 by omega,Nat.pow_zero]
    exact Nat.one_dvd _
  have h₁ : x.factorization r≤(x/i).factorization r+i.factorization r := by
    rw [Nat.factorization_div hi,Finsupp.tsub_apply];omega
  apply Nat.dvd_trans (Nat.pow_dvd_pow r h₁)
  rw [Nat.pow_add]
  exact Nat.mul_dvd_mul he (Nat.ordProj_dvd ..)

end A211384Rounding
#print axioms A211384Rounding.tie_visible_iff
#print axioms A211384Rounding.tie_hidden_dvd
