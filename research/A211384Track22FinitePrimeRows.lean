import A211384Track22SpanAvoid
import A211384Track22FiniteJunction

/-!
# Descent at either forbidden progression of the opposite prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.earlier_prime_rows (h : Peak p q z) (hi : 26 ≤ i) (hl : i ≤ z)
    (hc : ¬Nat.Prime i) (hd : d∣a i) (hs : (test p q z).oneSided (proposal a i d z))
    (hz : ¬Nat.Prime z) (ho : p≠2 ∨ ¬2∣z) (ht : ¬OutsideRows p q z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  have hf : ¬(test p q z).fits (proposal a i d z) :=
    fun he => ht (h.outside_rows (fun hh=>hz (prime_iff.mp hh)) (by omega) ho proposal_pos hs he)
  exact ⟨⟨i,d,hi,hl,hc,hd,hf⟩,composite_from_failure h hi hl hc hd hf⟩

theorem Peak.earlier_residue (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (ho : p≠2 ∨ ¬2∣z) (hs : (test p q z).oneSided (a (z-1)+2))
    (hl : p*z≤q) (hv : p≠2 ∨ ¬2∣k) (ht : q=k*z+1 ∨ (p<z ∧ q=k*(z-1)+1)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  have hf : ¬(test p q z).fits (proposal a z 1 z) := by
    rw [show proposal a z 1 z=a (z-1)+2 by unfold proposal next;omega]
    intro he
    obtain ⟨h₁,h₂⟩ := h.outside_large (fun hh=>hc (prime_iff.mp hh))
      (by omega) ho (by omega) hs he hl hv
    exact ht.elim h₁ fun ⟨hp,hh⟩=>h₂ hp hh
  exact ⟨⟨z,1,hz,Nat.le_refl _,hc,one_dvd _,hf⟩,
    composite_from_failure h hz (Nat.le_refl _) hc (one_dvd _) hf⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.earlier_prime_rows
#print axioms A211384Rounding.Peak.earlier_residue
