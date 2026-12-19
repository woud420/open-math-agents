import A211384Track22SpanSuccessor
import A211384Track22FiniteDeletion

/-!
# Earlier units from a failed comparison anywhere in the last block
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.earlier_block (h : Peak p q z) (hi : 26 ≤ i) (hl : i ≤ z)
    (hc : ¬Nat.Prime i) (hd : d ∣ a i) (hs : (test p q z).oneSided (proposal a i d z))
    (ht : ¬(NextBlock p q z ∧
      2*(z-1)*(a (p*q*z)*a (q*z-1))<z*(a (p*q*z-1)*a (q*z)))) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  have hf : ¬(test p q z).fits (proposal a i d z) :=
    fun he => ht ⟨h.next_block (by omega) proposal_pos hs he,
      (h.crossing (by omega)).side_factor proposal_pos hs he⟩
  exact ⟨⟨i,d,hi,hl,hc,hd,hf⟩,composite_from_failure h hi hl hc hd hf⟩

theorem Peak.earlier_next (h : Peak p q z) (hi : 26 ≤ i) (hl : i ≤ z)
    (hc : ¬Nat.Prime i) (hd : d ∣ a i) (hs : (test p q z).oneSided (proposal a i d z))
    (hp : 6*(z+1)≤p) (hq : 2*(z+1)≤q) (hx : q*(z-1)≤x) (hu : x<q*z)
    (hy : Q p x≤Q p z) (ht : ¬HardNext z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.earlier_block hi hl hc hd hs
  exact fun he=>ht ((((he.1 x hx hu).2.2.2 hy).2.2.2) (fits_next h.base hp hq))

end A211384Rounding
#print axioms A211384Rounding.Peak.earlier_block
#print axioms A211384Rounding.Peak.earlier_next
