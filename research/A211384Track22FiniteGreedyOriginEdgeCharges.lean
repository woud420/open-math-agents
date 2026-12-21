import A211384Track22FiniteGreedyOriginEdgeChange

/-!
# Exact charges for both old and fresh contributors in one deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

def originEdgeSaved (D : Nat→Nat) (q : Nat) (l : Finset Nat) (i u : Nat) :=
  if u∈originTill q l i then originBranchShare D q l i u else D u

theorem OriginStrip.edge_saved (h : OriginStrip D b) (hp : IsPrime p) (hq : 0<q)
    (hz : 0<z) (hl : l⊆originCaps p z) (hi : i∈l) (hu : u∈originTill (p*q) l i) :
    originBranchShare D (p*q) l i u ∣ originEdgeSaved D q l i u ∧
    originEdgeSaved D q l i u ∣ originEdgeCharge D (p*q*z) (q*z) u *
      originBranchShare D (p*q) l i u := by
  have ht := Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hq
  have hn := Nat.mul_pos ht hz
  have hv : ∀ j∈l,0<j := fun _ hj=>((origin_caps_iff hz).mp (hl hj)).1.1.1
  have hd : ∀ j∈l,p*q*j∣p*q*z :=
    fun _ hj=>Nat.mul_dvd_mul_left _ ((origin_caps_iff hz).mp (hl hj)).1.1.2.2
  have hh := (origin_till_iff ht hv hi).mp hu
  have hu' := Nat.pos_of_dvd_of_pos hh.1 (Nat.mul_pos ht (hv i hi))
  by_cases he : u∈originTill q l i
  · rw [originEdgeSaved,if_pos he]
    obtain ⟨h₁,h₂⟩ := h.edge_past hp hq hz hl hi he
    have h₃ : originBranchShare D q l i u ∣
        originEdgePart D (p*q*z) (q*z) u * originBranchShare D (p*q) l i u := by
      rw [h.past_share hu',h.past_share hu',residual_spec (h.term hu'),
        Nat.mul_comm (originEdgePart D (p*q*z) (q*z) u),Nat.mul_assoc (residual ..)]
      exact Nat.dvd_trans ((residual_spec (h.term hu')).mp (Nat.dvd_refl _))
        (Nat.mul_dvd_mul_left _ h₂)
    constructor
    · rw [h.past_share hu',h.past_share hu']
      exact corner_restrict (h.term hu') (h.term hu') (Nat.dvd_refl _) h₁
    apply Nat.dvd_trans (dvd_gcd_mul_of_dvd_mul h₃)
    apply Nat.mul_dvd_mul_right
    apply Nat.dvd_trans _ (origin_gcd_prod _ _ _)
    exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left ..) (h.past_supplier hq hv hi he))
      (Nat.gcd_dvd_right ..)
  rw [originEdgeSaved,if_neg he]
  refine ⟨h.past_supplier ht hv hi hu,?_⟩
  have hx : ¬u∣q*z := fun hh=>
    he ((origin_edge_iff hp hq hz hl hi).mpr ⟨hu,hh⟩)
  have hw : originEdgeRows (p*q*z) (q*z) u=originPartners (p*q*z) u :=
    Finset.filter_true_of_mem (fun _ _=>Or.inl hx)
  rw [originEdgeCharge,hw]
  apply h.branch_assign hn hu' (Nat.dvd_trans hh.1 (hd i hi))
  · exact fun _ he=>Nat.dvd_trans ((origin_till_iff ht hv hi).mp he).1 (hd i hi)
  apply Finset.lcm_dvd
  intro j hj
  obtain ⟨he,hj⟩ := Finset.mem_erase.mp hj
  exact origin_branch_single D hn hu' (Nat.dvd_trans hh.1 (hd i hi)) (hd j hj) (hh.2 j hj he)

end A211384Rounding
#print axioms A211384Rounding.OriginStrip.edge_saved
