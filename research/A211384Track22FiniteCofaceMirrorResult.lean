import A211384Track22FiniteCofaceMirrorExact

/-!
# Descent tests by aggregate overlaps or normalized gains at double deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem MirrorTrace.exact (h : MirrorTrace p z d l) (hp : IsPrime p)
    (hr : r∈l) (hc : 0<c)
    (ha : G p r (p*(z/r))^2*c≤tailWeight z r) :
    ∃ s∈l,s≠r ∧ z=r*s*Nat.gcd (z/r) (z/s) ∧ ¬mirrorExact p z r s∣c := by
  by_contra! hh
  have hu := mirror_exact_route hp h.2.1 hr hc (fun s hs hn=>
    hh s hs hn (mirror_intersection hp (h.2.1 hr) (h.2.1 hs) hn.symm).2.2)
  have hx := (joint_index (Finset.mem_filter.mp (h.2.1 hr)).1).1
  have hp' := Nat.zero_lt_of_lt hp.large
  have hv := Nat.mul_pos (Nat.pow_pos (Nat.gcd_pos_of_pos_left (Q r (p*(z/r)))
    (q_pos hp' (Nat.mul_pos hp' hx))) (n:=2)) hc
  exact Nat.not_lt_of_ge (le_trans (Nat.le_of_dvd hv hu) ha) (h.2.2.2 r hr).2.2.1

theorem Peak.mirror_exact_descent (h : Peak p p z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hu : 16≤jointBits z) (hd : 0<d) (hd' : d≤z^tailGoal z)
    (ht : ∀ l,MirrorTrace p z d l → ∃ r∈l,
      mirrorLayer p z r l*mirrorToll p z r≤tailWeight z r ∨
      ∃ c,0<c ∧ G p r (p*(z/r))^2*c≤tailWeight z r ∧
        ∀ s∈l,s≠r → z=r*s*Nat.gcd (z/r) (z/s) → mirrorExact p z r s∣c) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨l,hl⟩ := h.mirror_trace hz hs hf hh hc hu hd hd'
  obtain ⟨r,hr,ha|⟨c,hc',ha,hg⟩⟩ := ht l hl
  · exact Nat.not_le_of_gt (hl.toll h.pair.left hr) ha
  obtain ⟨s,hs',hne,he,hv⟩ := hl.exact h.pair.left hr hc' ha
  exact hv (hg s hs' hne he)

end A211384Rounding
#print axioms A211384Rounding.MirrorTrace.exact
#print axioms A211384Rounding.Peak.mirror_exact_descent
