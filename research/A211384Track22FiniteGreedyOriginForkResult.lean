import A211384Track22FiniteGreedyOriginForkTips

/-!
# Two incomparable multiplier losses above a common opposite gain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originForkLimit (p z b d s : Nat) := originForkPrice p z b
  (d*Nat.lcmUpto b^((p*z).log2+1)) s (originClashBound p p z d b)

def OriginAnyCollision (p z b : Nat) :=
  ∃ j,j∣p*p*z ∧ j<p*p*z ∧ OriginSharedForeign (p*p*z) j b

def OriginFork (p z b d s : Nat) :=
  ∃ i u j,OriginImpact p z b d s i ∧ OriginImpact p z b d s u ∧
    ¬i∣u ∧ ¬u∣i ∧ j∣i ∧ j∣u ∧ CornerIndex z j ∧ ¬p∣z/j ∧
    z/j<originRadius p (s*s)*originForkCut p s^s ∧ d*multiplier (p*j)<multiplier (p*p*j)

theorem Peak.origin_fork (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (ho : z.primeFactors.card≤s) (hs' : 2≤s) (hu : originRadius p (s*s)≤z) (hd : 0<d)
    (he : originForkLimit p z b d s^4≤a (z-1)) (hm : ¬OriginAnyCollision p z b) :
    OriginFork p z b d s := by
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz' := Nat.zero_lt_of_lt h.base
  have hb : 0<originClashBound p p z d b := Nat.mul_pos hd (Nat.pow_pos (Nat.lcmUpto_pos _))
  have h₀ : ¬OriginForkCollision p z b s (originClashBound p p z d b) := by
    rintro ⟨j,hj,hx⟩
    obtain ⟨i,hi,hj⟩ := Finset.mem_biUnion.mp hj
    have ht := (origin_spread_row hp hz' hb hi hj).1
    exact hm ⟨p*p*j,Nat.mul_dvd_mul_left _ ht.2.2,
      Nat.mul_lt_mul_of_pos_left ht.2.1 (Nat.mul_pos hp' hp'),hx⟩
  obtain ⟨i,hi,u,hu',hn',j,hj,hj',hc⟩ := (h.origin_fork_threat hz hs hf hh hn ho hs' hu
    (Nat.mul_pos hd (Nat.pow_pos (Nat.lcmUpto_pos b))) hb he).resolve_left h₀
  have hi' := origin_impact hp hz' ho hd hi h₀
  have hu'' := origin_impact hp hz' ho hd hu' h₀
  obtain ⟨h₁,h₂⟩ := origin_tip_apart hi hu' hn'
  have h₃ := ((origin_rows_iff hi'.1.1).mp (origin_local_sub hp.large hi'.1.1 _ hj)).1
  have h₄ := ((origin_rows_iff hu''.1.1).mp (origin_local_sub hp.large hu''.1.1 _ hj')).1
  obtain ⟨hj'',hv⟩ := origin_spread_row hp hz' hb hi hj
  have h₅ : ¬OriginSharedForeign (p*z) (p*j) b := by
    rintro ⟨v,t,n,⟨h₆,h₇,h₈,h₉⟩,ht,h₁₀,h₁₁,h₁₂,h₁₃⟩
    have hm' : p*z∣p*p*z := Nat.mul_dvd_mul_right (Nat.dvd_mul_right ..) _
    have ht' := Nat.mul_lt_mul_of_pos_left hj''.2.1 hp'
    exact hm ⟨p*j,Nat.dvd_trans (Nat.mul_dvd_mul_left _ hj''.2.2) hm',
      lt_of_lt_of_le ht' (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hp' hp') hz') hm'),
      v,t,n,⟨h₆,Nat.dvd_trans h₇ hm',h₈,h₉⟩,ht,h₁₀,h₁₁,h₁₂,h₁₃⟩
  refine ⟨i,u,j,hi',hu'',h₁,h₂,h₃,h₄,hj'',hv,?_,origin_rebound hp hz' hj'' hv h₅ hc⟩
  have hl := (Finset.mem_inter.mp ((Finset.mem_insert.mp hj).resolve_left
    (fun he=>h₁ (by rwa [he] at h₄)))).2
  have hk := Nat.le_trans (Finset.card_le_card (Nat.primeFactors_mono hi'.1.2.2 hz'.ne')) ho
  have hx : 0<originForkCut p s := Nat.pow_pos (by omega)
  have ht := origin_layer_cap hi'.1.1 hk hx hl
  have hw : z/j=z/i*(i/j) := by
    apply Nat.eq_of_mul_eq_mul_right hj''.1
    rw [Nat.div_mul_cancel hj''.2.2,Nat.mul_assoc,Nat.div_mul_cancel h₃,
      Nat.div_mul_cancel hi'.1.2.2]
  rw [hw]
  exact Nat.mul_lt_mul_of_le_of_lt hi'.2.1.le ht (Nat.zero_lt_of_lt hi'.2.1)

theorem Peak.origin_fork_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (ho : z.primeFactors.card≤s) (hs' : 2≤s) (hu : originRadius p (s*s)≤z) (hd : 0<d)
    (he : originForkLimit p z b d s^4≤a (z-1)) (hm : ¬OriginAnyCollision p z b)
    (hl : ¬OriginFork p z b d s) : FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.test_descent (by omega) hn
    (fun hf=>hl (h.origin_fork hz hs hf hh hn ho hs' hu hd he hm))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_fork_descent
