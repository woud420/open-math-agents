import A211384Track22WidePick

/-!
# A prime common to the base and the outside pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem pair_cover (hp : IsPrime p) (hr : IsPrime r) (he : p≠r)
    (hd : p∣z) (ht : r∣z) (hc : ¬ThreeDistinct z) : cover p r z := by
  intro d hv hw
  obtain ⟨s,hs,hu⟩ := prime_factor hv
  by_cases hi : p=s
  · exact .inl (by rwa [hi])
  by_cases hj : r=s
  · exact .inr (by rwa [hj])
  exact False.elim (hc ⟨p,r,s,hp,hr,hs,he,hi,hj,hd,ht,Nat.dvd_trans hu hw⟩)

theorem Peak.shared_failure (h : Peak p q z) (hv : Favored p q z)
    (hc : ¬IsPrime z) (hd : p∣z) (hz : 24≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (ht : ¬ThreeDistinct z)
    (hp : ¬p^2∣z) (hq : ¬q^2∣z) : ¬(test p q z).fits b := by
  rcases hv with he|⟨hm,hi⟩
  · exact he.failure h hb hs
  intro hf
  obtain ⟨ha,he,he'⟩ := h.step_resets hz hb hs hf
  obtain ⟨y,hy⟩ := hd
  subst z
  have hy' := prime_complement h.pair.left hc h.base
  obtain ⟨r,x,hr,hn,hx⟩ := reset_other h.pair.left hy' ha
  subst y
  rw [Nat.mul_left_comm p r] at h hm hi ha he he' hz hs hf hc ht hp hq
  have hw : ¬IsPrime (p*x) := fun hj=>h.step_loss (by omega) hr hj hb hs hf
  have hu := prime_complement hr hc h.base
  have hx := prime_complement h.pair.left hw hu
  have ht' := pair_cover h.pair.left hr hn
    (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..)) (Nat.dvd_mul_right ..) ht
  have ho : p≠2 ∨ r≠2 := by omega
  obtain ⟨heq,_,hnq⟩ := h.collapse hr ho hu
    (covered_reset h.pair.left hr (by omega) ht' he)
  have hne : p≠q := by
    rintro rfl
    exact hnq (by rw [heq];exact Nat.dvd_refl _)
  have hpd : ¬p∣x := by
    intro hd
    exact hp (by rw [Nat.pow_two];exact Nat.dvd_trans (Nat.mul_dvd_mul_left p hd) (Nat.dvd_mul_left ..))
  have hqd : ¬q∣p*x := by
    intro hd
    have hqr : q≠r := fun heq=>hq (by rw [Nat.pow_two];exact Nat.mul_dvd_mul (by rw [heq];exact Nat.dvd_refl _) hd)
    have hcov := pair_cover h.pair.right hr hqr (Nat.dvd_trans hd (Nat.dvd_mul_left ..))
      (Nat.dvd_mul_right ..) ht
    exact hnq (Nat.dvd_trans (covered_reset h.pair.right hr (by omega) hcov he') (residual_dvd ..))
  have hh := h.change hr ho hu heq
  have he₂ := second_if_away h hr h.pair.left hx (Ne.symm hn) ho hne heq hh ha he' hm ht hpd hqd
  exact hi _ _ _ hh (by ac_rfl) ⟨⟨q,p*x,h.pair.right,rfl,hu,hw⟩,he₂⟩

end A211384Rounding
#print axioms A211384Rounding.pair_cover
#print axioms A211384Rounding.Peak.shared_failure
