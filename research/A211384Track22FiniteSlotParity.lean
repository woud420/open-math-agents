import A211384Track22FiniteSlotRoot

/-!
# The square root term at both parities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.slot_root_even (h : Prior n) (hn : z≤n) (hz : 0<z) (he : 2∣z)
    (ho : SpanOdd z) : FiveOdd z ∨ RootCharge z := by
  obtain ⟨p,r,s,t,fp,fr,fs,ft,hl,hr,hs,ht⟩ := ho
  obtain ⟨x,rfl⟩ := he
  obtain ⟨v,hx⟩ := (fp.odd_half hl).four (fr.odd_half (by omega)) (fs.odd_half (by omega))
    (ft.odd_half (by omega)) hr hs ht
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
  subst x
  have hw : 0<p*(r*(s*(t*v))) := by omega
  have hv := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hw)))
  by_cases hc : SpanFive 2 p r s t v
  · have h₁ := lane_small_prime fr.prime (by omega)
    have h₂ := lane_small_prime fs.prime (by omega)
    have h₃ := h.slot_pair_five hl hr hs ht (by omega) hv hc rfl hn
    have h₄ := Nat.le_trans (by omega : 2≤p) (Nat.le_mul_of_pos_right p (by omega : 0<r))
    exact .inr (Nat.le_trans (Nat.mul_le_mul_right _
      (slot_root h₄ (by omega) (by omega) (by omega) (by omega) hv rfl)) h₃)
  unfold SpanFive at hc
  push Not at hc
  obtain ⟨k,hk,hk',hk'',ha,hb,hc',hd'⟩ := hc
  have := hk.large
  exact .inl ⟨p,r,s,t,k,fp,fr,fs,ft,⟨hk,Nat.dvd_trans hk'' (Nat.dvd_mul_left ..)⟩,
    hl,hr,hs,ht,by omega,ha,hb,hc',hd'⟩

theorem Prior.slot_root_odd (h : Prior n) (hn : z≤n) (_hz : 0<z) (he : ¬2∣z)
    (h₁ : FiveOdd z) : SpanSixOdd z ∨ RootCharge z := by
  obtain ⟨r,s,t,u,v,fr,fs,ft,fu,fv,hr,hrs,hst,htu,huv⟩ := h₁.ordered
  obtain ⟨x,hx⟩ := fr.corner_five fs ft fu fv hrs hst htu huv
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
  have hx' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
      (by omega : 0<r*(s*(t*(u*(v*x)))))))))
  by_cases hc : SpanFive r s t u v x
  · have hl := h.slot_pair_odd fr.prime fs.prime ft.prime fu.prime hr hrs hst htu huv
      hx' hc hx hn
    have hy := Nat.le_trans hrs.le (Nat.le_mul_of_pos_right s (by omega : 0<t))
    exact .inr (Nat.le_trans (Nat.mul_le_mul_right _
      (slot_root hy (by omega) (by omega) (by omega) (by omega) hx' hx)) hl)
  left
  unfold SpanFive at hc
  push Not at hc
  obtain ⟨j,hj,hj',hd,h₂,h₃,h₄,h₅⟩ := hc
  have fj : Factor z j := ⟨hj,by rw [hx];exact Nat.dvd_mul_left_of_dvd hd _⟩
  have := hj.large
  have : j≠2 := fun hi=>he (hi ▸ fj.dvd)
  exact span_six_insert fr fs ft fu fv fj hr hrs hst htu huv (by omega) hj' h₂ h₃ h₄ h₅

end A211384Rounding
#print axioms A211384Rounding.Prior.slot_root_even
#print axioms A211384Rounding.Prior.slot_root_odd
