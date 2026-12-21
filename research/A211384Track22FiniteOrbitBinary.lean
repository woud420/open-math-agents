import A211384Track22FiniteOrbitFloor

/-!
# Excluding the large preceding binary drop with a local prime count
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {B : Nat} {l : Finset Nat}

theorem SpanLocal.orbit_cube (hc : SpanLocal (3*v) (B^2) 2)
    (hf : SpanFriend (3*v) p r) (hp : r<p) (hv : 100≤v) (hp' : p≤B)
    (ht : 3≤t) (hz : (orbitAbove (3*v) t).card≤k) (ht' : t≤B) (hs : SpanVacant (3*v) (spanGridCost k) B)
    (h : Prior n) (hn : 3*v≤n) (ha : a (3*v)=modulus (3*v))
    (hb : a (2*(3*v))=modulus (2*(3*v))) :
    8*a (2*(3*v))≤a (3*v-1)^3 := by
  have he : SpanAbove (3*v) 3 := fun _ _ hh=>hh
  obtain ⟨l,ho,hl⟩ := span_odd_set (by decide : 2<3) (by omega : 0<v) he
  have hh : ∀ i∈l, ∃ p, Factor (3*v) p ∧ 2*v=p*i := by
    intro i hi
    obtain ⟨s,fs,_,ei,_⟩ := hl.entry (by decide) (by omega) hi
    exact ⟨s,fs,ei⟩
  obtain ⟨front,hf',ho',hl',m,hm,hm',hmi,h₀⟩ := h.orbit_above_floor
    (by omega : 0<3*v) (by omega : 0<2*v) (by omega) hz ht' hs ho hh
    (by decide : 1<2) (by omega) (by
      intro i hi
      obtain ⟨s,fs,_,ei,h₁⟩ := hl.entry (by decide) (by omega) hi
      exact h₁) (by omega) (Or.inr (rfl : (3:Nat)=3))
  have h₁ : 2*v/B≤2*v/3 := Nat.div_le_div_left (by omega) (by decide)
  have h₂ := Nat.le_trans (Nat.mul_le_mul_right 3 h₀)
    (hl.grid_fee hv hc hf hp hp' hf' hl' hm (by omega) hmi ho' h hn)
  have h₃ := q_pos (by omega : 0<3) (by omega : 0<v/2)
  have h₄ := Nat.le_of_dvd (Nat.mul_pos h₃ (Nat.mul_pos (positive (by omega : 0<2*v))
    (fee_pos (by omega) (by omega : 0<2*v) (by
      intro i hi
      obtain ⟨r,hr,hh,he⟩ := (hl i).mp hi
      exact ⟨r,hr,by omega,he⟩)))) (hl.consecutive threePrime (by omega) (by omega) he ha hb)
  have h₅ := Nat.mul_lt_mul_of_pos_left (by omega : v/2<v) (by omega : 0<3)
  have h₆ := Nat.mul_le_mul (term_mono (by omega : 2*v≤3*v-1))
    (Nat.mul_le_mul (term_mono (by omega : 3*(v/2)≤3*v-1)) h₂)
  rw [←quot 3 (v/2)] at h₆
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<v/2))
  rw [Nat.pow_succ',Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 8≤a 2*3) h₄))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₆ (Nat.le_of_eq (by ac_rfl))))


theorem Peak.orbit_above_binary (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ht : 3≤t) (hl : (orbitAbove z t).card≤k) (hb : t≤B) (hv : SpanVacant z (spanGridCost k) B)
    (hq : 24*(B^2)^2≤q) : 6*Q 2 (z-1)≤Q 2 z*a (z-1) := by
  by_contra! hd
  have h₁ : SpanFall q z := ⟨h,hz,hd⟩
  have h₂ := h.high_slot (by omega) hs hf hh
  have h₃ := h₂.1
  have h₄ := h₂.2.1
  obtain ⟨ha,hb',_⟩ := h.step_resets (by omega) (by omega) hs hf
  have h₅ := Nat.le_trans (slot_gcd h).1 (slot_gcd h).2
  have h₆ : a (z-1)<2*(Q 2 z+1) := by omega
  have hn := lt_index (by have := h.pair.right.large;omega : 1<2*q) (by omega : 0<z)
  obtain ⟨m,l,hm⟩ := h.before.orbit_above_grid hz hn h₄ hb' ht hl hb hv
  have h₇ := h₁.ceiling hq hm
  obtain ⟨r,p,hr,hp,_,i,hi,he⟩ := hm.close hz h₆
  have h₈ := hm.limit hi he
  obtain ⟨v,rfl⟩ := h₁.third hq hm h₆
  exact Nat.not_lt_of_ge (h₇.orbit_cube hr.symm hp (by omega) h₈ ht hl hb hv h.before hn.le ha hb')
    (h.binary_odd_high (by omega) hs hf hh).2

end A211384Rounding
#print axioms A211384Rounding.SpanLocal.orbit_cube
#print axioms A211384Rounding.Peak.orbit_above_binary
