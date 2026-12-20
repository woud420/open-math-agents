import A211384Track22FiniteSpanGridLean

/-!
# A long block of primes forced above every admissible threshold
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat}

theorem Prior.span_grid_block (h : Prior n)
    (hz : 27≤z) (hn : z<n) (hc : SmallFour z) (he : a (2*z)=modulus (2*z))
    (ht : 3≤t) (hl : ¬SpanBurst z t B) (ht' : t≤B) :
    ∃ m l, SpanGrid z B m l := by
  obtain ⟨l,ho,hr⟩ := span_removals (p:=2) (by omega : 0<z)
  obtain ⟨e,hm⟩ := span_project_sheet hz hc
  have hh : ∀ i∈l, 6≤ i ∧ 2*i≤z-1 :=
    fun i hi=>hm.2 i ((hm.1 i).mpr ((hr _).mp hi))
  have ha := deletion_bound twoPrime (by omega : 0<z) hr
    (by rw [Nat.one_mul];exact Nat.le_of_eq he : a (2*z)≤1*modulus (2*z))
  rw [Nat.one_mul] at ha
  obtain ⟨front,hf,ho',hp,m,hm',hm'',h₁,h₂⟩ := h.span_grid_lean
    (by omega : 0<z) (by omega) hl ht' (by exact Or.inl ⟨rfl,rfl⟩ : SpanTariff 2 2) ho (by
      intro i hi
      obtain ⟨p,fp,_,he⟩ := (hr _).mp hi
      exact ⟨p,⟨fp,i,he⟩,he⟩) (by decide : 1<6) (by omega)
      (fun i hi=>(hh _ hi).1) hn
  have h₃ := Nat.le_trans (Nat.mul_le_mul ha (by decide : 7≤a 6)) h₂
  rw [span_grid_fee_eq ho'] at h₃

  have h₄ : z/t≤z/3 := Nat.div_le_div_left (by omega) (by decide)
  have h₅ : 3*m≤z := by omega
  refine ⟨m,front.toFinset,hm',h₅,?_,?_,h₃⟩
  · intro i hi
    have hi' := List.mem_toFinset.mp hi
    exact ⟨h₁ i hi',(hh _ (hf hi')).2⟩
  intro i hi
  have hi' := List.mem_toFinset.mp hi
  obtain ⟨p,fp,hp',hi''⟩ := hp _ hi'
  obtain ⟨r,fr,hr',he'⟩ := (hr _).mp (hf hi')
  have h₆ := h₁ i hi'
  have h₇ := Nat.mul_right_cancel (by omega : 0< i) (hi''.symm.trans he')
  have h₈ := fr.large
  exact ⟨p,fp,by omega,hp',hi''⟩
theorem SpanLocal.cube_block (hc : SpanLocal (3*v) (B^2) 2)
    (hf : SpanFriend (3*v) p r) (hp : r<p) (hv : 100≤v) (hp' : p≤B)
    (ht : 3≤t) (hz : ¬SpanBurst (3*v) t B) (ht' : t≤B)
    (h : Prior n) (hn : 3*v≤n) (ha : a (3*v)=modulus (3*v))
    (hb : a (2*(3*v))=modulus (2*(3*v))) :
    8*a (2*(3*v))≤a (3*v-1)^3 := by
  have he : SpanAbove (3*v) 3 := fun _ _ hh=>hh
  obtain ⟨l,ho,hl⟩ := span_odd_set (by decide : 2<3) (by omega : 0<v) he
  have hh : ∀ i∈l, ∃ p, Factor (3*v) p ∧ 2*v=p*i := by
    intro i hi
    obtain ⟨s,fs,_,ei,_⟩ := hl.entry (by decide) (by omega) hi
    exact ⟨s,fs,ei⟩
  obtain ⟨front,hf',ho',hl',m,hm,hm',hmi,h₀⟩ := h.span_grid_lean
    (by omega : 0<2*v) (by omega) hz ht' (by exact Or.inr ⟨rfl,rfl⟩ : SpanTariff 3 1) ho hh
    (by decide : 1<2) (by omega) (by
      intro i hi
      obtain ⟨s,fs,_,ei,h₁⟩ := hl.entry (by decide) (by omega) hi
      exact h₁) (by omega)
  have h₁ : 2*v/t≤2*v/3 := Nat.div_le_div_left (by omega) (by decide)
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



theorem Peak.span_grid_block (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ht : 3≤t) (hl : ¬SpanBurst z t B) (ht' : t≤B)
    (hq : 24*B^4≤q) : 6*Q 2 (z-1)≤Q 2 z*a (z-1) := by
  have hq' : 24*(B^2)^2≤q := by rw [←Nat.pow_mul];exact hq
  by_contra! hd
  have h₁ : SpanFall q z := ⟨h,hz,hd⟩
  have h₂ := h.high_slot (by omega) hs hf hh
  have h₃ := h₂.1
  have h₄ := h₂.2.1
  obtain ⟨ha,hb',_⟩ := h.step_resets (by omega) (by omega) hs hf
  have h₅ := Nat.le_trans (slot_gcd h).1 (slot_gcd h).2
  have h₆ : a (z-1)<2*(Q 2 z+1) := by omega
  have hn := lt_index (by have := h.pair.right.large;omega : 1<2*q) (by omega : 0<z)
  obtain ⟨m,l,hm⟩ := h.before.span_grid_block hz hn h₄ hb' ht hl ht'
  have h₇ := h₁.ceiling hq' hm
  obtain ⟨r,p,hr,hp,_,i,hi,he⟩ := hm.close hz h₆
  have h₈ := hm.limit hi he
  obtain ⟨v,rfl⟩ := h₁.third hq' hm h₆
  exact Nat.not_lt_of_ge (h₇.cube_block hr.symm hp (by omega) h₈ ht hl ht' h.before hn.le ha hb')
    (h.binary_odd_high (by omega) hs hf hh).2

theorem Peak.span_grid_burst (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ht : 3≤t) (hb : t≤B)
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*B^4≤q) :
    SpanBurst z t B :=
  Classical.byContradiction fun he=>Nat.not_lt_of_ge (h.span_grid_block hz hs hf hh ht he hb hq) hd

end A211384Rounding
#print axioms A211384Rounding.Prior.span_grid_block
#print axioms A211384Rounding.SpanLocal.cube_block
#print axioms A211384Rounding.Peak.span_grid_block
#print axioms A211384Rounding.Peak.span_grid_burst
