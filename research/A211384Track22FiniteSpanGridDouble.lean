import A211384Track22FiniteSpanGridFloor

/-!
# Three small odd primes per dyadic interval
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {l e : Finset Nat}

theorem SpanGrid.packet (h : SpanGrid z B d l) (_hz : 27≤z)
    (hl : ¬SpanWidth l k) :
    ∃ e, SpanPacket z e ∧ k<e.card ∧ ∀ p∈e,p≤B := by
  classical
  unfold SpanWidth at hl
  push Not at hl
  obtain ⟨i,hi,hs⟩ := hl
  let m := l.filter (fun j=>i≤j ∧ j<2*i)
  let f := fun j => z/j
  have hm : ∀ j∈m, Factor z (f j) ∧ 2<f j ∧ z=f j*j ∧ i≤j ∧ j<2*i := by
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    obtain ⟨p,hp,hp',he⟩ := h.removed hj
    have h₁ : f j=p := by unfold f;rw [he,Nat.mul_div_cancel _ (by have := (h.bound _ hj).1;have := h.floor;omega)]
    rw [h₁]
    exact ⟨⟨hp,j,he⟩,by have := hp.large;omega,he,hj'⟩
  have hf : Set.InjOn f m := by
    intro s hs t ht he
    obtain ⟨_,_,hs',_⟩ := hm s hs
    obtain ⟨_,ht',ht'',_⟩ := hm t ht
    exact Nat.mul_left_cancel (by omega : 0<f t) (by rw [←ht'',←he,←hs'])
  refine ⟨m.image f,⟨?_,?_⟩,by rw [Finset.card_image_of_injOn hf];exact hs,?_⟩
  rotate_right
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    exact h.limit (Finset.mem_filter.mp hj).1 (hm _ hj).2.2.1
  · intro r hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(hm j hj).1,(hm j hj).2.1⟩
  intro r hr s hs
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨_,_,hu',hu'',_⟩ := hm u hu
  obtain ⟨_,hv',hv'',_,hv'''⟩ := hm v hv
  have ht := Nat.mul_lt_mul_of_pos_left (by omega : v<2*u) (by omega : 0<f v)
  apply Nat.lt_of_mul_lt_mul_right (a:=u)
  rw [←hu',Nat.mul_assoc]
  rw [Nat.mul_left_comm (f v) 2,← hv''] at ht
  exact ht


theorem SpanLocal.double (h : SpanLocal z (B^2) k) (hb : ∀ p∈e,p≤B)
    (hc : SpanPacket z e) (hr : r∈e) (hs : s∈e) (hh : r≠s) :
    2*e.card<k+4 := by
  let m := (e.erase r).erase s
  have ht : ∀ u∈m,u∈e ∧ u≠r ∧ u≠s := by
    intro u hu
    obtain ⟨hu,h₀⟩ := Finset.mem_erase.mp hu
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp h₀
    exact ⟨h₂,h₁,hu⟩
  have hc' : m.card+2=e.card := by
    have h₀ : s∈e.erase r := Finset.mem_erase.mpr ⟨hh.symm,hs⟩
    rw [show m.card+2=m.card+1+1 by omega,Finset.card_erase_add_one h₀,Finset.card_erase_add_one hr]
  let J := m.image (r*·)
  let L := m.image (s*·)
  have hd : Disjoint J L := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨t,ht',h₀⟩ := Finset.mem_image.mp hj
    exact hc.cross hr hs hh (ht _ hu).1 (ht _ ht').1 (ht _ ht').2.1 h₀.symm
  obtain ⟨fr,hr'⟩ := hc.1 _ hr
  obtain ⟨fs,hs'⟩ := hc.1 _ hs
  have hm : (J∪L).card=m.card+m.card := by
    rw [Finset.card_union_of_disjoint hd]
    unfold J L
    rw [Finset.card_image_of_injective _ (fun _ _ => Nat.mul_left_cancel (by omega : 0<r)),
      Finset.card_image_of_injective _ (fun _ _ => Nat.mul_left_cancel (by omega : 0<s))]
  have ha : (J∪L).card<k := by
    apply h _ (by rw [Nat.pow_two];exact Nat.mul_le_mul (hb _ hr) (hb _ hs)) (span_packet_pair fr fs hr' hs' hh)
    intro u hu
    rcases Finset.mem_union.mp hu with hu|hu
    · obtain ⟨u,hum,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨h₀,h₁,h₂⟩ := ht _ hum
      exact hc.near hr hs h₀ h₁ h₂
    rw [Nat.mul_comm r s]
    obtain ⟨u,hum,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨h₀,h₁,h₂⟩ := ht _ hum
    exact hc.near hs hr h₀ h₂ h₁
  omega
theorem SpanFall.three (h : SpanFall q z) (hq : 24*(B^2)^2≤q)
    (hl : SpanGrid z B m l) : SpanWidth l 3 := by
  have ht : ∃ k, SpanWidth l k :=
    ⟨l.card,fun i _=>Finset.card_filter_le _ _⟩
  classical
  have hw := Nat.find_spec ht
  by_cases hk : Nat.find ht≤3
  · exact fun i hi=>Nat.le_trans (hw i hi) hk
  have hu := Nat.find_min ht (by omega : Nat.find ht-1<Nat.find ht)
  obtain ⟨e,hc,hc',hb⟩ := hl.packet h.2.1 hu
  have hm : 1<e.card := by omega
  obtain ⟨r,hr,s,hs,hh⟩ := Finset.one_lt_card.mp hm
  have ha := h.local_bound hq (hl.price hw (by omega)) (by omega)
  have := ha.double hb hc hr hs hh
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanGrid.packet
#print axioms A211384Rounding.SpanLocal.double
#print axioms A211384Rounding.SpanFall.three
