import A211384Track22SpreadTwin

/-!
# Deletions from different rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A F R S H s : Nat} {l : List Nat}

theorem SpreadRow.mixed (f : SpreadRow n b p A w)
    (hr : IsPrime r) (hs : IsPrime s) (hn : r≠s) (ha : r≠p) (hb : s≠p)
    (he : A=r*(s*F)) (hc : RowClose (p*(s*F)) (r*F)) :
    RowEdge p A (p*(s*F)) (r*F) := by
  have he' : A=s*(r*F) := by rw [he,Nat.mul_left_comm]
  have hd (v) (hv : Factor A v) (h₁ : v≠r) (h₂ : v≠s) : v∣F :=
    factor_of_other (show Factor (s*F) v from ⟨hv.prime,factor_of_other hv he hr h₁⟩)
      rfl hs h₂
  have hg := f.near (r:=r) (s:=s) (R:=p*s) (S:=r) (F:=F) (H:=1)
    (.inr (.inr ⟨_,⟨r,hr,ha,he⟩,rfl⟩)) (.inr (.inl ⟨s,hs,hb,he'⟩))
    hc (by ac_rfl) rfl (by rw [he,Nat.one_mul];ac_rfl)
    (.inl rfl) (fun v hv _=>hd v hv)
  obtain ⟨h₁,h₂,_,hv⟩ := f.color hg (Nat.lt_of_lt_of_le hs.large
    (Nat.le_mul_of_pos_left _ (by have := f.hi;omega))) hr.large (by decide)
  have hm (v) (hw : Factor A v) (h₃ : v≠r) (h₄ : v≠s) :=
    hv v ⟨hw.prime,hd v hw h₃ h₄⟩
  rw [Nat.mul_mod] at h₁
  rcases f.unit (Nat.dvd_mul_right p A) with hp|hp
  · rw [hp,Nat.one_mul,Nat.mod_mod] at h₁
    exact .inl ⟨hp,r,s,_,_,hr,hs,hn,he,he',h₂,h₁,.inr rfl,.inl rfl,hm⟩
  rw [hp] at h₁
  refine .inr ⟨hp,r,_,hr,ha,he,h₂,.inl rfl,?_⟩
  intro v hw _ h₃
  by_cases hx : v=s
  · omega
  exact hm v hw h₃ hx

theorem SpreadRow.top (f : SpreadRow n b p A w)
    (hr : IsPrime r) (ha : r≠p) (he : A=r*d) (hc : RowClose A (p*d)) :
    RowEdge p A A (p*d) := by
  have hg := f.near (r:=r) (s:=r) (R:=r) (S:=p) (F:=d) (H:=1)
    (.inl rfl) (.inr (.inr ⟨_,⟨r,hr,ha,he⟩,rfl⟩))
    hc he rfl (by rw [he,Nat.one_mul];ac_rfl)
    (.inl rfl) (fun _ hv _ h₁ _=>factor_of_other hv he hr h₁)
  obtain ⟨h₁,h₂,_,hv⟩ := f.color hg hr.large f.prime.large (by decide)
  exact .inr ⟨h₂,r,_,hr,ha,he,h₁,.inr rfl,
    fun v hw _ h₃=>hv v ⟨hw.prime,factor_of_other hw he hr h₃⟩⟩

end A211384Rounding
#print axioms A211384Rounding.SpreadRow.mixed
#print axioms A211384Rounding.SpreadRow.top
