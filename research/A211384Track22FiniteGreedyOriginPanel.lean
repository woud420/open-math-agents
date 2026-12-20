import A211384Track22FiniteGreedyOriginSurgeResult

/-!
# A minimal violating family with two independent lcm contributions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e f : Finset Nat} {D Y C W : Nat → Nat}

def OriginPanel (D Y C W : Nat → Nat) (g : Nat) (l : Finset Nat) :=
  (∏ i∈l,W i)*l.lcm C < g*(l.lcm D*l.lcm Y)

def OriginPanelMin (D Y C W : Nat → Nat) (g : Nat) (l : Finset Nat) :=
  l.Nonempty ∧ OriginPanel D Y C W g l ∧
    ∀ e : Finset Nat,e⊆l → e.Nonempty → e.card<l.card → ¬OriginPanel D Y C W g e

theorem origin_panel_min (hf : f.Nonempty) (h : OriginPanel D Y C W w f) :
    ∃ l⊆f,OriginPanelMin D Y C W w l := by
  let P := fun n=>∃ l : Finset Nat,l⊆f ∧ l.card=n ∧ l.Nonempty ∧ OriginPanel D Y C W w l
  obtain ⟨_,⟨l,hl,rfl,he,hh⟩,hu⟩ := least_of_exists (P:=P) ⟨_,f,Finset.Subset.refl _,rfl,hf,h⟩
  exact ⟨l,hl,he,hh,fun e h₁ he h₂ hh=>hu _ h₂ ⟨e,Finset.Subset.trans h₁ hl,rfl,he,hh⟩⟩


def originJoin (D : Nat → Nat) (l e : Finset Nat) :=
  Nat.gcd ((l \ e).lcm D) (e.lcm D)

theorem OriginPanelMin.split (h : OriginPanelMin D Y C W w l) (he : e⊆l) (he' : e.Nonempty)
    (hf : (l \ e).Nonempty) (hc : 0<l.lcm C) :
    w*(originJoin D l e * originJoin Y l e)<originJoin C l e := by
  have h₁ := (Finset.ssubset_iff_of_subset he).mpr (by
    obtain ⟨i,hi⟩ := hf;exact ⟨i,Finset.mem_sdiff.mp hi⟩)
  have h₂ := (Finset.ssubset_iff_of_subset (Finset.sdiff_subset (s:=l) (t:=e))).mpr (by
    obtain ⟨i,hi⟩ := he';exact ⟨i,he hi,fun h=>(Finset.mem_sdiff.mp h).2 hi⟩)
  have hv := Nat.mul_le_mul
    (Nat.le_of_not_lt (h.2.2 _ Finset.sdiff_subset hf (Finset.card_lt_card h₂)))
    (Nat.le_of_not_lt (h.2.2 _ he he' (Finset.card_lt_card h₁)))
  rw [Nat.mul_mul_mul_comm w _ w,Nat.mul_mul_mul_comm ((l \ e).lcm D),
    Nat.mul_mul_mul_comm _ _ (∏ i∈e,W i),Finset.prod_sdiff he,
    ←origin_bloc_id he D,←origin_bloc_id he Y,←origin_bloc_id he C] at hv
  have hu : 0<originJoin C l e := Nat.gcd_pos_of_pos_left _
    (Nat.pos_of_dvd_of_pos (Finset.lcm_dvd (fun _ h=>Finset.dvd_lcm (Finset.sdiff_subset h))) hc)
  apply Nat.lt_of_mul_lt_mul_right (a:=w*(l.lcm D*l.lcm Y))
  have hx := Nat.mul_lt_mul_of_pos_left h.2.1 hu
  apply lt_of_le_of_lt _ hx
  unfold originJoin
  convert hv using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.origin_panel_min
#print axioms A211384Rounding.OriginPanelMin.split
