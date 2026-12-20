import A211384Track22FiniteGreedyOriginContestResult

/-!
# Minimal violating families for exact lcm ratios
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e f : Finset Nat} {D C W : Nat → Nat}

def OriginBloc (D C W : Nat → Nat) (g : Nat) (l : Finset Nat) :=
  (∏ i∈l,W i)*l.lcm C < g*l.lcm D

def OriginLeast (D C W : Nat → Nat) (g : Nat) (l : Finset Nat) :=
  l.Nonempty ∧ OriginBloc D C W g l ∧
    ∀ e : Finset Nat,e⊆l → e.Nonempty → e.card<l.card → ¬OriginBloc D C W g e

theorem origin_bloc_min (hf : f.Nonempty) (h : OriginBloc D C W w f) :
    ∃ l⊆f,OriginLeast D C W w l := by
  let P := fun n=>∃ l : Finset Nat,l⊆f ∧ l.card=n ∧ l.Nonempty ∧ OriginBloc D C W w l
  obtain ⟨_,⟨l,hl,rfl,he,hh⟩,hu⟩ := least_of_exists (P:=P) ⟨_,f,Finset.Subset.refl _,rfl,hf,h⟩
  exact ⟨l,hl,he,hh,fun e h₁ he h₂ hh=>hu _ h₂ ⟨e,Finset.Subset.trans h₁ hl,rfl,he,hh⟩⟩

theorem origin_bloc_id (he : e⊆l) (D : Nat → Nat) :
    Nat.gcd ((l \ e).lcm D) (e.lcm D)*l.lcm D =
      (l \ e).lcm D*e.lcm D := by
  have hv : Nat.lcm ((l \ e).lcm D) (e.lcm D) = l.lcm D := by
    change lcm ((l \ e).lcm D) (e.lcm D) = l.lcm D
    rw [←Finset.lcm_union,Finset.sdiff_union_of_subset he]
  exact hv ▸ Nat.gcd_mul_lcm ((l \ e).lcm D) (e.lcm D)

theorem OriginLeast.split (h : OriginLeast D C W w l) (he : e⊆l) (he' : e.Nonempty)
    (hf : (l \ e).Nonempty) (hd : 0<l.lcm D) :
    w*Nat.gcd ((l \ e).lcm D) (e.lcm D)<Nat.gcd ((l \ e).lcm C) (e.lcm C) := by
  have h₁ := (Finset.ssubset_iff_of_subset he).mpr (by
    obtain ⟨i,hi⟩ := hf;exact ⟨i,Finset.mem_sdiff.mp hi⟩)
  have h₂ := (Finset.ssubset_iff_of_subset (Finset.sdiff_subset (s:=l) (t:=e))).mpr (by
    obtain ⟨i,hi⟩ := he';exact ⟨i,he hi,fun h=>(Finset.mem_sdiff.mp h).2 hi⟩)
  have hv := Nat.mul_le_mul
    (Nat.le_of_not_lt (h.2.2 _ Finset.sdiff_subset hf (Finset.card_lt_card h₂)))
    (Nat.le_of_not_lt (h.2.2 _ he he' (Finset.card_lt_card h₁)))
  rw [Nat.mul_mul_mul_comm w _ w,Nat.mul_mul_mul_comm _ _ (∏ i∈e,W i),Finset.prod_sdiff he,
    ←origin_bloc_id he D,←origin_bloc_id he C] at hv
  have hw : 0<w := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h.2.1)
  have hu : 0<Nat.gcd ((l \ e).lcm C) (e.lcm C) := by
    by_contra! hh
    have hh' : 0<Nat.gcd ((l \ e).lcm D) (e.lcm D) := Nat.gcd_pos_of_pos_left _
      (Nat.pos_of_dvd_of_pos (Finset.lcm_dvd (fun _ h=>Finset.dvd_lcm (Finset.sdiff_subset h))) hd)
    rw [Nat.eq_zero_of_le_zero hh,Nat.zero_mul,Nat.mul_zero] at hv
    exact Nat.not_le_of_gt (Nat.mul_pos (Nat.mul_pos hw hw) (Nat.mul_pos hh' hd)) hv
  apply Nat.lt_of_mul_lt_mul_right (a:=w*l.lcm D)
  have hx := Nat.mul_lt_mul_of_pos_left h.2.1 hu
  apply lt_of_le_of_lt _ hx
  convert hv using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.OriginLeast.split
