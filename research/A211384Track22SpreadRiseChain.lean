import A211384Track22SpreadRise

/-!
# A long chain of even indices under a bound on the odd jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.rise_chain (hg : AboveTwo) (b t C k : Nat) :
    ∃ w, ∀ n x, NoOneRise n b t C → ManyEven n b x → w≤x →
      ∃ f : Nat → Nat, f 0=x ∧ (∀ i, i≤k → 0<f i ∧ f i∣x) ∧
      (∀ i j, i<j → j≤k → f j<f i ∧ f j∣f i) := by
  induction k with
  | zero =>
    exact ⟨1,fun n x _ h hx => ⟨fun _ => x,rfl,
      fun _ _ => ⟨h.1.1.pos,Nat.dvd_refl _⟩,by intros;omega⟩⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨w,hw⟩ := hg.rise_child b t C u
    refine ⟨w,?_⟩
    intro n x hs h hx
    obtain ⟨d,hd,ht,h₁⟩ := hw n x hs h hx
    obtain ⟨f,_,hf,hh⟩ := hu n d hs h₁ ht
    refine ⟨fun i => match i with | 0 => x | j+1 => f j,rfl,?_,?_⟩
    · rintro (_|i) hi
      · exact ⟨h.1.1.pos,Nat.dvd_refl _⟩
      exact ⟨(hf i (by omega)).1,Nat.dvd_trans (hf i (by omega)).2 hd.dvd⟩
    rintro (_|i) (_|j) hi hj
    · omega
    · have hv := (hf j (by omega)).2
      exact ⟨Nat.lt_of_le_of_lt (Nat.le_of_dvd h₁.1.1.pos hv)
        (hd.lt h.1.1.pos),Nat.dvd_trans hv hd.dvd⟩
    · omega
    exact hh i j (by omega) (by omega)

theorem AboveTwo.rise_ratio (hg : AboveTwo) (b t C m : Nat) (hm : 1<m) :
    ∃ w, ∀ n x, NoOneRise n b t C → ManyEven n b x → w≤x → ∃ d, 1<d ∧ d∣x ∧ m∣d-1 := by
  obtain ⟨u,hu⟩ := hg.offset_smooth_bound b (m+1)
  obtain ⟨w,hw⟩ := hg.rise_chain b t C (m^(u+1))
  refine ⟨w,?_⟩
  intro n x hs h hx
  obtain ⟨f,_,hf,hh⟩ := hw n x hs h hx
  obtain ⟨i,j,hi,hj,he⟩ := offset_pigeonhole (fun i => f i % (m^(u+1))) _
    (fun _ => Nat.mod_lt _ (Nat.pow_pos (by omega : 0<m)))
  obtain ⟨hl,d,hd⟩ := hh i j hi hj
  obtain ⟨hv,ht⟩ := hf j hj
  have h₁ := offset_same_mod (Nat.le_of_lt hl) he.symm
  have h₂ : m^(u+1)∣f j*(d-1) := by rw [Nat.mul_sub_one,←hd];exact h₁
  have h₃ : 1<d := Nat.lt_of_mul_lt_mul_left (a:=f j) (by rw [Nat.mul_one,←hd];exact hl)
  have h₄ : d∣x := Nat.dvd_trans (by rw [hd];exact Nat.dvd_mul_left ..) (hf i (by omega)).2
  have h₅ := h.1.1.below
  have h₆ := h.1.1.pos
  refine ⟨d,h₃,h₄,offset_smooth_cancel hm hv ?_ h₂⟩
  intro y hy hz
  exact hu n _ y h.1.1.before (by omega) (by omega) h.1.1.low
    (Nat.dvd_trans (Nat.dvd_trans hy ht) (Nat.dvd_mul_left ..)) hz


end A211384Rounding
#print axioms A211384Rounding.AboveTwo.rise_chain
#print axioms A211384Rounding.AboveTwo.rise_ratio
