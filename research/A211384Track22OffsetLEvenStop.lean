import A211384Track22OffsetLEvenPlace

/-!
# The uniform low-index problem reduces to exact resets at odd indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem OffsetEven.project (h : OffsetEven n b x) (hd : d∣x) (ho : ¬2∣d)
    (he : x=2^i*y) (hy : ¬2∣y) :
    OffsetEven n b (2^i*d) := by
  have hx := hd
  rw [he] at hx
  have hi := ((twoPrime.coprime_of_not_dvd ho).symm.pow_right i).dvd_of_dvd_mul_left hx
  obtain ⟨k,hk⟩ := hi
  have hn : ¬2∣k := fun hh => hy (Nat.dvd_trans hh ⟨d,hk.trans (Nat.mul_comm ..)⟩)
  exact h.part (by rw [he,hk];ac_rfl) hn

theorem AboveTwo.offset_variable_stop (hg : AboveTwo) (f : Nat → Nat)
    (b t : Nat) :
    ∃ w, ∀ n x, OffsetCap n (oddPrice f b 3) t f → OffsetEven n b x →
      w≤x → a (2*x)≤b*modulus (2*x) → False := by
  obtain ⟨v,hv⟩ := hg.two_power_bound b
  obtain ⟨m,hm,ho,hh⟩ := hg.offset_variable_congruence f b t (2*2^v)
  have hp₀ : b≤oddPrice f b 3 := oddPrice_mono f b (by decide : 0≤3)
  obtain ⟨w,hw⟩ := hg.offset_reset_ratio b (f b) t m hm
  refine ⟨w,?_⟩
  intro n x hs h hx ha
  obtain ⟨d,hd,he,hr⟩ := hw n x (hs b hp₀) ⟨h,ha⟩ hx
  obtain ⟨i,y,h₀,hy⟩ := strip_power h.pos twoPrime
  have h₁ := Nat.dvd_trans ho hr
  have h₂ := h.project he (by omega) h₀ hy
  have hi := hv n _ i h.before (by have := h.pos;omega) (by have := h.below;omega)
    h.low (Nat.dvd_mul_left_of_dvd (show 2^i∣x from ⟨y,h₀⟩) _)
  have ht := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : i≤v)
  have hp := Nat.pow_pos (by decide : 0<2) (n:=i)
  exact hh n d (2*2^i) hs h.before hd hr (by omega) (by omega)
    (by rw [Nat.mul_assoc];have := h₂.below;omega) (by rw [Nat.mul_assoc];exact h₂.low)

theorem AboveTwo.offset_wide_stop {C : Nat} (hg : AboveTwo) (hC : 2≤C)
    (b t : Nat) :
    ∃ w, ∀ n x, OffsetNoOdd n (C^3*b) C t → OffsetEven n b x →
      w≤x → a (2*x)≤b*modulus (2*x) → False := by
  have hh := hg.offset_variable_stop (fun _ => C) b t
  rw [oddPrice_fixed hC] at hh
  obtain ⟨w,hw⟩ := hh
  exact ⟨w,fun n x hs => hw n x hs.fixed⟩

theorem oddPrice_twice (f : Nat → Nat) (b : Nat) :
    oddPrice f (oddPrice f b 3) 3=oddPrice f b 6 := rfl

theorem AboveTwo.offset_variable_odd (hg : AboveTwo) (f : Nat → Nat) (b t : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y d, t≤y ∧ y≤x ∧ ¬2∣y ∧ Q 2 y≤d ∧ d≤oddPrice f b 6 ∧
        a y=modulus y ∧ f d*a (y-1)<a y := by
  obtain ⟨u,hu⟩ := hg.offset_variable_window f b t
  obtain ⟨v,hv⟩ := hg.offset_variable_stop f (oddPrice f b 3) t
  rw [oddPrice_twice] at hv
  refine ⟨u+2*v+5,?_⟩
  intro n x h hx hn hc
  apply Classical.byContradiction
  intro he
  have hs : OffsetCap (2*x+1) (oddPrice f b 6) t f := by
    intro d hd y hy hi ho hl hm hr
    exact he ⟨y,d,hy,by omega,ho,hl,hd,hm,hr⟩
  have hi : Prior (2*x+1) := fun p q z hp hz hh => h p q z hp hz (by omega)
  have hl := oddPrice_mono f b (by decide : 3≤6)
  obtain ⟨d,hd,_,hh⟩ := hu _ x (hs.weaken hl) hi (by omega) (by omega) hc
  exact hv _ d hs hh.1 (by omega) hh.2

theorem AboveTwo.offset_large_odd {C : Nat} (hg : AboveTwo) (hC : 2≤C) (b t : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b →
      ∃ y, t≤y ∧ y≤x ∧ ¬2∣y ∧ Q 2 y≤C^6*b ∧ a y=modulus y ∧ C*a (y-1)<a y := by
  have hh := hg.offset_variable_odd (fun _ => C) b t
  rw [oddPrice_fixed hC] at hh
  obtain ⟨w,hw⟩ := hh
  refine ⟨w,?_⟩
  intro n x h hx hn hc
  obtain ⟨y,d,hy,hi,ho,hl,hd,hm,hr⟩ := hw n x h hx hn hc
  exact ⟨y,hy,hi,ho,Nat.le_trans hl hd,hm,hr⟩

theorem AboveTwo.offset_odd_to_all_wide {C : Nat} (hg : AboveTwo) (hC : 2≤C)
    (hs : OffsetOddStop (C^6*b) C t) :
    ∃ w, ∀ n x, Prior n → 2*x<n → Q 2 x≤b → x<w := by
  obtain ⟨w,hw⟩ := hg.offset_large_odd hC b t
  refine ⟨w,?_⟩
  intro n x h hn hc
  apply Nat.lt_of_not_ge
  intro hx
  obtain ⟨y,hy,hi,ho,hl,hm,hr⟩ := hw n x h hx hn hc
  exact hs n y h hy (by omega) ho hl hm hr

theorem AboveTwo.offset_even_stop (hg : AboveTwo) (hs : OffsetOddStop (8*b) 2 t) :
    ∃ w, OffsetEvenStop b w :=
  by
    obtain ⟨w,hw⟩ := hg.offset_wide_stop (C:=2) (by decide) b t
    exact ⟨w,fun n x h => hw n x (fun y => hs n y h.before) h⟩

theorem AboveTwo.offset_odd_to_all (hg : AboveTwo) (hs : OffsetOddStop (64*b) 2 t) :
    ∃ w, ∀ n x, Prior n → 2*x<n → Q 2 x≤b → x<w :=
  hg.offset_odd_to_all_wide (C:=2) (by decide) hs

end A211384Rounding
#print axioms A211384Rounding.OffsetEven.project
#print axioms A211384Rounding.AboveTwo.offset_wide_stop
#print axioms A211384Rounding.AboveTwo.offset_odd_to_all_wide
#print axioms A211384Rounding.AboveTwo.offset_even_stop
#print axioms A211384Rounding.AboveTwo.offset_odd_to_all
#print axioms A211384Rounding.AboveTwo.offset_large_odd
#print axioms A211384Rounding.AboveTwo.offset_variable_stop
#print axioms A211384Rounding.oddPrice_twice
#print axioms A211384Rounding.AboveTwo.offset_variable_odd
