import A211384Track22RecoverScaleFit

/-!
# Prime cost at any close scale and a bound for a whole family
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset
variable {J D N : ℕ} {μ : ℝ}

noncomputable def scaleFitted (μ : ℝ) (J N : ℕ) : Finset ℕ := by
  classical
  exact N.primesLE.filter fun p => 3 ≤ p ∧ ∃ t, ScaleFit μ J p t ∧ a t < 2*a p

theorem ScaleWord.price (h : ScaleWord k μ) (hb : ScaleBudget D N w r)
    (hj : 0 < J) (hd : J*scaleLength k ≤ D) :
    #(scaleFitted μ J N) ≤ 5*D*markExp w r := by
  classical
  obtain ⟨l,hl,S,hs,hg⟩ := h.travel hb
  have hh := (Nat.mul_le_mul_left J hl).trans hd
  have hv := Nat.le_mul_of_pos_left l hj
  let T := scaleFitted μ J N \ S
  have ht : #T ≤ #(changeSet D w) := by
    have he (p) (hp : p ∈ T) :
        ∃ t ∈ changeSet D w, ScaleFit μ J p t := by
      obtain ⟨ha,hm⟩ := mem_sdiff.mp hp
      obtain ⟨hi,hp',t,hf,ht⟩ := mem_filter.mp ha
      obtain ⟨hn,hp''⟩ := Nat.mem_primesLE.mp hi
      have hu : (t:ℝ) ≤ 6*N := by
        have hh' : (t:ℝ) ≤ μ*p :=
          (le_add_of_nonneg_right (by positivity)).trans hf.right
        exact hh'.trans (mul_le_mul h.upper (Nat.cast_le.mpr hn) (Nat.cast_nonneg _) (by norm_num))
      have hw := (Nat.mul_le_mul_left D (show t ≤ 6*N by exact_mod_cast hu)).trans
        (le_trans (by rw [Nat.mul_left_comm, Nat.mul_assoc 18];exact Nat.mul_le_mul_right _ (by decide) : D*(6*N) ≤ 18*D*N) hb.width)
      exact ⟨_,hf.failure hp' hp'' ht hj h.upper hh hb.pos hw (hg p hp' hn hm),hf⟩
    choose! f hf hu using he
    apply card_le_card_of_injOn f (fun _ hp => hf _ hp)
    intro i hi j hj' he'
    exact (hu _ hi).single (he'.symm ▸ hu _ hj' : ScaleFit μ J j (f i)) h.lower hj
  have hf : scaleFitted μ J N ⊆ S ∪ T := by intro p hp;simp [T,hp]
  refine ((card_le_card hf).trans (card_union_le ..)).trans
    ((Nat.add_le_add hs (ht.trans hb.initial)).trans ?_)
  rw [←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

variable {P : Finset ℕ} {f : ℕ → ℝ}

noncomputable def scaleMiss (P : Finset ℕ) (f : ℕ → ℝ) (J N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun p => ¬∃ i ∈ P, ∃ t, ScaleFit (f i) J p t

theorem scale_price (hb : ScaleBudget D N w r) (hj : 0 < J)
    (hd : J*scaleLength k ≤ D) (hc : 0 < d) (hl : 100*N ≤ J*d) (hw : N+d ≤ w)
    (hn : ¬N.Prime)
    (hh : ∀ i ∈ P, ScaleWord k (f i) ∧ f i ≤ 1+100/J) :
    #N.primesLE ≤ 3+#(scaleMiss P f J N)+(d+#P*(5*D)*r)*(Nat.log 2 (a w)+1) := by
  classical
  have hv : N.primesLE ⊆ range 3 ∪ scaleMiss P f J N ∪ bandHeavy N w d 1 ∪
      P.biUnion (fun i => scaleFitted (f i) J N) := by
    intro p hp
    obtain ⟨hp',hu⟩ := Nat.mem_primesLE.mp hp
    simp only [mem_union,mem_range]
    by_cases h₁ : p < 3
    · exact .inl (.inl (.inl h₁))
    by_cases h₂ : 2*a p ≤ a (p+d)
    · exact .inl (.inr (mem_filter.mpr ⟨mem_Icc.mpr (by omega),by simpa using h₂,by omega⟩))
    by_cases he : ∃ i ∈ P, ∃ t, ScaleFit (f i) J p t
    · obtain ⟨i,hi,t,ht⟩ := he
      have := term_mono (ht.band hj hp' (hh i hi).2 hl)
      exact .inr (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hp,by omega,t,ht,by omega⟩⟩)
    have hn' : p < N := lt_of_le_of_ne hp' (fun he => hn (he ▸ hu))
    exact .inl (.inl (.inr (mem_filter.mpr ⟨mem_range.mpr hn',he⟩)))
  have h₁ {U V W X : Finset ℕ} :
      #(U ∪ V ∪ W ∪ X) ≤ #U + #V + #W + #X :=
    (card_union_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _)) _)
  have h₂ := card_biUnion_le_card_mul P (fun i => scaleFitted (f i) J N)
    (5*D*markExp w r) (fun i hi => (hh i hi).1.price hb hj hd)
  have h₃ := band_count (R:=1) (N:=N) (W:=w) hc
  have he := (((card_le_card hv).trans h₁).trans (Nat.add_le_add
    (Nat.add_le_add_left h₃ _) h₂))
  rw [card_range] at he
  exact he.trans_eq (by unfold markExp;ring)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.ScaleWord.price
#print axioms A211384Rounding.LastFall.scale_price
