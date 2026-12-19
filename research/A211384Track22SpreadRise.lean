import A211384Track22SpreadFirst

/-!
# A prescribed odd jump in the residue class one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def NoOneRise (n b t C : Nat) : Prop :=
  ∀ y, t≤y → 2*y<n → ¬2∣y → y%3=1 → Q 2 y≤b →
    a y=modulus y → C*a (y-1)<a y → False

variable {C : Nat}

theorem AboveTwo.rise_child (hg : AboveTwo) (b t C k : Nat) :
    ∃ w, ∀ n x, NoOneRise n b t C → ManyEven n b x → w≤x →
      ∃ d, Removed 2 x d ∧ k≤d ∧ ManyEven n b d := by
  obtain ⟨u,hu⟩ := hg.odd_small b 1
  obtain ⟨w,hw⟩ := hg.offset_even_or_odd b C (k+t+u+3)
  refine ⟨w,?_⟩
  intro n x hs h hx
  obtain ⟨d,hd,ht,ha⟩ := hw n x h.1.1 hx h.1.2
  obtain ⟨hh,hn⟩ := h.1.1.removed hd
  have ho : ¬3∣d := fun he => h.2 (Nat.dvd_trans he hd.dvd)
  refine ⟨d,hd,by omega,⟨hh,?_⟩,ho⟩
  rcases ha with hm|⟨hb,hj,hm⟩
  · exact hm
  by_cases hi : 3∣2*d-1
  · have := hu _ _ hh.before (by omega) (by omega) (by omega) (.inl hi) hb
    omega
  exact False.elim (hs _ (by omega) (by omega) (by omega) (by omega) hb hm
    (by rw [show 2*d-1-1=2*d-2 by omega];exact hj))

theorem AboveTwo.rise_floor (hg : AboveTwo) (b t C k : Nat) :
    ∃ w, ∀ n x, NoOneRise n b t C → ManyEven n b x → k≤x → ∃ d, k≤d ∧ d≤w ∧ d∣x := by
  obtain ⟨w,hw⟩ := hg.rise_child b t C k
  refine ⟨w,?_⟩
  intro n x hs h hx
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hh : x≤w
    · exact ⟨x,hx,hh,Nat.dvd_refl _⟩
    obtain ⟨d,hd,ht,ha⟩ := hw n x hs h (by omega)
    obtain ⟨u,hu,hu',he⟩ := ih d (hd.lt h.1.1.pos) ha ht
    exact ⟨u,hu,hu',Nat.dvd_trans he hd.dvd⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.rise_child
#print axioms A211384Rounding.AboveTwo.rise_floor
