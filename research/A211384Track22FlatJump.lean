import A211384Track22Flat

/-!
# An earlier exact equality accompanied by a large greedy jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def AtFlat (n t b : Nat) := ∃ r u, IsPrime r ∧ r≠2 ∧ 1<u ∧ t≤u ∧ 2*(r*u)<n ∧
  Q 2 u=Q 2 (r*u) ∧ Q 2 u≤b ∧ a (r*u)<(b+1)*(a (r*u)-a (r*u-1))

theorem AtFlat.mono (h : AtFlat n t b) (hl : b≤c) : AtFlat n t c := by
  obtain ⟨r,u,hr,ho,hu,ht,hi,he,hb,hg⟩ := h
  exact ⟨r,u,hr,ho,hu,ht,hi,he,by omega,Nat.lt_of_lt_of_le hg
    (Nat.mul_le_mul_right _ (by omega))⟩

theorem TripleGrowth.flat_jump (hg : TripleGrowth) (b t : Nat) :
    ∃ w, ∀ n x, Prior n → w≤x → 2*x<n → Q 2 x≤b → AtFlat n t b := by
  induction b with
  | zero =>
    refine ⟨1,?_⟩
    intro n x _ hx _ hc
    have := q_pos (by decide : 0<2) (by omega : 0<x)
    omega
  | succ b ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨v,hv⟩ := hg.bounded_step (b+1) (w+t)
    refine ⟨v,?_⟩
    intro n x h hx hl he
    obtain ⟨r,u,hr,ho,ht,hu,_,hi,hs,hd,ha⟩ := hv n x h hx hl he
    by_cases hm : Q 2 u=Q 2 (r*u)
    · exact ⟨r,u,hr,ho,hu,by omega,by omega,hm,by omega,ha⟩
    have hh := lt_index hr.large (by omega : 0<u)
    exact (hw n u h (by omega) (by omega) (by omega)).mono (by omega)

theorem TripleGrowth.flat_peak (hg : TripleGrowth) (k t : Nat) :
    ∃ w, ∀ p q z, Peak p q z → p≤q → z≤k → w≤p*q*z →
      p=2 ∧ AtFlat (p*q*z) t (a (2*k)) := by
  let b := a (2*k)
  obtain ⟨u,hu⟩ := hg.peak_finite k
  obtain ⟨v,hv⟩ := hg.flat_jump b t
  obtain ⟨s,hs⟩ := hg.index (price (v+2) b)
  refine ⟨u+2*v+4*s+20,?_⟩
  intro p q z h hl hz hn
  obtain ⟨rfl,hd,hb⟩ := hu p q z h hl hz (by omega)
  rw [Nat.mul_assoc] at hn ⊢
  have hi := h.before
  rw [Nat.mul_assoc] at hi
  refine ⟨rfl,?_⟩
  by_cases ht : Q 2 (q*z-1)≤b
  · exact hv _ _ hi (by omega) (by omega) ht
  have hh : ¬thin (q*z) (v+2) := by
    intro hw
    have hc : Q 2 (q*z)≤b := Nat.le_trans (Nat.le_of_lt hd) hb
    have hp := q_pos (by decide : 0<2) (by omega : 0<q*z)
    have ha := Nat.lt_of_lt_of_le (priced_step (by omega) hc (Nat.lt_of_not_ge ht))
      (Nat.mul_le_mul_left _ (hw.le (by omega)))
    have hm := Nat.mul_lt_mul_of_pos_left ha (by omega : 0<b)
    have h₁ := Nat.mul_le_mul_right (a (q*z)) hc
    rw [quot] at h₁
    have h₂ := term_mono (by omega : 3*(q*z/2)≤2*(q*z))
    have h₃ := hs (q*z/2) (by omega)
    rw [price,Nat.mul_assoc,Nat.mul_assoc] at h₃
    omega
  apply Classical.byContradiction
  intro he
  apply hh
  intro r y hr ho hy
  apply Nat.lt_of_not_ge
  intro hw
  have h₁ : 2*r*y=2*q*z := by rw [Nat.mul_assoc,Nat.mul_assoc 2 q,hy]
  have h₂ := h.best 2 r y ⟨twoPrime,hr,.inr ho⟩ (by omega) h₁
  rw [value,value,←hy] at h₂
  have he' := Nat.le_of_mul_le_mul_right h₂ (positive (by omega : 0<q*z))
  have := lt_index hr.large (by omega : 0<y)
  exact he (hv _ _ hi (by omega) (by omega) (Nat.le_trans he' hb))

end A211384Rounding
#print axioms A211384Rounding.AtFlat.mono
#print axioms A211384Rounding.TripleGrowth.flat_jump
#print axioms A211384Rounding.TripleGrowth.flat_peak
