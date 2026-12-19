import A211384Track22SpreadPair

/-!
# A shared prime in a close pair has residue one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {P R S F H : Nat}

theorem NearPair.ordered (g : NearPair y w P R S F H)
    (h : SpreadTrial n b y w P) (hp : 0<P) (hr : 1<R) (hl : R<S) :
    S%3=2 ∧ F%3=1 ∧ ∀ r, Factor F r → r%3=1 := by
  have h₀ : 0<H := by rcases g.either with e|e <;> omega
  have ha := h.multiple (g.part (Nat.dvd_refl _)) (g.flip.part (Nat.dvd_refl _))
    (g.flip.lt (Nat.dvd_refl _) h₀ hr) (by rw [Nat.mul_comm F];exact g.scale.1)
    (by have := g.enough;omega) hl g.close.2.1
  have hf : F∣y := ⟨H*(R*S),by rw [g.prod];ac_rfl⟩
  have hc (r) (hd : Factor F r) : r%3=1 := by
    obtain ⟨s,hs,hne⟩ := g.spare r hd
    obtain ⟨k,hk⟩ := hd.dvd
    have hv := h.least s ⟨hs.prime,Nat.dvd_trans hs.dvd hf⟩
    have ht := Nat.le_of_dvd (Nat.pos_of_mul_pos_left
      (by rw [←hk];exact g.positive.2.2 : 0<r*k))
      ((hs.coprime hd hne.symm).dvd_of_dvd_mul_left (by rw [←hk];exact hs.dvd : s∣r*k))
    have hd' : k∣F := by rw [hk];exact Nat.dvd_mul_left ..
    have hb := h.multiple (g.part hd') (g.flip.part hd') (g.flip.lt hd' h₀ hr)
      (g.large_div h hp hd.prime hk) (by omega) hl g.close.2.1
    rw [hk,Nat.mul_assoc,Nat.mul_mod,hb] at ha
    omega
  have he := fb_thirteen_prod g.positive.2.2 hc
  rw [Nat.mul_mod,he,Nat.one_mul,Nat.mod_mod] at ha
  exact ⟨ha,he,hc⟩

theorem NearPair.shared (g : NearPair y w P R S F H)
    (h : SpreadTrial n b y w P) (hp : 0<P) (hr : 1<R) (hs : 1<S) :
    (R%3=2 ∨ S%3=2) ∧ F%3=1 ∧ ∀ r, Factor F r → r%3=1 := by
  rcases Nat.lt_or_gt_of_ne g.close.1 with hh|hh
  · have := g.ordered h hp hr hh
    exact ⟨.inr this.1,this.2⟩
  have := g.flip.ordered h hp hs hh
  exact ⟨.inl this.1,this.2⟩

end A211384Rounding
#print axioms A211384Rounding.NearPair.ordered
#print axioms A211384Rounding.NearPair.shared
