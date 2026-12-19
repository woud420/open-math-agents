import A211384Track22Sixteen

/-!
# A second pair of neighbors forces the prime successor to be divisible by 64
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Prior.six_neighbor (h : Prior n) (hp : IsPrime p) (hh : 20≤p)
    (hn : 2*p^2<n) (hc : Q 2 (p^2-1)≤b) (hr : p%12=7) :
    Q 2 (6*(p+1))≤b := by
  have hu : ¬2∣((p-1)/6) := by omega
  have hv : p^2-1=((p-1)/6)*(6*(p+1)) := by
    rw [square_split hp.large,←Nat.mul_assoc,show (p-1)/6*6=p-1 by omega]
  rw [hv] at hc
  exact Nat.le_trans (h.scale twoPrime (by omega) (by omega) (.inr hu)
    (by rw [←hv];omega)) hc

theorem TripleGrowth.square_sixtyfour (hg : TripleGrowth) (b : Nat) :
    ∃ t, ∀ n x p, Prior n → t≤p → IsPrime p → ¬2∣x → p^2∣x →
      2*x<n → Q 2 x≤b → p%192=127 := by
  obtain ⟨w,hw⟩ := hg.isolated b
  obtain ⟨u,hu⟩ := hg b
  obtain ⟨v,hv⟩ := hg.square_sixteen b
  refine ⟨20+w+u+v,?_⟩
  intro n x p h hp hpr ho hd hl hc
  have hr := square_lower (by omega : 20≤p)
  have hx := Nat.le_of_dvd (by omega : 0<x) hd
  have hs := hv n x p h (by omega) hpr ho hd hl hc
  have h₂ := Nat.le_trans (h.odd_divisor (by omega : 1<p^2) ho hd hl) hc
  have hb : Q 2 (p^2-1)≤b := by
    rw [Nat.pow_succ'] at h₂ ⊢
    exact back_power hpr (by omega) h₂ (hu _ (by rw [Nat.pow_one];omega))
  have hn (k u : Nat) := h.square_binary (k:=k) (u:=u) hpr (by omega)
    (by omega) hb (by omega)
  have he := h.six_neighbor hpr (by omega) (by omega) hb (by omega)
  by_cases h₄ : ¬32∣p+1
  · obtain ⟨_,y,hy,ha⟩ := hn 16 ((p+1)/16) (by omega) (by omega)
    exact False.elim (hw n y (6*(p+1)) h (by omega) (by omega)
      (by omega) (by omega) ha he)
  by_cases h₈ : ¬64∣p+1
  · obtain ⟨_,y,hy,ha⟩ := hn 32 ((p+1)/32) (by omega) (by omega)
    exact False.elim (hw n (6*(p+1)) y h (by omega) (by omega)
      (by omega) (by omega) he ha)
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.six_neighbor
#print axioms A211384Rounding.TripleGrowth.square_sixtyfour
