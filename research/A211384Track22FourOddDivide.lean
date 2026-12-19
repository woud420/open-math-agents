import A211384Track22FourOddCancel
import A211384Track22OddBand

/-!
# Restricting the residues at close prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

structure FoRules (n b x t : Nat) extends OddBand n b x where
  lim : 400000≤t
  sep : ∀ y z, t≤y → y+4≤z → z≤2*y → 2*z<n → Q 2 y≤b → Q 2 z≤b → False
  third : ∀ p q r, Factor x p → Factor x q → Factor x r → t≤p → p<q → q<r →
    3∣p*(q*r)-1 → Q 2 ((p*(q*r)-1)/3)≤b
  pairThird : ∀ p q, Factor x p → Factor x q → t≤p → p<q →
    3∣p*q-1 → Q 2 ((p*q-1)/3)≤b

theorem AboveTwo.fo_rules (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n x, OddBand n b x → FoRules n b x t := by
  obtain ⟨w,hw⟩ := hg.triples.isolated b
  obtain ⟨v,hv⟩ := hg.odd_pqr_predecessor b
  obtain ⟨u,hu⟩ := hg.low_previous b
  refine ⟨400000+w+u+v,?_⟩
  intro n x h
  refine ⟨h,by omega,fun y z hy => hw n y z h.before (by omega),?_,?_⟩
  · intro p q r hp hq hr hi hj hk hd
    obtain ⟨_,hn,hc⟩ := h.triple hp hq hr hj hk
    have ht := Nat.le_mul_of_pos_right p (Nat.mul_pos (by omega : 0<q) (by omega : 0<r))
    have hl := hv n p q r h.before hp.prime hq.prime hr.prime
      (by omega) (by omega) (by omega) (by omega) hn hc
    exact h.before.low_div hd (by decide) (by omega) (by omega) (Nat.le_trans hl hc)
  intro p q hp hq hi hj hd
  obtain ⟨_,hn,hc⟩ := h.pair hp hq hj
  have ht := Nat.le_mul_of_pos_right p (by omega : 0<q)
  have hl := hu n _ h.before (by omega) hn hc (no_three_pair hp.prime hq.prime)
  exact h.before.low_div hd (by decide) (by omega) (by omega) hl

theorem FoRules.third_gap (h : FoRules n b x t) (hu : 20≤u)
    (hp : t≤p) (hq : IsPrime q) (hl : p<q) (hh : q≤6*p)
    (hq' : Q 2 (u*q)≤b) (hn : 2*(u*q)<n) (hc : Q 2 (u*p)≤b) (hd : 3∣u*q-1)
    (hf : Q 2 ((u*q-1)/3)≤b) : False := by
  have hr := h.lim
  have h₁ := Nat.mul_le_mul_left u (by omega : p+1≤q)
  rw [Nat.mul_add,Nat.mul_one] at h₁
  have h₂ := Nat.mul_le_mul_left u hh
  rw [Nat.mul_left_comm u 6] at h₂
  have h₄ := Nat.mul_le_mul_right p hu
  have hi : 2*(u*p)<u*q := Nat.lt_of_not_ge fun he =>
    h.sep _ _ (by omega) (by omega) he hn hc hq'
  have hv : u*q=3*((u*q-1)/3)+1 := by omega
  rw [Nat.mul_comm u q] at hv
  rcases tri_away hu hq (by omega : 1<p) hv with hs|hs
  · rw [Nat.mul_comm q u,Nat.mul_comm p u] at hs
    exact h.sep _ _ (by omega) hs (by omega) (by omega) hf hc
  rw [Nat.mul_comm q u,Nat.mul_comm p u] at hs
  exact h.sep _ _ (by omega) hs (by omega) (by omega) hc hf

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fo_rules
#print axioms A211384Rounding.FoRules.third_gap
