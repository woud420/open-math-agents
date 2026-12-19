import A211384Track22FourBoundThirteenResidue

/-!
# The centers outside the ratio exclusions are interleaved
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fb_thirteen_gap_between (ht : 100≤t)
    (hs : ∀ y z, t≤y → y+4≤z → z≤2*y → 2*z<n → Q 2 y≤b → Q 2 z≤b → False)
    (hu : 4≤u) (hp : t≤p) (hq : IsPrime q) (hl : p<q) (hh : q<26*p)
    (hq' : Q 2 (u*q)≤b) (hn : 26*(u*q)<n) (hc : Q 2 (13*(u*p))≤b) :
    2*q<13*p := by
  have h₁ := Nat.mul_le_mul_left u (by omega : p+1≤q)
  rw [Nat.mul_add,Nat.mul_one] at h₁
  have h₂ := Nat.mul_le_mul_left u (show q≤26*p by omega)
  rw [Nat.mul_left_comm u 26] at h₂
  have h₃ := Nat.le_mul_of_pos_left p (by omega : 0<u)
  have h₄ : q≠13*p := by
    intro he
    have := (hq.factors p (by rw [he];exact Nat.dvd_mul_left ..)).resolve_left (by omega)
    omega
  apply Nat.lt_of_not_ge
  intro he
  have h₅ := Nat.mul_le_mul_left u he
  rw [Nat.mul_left_comm u 13,Nat.mul_left_comm u 2] at h₅
  by_cases h₆ : q<13*p
  · have hd' := Nat.mul_le_mul_left u (by omega : q+1≤13*p)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm u 13] at hd'
    exact hs _ _ (by omega) (by omega) (by omega) (by omega) hq' hc
  have hd' := Nat.mul_le_mul_left u (by omega : 13*p+1≤q)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm u 13] at hd'
  exact hs _ _ (by omega) (by omega) (by omega) (by omega) hc hq'

theorem AboveTwo.fb_thirteen_spacing (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r s, Prior n → IsPrime q → IsPrime r → IsPrime s → w≤q → q<r → r<s →
      2*(13*(q*(r*s)))<n → Q 2 (13*(q*(r*s)))≤b → r<26*q → s<26*r →
      26*q≤s ∧ 4*q<r ∧ 2*r<13*q := by
  obtain ⟨v,hv⟩ := hg.fb_thirteen_residue b
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  let t := u+v+100
  refine ⟨t,?_⟩
  intro n q r s h hq hr hs ht hi hj hn hc hh hl
  have ht' : 100≤t := by unfold t;omega
  have hk := h.fo_grid thirteenPrime hq hr hs (by decide) (by omega) hi hj hn hc
  have ho : ¬2∣13*(q*(r*s)) := by
    intro hd
    have := fix_three_dvd hq hr hs twoPrime
      ((twoPrime.coprime_of_not_dvd (by decide : ¬2∣13)).dvd_of_dvd_mul_left hd)
    omega
  have h₁ := Nat.le_mul_of_pos_left s (by omega : 0<r)
  have h₂ := Nat.le_mul_of_pos_left (r*s) (by omega : 0<q)
  have h₃ := Nat.le_mul_of_pos_left s (by omega : 0<q)
  have h₄ := Nat.mul_le_mul_right s (by omega : q≤r)
  have h₅ := Nat.mul_le_mul_left q (by omega : r≤s)
  have h₆ := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have hx := Nat.le_trans (h.odd_divisor (by omega : 1<13*(q*r)) ho
    (show 13*(q*r)∣13*(q*(r*s)) from ⟨s,by ac_rfl⟩) hn) hc
  have hu' := fun y z (hy : t≤y) => hu n y z h (by unfold t at hy;omega)
  have hs₁ := fb_thirteen_gap_between ht' hu' (by omega : 4≤q) (by omega) hs hj hl
    hk.six (by omega) hx
  have hr₁ := hk.seven
  have hr₂ := hk.nine
  rw [Nat.mul_comm r s] at hr₁
  rw [Nat.mul_comm q s] at hr₂
  have hr₃ := fb_thirteen_gap_between ht' hu' (by omega : 4≤s) ht hr hi hh
    hr₁ (by rw [Nat.mul_comm s r];omega) hr₂
  have hs₂ : 26*q≤s := by
    apply Nat.le_of_not_lt
    intro he
    rw [Nat.mul_comm q r] at hx
    have he₁ := fb_thirteen_gap_between ht' hu' (by omega : 4≤r) ht hs
      (by omega) he hk.seven (by omega) hx
    have he₂ := Nat.mul_le_mul_left q (by omega : r+1≤s)
    rw [Nat.mul_add,Nat.mul_one] at he₂
    have he₃ := Nat.mul_le_mul_right s (by omega : q+1≤r)
    rw [Nat.add_mul,Nat.one_mul] at he₃
    have he₄ : 2*(q*r)<q*s := Nat.lt_of_not_ge fun he => hu' _ _ (by omega) (by omega)
      he (by omega) hk.five hk.six
    have he₅ : 2*(q*s)<r*s := Nat.lt_of_not_ge fun he => hu' _ _ (by omega) (by omega)
      he (by omega) hk.six hk.seven
    rw [Nat.mul_left_comm 2 q] at he₄
    rw [←Nat.mul_assoc] at he₅
    have := Nat.lt_of_mul_lt_mul_left he₄
    have := Nat.lt_of_mul_lt_mul_right he₅
    exact hv n q r s h hq hr hs (by unfold t at ht;omega) hi hj hn hc (by omega) (by omega)
  exact ⟨hs₂,by omega,hr₃⟩

end A211384Rounding
#print axioms A211384Rounding.fb_thirteen_gap_between
#print axioms A211384Rounding.AboveTwo.fb_thirteen_spacing
