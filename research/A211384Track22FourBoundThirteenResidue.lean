import A211384Track22FourBoundThirteenComparable

/-!
# Two small adjacent ratios force incompatible residues
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fb_thirteen_gap (ht : 100≤t) (hs : ∀ y z, t≤y → y+4≤z → z≤2*y → 2*z<n → Q 2 y≤b → Q 2 z≤b → False)
    (hu : 13≤u)
    (hp : t≤p) (hq : IsPrime q) (hl : p<q) (hh : q≤6*p)
    (hq' : Q 2 (u*q)≤b) (hn : 2*(u*q)<n) (hc : Q 2 (u*p)≤b) (hd : 3∣u*q-1)
    (hf : Q 2 ((u*q-1)/3)≤b) : False := by
  have h₁ := Nat.mul_le_mul_left u (by omega : p+1≤q)
  rw [Nat.mul_add,Nat.mul_one] at h₁
  have h₂ := Nat.mul_le_mul_left u hh
  rw [Nat.mul_left_comm u 6] at h₂
  have h₄ := Nat.mul_le_mul_right p hu
  have hi : 2*(u*p)<u*q := Nat.lt_of_not_ge fun he =>
    hs _ _ (by omega) (by omega) he hn hc hq'
  have hv : u*q=3*((u*q-1)/3)+1 := by omega
  have h₅ : q≠3*p := by
    intro he
    have := (hq.factors p (by rw [he];exact Nat.dvd_mul_left ..)).resolve_left (by omega)
    omega
  by_cases h₆ : q<3*p
  · have hd' := Nat.mul_le_mul_left u (by omega : q+1≤3*p)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm u 3] at hd'
    exact hs _ _ (by omega) (by omega) (by omega) (by omega) hf hc
  have hd' := Nat.mul_le_mul_left u (by omega : 3*p+1≤q)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm u 3] at hd'
  exact hs _ _ (by omega) (by omega) (by omega) (by omega) hc hf


theorem AboveTwo.fb_thirteen_residue (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n q r s, Prior n → IsPrime q → IsPrime r → IsPrime s → w≤q → q<r → r<s →
      2*(13*(q*(r*s)))<n → Q 2 (13*(q*(r*s)))≤b → r≤6*q → s≤6*r → False := by
  obtain ⟨u,hu⟩ := hg.triples.isolated b
  obtain ⟨v,hv⟩ := hg.low_previous b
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
  have hq' := Nat.le_trans (h.odd_divisor (by omega : 1<13*q) ho
    (show 13*q∣13*(q*(r*s)) from ⟨r*s,by ac_rfl⟩) hn) hc
  have h₁ := Nat.le_mul_of_pos_left s (by omega : 0<r)
  have h₂ := Nat.le_mul_of_pos_left (r*s) (by omega : 0<q)
  have h₃ := Nat.le_mul_of_pos_left s (by omega : 0<q)
  have h₄ := Nat.mul_le_mul_right s (by omega : q≤r)
  have gap (i j k : Nat) (hi : IsPrime i) (hj : IsPrime j)
      (hc : 13≤i) (hd : t≤k) (he : k<j) (hf : j≤6*k)
      (hl : 2*(i*j)<n) (ha : Q 2 (i*j)≤b) (hb : Q 2 (i*k)≤b) : ¬3∣i*j-1 := by
    intro hv'
    have h₅ := Nat.le_mul_of_pos_left j (by omega : 0<i)
    have h₆ := hv n _ h (by unfold t at hd;omega) hl ha (no_three_pair hi hj)
    exact fb_thirteen_gap ht' (fun _ _ hx => hu n _ _ h (by unfold t at hx;omega))
      hc hd hj he hf ha hl hb hv' (h.low_div hv' (by decide) (by omega) (by omega) h₆)
  have h₅ := gap 13 r q thirteenPrime hr (by decide) ht hi hh (by omega) hk.three hq'
  have h₆ := gap 13 s r thirteenPrime hs (by decide) (by omega) hj hl (by omega) hk.four hk.three
  have h₇ := hk.seven
  have h₈ := hk.six
  rw [Nat.mul_comm] at h₇ h₈
  have h₉ := gap s r q hs hr (by omega) ht hi hh (by rw [Nat.mul_comm s r];omega) h₇ h₈
  have hr' : r%3=2 := by
    have ha : ¬3∣r := by intro hd;rcases hr.factors 3 hd with h|h <;> omega
    omega
  have hs' : s%3=2 := by
    have ha : ¬3∣s := by intro hd;rcases hs.factors 3 hd with h|h <;> omega
    omega
  have he : (s*r)%3=1 := by rw [Nat.mul_mod,hs',hr']
  omega

end A211384Rounding
#print axioms A211384Rounding.fb_thirteen_gap
#print axioms A211384Rounding.AboveTwo.fb_thirteen_residue
