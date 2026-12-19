import A211384Track22FourOddRatioTwo

/-!
# Constructing the four centers for all prime ratios
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fo_ratio_bound (hp : 0<p) (hq : 0<q)
    (hh : 6*r<s) : 6*(p*(q*r))+1≤p*(q*s) := by
  have hi := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hh hq) hp
  rw [Nat.mul_left_comm q 6,Nat.mul_left_comm p 6] at hi
  exact hi

theorem FoRules.gap (h : FoRules n b x t) (hp : Factor x p) (hq : Factor x q)
    (hr : Factor x r) (hs : Factor x s) (ht : t≤p) (hi : p<q) (hj : q<r) (hk : r<s) :
    2*(p*(q*r))≤p*(q*s) ∧ 2*(p*(q*s))≤p*(r*s) := by
  have hl := h.lim
  have hv := Nat.le_mul_of_pos_right p (Nat.mul_pos (by omega : 0<q) (by omega : 0<r))
  have hu := Nat.mul_le_mul_left p (Nat.mul_le_mul_left q (by omega : r+1≤s))
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at hu
  have hw := Nat.mul_le_mul_left p (Nat.mul_le_mul_right s (by omega : q+1≤r))
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add] at hw
  have hx := Nat.le_mul_of_pos_right p (by omega : 0<q)
  have hz := Nat.le_mul_of_pos_right p (by omega : 0<s)
  have ha := h.triple hp hq hr hi hj
  have hb := h.triple hp hq hs hi (by omega)
  have hc := h.triple hp hr hs (by omega) hk
  exact ⟨Nat.le_of_not_lt fun he => h.sep _ _ (by omega) (by omega) (Nat.le_of_lt he)
    hb.2.1 ha.2.2 hb.2.2,Nat.le_of_not_lt fun he => h.sep _ _ (by omega)
      (by omega) (Nat.le_of_lt he) hc.2.1 hb.2.2 hc.2.2⟩

theorem FoRules.centers (h : FoRules n b x t)
    (hp : Factor x p) (hq : Factor x q) (hr : Factor x r) (hs : Factor x s)
    (ht : t≤p) (hi : p<q) (hj : q<r) (hk : r<s) :
    FoCenters n b (p*(q*r)) (p*(q*s)) (p*(r*s)) (q*(r*s)) := by
  have hl := h.lim
  obtain ⟨h₁,h₂⟩ := h.gap hp hq hr hs ht hi hj hk
  have h₃ := h.first_gap hp hq hr hs ht hi hj hk
  have h₄ := Nat.le_mul_of_pos_right p (Nat.mul_pos (by omega : 0<q) (by omega : 0<r))
  have ha := (h.triple hp hq hr hi hj).2.2
  have hb := (h.triple hp hq hs hi (by omega)).2.2
  have hc := (h.triple hp hr hs (by omega) hk).2.2
  have hd := h.triple hq hr hs hj hk
  refine ⟨?_,hd.2.2,hd.2.1,by omega,by omega,by omega⟩
  by_cases hv : r≤6*q
  · have hr' := h.middle_ratio hp hq hr hs ht hi hj hk hv
    have hh : 6*r<s := Nat.lt_of_not_ge fun he' => by
      have := h.last_ratio hp hq hr hs ht hi hj hk he'
      omega
    have hs' := fo_ratio_bound (by omega : 0<p) (by omega : 0<q) hh
    have hy : 2*q<r := by
      rw [Nat.mul_left_comm 2 p] at h₂
      have ht' := Nat.le_of_mul_le_mul_left h₂ (by omega : 0<p)
      rw [←Nat.mul_assoc] at ht'
      have ho := odd_prime_not_even hr.prime (by omega)
      have he := Nat.le_of_mul_le_mul_right ht' (by omega : 0<s)
      omega
    have hz := Nat.mul_le_mul_left p (Nat.mul_le_mul_right s (show 2*q+1≤r by omega))
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_assoc 2,Nat.mul_left_comm p 2] at hz
    have hx := Nat.le_mul_of_pos_right p (by omega : 0<s)
    exact ⟨p*(q*r),p*(q*s),p*(r*s),by omega,by omega,by omega,
      .inr ⟨by omega,by omega⟩,h₃,ha,hb,hc⟩
  have hv' := fo_ratio_bound (by omega : 0<p) (by omega : 0<s) (by omega : 6*q<r)
  rw [Nat.mul_comm s q,Nat.mul_comm s r] at hv'
  by_cases hw : 3*r≤s
  · have hu := Nat.mul_le_mul_left p (Nat.mul_le_mul_left q hw)
    rw [Nat.mul_left_comm q 3,Nat.mul_left_comm p 3] at hu
    exact ⟨p*(q*r),p*(q*s),p*(r*s),by omega,by omega,by omega,.inl ⟨hu,by omega⟩,h₃,ha,hb,hc⟩
  obtain ⟨he,hf,hg⟩ := h.last_ratio hp hq hr hs ht hi hj hk (by omega)
  by_cases hx : r%3=1
  · have hu : (p*(q*r))%3=1 := by rw [Nat.mul_mod,Nat.mul_mod q r,he,hf,hx]
    have hw' := h.third _ _ _ hp hq hr ht hi hj (by omega)
    have hy := Nat.mul_le_mul_left p (Nat.mul_le_mul_left q (by omega : s≤3*r))
    rw [Nat.mul_left_comm q 3,Nat.mul_left_comm p 3] at hy
    exact ⟨(p*(q*r)-1)/3,p*(q*r),p*(r*s),by omega,by omega,by omega,
      .inl ⟨by omega,by omega⟩,h₃,hw',ha,hc⟩
  have hx' : r%3=2 := by
    have h₅ : ¬3∣r := by intro he';rcases hr.prime.factors 3 he' with he'|he' <;> omega
    omega
  have hu : (p*(r*s))%3=1 := by rw [Nat.mul_mod,Nat.mul_mod r s,he,hg,hx']
  have hw' := h.third _ _ _ hp hr hs ht (by omega) hk (by omega)
  exact ⟨p*(q*r),(p*(r*s)-1)/3,p*(r*s),by omega,by omega,by omega,
    .inl ⟨by omega,by omega⟩,h₃,ha,hw',hc⟩

end A211384Rounding
#print axioms A211384Rounding.fo_ratio_bound
#print axioms A211384Rounding.FoRules.gap
#print axioms A211384Rounding.FoRules.centers
