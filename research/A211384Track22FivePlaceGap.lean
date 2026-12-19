import A211384Track22FiveAnchor

/-!
# Simultaneous separation of divisors and thirds of their predecessors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def thirdAt (i : Nat) := (i-1)/3
def apartAt (i j : Nat) := 2*i≤j ∨ 2*j≤i

theorem FiveRules.apart (h : FiveRules n b y t) (hi : t≤i) (hj : t≤j)
    (hl : 2*i<n) (hk : 2*j<n) (ha : Q 2 i≤b) (hb : Q 2 j≤b)
    (hd : i+4≤j ∨ j+4≤i) : apartAt i j := by
  rcases hd with hd|hd
  · exact .inl (Nat.le_of_not_lt fun he => h.sparse _ _ hi hd (Nat.le_of_lt he) hk ha hb)
  exact .inr (Nat.le_of_not_lt fun he => h.sparse _ _ hj hd (Nat.le_of_lt he) hl hb ha)

theorem far_multiple (hp : 20≤p) (hi : p∣i) (hj : p∣j) (he : i≠j) :
    i+20≤j ∨ j+20≤i := by
  rcases Nat.lt_or_gt_of_ne he with he|he
  · have := Nat.le_of_dvd (by omega : 0<j-i) (Nat.dvd_sub hj hi)
    omega
  have := Nat.le_of_dvd (by omega : 0<i-j) (Nat.dvd_sub hi hj)
  omega

theorem Anchor.base (h : Anchor y i) (hf : FiveRules n b y t) :
    t≤i ∧ 2*i<n ∧ Q 2 i≤b := by
  have ht := h.large hf
  exact ⟨by omega,(hf.part h.dvd (h.size hf.low.1).1).2⟩

theorem Anchor.third (h : Anchor y i) (hf : FiveRules n b y t) (hh : i%3=1) :
    i=3*thirdAt i+1 ∧ t≤thirdAt i ∧ 2*thirdAt i<n ∧ Q 2 (thirdAt i)≤b := by
  obtain ⟨hi,hl⟩ := h.size hf.low.1
  have ht := h.large hf
  have hv := hf.large
  have hn := hf.low.2.1
  unfold thirdAt
  exact ⟨by omega,by omega,by omega,hf.before.low_div (by omega) (by decide)
    (by omega) (by omega) (hf.back i h.dvd hi hl)⟩

theorem FiveRules.apart_base (h : FiveRules n b y t) (hi : Anchor y i)
    (hj : Anchor y j) (he : i≠j) : apartAt i j := by
  obtain ⟨p,hp,hd,hv⟩ := hi.common hj
  obtain ⟨hu,hl,ha⟩ := hi.base h
  obtain ⟨hw,hk,hb⟩ := hj.base h
  exact h.apart hu hw hl hk ha hb
    (by have := far_multiple (by have := h.large;have := h.over p hp;omega) hd hv he;omega)

theorem FiveRules.apart_shift (h : FiveRules n b y t) (hi : Anchor y i)
    (hj : Anchor y j) (hh : j%3=1) : apartAt i (thirdAt j) := by
  obtain ⟨p,hp,hd,hv⟩ := hi.common hj
  obtain ⟨hu,hl,ha⟩ := hi.base h
  obtain ⟨he,hw,hk,hb⟩ := hj.third h hh
  have hx := far_multiple (by have := h.large;have := h.over p hp;omega)
    (Nat.dvd_mul_left_of_dvd hd 3) hv (by omega)
  exact h.apart hu hw hl hk ha hb (by omega)

theorem FiveRules.apart_both (h : FiveRules n b y t) (hi : Anchor y i)
    (hj : Anchor y j) (hu : i%3=1) (hv : j%3=1) (he : i≠j) :
    apartAt (thirdAt i) (thirdAt j) := by
  obtain ⟨p,hp,hd,hv'⟩ := hi.common hj
  obtain ⟨he',hu',hl,ha⟩ := hi.third h hu
  obtain ⟨he'',hw,hk,hb⟩ := hj.third h hv
  have := far_multiple (by have := h.large;have := h.over p hp;omega) hd hv' he
  exact h.apart hu' hw hl hk ha hb (by omega)

end A211384Rounding
#print axioms A211384Rounding.Anchor.base
#print axioms A211384Rounding.Anchor.third
#print axioms A211384Rounding.FiveRules.apart_base
#print axioms A211384Rounding.FiveRules.apart_shift
#print axioms A211384Rounding.FiveRules.apart_both
