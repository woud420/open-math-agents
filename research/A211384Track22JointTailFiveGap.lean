import A211384Track22JointTailPair

/-!
# Effective separation of the prime deletions above five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem tail_seven (ho : ¬2∣w) (ht : ¬3∣w) (hr : IsPrime r) (he : r≠5) (hd : r∣w) :
    7≤r := by
  have := hr.large
  have h₂ : ¬2∣r := fun h => ho (Nat.dvd_trans h hd)
  have h₃ : ¬3∣r := fun h => ht (Nat.dvd_trans h hd)
  omega

theorem Prior.tail_prime_gap (h : Prior (2*(5*(q*w)))) (hq : IsPrime q)
    (ht : ¬3∣q*w) (hc : JointLow b (5*(q*w))) (hd : 1<d)
    (hh : 4*d≤q) (hs : 20≤q) (hg : b*b<Q 2 d)
    (ha : b*a w<Q 2 d) (hf : b*Q 5 w*b^3<Q 2 d)
    (hu : IsPrime s) (hr' : 7≤r) (hl : 2*r<s)
    (hrw : r∣w) (hsw : s∣w) (hw : s<w) : 5*r<2*s := by
  have hv := Nat.mul_lt_mul_of_pos_left hw (by omega : 0<q)
  have he := Nat.mul_lt_mul_of_pos_left hl (by omega : 0<q)
  rw [Nat.mul_left_comm q 2] at he
  have hy := Nat.mul_le_mul_left q hr'
  rw [Nat.mul_comm q 7] at hy
  have hd' := Nat.mul_dvd_mul_left q hsw
  have h₁ := hc (q*r) (by omega)
    (Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul_left q hrw) 5)
  have h₂ := hc (5*(q*r)) (by omega)
    (Nat.mul_dvd_mul_left 5 (Nat.mul_dvd_mul_left q hrw))
  have h₃ := hc (q*s) (by omega) (Nat.dvd_mul_left_of_dvd hd' 5)
  have h₄ := hc.part (Nat.mul_dvd_mul_left 5 hd')
  have h₅ := h.tail_semi hq hu (by omega) (by omega) h₃ hd hh
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono (by omega))) ha)
  have h₆ : Q 5 s≤Q 5 w := by
    obtain ⟨v,he⟩ := hsw
    have hv := Nat.pos_of_mul_pos_left (by omega : 0<s*v)
    have := Nat.le_mul_of_pos_left w (by omega : 0<q)
    rw [Nat.mul_comm] at he
    rw [he]
    exact h.scale fivePrime hu.large hv (.inl (by decide)) (by omega)
  have h₇ := h.tail_factor hq hu (by omega) (by omega) h₄ hd hh hs
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₆)) hf)
  have ht' : ¬3∣q*s := fun he => ht (Nat.dvd_trans he hd')
  have hi := h.tail_space ht' he (by omega) h₁ h₂ h₅ h₇ hd (by omega) hg
  rw [Nat.mul_left_comm 5 q,Nat.mul_left_comm 2 q] at hi
  exact Nat.lt_of_mul_lt_mul_left hi

theorem Prior.tail_five_adjacent (h : Prior (2*(5*(q*w)))) (hq : IsPrime q)
    (ho : ¬2∣5*w) (ht : ¬3∣q*w) (hc : JointLow b (5*(q*w)))
    (hz : JointSparse (5*w)) (hd : 1<d) (hh : 4*d≤q) (hs : 20≤q) (hg : b*b<Q 2 d)
    (ha : b*a w<Q 2 d) (hf : b*Q 5 w*b^3<Q 2 d)
    (hx : Removed 5 w x) (hy : Removed 5 w y) (hl : x<y) : 10*x<y := by
  have hw : 0<w := by omega
  rcases hz.tail ho (by decide) hx hy hl with he|he
  · omega
  obtain ⟨r,s,t,hr,hu,hn,_,hv,hx',hy',he'⟩ := hx.common hy hw hl
  have hw' : w=r*(t*s) := by rw [he',hx',Nat.mul_assoc]
  have hrw : r∣w := ⟨_,hw'⟩
  have hsw : s∣w := by rw [he'];exact Nat.dvd_mul_left ..
  have hr' := tail_seven (by omega) (fun hh => ht (Nat.dvd_mul_left_of_dvd hh _))
    hr hn hrw
  have h' : 2*r<s := by
    apply Nat.lt_of_mul_lt_mul_right (a:=t)
    rw [Nat.mul_assoc,←hx',←hy']
    omega
  have hi := Nat.le_mul_of_pos_right r hv
  have hl' : s<w := by
    rw [he']
    exact lt_index (by omega) (by omega)
  have him := Nat.mul_lt_mul_of_pos_right
    (h.tail_prime_gap hq ht hc hd hh hs hg ha hf hu hr' h' hrw hsw hl') hv
  rw [Nat.mul_assoc,Nat.mul_assoc 2,←hx',←hy'] at him
  omega

end A211384Rounding
#print axioms A211384Rounding.tail_seven
#print axioms A211384Rounding.Prior.tail_prime_gap
#print axioms A211384Rounding.Prior.tail_five_adjacent
