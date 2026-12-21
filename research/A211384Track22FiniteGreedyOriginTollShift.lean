import A211384Track22FiniteGreedyOriginTollRatio

/-!
# Adjoining a prime shifts every private index and preserves its prime-free copies
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originTillBase (p : Nat) (l : Finset Nat) (i : Nat) :=
  (originTill 1 l i).filter (fun u=>¬p∣u)

theorem origin_till_free (hp : IsPrime p) (hl : ∀ j∈l,0<j) (hi : i∈l) (h : ¬p∣u) :
    u∈originTill p l i ↔ u∈originTill 1 l i := by
  rw [origin_till_iff (Nat.zero_lt_of_lt hp.large) hl hi,origin_till_iff (by decide : 0<1) hl hi]
  have hv : ∀ i,u∣p*i ↔ u∣1*i := by
    intro j
    rw [Nat.one_mul]
    exact ⟨(hp.coprime_of_not_dvd h).symm.dvd_of_dvd_mul_left,fun hh=>Nat.dvd_mul_left_of_dvd hh _⟩
  simp only [hv]

theorem origin_till_shift (hp : IsPrime p) (hq : 0<q) (hl : ∀ j∈l,0<j) (hi : i∈l) :
    originTill (p*q) l i = ((originTill q l i).image (fun u=>p*u)) ∪
      ((originTill q l i).filter (fun u=>¬p∣u)) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  ext u
  rw [Finset.mem_union,Finset.mem_image,Finset.mem_filter]
  by_cases h : p∣u
  · obtain ⟨v,rfl⟩ := h
    have he : (∃ w∈originTill q l i,p*w=p*v) ↔ v∈originTill q l i :=
      ⟨fun ⟨w,hw,he⟩=>Nat.mul_left_cancel hp' he ▸ hw,fun hv=>⟨v,hv,rfl⟩⟩
    rw [he]
    simp only [Nat.dvd_mul_right,not_true_eq_false,and_false,or_false,
      origin_till_iff (Nat.mul_pos hp' hq) hl hi,origin_till_iff hq hl hi,
      Nat.mul_assoc,Nat.mul_dvd_mul_iff_left hp']
  have he : ¬∃ w∈originTill q l i,p*w=u := by
    rintro ⟨w,_,rfl⟩
    exact h (Nat.dvd_mul_right ..)
  rw [or_iff_right he,and_iff_left h,origin_till_iff (Nat.mul_pos hp' hq) hl hi,origin_till_iff hq hl hi]
  have hv : ∀ i,u∣p*q*i ↔ u∣q*i := by
    intro j
    rw [Nat.mul_assoc]
    exact ⟨(hp.coprime_of_not_dvd h).symm.dvd_of_dvd_mul_left,fun hh=>Nat.dvd_mul_left_of_dvd hh _⟩
  simp only [hv]

end A211384Rounding
#print axioms A211384Rounding.origin_till_free
#print axioms A211384Rounding.origin_till_shift
