import A211384Track22SpanDouble

/-!
# Transition from an odd prime times a square to a smaller even jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem no_three_square (hr : IsPrime r) (ht : IsPrime t) :
    ¬ThreeDistinct (t*(r*r)) := by
  have hv (p) (hp : IsPrime p) (hd : p∣t*(r*r)) : p=t ∨ p=r := by
    by_cases he : p∣t
    · exact .inl ((ht.factors p he).resolve_left (by have := hp.large;omega))
    have := prime_two_factors hp hr hr ((hp.coprime_of_not_dvd he).dvd_of_dvd_mul_left hd)
    omega
  rintro ⟨i,j,k,hi,hj,hk,_,_,_,ha,hb,hc⟩
  have := hv i hi ha
  have := hv j hj hb
  have := hv k hk hc
  omega

theorem Prior.odd_square_step (h : Prior n) (hr : IsPrime r) (ht : IsPrime t)
    (ho : t≠2) (hn : t*(r*r)<n) (hh : 2*a (t*(r*r)-1)<a (t*(r*r))) :
    24≤r ∧ r+1<t*(r*r) ∧ 2*a r<a (r+1) ∧ a (r+1)=modulus (r+1) ∧
      (ThreeDistinct (r+1) ∨ TwoSpans (r+1)) := by
  have hr' := hr.large
  have ht' := ht.large
  have ha := Nat.mul_le_mul_left r hr'
  have hb := Nat.mul_le_mul_right (r*r) ht'
  have hm := reset_large (by omega : 3≤t*(r*r)) hh
  have hi : t≠r := by
    rintro rfl
    have hc : cover t t (t*t) := by simpa only [Nat.pow_two] using ht.power_cover t 2
    rw [←pitch ht.large (by omega),modulus_repeated ht (by omega) hc,Nat.one_mul] at hm
    have := gap (by omega : t*t≤t*(t*t))
    omega
  have he := ((reset_face ht hr (by omega) hi (no_three_square hr ht) hm).tie h ht hr hi hr' hn).2.2.1
  have hl := h.square_small hr ht ho hn he hh
  have hv := h.square_double hr ht hl ho hn he hh
  have hu : 2*a (r+1-1)<a (r+1) := by rwa [Nat.add_sub_cancel]
  exact ⟨hl,by omega,hv,reset_large (by omega) hu,
    Classical.or_iff_not_imp_left.mpr (h.step_pair (by omega) (by omega) hu)⟩

end A211384Rounding
#print axioms A211384Rounding.no_three_square
#print axioms A211384Rounding.Prior.odd_square_step
