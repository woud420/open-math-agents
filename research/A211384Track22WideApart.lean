import A211384Track22WideShared

/-!
# Every exchange is strict for two distinct primes away from the outside pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem extra_three (hp : IsPrime p) (hr : IsPrime r) (hx : 1<x)
    (hi : p≠r) (hu : ¬p∣x) (hv : ¬r∣x) : ThreeDistinct (p*(r*x)) := by
  rw [←Nat.mul_assoc]
  exact face_three hp hr hx hi hu hv

theorem Peak.apart_strict (h : Peak p q (r*(s*x))) (hv : Favored p q (r*(s*x)))
    (hr : IsPrime r) (hs : IsPrime s) (hi : r≠s) (hx : 1<x)
    (hz : 24≤r*(s*x)) (hb : 0<b) (ho : (test p q (r*(s*x))).oneSided b)
    (hf : (test p q (r*(s*x))).fits b)
    (ht : ¬ThreeDistinct (r*(s*x))) (hp : ¬p∣r*(s*x)) (hq : ¬q∣r*(s*x)) :
    Q p (q*(s*x)) < Q p (r*(s*x)) := by
  rcases hv with he|⟨hm,hk⟩
  · exact False.elim (he.failure h hb ho hf)
  have hpr : p≠r := fun he=>hp (by rw [he];exact Nat.dvd_mul_right ..)
  have hqs : q≠s := fun he=>hq (by rw [he];exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..))
  have hpx : ¬p∣x := fun hd=>hp (Nat.dvd_trans hd (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)))
  have hqx : ¬q∣x := fun hd=>hq (Nat.dvd_trans hd (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)))
  have ha := lt_index hs.large (by omega : 0<x)
  have hd := lt_index h.pair.right.large (by omega : 0<s*x)
  apply Nat.lt_of_not_ge
  intro a₁
  have hh : Peak p r (q*(s*x)) := by
    apply h.alternate ⟨h.pair.left,hr,by omega⟩ (by omega) (by ac_rfl)
    rw [value,value,Nat.mul_left_comm r q]
    exact Nat.mul_le_mul_right _ a₁
  have ht' : ¬ThreeDistinct (q*(s*x)) := fun hw=>ht (hm _ _ _ hh (by ac_rfl) hw)
  have hy : a (q*(s*x))=modulus (q*(s*x)) := by
    refine Classical.byContradiction fun hw=>hk _ _ _ hh (by ac_rfl) ⟨⟨q,s*x,h.pair.right,rfl,by omega,?_⟩,hw⟩
    intro hj
    rcases hj.factors x (Nat.dvd_mul_left ..) with hh'|hh' <;> omega
  have he := opposite_from_second h hr hs hx hqs ht' hy (h.step_resets hz hb ho hf).2.2
  have hw := h.symm
  rw [Nat.mul_left_comm r s] at hw he
  have hrx := lt_index hr.large (by omega : 0<x)
  have hh' := hw.change hs (by omega) (by omega) he
  have ht'' : ¬ThreeDistinct (p*(r*x)) := fun hw=>ht (hm _ _ _ hh' (by ac_rfl) hw)
  have hrd : r∣x := Classical.byContradiction fun hd=>ht'' (extra_three h.pair.left hr hx hpr hpx hd)
  exact ht' ⟨q,s,r,h.pair.right,hs,hr,hqs,fun he=>hq (by rw [he];exact Nat.dvd_mul_right ..),
    Ne.symm hi,Nat.dvd_mul_right ..,Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..),
    Nat.dvd_trans hrd (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..))⟩

end A211384Rounding
#print axioms A211384Rounding.extra_three
#print axioms A211384Rounding.Peak.apart_strict
