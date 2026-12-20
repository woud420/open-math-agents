import A211384Track22FiniteCofaceReflectLowerCommon

/-!
# A simultaneous prime power at two strictly smaller divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReflectEarlier (q r x c : Nat) :=
  ∃ i j t k, CornerIndex x i ∧ CornerIndex x j ∧ IsPrime t ∧ 0<k ∧
    ¬t^k∣c ∧ t^k∣originPiece q (a x) i ∧ t^k∣originPiece r (a x) j

theorem reflect_lower_pair (hq : 0<q) (hr : 0<r) (hx : 0<x) (hc : 0<c)
    (hd : ¬Nat.gcd (reflectLower q x) (reflectLower r x)∣c) :
    ReflectEarlier q r x c := by
  have hg := Nat.gcd_pos_of_pos_left (reflectLower r x) (reflect_lower_pos (x:=x) hq)
  obtain ⟨t,k,ht,hk,hu,hw⟩ := corner_factor hg hc hd
  have ha {u : Nat} (hp : 0<u) (hd : t^k∣reflectLower u x) :
      ∃ i, CornerIndex x i ∧ t^k∣originPiece u (a x) i := by
    obtain ⟨i,hi,hv⟩ := rise_attain_power (l:=x.properDivisors) (originPiece u (a x))
      (fun _ hi=>origin_piece_pos hp (Nat.pos_of_mem_properDivisors hi) _) ht hk hd
    exact ⟨i,(corner_row_iff hx).mp hi,hv⟩
  obtain ⟨i,hi,hv⟩ := ha hq (Nat.dvd_trans hu (Nat.gcd_dvd_left ..))
  obtain ⟨j,hj,hl⟩ := ha hr (Nat.dvd_trans hu (Nat.gcd_dvd_right ..))
  exact ⟨i,j,t,k,hi,hj,ht,hk,hw,hv,hl⟩

theorem Peak.reflect_lower_test (h : Peak p q (r*x)) (hr : IsPrime r)
    (hn : r≠q) (hx : 1<x)
    (he : a (q*(r*x))=modulus (q*(r*x))) (ha : a (r*x)=modulus (r*x))
    (hb : 0<b) (hd : ReflectCost q r x b) (hn' : x≤2^n)
    (hc : 0<c) (hm : ¬ReflectEarlier q r x c) :
    Q q x∣cofaceFree q (r*x) x*(c^n*b) := by
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hx' := Nat.zero_lt_of_lt hx
  have hu := h.reflect_lower_common hr hn hx he ha hb hd hn'
  have hv : Nat.gcd (reflectLower q x) (reflectLower r x)∣c :=
    of_not_not fun hh=>hm (reflect_lower_pair hq' (Nat.zero_lt_of_lt hr.large) hx' hc hh)
  have hg := Nat.gcd_pos_of_pos_left (Q r x) (q_pos hq' hx')
  have hl := (residual_spec hg).mp (Nat.dvd_trans hu (pow_dvd_pow_of_dvd hv n))
  rw [coface_free_eq hq' hx']
  have := Nat.mul_dvd_mul_left (residual (Q q x) (Q r x)) hl
  rwa [residual_mul] at this

end A211384Rounding
#print axioms A211384Rounding.reflect_lower_pair
#print axioms A211384Rounding.Peak.reflect_lower_test
