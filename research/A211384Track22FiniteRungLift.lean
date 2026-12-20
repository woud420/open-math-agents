import A211384Track22FiniteRungScale

/-!
# The two resets when the new prime is below every prime divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieLeast.lifted (h : TieLeast r (r*x)) (hp : IsPrime p) (hh : p<r)
    (hx : 0<x) (ha : a (r*x)=modulus (r*x)) (hb : a (p*(r*x))=modulus (p*(r*x)))
    (l : Finset Nat) (hl : ∀ i, i∈l ↔ Removed r x i) :
    a (p*(r*x))≤(∏ i∈l, Q r (p*i))*a (p*x) := by
  have hp' := hp.large
  have hr := h.1.large
  have ho : ¬p∣r*x := fun hd=>Nat.not_le_of_lt hh (h.2 p ⟨hp,hd⟩)
  let L := l.toList.map (p*·)
  have ht : SpanBucket p (p*(r*x)) (fee r L*a (p*x)) := by
    intro s y hs hv hy
    have hs' := hs.large
    rw [Nat.mul_left_comm] at hy
    by_cases hu : s=r
    · subst s
      rw [←Nat.mul_left_cancel (by omega : 0<r) hy]
      exact Nat.dvd_mul_left ..
    obtain ⟨j,hj⟩ := (hs.coprime_of_not_dvd (fun hd=>hv
      ((hp.factors s hd).resolve_left (by omega)))).dvd_of_dvd_mul_left
      ((hs.coprime_of_not_dvd (fun hd=>hu
        ((h.1.factors s hd).resolve_left (by omega)))).dvd_of_dvd_mul_left
        (show s∣r*(p*x) from ⟨y,hy⟩))
    have he : y=r*(p*j) := Nat.mul_left_cancel (by omega : 0<s) (by
      rw [←hy,hj,Nat.mul_left_comm p s,Nat.mul_left_comm r s])
    have hi : p*j∈L := List.mem_map.mpr
      ⟨j,Finset.mem_toList.mpr ((hl _).mpr ⟨s,hs,hu,hj⟩),rfl⟩
    rw [he,←quot]
    exact Nat.mul_dvd_mul (fee_dvd hi) (divides (Nat.mul_dvd_mul_left _ (by
      rw [hj];exact Nat.dvd_mul_left ..)))
  have hm : multiplier (r*x)=1 := by
    apply Nat.eq_of_mul_eq_mul_right (modulus_pos (r*x))
    rw [multiplier_eq (Nat.mul_pos (by omega) hx),Nat.one_mul,ha]
  have hv := ht.single (v:=1) (by omega) (Nat.mul_pos (by omega) hx)
    (fun y he=>False.elim (ho ⟨y,he⟩))
  rw [hm,Nat.one_mul,←hb] at hv
  have hf : 0<fee r L := by
    rw [fee,show L=l.toList.map (p*·) by rfl,List.map_map,Finset.prod_map_toList]
    exact Finset.prod_pos (fun i hi=>q_pos (by omega)
      (Nat.mul_pos (by omega) (Nat.pos_of_dvd_of_pos ((hl _).mp hi).dvd hx)))
  have hl' := Nat.le_of_dvd (Nat.mul_pos hf (positive (Nat.mul_pos (by omega : 0<p) hx))) hv
  rw [fee,show L=l.toList.map (p*·) by rfl,List.map_map,Finset.prod_map_toList] at hl'
  exact hl'

end A211384Rounding
#print axioms A211384Rounding.TieLeast.lifted
