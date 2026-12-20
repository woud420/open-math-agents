import A211384Track22OriginRungCover

/-!
# A cover from every scaled prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem RungCover.build (hr : IsPrime r)
    (l : List Nat) (hl : ∀ i, i∈l ↔ Removed r x i) :
    RungCover (r*x) v (fee r (l.map (v*·))*a (v*x)) := by
  intro s y hs hy
  have hs' := hs.large
  by_cases hu : s=r
  · subst s
    rw [←Nat.mul_left_cancel (by omega : 0<r) hy]
    exact Nat.dvd_mul_left ..
  obtain ⟨j,hj⟩ := (hs.coprime_of_not_dvd (fun hd=>hu
    ((hr.factors s hd).resolve_left (by omega)))).dvd_of_dvd_mul_left
    (show s∣r*x from ⟨y,hy⟩)
  have he : y=r*j := Nat.mul_left_cancel (by omega : 0<s) (by
    rw [←hy,hj,Nat.mul_left_comm r s])
  have hi : v*j∈l.map (v*·) := List.mem_map.mpr ⟨j,(hl _).mpr ⟨s,hs,hu,hj⟩,rfl⟩
  rw [he,Nat.mul_left_comm,←quot]
  exact Nat.mul_dvd_mul (fee_dvd hi)
    (divides (Nat.mul_dvd_mul_left _ (by rw [hj];exact Nat.dvd_mul_left ..)))

end A211384Rounding
#print axioms A211384Rounding.RungCover.build
