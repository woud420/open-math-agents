import A211384Track22FiniteGreedyOriginWidePayFace

/-!
# Every proper subproduct has a large increase in each direction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K S T : Finset Nat}

def originFaceIndex (x : Nat) (S : Finset Nat) := (∏ r∈S,r)*x

theorem origin_face_index_mono (hs : S⊆K) (x : Nat) :
    originFaceIndex x S∣originFaceIndex x K :=
  Nat.mul_dvd_mul_right (Finset.prod_dvd_prod_of_subset _ _ _ hs) x

theorem OriginFace.dvd (o : OriginFace n x c K) (hs : S⊆K) :
    originFaceIndex x S∣n :=
  Nat.dvd_trans (origin_face_index_mono hs _) o.total

theorem OriginFace.pos (o : OriginFace n x c K) (hs : S⊆K) :
    0<originFaceIndex x S :=
  Nat.mul_pos (Finset.prod_pos (fun _ h=>Nat.zero_lt_of_lt (o.prime _ (hs h))))
    (Nat.zero_lt_of_lt o.large)

theorem origin_face_index_join (x : Nat) (hr : r∈S) :
    r*originFaceIndex x (S.erase r)=originFaceIndex x S := by
  rw [originFaceIndex,originFaceIndex,←Nat.mul_assoc,Finset.mul_prod_erase _ (fun i=>i)
    (show r∈S from hr)]

theorem OriginFace.strict (o : OriginFace n x c K) (hn : 0<n) (hs : S⊂K) :
    originFaceIndex x S<n := by
  obtain ⟨r,hr,hr'⟩ := Finset.exists_of_ssubset hs
  have h₁ := o.dvd (Finset.insert_subset hr hs.1)
  rw [originFaceIndex,Finset.prod_insert hr',Nat.mul_assoc] at h₁
  exact lt_of_lt_of_le (lt_index (o.prime _ hr) (o.pos hs.1)) (Nat.le_of_dvd hn h₁)

theorem OriginFace.layer (o : OriginFace n x c K) (h : Prior n) (hn : 0<n)
    (hs : S⊂K) (hr : r∈S) :
    c<Q r (originFaceIndex x (S.erase r)) := by
  have hv := o.gain _ (hs.1 hr)
  apply lt_of_lt_of_le hv
  apply h.row (Nat.zero_lt_of_lt (o.prime _ (hs.1 hr)))
    (Finset.prod_pos (fun _ h=>Nat.zero_lt_of_lt (o.prime _ (hs.1 (Finset.mem_of_mem_erase h))))) o.large
  · by_contra! he
    have hc : Nat.Coprime r (∏ s∈S.erase r,s) := Nat.Coprime.prod_right
      (fun s h=>o.coprime _ (hs.1 hr) _ (hs.1 (Finset.mem_of_mem_erase h)) (Finset.mem_erase.mp h).1.symm)
    have hh := Nat.dvd_gcd he.1 he.2
    rw [hc.gcd_eq_one] at hh
    omega
  exact lt_of_eq_of_lt (origin_face_index_join _ hr) (o.strict hn hs)

end A211384Rounding
#print axioms A211384Rounding.origin_face_index_join
#print axioms A211384Rounding.OriginFace.strict
#print axioms A211384Rounding.OriginFace.layer
