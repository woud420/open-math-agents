import A211384Track22FiniteGreedyOriginAccount

/-!
# Maximal active divisors cover every earlier supplier below the cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originMaxima (l : Finset Nat) :=
  l.filter (fun i=>∀ j∈l, i∣j → i=j)

theorem origin_maxima (hi : i∈l) (hl : ∀ j∈l,0<j) :
    ∃ j∈originMaxima l,i∣j := by
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (l.filter (fun j=>i∣j)) id
    ⟨i,Finset.mem_filter.mpr ⟨hi,Nat.dvd_refl _⟩⟩
  obtain ⟨hj,hij⟩ := Finset.mem_filter.mp hj
  refine ⟨j,Finset.mem_filter.mpr ⟨hj,?_⟩,hij⟩
  intro k hk he
  exact Nat.le_antisymm (Nat.le_of_dvd (hl k hk) he)
    (hmax k (Finset.mem_filter.mpr ⟨hk,Nat.dvd_trans hij he⟩))

def originPool (p z d : Nat) (l : Finset Nat) :=
  ∏ i∈originMaxima l,originTerm p z d i

theorem origin_pool_pos (hp : 0<p) (hl : ∀ j∈l,CornerIndex z j) (d : Nat) :
    0<originPool p z d l :=
  Finset.prod_pos (fun _ hi=>origin_term_pos hp (hl _ (Finset.mem_filter.mp hi).1).1)

theorem origin_pool_covers (hp : 0<p) (hl : ∀ j∈l,CornerIndex z j) (hi : i∈l) (d : Nat) :
    a (p*i)∣originPool p z d l*(a z*d) := by
  obtain ⟨j,hj,hij⟩ := origin_maxima hi (fun j hj=>(hl j hj).1)
  have hv := positive (Nat.mul_pos hp (hl j (Finset.mem_filter.mp hj).1).1)
  apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hij))
  apply (residual_spec hv).mp
  rw [residual_cancel hv]
  exact Finset.dvd_prod_of_mem (originTerm p z d) hj

theorem origin_piece_pos (hp : 0<p) (hi : 0< i) (d : Nat) :
    0<originPiece p d i :=
  Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right ..) (mul_pos_of_step (Nat.mul_pos hp hi))

theorem origin_piece_drop (hp : 0<p) (hi : 0< i) (hd : d∣c) :
    originPiece p c i∣originPiece p d i := by
  have hv := positive (Nat.mul_pos hp hi)
  exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left ..)
    (corner_restrict hv hv (Nat.dvd_refl _) hd)) (Nat.gcd_dvd_right ..)

theorem origin_piece_zero (hp : 0<p) (hi : 0< i) (hd : a (p*i)∣d) (c : Nat) :
    originPiece p d i∣c := by
  apply Nat.dvd_trans (Nat.gcd_dvd_left ..)
  exact (residual_spec (positive (Nat.mul_pos hp hi))).mpr (Nat.dvd_mul_left_of_dvd hd _)

end A211384Rounding
#print axioms A211384Rounding.origin_maxima
#print axioms A211384Rounding.origin_pool_covers
#print axioms A211384Rounding.origin_piece_drop
