import A211384Track22FiniteCornerRiseMinimal

/-!
# Both halves of every partition must share earlier numerator factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem rise_overlap (hm : 0<m) (hu : 0<u) (_hv : 0<v)
    (hh : m*Nat.lcm u v<Nat.lcm x y) (hx : x≤m*u) (hy : y≤m*v) :
    Nat.gcd x y<m*Nat.gcd u v := by
  by_contra! he
  have ht := Nat.mul_lt_mul_of_pos_left hh (Nat.mul_pos hm (Nat.gcd_pos_of_pos_left v hu))
  have hd := Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_right _ he)
  rw [Nat.gcd_mul_lcm, Nat.mul_mul_mul_comm m (Nat.gcd u v),Nat.gcd_mul_lcm] at hd
  have hh' := Nat.mul_le_mul hx hy
  rw [Nat.mul_mul_mul_comm] at hh'
  exact Nat.not_le_of_gt hd hh'

variable {l e f : Finset Nat}

theorem rise_lcm_union (g : Nat → Nat) (e f : Finset Nat) :
    (e ∪ f).lcm g=Nat.lcm (e.lcm g) (f.lcm g) := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    rcases Finset.mem_union.mp hi with he|hf
    · exact Nat.dvd_trans (Finset.dvd_lcm he) (Nat.dvd_lcm_left ..)
    exact Nat.dvd_trans (Finset.dvd_lcm hf) (Nat.dvd_lcm_right ..)
  exact Nat.lcm_dvd (Finset.lcm_dvd fun i hi=>Finset.dvd_lcm (Finset.mem_union_left _ hi))
    (Finset.lcm_dvd fun i hi=>Finset.dvd_lcm (Finset.mem_union_right _ hi))

theorem RiseMinimal.split (h : RiseMinimal p q z m l) (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (he : e ⊂ l) (hf : f ⊂ l) (hl : e ∪ f=l) :
    Nat.gcd (debtLCM p q e) (debtLCM p q f)<m*Nat.gcd (riseFloor p q z e) (riseFloor p q z f) := by
  have hv (s : Finset Nat) (hs : s ⊂ l) : 0<riseFloor p q z s :=
    Nat.pos_of_dvd_of_pos (rise_floor_dvd hp hq hz (fun i hi=>(h.rows i (hs.1 hi)).1))
      (corner_num_pos hz)
  apply rise_overlap h.mult (hv e he) (hv f hf) _ (h.prior _ he) (h.prior _ hf)
  rw [riseFloor,riseFloor,debtLCM,debtLCM,←rise_lcm_union,←rise_lcm_union,hl]
  exact h.fails

end A211384Rounding
#print axioms A211384Rounding.rise_overlap
#print axioms A211384Rounding.rise_lcm_union
#print axioms A211384Rounding.RiseMinimal.split
