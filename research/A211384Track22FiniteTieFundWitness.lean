import A211384Track22FiniteTieFundCluster

/-!
# Each chosen deletion is detected by its own prime of a common divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def TieMarked (p x y d t : Nat) (l : List Nat) :=
  IsPrime t ∧ t∣y ∧ ¬t∣a (p*x)/a (p*d) ∧
    (∀ j∈l, j≠d → t∣a (p*x)/a (p*j)) ∧
    ∃ i u, SideSource p x t i u ∧ i∣d ∧ (∀ j∈l, j≠d → ¬i∣j)

theorem SideSource.tie_top (h : SideSource p x t i u) (hp : 0<p) (ht : IsPrime t)
    (hi : i∣d) (hd : d∣x) :
    ¬t∣a (p*x)/a (p*d) := by
  intro hh
  have he := h.clean
  have ht' : t∣Q u (p*i) := by
    have hv := Nat.mul_pos hp h.positive
    apply Nat.dvd_of_mul_dvd_mul_right (A211384Rounding.positive hv)
    rw [quot,Nat.mul_left_comm,←h.base]
    have hy := Nat.mul_dvd_mul hh (divides (Nat.mul_dvd_mul_left p hi))
    rwa [Nat.div_mul_cancel (divides (Nat.mul_dvd_mul_left p hd))] at hy
  have hh' := Nat.eq_one_of_dvd_one (he.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_refl t) ht' : t∣1)
  have := ht.large
  omega

theorem TieBasis.marked (h : TieBasis p x (Q p x/y) l) (hp : IsPrime p) (hx : 0<x)
    (hy : y∣Q p x) (hd : d∈l) :
    ∃ t, TieMarked p x y d t l := by
  obtain ⟨t,ht⟩ := h.exclusive hd
  obtain ⟨i,u,hs,hi⟩ := ht.source
  have hp' := hp.large
  have hv := ht.unpaid
  rw [tie_fund_divisor hy (q_pos (by omega) hx)] at hv
  exact ⟨t,ht.prime,hv,hs.tie_top (by omega) ht.prime hi (h.deleted d hd).dvd,
    fun _ hj hv=>ht.cut h hp hx hj hv,i,u,hs,hi,fun _ hj hh he=>hh (ht.unique _ hj i u hs he)⟩

theorem TieMarked.ne (h : TieMarked p x y d t l) (hj : j∈l) (hv : j≠d)
    (hh : TieMarked p x y j s l) : s≠t := by
  rintro rfl
  exact hh.2.2.1 (h.2.2.2.1 _ hj hv)

theorem TieBasis.grid (h : TieBasis p x (Q p x/y) l) (hp : IsPrime p) (hx : 0<x)
    (hy : y∣Q p x) :
    ∃ f : Nat → Nat, (∀ d∈l, TieMarked p x y d (f d) l) ∧
      ∀ d∈l, ∀ j∈l, j≠d → f j≠f d := by
  classical
  let f := fun d=>if hd : d∈l then Classical.choose (h.marked hp hx hy hd) else 1
  have hf : ∀ d∈l, TieMarked p x y d (f d) l := by
    intro d hd
    rw [show f d=Classical.choose (h.marked hp hx hy hd) from dif_pos hd]
    exact Classical.choose_spec (h.marked hp hx hy hd)
  exact ⟨f,hf,fun d hd j hj hv=>(hf d hd).ne hj hv (hf j hj)⟩

end A211384Rounding
#print axioms A211384Rounding.SideSource.tie_top
#print axioms A211384Rounding.TieBasis.marked
#print axioms A211384Rounding.TieMarked.ne
#print axioms A211384Rounding.TieBasis.grid
