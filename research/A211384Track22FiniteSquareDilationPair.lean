import A211384Track22FiniteSquareDilation

/-!
# Covering all but a sparse set of residues by short dilations
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


/-- Bad residues lie very near a rational of denominator at most J. -/
def Miss (p J M : ℕ) := ∃ j d, j∈Icc 1 J ∧
    j*p≤12*M*d+J^2 ∧ 12*M*d≤j*p+J^2

def ShortMatch (p J M : ℕ) := ∃ k t, M≤k ∧ J*k≤J*M+36*M ∧
    t%12=9 ∧ k*(p-1)≤M*(t-1) ∧ M*t≤k*p

private theorem short_pair (_hp : 0<p) (hJ : 1<J) (hM : J*B=12*M) (hb : 0<B)
    (hh : ¬Miss p J M) :
    ∃ j d u, 0<j ∧ j≤J ∧ J^2<u ∧ u<B ∧
      (j*p=12*M*d+u ∨ 12*M*d=j*p+u) := by
  let f := fun i=>i*p%(12*M)/B
  have h₀ : 0<12*M := by rw [←hM];positivity
  have hf : Set.MapsTo f ↑(range (J+1)) ↑(range J) := by
    intro i _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mpr
      (by rw [hM];exact Nat.mod_lt _ h₀))
  obtain ⟨i,hi,j,hj,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hf
  suffices ∀ i j, i<j → j<J+1 → f i=f j →
      ∃ a d u, 0<a ∧ a≤J ∧ J^2<u ∧ u<B ∧
      (a*p=12*M*d+u ∨ 12*M*d=a*p+u) by
    rcases Nat.lt_or_gt_of_ne hij with h|h
    · exact this i j h (mem_range.mp hj) he
    exact this j i h (mem_range.mp hi) he.symm
  intro i j hi hj he
  let d := j*p/(12*M) - i*p/(12*M)
  have h₁ := Nat.div_add_mod (j*p) (12*M)
  have h₂ := Nat.div_add_mod (i*p) (12*M)
  have h₃ : (j-i)*p+i*p=j*p := by rw [←Nat.add_mul,Nat.sub_add_cancel hi.le]
  have h₄ : 12*M*d+12*M*(i*p/(12*M))=12*M*(j*p/(12*M)) := by
    rw [←Nat.mul_add,Nat.sub_add_cancel (Nat.div_le_div_right (Nat.mul_le_mul_right _ hi.le))]
  have h₅ := Nat.div_mul_le_self (i*p%(12*M)) B
  have h₆ := Nat.lt_div_mul_add (a:=i*p%(12*M)) hb
  have h₇ := Nat.div_mul_le_self (j*p%(12*M)) B
  have h₈ := Nat.lt_div_mul_add (a:=j*p%(12*M)) hb
  unfold f at he
  rw [he] at h₅ h₆
  have h₉ : ¬((j-i)*p≤12*M*d+J^2 ∧ 12*M*d≤(j-i)*p+J^2) :=
    fun h=>hh ⟨j-i,d,mem_Icc.mpr (by omega),h⟩
  by_cases hl : 12*M*d≤(j-i)*p
  · exact ⟨j-i,d,(j-i)*p-12*M*d,by omega,by omega,by omega,by omega,.inl (by omega)⟩
  exact ⟨j-i,d,12*M*d-(j-i)*p,by omega,by omega,by omega,by omega,.inr (by omega)⟩

private theorem find_multiple (hu : 0<u) (hr : r<12*M) :
    ∃ v, v*u≤r ∧ r<v*u+u ∧ v*u<12*M := by
  have := Nat.div_mul_le_self r u
  exact ⟨r/u,this,Nat.lt_div_mul_add hu,lt_of_le_of_lt this hr⟩

private theorem match_cost (hj : j≤J) (hu : J^2<u) (hM : J*B=12*M)
    (hv : v*u≤24*M) (hc : M+B≤k ∧ k≤M+B+v*j) (_he : 0<J) :
    M≤k ∧ J*k≤J*M+36*M := by
  have hi := Nat.mul_le_mul_left J hc.2
  have hh := Nat.mul_le_mul_left v (Nat.mul_le_mul_left J hj)
  rw [←Nat.pow_two] at hh
  have := Nat.mul_le_mul_left v hu.le
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm,hM] at hi
  exact ⟨by omega,by omega⟩

private theorem match_build (hp : 0<p) (_hM : 0<M) (hb : M+B≤k)
    (hc : M≤k ∧ J*k≤J*M+36*M)
    (hd : 12*M*d+9*M≤k*p ∧ k*p<12*M*d+9*M+B) : ShortMatch p J M := by
  have := Nat.le_mul_of_pos_right k hp
  refine ⟨k,12*d+9,hc.1,hc.2,by omega,?_,?_⟩
  · rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one,Nat.mul_add,
      Nat.mul_left_comm M 12,Nat.mul_comm M 9,←Nat.mul_assoc 12]
    omega
  rw [Nat.mul_add,Nat.mul_left_comm M 12,Nat.mul_comm M 9,←Nat.mul_assoc 12]
  omega

theorem short_covered (hp : 0<p) (hJ : 12≤J) (hM : J*B=12*M) (hb : 0<B)
    (hh : ¬Miss p J M) : ShortMatch p J M := by
  have h₀ : 0<12*M := by rw [←hM];positivity
  obtain ⟨j,d,u,hj,hj',hu,hl,hs⟩ := short_pair hp (by omega) hM hb hh
  let k := M+B
  have ha := Nat.div_add_mod (k*p+3*M) (12*M)
  let e := (k*p+3*M)/(12*M)
  let r := (k*p+3*M)%(12*M)
  have he : 12*M*e+r=k*p+3*M := ha
  have hr : r<12*M := Nat.mod_lt _ h₀
  rcases hs with hs|hs
  · let w := 12*M-1-r
    obtain ⟨v,hv,ht,hc⟩ := find_multiple (by omega : 0<u) (by unfold w;omega : w<12*M)
    have hf : (k+(v+1)*j)*p=k*p+12*M*((v+1)*d)+v*u+u := by
      rw [Nat.add_mul,Nat.mul_assoc,hs]
      ring
    have h₂ : B≤12*M := by rw [←hM];exact Nat.le_mul_of_pos_left _ (by omega)
    have h₃ := match_cost hj' hu hM (by rw [Nat.succ_mul];omega : (v+1)*u≤24*M)
      (by unfold k;omega : M+B≤k+(v+1)*j ∧ k+(v+1)*j≤M+B+(v+1)*j) (by omega)
    apply match_build hp (by omega) (by unfold k;omega : M+B≤k+(v+1)*j) h₃ (d:=e+(v+1)*d)
    rw [Nat.mul_add]
    unfold w at *
    omega
  obtain ⟨v,hv,ht,hc⟩ := find_multiple (by omega : 0<u) hr
  have hf : (k+v*j)*p+v*u=k*p+12*M*(v*d) := by
    have := congrArg (fun a=>v*a) hs
    linarith
  have h₂ := match_cost hj' hu hM (by omega : v*u≤24*M) (by unfold k;omega : M+B≤k+v*j ∧ k+v*j≤M+B+v*j)
    (by omega)
  have h₃ : B≤M := by
    have := Nat.mul_le_mul_right B hJ
    omega
  have h₄ : 12*M≤12*M*e + 12*M*(v*d) := by
    by_cases hh : e+v*d=0
    · have ha : 12*M*(e+v*d)=0 := by rw [hh,Nat.mul_zero]
      rw [Nat.mul_add] at ha
      omega
    rw [←Nat.mul_add]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hh)
  apply match_build hp (by omega) (by unfold k;omega : M+B≤k+v*j) h₂ (d:=e+v*d-1)
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_add]
  omega

end A211384Rounding
#print axioms A211384Rounding.short_covered
