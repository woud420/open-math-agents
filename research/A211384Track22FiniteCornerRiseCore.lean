import A211384Track22FiniteCornerRiseRetain

/-!
# A minimal violation using only surviving denominator factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e f : Finset Nat}

def riseNet (p q s : Nat) (l : Finset Nat) := l.lcm (riseRetained p q s)

structure RiseCore (p q z m s : Nat) (l : Finset Nat) : Prop where
  rows : ∀ i∈l, CornerIndex z i ∧ 1< i
  mult : 0<m
  pos : 0<s
  fails : m*riseFloor p q z l<riseNet p q s l
  prior : ∀ e : Finset Nat, e ⊂ l → riseNet p q s e ≤ m*riseFloor p q z e

theorem rise_core (hl : ∀ i∈l, CornerIndex z i ∧ 1< i)
    (hp : 0<p) (hq : 0<q) (hz : 0<z) (hm : 0<m)
    (hs : m*cornerNum p q z<s) (hd : s∣debtLCM p q l) :
    ∃ e⊆l, RiseCore p q z m s e := by
  have hf : m*riseFloor p q z l<riseNet p q s l := by
    rw [riseNet,rise_retain (Nat.zero_lt_of_lt hs) hp (fun i hi=>(hl i hi).1.1) hd]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.le_of_dvd (corner_num_pos hz) (rise_floor_dvd hp hq hz (fun i hi=>(hl i hi).1)))) hs
  let P := fun n=>∃ e : Finset Nat, e⊆l ∧ e.card=n ∧ m*riseFloor p q z e<riseNet p q s e
  have hv : ∃ n, P n := ⟨_,l,Finset.Subset.refl _,rfl,hf⟩
  obtain ⟨_,⟨e,he,rfl,hg⟩,ht⟩ := least_of_exists hv
  refine ⟨e,he,fun _ hi=>hl _ (he hi),hm,Nat.zero_lt_of_lt hs,hg,?_⟩
  intro u hu
  exact Nat.le_of_not_lt fun hh=>ht _ (Finset.card_lt_card hu)
    ⟨u,Finset.Subset.trans hu.1 he,rfl,hh⟩

theorem rise_net_dvd (p q s : Nat) (l : Finset Nat) : riseNet p q s l∣s :=
  Finset.lcm_dvd fun _ _=>Nat.gcd_dvd_left ..

theorem RiseCore.used (h : RiseCore p q z m s l) : l.Nonempty := by
  by_contra! he
  have ht := h.fails
  rw [he,riseFloor,riseNet,Finset.lcm_empty,Finset.lcm_empty,Nat.mul_one] at ht
  exact Nat.not_le_of_gt ht h.mult

theorem RiseCore.split (h : RiseCore p q z m s l) (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (he : e ⊂ l) (hf : f ⊂ l) (hl : e ∪ f=l) :
    Nat.gcd (riseNet p q s e) (riseNet p q s f)<m*Nat.gcd (riseFloor p q z e) (riseFloor p q z f) := by
  have hv (u : Finset Nat) (hu : u ⊂ l) : 0<riseFloor p q z u :=
    Nat.pos_of_dvd_of_pos (rise_floor_dvd hp hq hz (fun i hi=>(h.rows i (hu.1 hi)).1))
      (corner_num_pos hz)
  apply rise_overlap h.mult (hv e he) (hv f hf) _ (h.prior _ he) (h.prior _ hf)
  rw [riseFloor,riseFloor,riseNet,riseNet,←rise_lcm_union,←rise_lcm_union,hl]
  exact h.fails

end A211384Rounding
#print axioms A211384Rounding.rise_core
#print axioms A211384Rounding.rise_net_dvd
#print axioms A211384Rounding.RiseCore.used
#print axioms A211384Rounding.RiseCore.split
