import A211384Track22FiniteCofaceTailRise
import A211384Track22FiniteCornerRiseInsert
import A211384Track22CofaceMirrorCost

/-!
# Charging each full denominator against the lcm of the surviving gains
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e : Finset Nat} {D W G : Nat → Nat}

def MirrorMin (x c : Nat) (D W G : Nat → Nat) (l e : Finset Nat) :=
  c*(∏ r∈l,W r)*l.lcm G<cutValue x D D l e ∧
  ∀ u⊆l,u.card<l.card → cutValue x D D u e≤c*(∏ r∈u,W r)*u.lcm G

theorem mirror_min (hx : 0<x) (hd : x∣e.lcm D)
    (hh : c*(∏ r∈e,W r)*e.lcm G<x) :
    ∃ l⊆e,MirrorMin x c D W G l e := by
  let P := fun n=>∃ l⊆e,l.card=n ∧ c*(∏ r∈l,W r)*l.lcm G<cutValue x D D l e
  have hv : P e.card :=
    ⟨e,Finset.Subset.refl _,rfl,by rwa [cut_all hx hd hd]⟩
  obtain ⟨_,⟨l,hl,rfl,hw⟩,hm⟩ := least_of_exists (P:=P) ⟨_,hv⟩
  exact ⟨l,hl,hw,fun u hu hi=>Nat.le_of_not_lt
    fun hn=>hm _ hi ⟨u,Finset.Subset.trans hu hl,rfl,hn⟩⟩

theorem MirrorMin.used (h : MirrorMin x c D W G l e) (hc : 0<c) :
    l.Nonempty := by
  by_contra! he
  have ht := h.1
  have hu : cutSet x D D ∅ e=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t hh
    obtain ⟨hi,hd,_⟩ := Finset.mem_filter.mp hh
    obtain ⟨hp,hm,hn⟩ := Nat.mem_primeFactors.mp hi
    have hk := (hp.dvd_iff_one_le_factorization hn).mp hm
    rw [Finset.lcm_empty] at hd
    exact hp.ne_one (Nat.eq_one_of_dvd_one (Nat.dvd_trans
      (dvd_pow_self t (Nat.ne_of_gt hk)) hd))
  rw [he,cutValue,hu,Finset.prod_empty,Finset.prod_empty,Finset.lcm_empty,
    Nat.mul_one,Nat.mul_one] at ht
  omega

theorem MirrorMin.price (h : MirrorMin x c D W G l e) (hr : r∈l)
    (hg : l.lcm G=u*(l.erase r).lcm G) :
    W r*u<cutShare x D D l e r := by
  have ha := h.1
  have hb := h.2 _ (Finset.erase_subset _ _) (Finset.card_erase_lt_of_mem hr)
  have ht : c*(∏ i∈l,W i)*l.lcm G=W r*u*(c*(∏ i∈l.erase r,W i)*(l.erase r).lcm G) := by
    rw [←Finset.mul_prod_erase l W hr,hg]
    ac_rfl
  rw [ht,cutValue,←Finset.prod_sdiff (cut_set_mono (Finset.erase_subset r l)
    (Finset.Subset.refl e))] at ha
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le ha (Nat.mul_le_mul_left _ hb))

end A211384Rounding
#print axioms A211384Rounding.mirror_min
#print axioms A211384Rounding.MirrorMin.used
#print axioms A211384Rounding.MirrorMin.price
