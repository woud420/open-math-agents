import A211384Track22FiniteGreedyOriginComplete

/-!
# A family of prime deletions whose retained charges overpay every final insertion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

structure OriginFamily (p q z d k m : Nat) (l : Finset Nat) : Prop where
  rows : l⊆primeRows z
  pos : 0<m
  rate : 0<k
  fails : m*k^l.card*riseFloor p q z l<originFloor p q z d l
  prior : ∀ e : Finset Nat, e ⊂ l →
    originFloor p q z d e≤m*k^e.card*riseFloor p q z e

theorem origin_family_of_large (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hd : 0<d) (hk : 0<k) (hm : 0<m)
    (hh : m*k^z.log2*cornerNum p q z<residual (requirement p q z) d) :
    ∃ l, OriginFamily p q z d k m l := by
  let P := fun n=>∃ l : Finset Nat,l⊆primeRows z ∧ l.card=n ∧
    m*k^l.card*riseFloor p q z l<originFloor p q z d l
  have hv : ∃ n,P n := by
    refine ⟨_,primeRows z,Finset.Subset.refl _,rfl,?_⟩
    rw [origin_floor_eq hp hq hz ha hb hd]
    apply lt_of_le_of_lt _ hh
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk
      (origin_prime_count hz))) (Nat.le_of_dvd (corner_num_pos hz)
        (rise_floor_dvd (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large) hz
          (fun _ hi=>((prime_rows_iff hz).mp hi).1)))
  obtain ⟨_,⟨l,hl,rfl,hv⟩,he⟩ := least_of_exists hv
  exact ⟨l,hl,hm,hk,hv,fun e hu=>Nat.le_of_not_lt fun hh=>he _ (Finset.card_lt_card hu)
    ⟨e,Finset.Subset.trans hu.1 hl,rfl,hh⟩⟩

theorem OriginFamily.nonempty (h : OriginFamily p q z d k m l) : l.Nonempty := by
  by_contra! he
  have hg := h.fails
  rw [he,riseFloor,originFloor,Finset.lcm_empty,Finset.lcm_empty,Finset.card_empty,
    Nat.pow_zero,Nat.mul_one,Nat.mul_one] at hg
  exact Nat.not_lt_of_ge h.pos hg

def originBill (p q z d i : Nat) (l : Finset Nat) := d*originFloor p q z d (l.erase i)
def originBid (p q z d i : Nat) (l : Finset Nat) :=
  residual (originFoot p q z i) (originBill p q z d i l)

def originReturn (p q z i : Nat) (l : Finset Nat) :=
  residual (riseNum p q i) (riseSideCost p q z i*riseFloor p q z (l.erase i))

end A211384Rounding
#print axioms A211384Rounding.origin_family_of_large
#print axioms A211384Rounding.OriginFamily.nonempty
