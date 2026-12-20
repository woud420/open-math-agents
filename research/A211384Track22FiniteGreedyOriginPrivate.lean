import A211384Track22FiniteGreedyOriginWitness

/-!
# Every large private charge has a prime power shared with a local pair of greedy terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originStrip (p q z b c i : Nat) (l : Finset Nat) :=
  c*originFloor p q z (originCutoff z b*c) (l.erase i)

theorem origin_bid_eq (p q z b c i : Nat) (l : Finset Nat) :
    originBid p q z (originCutoff z b*c) i l=
      residual (originFoot p q z i) (originCutoff z b*originStrip p q z b c i l) := by
  rw [originBid,originBill,Nat.mul_assoc,originStrip]

theorem OriginFamily.local_power (h : OriginFamily p q z (originCutoff z b*c) k m l)
    (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (q*z)=modulus (q*z)) (hk : Nat.lcmUpto b≤k) (hi : i∈l) :
    ∃ t u v w, IsPrime t ∧ CornerIndex z u ∧ CornerIndex z v ∧ OriginInside p q i u v ∧
      0<w ∧ b<t^w ∧ t^w∣originJoint p q z (originStrip p q z b c i l) u v ∧
      t^w∣originBid p q z (originCutoff z b*c) i l := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have he := h.bid_large hp' hq' hz hi
  obtain ⟨t,n,ht,hn,hn',hd⟩ := origin_prime (Nat.zero_lt_of_lt he) (b:=b)
    fun hd=>Nat.not_lt_of_ge (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos b) hd) hk) he
  have hh := Nat.dvd_trans (dvd_pow_self t hn.ne') hd
  rw [origin_bid_eq] at hh
  obtain ⟨u,v,w,hu,hv,hh',hw,hw',he'⟩ :=
    origin_witness hp hq hz ha ((prime_rows_iff hz).mp (h.rows hi)).1 ht hh
  rcases le_total w n with hv'|hv'
  · exact ⟨t,u,v,w,ht,hu,hv,hh',hw,hw',he',Nat.dvd_trans (Nat.pow_dvd_pow _ hv') hd⟩
  exact ⟨t,u,v,n,ht,hu,hv,hh',hn,hn',Nat.dvd_trans (Nat.pow_dvd_pow _ hv') he',hd⟩

theorem OriginFamily.bill_other (h : OriginFamily p q z d k m l)
    (hp : 0<p) (hq : 0<q) (hz : 0<z) (hj : j∈l) (hn : j≠i) :
    originFoot p q z j∣originBill p q z d i l := by
  rw [originBill,Nat.mul_comm]
  exact (origin_floor_spec hp hq hz (l:=l.erase i)
    (fun _ hi=>((prime_rows_iff hz).mp (h.rows (Finset.mem_erase.mp hi).2)).1.1)).mp
      (Nat.dvd_refl _) j (Finset.mem_erase.mpr ⟨hn,hj⟩)

end A211384Rounding
#print axioms A211384Rounding.origin_bid_eq
#print axioms A211384Rounding.OriginFamily.local_power
#print axioms A211384Rounding.OriginFamily.bill_other
