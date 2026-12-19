import A211384Track22OffsetLJunctionColor

/-!
# Telescoping when every ratio exceeds six
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A s : Nat} {l : List Nat}


theorem OffJunction.run (f : OffJunction n b p A t) (g : SoloRate p k j m)
    (ht : t≤d) (ho : (d::l).Pairwise (· < ·)) (hl : ∀ i∈d::l, Removed p A i)
    (hw : ∀ x∈d::l, ∀ y∈d::l, x<y → 6*x<y) :
    thirdQ (p*d)^m*fee p (d::l) ≤ (b^(4*m))^(l.length+1)*(b^(2*m)*halfQ A^m) := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := g.pay
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  have hj : j+1≤m := by
    have := g.smallGap
    omega
  have H (d z) (hd : Removed p A d) (hd' : t≤d) (hz : 6*(p*d)≤z)
      (hn : 2*z<n) (hc : Q 2 z≤b) :
      thirdQ (p*d)^m*Q p d ≤ b^(4*m)*thirdQ z^m := by
    have h₃ := Nat.le_mul_of_pos_left d (by omega : 0<p)
    obtain ⟨_,hf,_⟩ := f.part_pair hd.dvd (by omega)
    have hm : 0<halfQ (p*d) := q_pos (by decide) (by omega)
    have h₄ := Nat.pow_le_pow_left (f.before.off_junction_transfer (by omega) hn hf hc hz) m
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul] at h₄
    have h₅ := Nat.le_trans (f.bill g hd hd').1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hj))
    apply Nat.le_trans (Nat.mul_le_mul_left _ h₅)
    rw [Nat.mul_left_comm,show 4*m=2*m+2*m by omega,Nat.pow_add,Nat.mul_assoc (b^(2*m))]
    exact Nat.mul_le_mul_left _ h₄
  induction l generalizing d with
  | nil =>
    have hd := hl d (.head _)
    have h₃ := f.top hd (by omega)
    have h₄ := Nat.le_mul_of_pos_left d (by omega : 0<p)
    have h₅ := f.part (Nat.dvd_mul_left A p) (by omega)
    have h₆ := lt_index f.prime.large f.pos
    have h₇ : A%3=1 := (row_inverse f.trial.one).symm.trans f.res
    have h₈ : 6*(p*d)≤A := by
      obtain ⟨r,hr,_,hr'⟩ := hd
      have hh := f.first r ⟨hr,Nat.dvd_mul_left_of_dvd ⟨d,hr'⟩ p⟩
      by_cases he : 6*p<r
      · rw [hr',←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by omega)
      have hv := f.trial.multiple (k:=d) (p:=p) (q:=r)
        (by rw [Nat.mul_comm];exact Nat.mul_dvd_mul_left p (by rw [hr'];exact Nat.dvd_mul_left ..))
        (by rw [Nat.mul_comm,←hr'];exact Nat.dvd_mul_left ..)
        (by rwa [Nat.mul_comm,←hr'])
        (by rw [Nat.mul_comm d p];exact Nat.mul_le_mul (by omega) ht)
        (by omega) (by omega) (by omega)
      rw [Nat.mul_comm,←hr'] at hv
      omega
    have h₉ := Nat.pow_le_pow_left (off_junction_third (by omega) h₅.2.2
      (f.trial.third (Nat.dvd_mul_left A p) (by omega) h₆ h₇)) m
    rw [Nat.mul_pow,←Nat.pow_mul] at h₉
    rw [fee_cons,fee_nil,Nat.mul_one,List.length_nil,Nat.pow_one]
    exact Nat.le_trans (H d A hd ht h₈ h₅.2.1 h₅.2.2) (Nat.mul_le_mul_left _ h₉)
  | cons y l ih =>
    obtain ⟨hd,hy⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ha,hr⟩ := List.pairwise_cons.mp ho
    have hv := ha y (.head _)
    have hh := ih (by omega) hr hy (fun _ hu _ hv=>hw _ (.tail _ hu) _ (.tail _ hv))
    obtain ⟨_,hc,hn⟩ := f.part_pair (hy _ (.head _)).dvd (by omega)
    have h₃ := Nat.mul_le_mul_left p (Nat.le_of_lt (hw _ (.head _) _ (.tail _ (.head _)) hv))
    rw [Nat.mul_left_comm p] at h₃
    have h₄ := H d (p*y) hd ht h₃ hn hc
    rw [fee_cons,←Nat.mul_assoc,List.length_cons,Nat.pow_succ' (m:=b^(4*m)),
      Nat.mul_assoc (b^(4*m))]
    apply Nat.le_trans (Nat.mul_le_mul_right _ h₄)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hh

end A211384Rounding
#print axioms A211384Rounding.OffJunction.run
