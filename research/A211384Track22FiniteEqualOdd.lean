import A211384Track22FiniteEqualDelete

/-!
# Saving a square-root factor across any number of odd deletion pairs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem delete_three_left (ho : l.Pairwise (· > ·)) (hl : ∀ i∈l, Removed p x i)
    (hm : 3≤l.length) :
    ∃ i j d, ∃ e : List Nat, Removed p x i ∧ Removed p x j ∧ Removed p x d ∧ j< i ∧ d<j ∧
      e.Pairwise (· > ·) ∧ (∀ w∈e, Removed p x w ∧ w<d) ∧ l=i::j::d::e := by
  cases l with
  | nil => simp at hm
  | cons i l =>
    cases l with
    | nil => simp at hm
    | cons j l =>
      cases l with
      | nil => simp at hm
      | cons d e =>
        simp only [List.pairwise_cons,List.forall_mem_cons] at ho hl
        exact ⟨i,j,d,e,hl.1,hl.2.1,hl.2.2.1,ho.1.1,ho.2.1.1,ho.2.2.2,
          fun w hw=>⟨hl.2.2.2 w hw,ho.2.2.1 w hw⟩,rfl⟩

theorem TieLeast.odd_fee (ht : TieLeast p (p*x)) (h : Prior n)
    (hp : 3≤p) (hx : 0<x) (hn : p*x≤n) (hs : SmallFour (p*x))
    (ho : l.Pairwise (· > ·)) (hl : ∀ i∈l, Removed p x i) (hk : l.length≤2*k+3) (hk' : 0<k) :
    fee p l*a x*a (Nat.sqrt (p*x))≤a (p*x-1)^(k+2) := by
  have hv := lt_index ht.1.large hx
  have hy := Nat.sqrt_lt_self (by omega : 1<p*x)
  rw [Nat.pow_add]
  by_cases he : l.length≤2*k
  · have hu := h.least_delete_pairs ht hx hn hs ho hl
      (fun i hi=>le_trans ht.1.large.le (ht.large hs hx (hl i hi)) : ∀ i∈l,1≤ i) (by omega) he
    rw [show a 1=1 by decide,Nat.one_pow,Nat.mul_one] at hu
    rw [Nat.pow_two,Nat.mul_assoc]
    exact Nat.mul_le_mul hu (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))
  obtain ⟨i,j,d,e,hi,hj,hd,hij,hjd,hoe,hle,rfl⟩ := delete_three_left ho hl (by omega)
  obtain ⟨r,s,t,w,hr,hs',ht',h₁,h₂,h₃,hw,hx',hi',hj',hd'⟩ :=
    delete_triple ht hx hi hj hd hij hjd
  have hu := h.span_fee_high ht.1 hr hs' ht' hw hp h₁ h₂ h₃
    (congrArg (p*·) hx') hn
  unfold spanFee at hu
  rw [←hx',←hi',←hj',←hd'] at hu
  have ht₁ : fee p e≤a (p*x-1)^k := by
    have hl' := h.least_delete_pairs ht hx hn hs hoe (fun i hi=>(hle i hi).1)
      (fun i hi=>le_trans ht.1.large.le (ht.large hs hx (hle i hi).1) : ∀ i∈e,1≤ i)
      (by omega) (k:=k) (by simp at hk;omega)
    rwa [show a 1=1 by decide,Nat.one_pow,Nat.mul_one] at hl'
  rw [fee_cons,fee_cons,fee_cons]
  by_cases h₄ : Nat.sqrt (p*x)≤d
  · exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul ht₁ (le_trans
      (Nat.mul_le_mul_right _ (term_mono h₄)) hu))
  have hh : fee p e*a (Nat.sqrt (p*x))≤a (p*x-1)^k := by
    cases e with
    | nil =>
      rw [fee_nil,Nat.one_mul]
      exact le_trans (term_mono (by omega)) (Nat.le_self_pow hk'.ne' _)
    | cons v e =>
      obtain ⟨hh,hl⟩ := hle v (.head _)
      exact False.elim (h₄ (ht.root hs hx hh hd hl))
  have hd' := positive (Nat.pos_of_dvd_of_pos hd.dvd hx)
  exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul hh
    (le_trans (Nat.le_mul_of_pos_left _ hd') hu))

end A211384Rounding
#print axioms A211384Rounding.delete_three_left
#print axioms A211384Rounding.TieLeast.odd_fee
