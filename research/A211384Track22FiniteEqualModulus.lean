import A211384Track22FiniteEqualTail

/-!
# The modulus costs at most one earlier factor per pair of distinct primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieLeast.even_fee (ht : TieLeast 2 (2*x)) (h : Prior n)
    (hx : 0<x) (hn : 2*x≤n) (hs : SmallFour (2*x))
    (ho : l.Pairwise (· > ·)) (hl : ∀ i∈l, Removed 2 x i) (hk : l.length≤2*k+3)
    (hk' : 0<k) :
    fee 2 l*a x*a (Nat.sqrt (2*x))≤a (2*x-1)^(k+2) := by
  have hy := Nat.sqrt_lt_self (by omega : 1<2*x)
  by_cases he : l.length≤2*k
  · have hu := ht.delete_short h hx hn hs ho hl he
    rw [Nat.pow_add,Nat.pow_two,Nat.mul_assoc]
    exact Nat.mul_le_mul hu (Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega)))
  obtain ⟨i,j,d,e,hi,hj,hd,hij,hjd,hoe,hle,rfl⟩ := delete_three_left ho hl (by omega)
  have h₁ := h.least_delete_two ht hx hn hs hj hi hij
  have h₂ := ht.root hs hx hd hj hjd
  have ht' := (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2)
  have h₃ := ht.even_tail h hx hn hs ht'.2
    (fun w hw=>hl w (.tail _ (.tail _ hw))) (k:=k-1) (by simp at hk ⊢;omega) hj ht'.1
  rw [Nat.sub_add_cancel hk'] at h₃
  rw [fee_cons,fee_cons,Nat.pow_succ,Nat.pow_succ]
  exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul
    (Nat.mul_le_mul h₃ (le_trans (Nat.mul_le_mul_left _ (term_mono h₂)) h₁))
    (term_mono (by omega)))

theorem Prior.delete_modulus (h : Prior n)
    (hz : 1<z) (hn : z≤n) (hs : SmallFour z) (hk : z.primeFactors.card≤2*k+4) (hk' : 0<k) :
    modulus z*a (Nat.sqrt z)≤a (z-1)^(k+2) := by
  obtain ⟨p,x,rfl,ht⟩ := tie_least_exists hz
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<p*x)
  obtain ⟨l,ho,he⟩ := span_removals (p:=p) hx
  have hl : ∀ i∈l, Removed p x i := fun i hi=>(he i).mp hi
  have hc := delete_card ht.1 hx ho hl
  have hv : K p x∣fee p l := by
    by_contra hh
    obtain ⟨r,y,hr,ho',hy,hd⟩ := factor_missing ht.1 hx hh
    exact hd (Nat.dvd_trans (residual_dvd ..) (fee_dvd ((he y).mpr ⟨r,hr,ho',hy⟩)))
  rw [←pitch ht.1.large hx]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.le_of_dvd (fee_pos (Nat.zero_lt_of_lt ht.1.large) hx hl) hv)))
  have hp := ht.1.large
  by_cases hb : p=2
  · subst p
    exact ht.even_fee h hx hn hs ho hl (by omega) hk'
  exact ht.odd_fee h (by omega) hx hn hs ho hl (by omega) hk'

end A211384Rounding
#print axioms A211384Rounding.TieLeast.even_fee
#print axioms A211384Rounding.Prior.delete_modulus
