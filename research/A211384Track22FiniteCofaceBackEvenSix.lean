import A211384Track22FiniteCofaceBackFees

/-!
# Six primes for a nearby even reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem Prior.reflect_four (h : Prior n) (hn : 2*x≤n) (hd : 0<d)
    (h₃ : ¬3∣2*d) (h₅ : ¬5∣2*d) (hl : 2*d<5*x)
    (hs : SmallFour (2*d)) (hr : 144≤a (Nat.sqrt (2*d)))
    (ho : l.Pairwise (· > ·)) (hi : ∀ i∈l,Removed 2 d i) (hc : l.length≤4) :
    144*fee 2 l≤a (2*x-1)^2 := by
  have ht : TieLeast 2 (2*d) := ⟨twoPrime,fun r hh=>hh.prime.large⟩
  rw [Nat.pow_two]
  by_cases he : l.length≤2
  · have hv : Nat.sqrt (2*d)<2*x := by
      have hx : 2≤x := by
        by_contra! hh
        have hw := term_mono (Nat.sqrt_le_self (2*d) |>.trans (by omega : 2*d≤4))
        rw [show a 4=6 by decide] at hw
        omega
      exact Nat.sqrt_lt.mpr (by nlinarith)
    exact Nat.mul_le_mul (le_trans hr (term_mono (by omega)))
      (h.reflect_short hn hd h₃ h₅ hl ho hi he)
  obtain ⟨i,j,k,l,hi',hj,hk,hij,hjk,ho',hl',rfl⟩ := delete_three_left ho hi (by omega)
  have hh := h.reflect_pair hn hd h₃ h₅ hl hi' hj hij
  have hh' := ht.root hs hd hk hj hjk
  have hv := h.reflect_short hn hd h₃ h₅ hl (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).2
    (fun w hw=>hi w (.tail _ (.tail _ hw))) (by simp only [List.length_cons] at hc ⊢;omega)
  rw [fee_cons,fee_cons]
  exact le_trans (le_of_eq (by ac_rfl : 144*(Q 2 i*(Q 2 j*fee 2 (k::l)))=
    Q 2 i*Q 2 j*144*fee 2 (k::l)))
    (Nat.mul_le_mul (le_trans (Nat.mul_le_mul_left _ (le_trans hr (term_mono hh'))) hh) hv)

theorem Prior.reflect_six (h : Prior n) (hn : 2*x≤n) (hd : 0<d)
    (h₃ : ¬3∣2*d) (h₅ : ¬5∣2*d) (hl : 2*d<5*x)
    (hs : SmallFour (2*d)) (hr : 144≤a (Nat.sqrt (2*d)))
    (ha : a (2*x-1)^2<144*K 2 d) : 6≤(2*d).primeFactors.card := by
  obtain ⟨l,ho,he⟩ := span_removals (p:=2) hd
  have hi : ∀ i∈l, Removed 2 d i := fun i hi=>(he i).mp hi
  have hc := delete_card twoPrime hd ho hi
  have hv : K 2 d∣fee 2 l := by
    by_contra hh
    obtain ⟨r,y,hr,ho',hy,hu⟩ := factor_missing twoPrime hd hh
    exact hu (Nat.dvd_trans (residual_dvd ..) (fee_dvd ((he y).mpr ⟨r,hr,ho',hy⟩)))
  by_contra! hu
  exact Nat.not_le_of_lt ha (le_trans
    (Nat.mul_le_mul_left 144 (Nat.le_of_dvd (fee_pos (by decide : 0<2) hd hi) hv))
    (h.reflect_four hn hd h₃ h₅ hl hs hr ho hi (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.reflect_four
#print axioms A211384Rounding.Prior.reflect_six
