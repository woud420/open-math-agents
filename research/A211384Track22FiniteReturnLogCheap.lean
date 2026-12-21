import A211384Track22FiniteReturnLogCenters

/-!
# Charging the early part of the baseline in groups of twelve
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_ladder_cost (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) (ho : ¬2∣z) (hr : s*x=z) (hl : s=z.minFac) (h₀ : 4096≤s)
    (hm : 7+m=(x.primeFactors.erase s).card)
    (hd : 1<d) (hw : 4096*d≤q*2^(Nat.log 2 s*m)) :
    Q 2 d^12 ≤ Q 2 z^8*packCeiling z^5 := by
  let S := x.primeFactors.erase s
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<s*x)
  have hp : (∏ r∈S, r)∣x := Nat.dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.erase_subset s x.primeFactors)) (Nat.prod_primeFactors_dvd _)
  obtain ⟨v,hv⟩ := hp
  have hv' := Nat.pos_of_mul_pos_left (by omega : 0<(∏ r∈S,r)*v)
  have hr' := Nat.le_trans h₀ (Nat.le_mul_of_pos_right s hv')
  have he : z=s*v*(∏ r∈S, r) := by rw [Nat.mul_right_comm,Nat.mul_assoc,←hv,hr]
  have hh (r : Nat) (hr' : r∈S) : s≤r := by
    obtain ⟨_,hw⟩ := Finset.mem_erase.mp hr'
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hw
    rw [hl]
    apply Nat.minFac_le_of_dvd hp.two_le
    exact Nat.dvd_trans hd (by rw [←hr];exact Nat.dvd_mul_left ..)
  have hu : 30≤∏ u∈S,u := by
    have h₁ := Finset.prod_le_prod (fun _ _=>Nat.zero_le s) hh
    rw [Finset.prod_const] at h₁
    have h₂ := Nat.pow_le_pow_right (by omega : 0<s) (by unfold S;omega : 1≤S.card)
    rw [Nat.pow_one] at h₂
    omega
  exact h.return_ladder_pay hz hb hs hf hq hd hu (h.return_ladder_centers ho hr'
    (Nat.pow_log_le_self 2 (by omega : s≠0)) h₀ he hh hm hw) he hr'

theorem Peak.return_ladder_cheap (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) (ho : ¬2∣z) (hr : s*x=z) (hl : s=z.minFac) (h₀ : 4096≤s)
    (hm : 7+m=(x.primeFactors.erase s).card)
    (hc : 12*k+12≤Nat.log 2 s*m) :
    a (2^(12*k)*q) ≤ (Q 2 z^8*packCeiling z^5)^k*a q := by
  have hh : (a (2^(12*k)*q))^12 ≤
      (Q 2 z^8*packCeiling z^5)^(12*k)*(a q)^12 := by
    generalize he : 12*k=t
    rw [he] at hc
    clear he
    induction t with
    | zero => simp
    | succ i ih =>
      have h₁ := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i+12≤Nat.log 2 s*m)
      have h₂ := Nat.mul_le_mul_left q h₁
      rw [Nat.pow_add,Nat.mul_comm _ (2^12),Nat.mul_left_comm q,Nat.mul_comm q (2^i)] at h₂
      have h₃ := Nat.le_mul_of_pos_left q (Nat.two_pow_pos i)
      have h₄ := h.return_ladder_cost hz hb hs hf hq ho hr hl h₀ hm
        (by omega : 1<2^i*q) h₂
      have h₅ := Nat.mul_le_mul h₄ (ih (by omega))
      rw [←Nat.mul_pow,quot] at h₅
      rw [Nat.pow_succ' (n:=i),Nat.pow_succ' (n:=i),Nat.mul_assoc,Nat.mul_assoc]
      exact h₅
  apply Nat.le_of_not_lt
  intro hu
  apply Nat.not_le_of_lt (Nat.pow_lt_pow_left hu (by decide : 12≠0))
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm k]
  exact hh

end A211384Rounding
#print axioms A211384Rounding.Peak.return_ladder_cost
#print axioms A211384Rounding.Peak.return_ladder_cheap
