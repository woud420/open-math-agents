import A211384Track22FiniteReturnLogRungs

/-!
# Grouped doublings below the medium prime centers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_rung_centers (h : Peak 2 q z) (ho : ¬2∣z)
    (hr : 64≤r) (hs : 2^i≤s) (hh : 64≤s)
    {S : Finset Nat} (he : z=r*(∏ u∈S,u))
    (hl : ∀ u∈S, s≤u) (hk : k+m=S.card)
    (hd : 512*d≤q*2^(i*m)) :
    ReturnRung (2*q*z) (Q 2 z) d k (q*(∏ u∈S,u)) := by
  induction k generalizing r S with
  | zero =>
    have hp : 0<∏ u∈S,u := Nat.pos_of_mul_pos_left (by have := h.base;omega : 0<r*(∏ u∈S,u))
    have hw : 2^(i*m)≤∏ u∈S,u := by
      have := Finset.prod_le_prod (fun _ _=>Nat.zero_le (2^i))
        (fun u hu=>Nat.le_trans hs (hl u hu))
      rw [Finset.prod_const,←Nat.pow_mul,←hk,Nat.zero_add] at this
      exact this
    refine .first (Nat.le_trans hd (Nat.mul_le_mul_left _ hw)) ?_
      (h.tie_projection hp (by omega) (fun ht=>ho (by
        rw [he];exact Nat.dvd_trans ht (Nat.dvd_mul_right ..))) he)
    have hx := Nat.mul_le_mul_right (q*(∏ u∈S,u)) hr
    have hu := Nat.mul_pos (by have := h.pair.right.large;omega : 0<q) hp
    rw [he,Nat.mul_assoc,Nat.mul_left_comm q]
    omega
  | succ k ih =>
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0<S.card)
    have hv := hl u hu
    have hx := Nat.mul_pos (by omega : 0<r) (by omega : 0<u)
    have he' := Finset.mul_prod_erase S (fun x=>x) hu
    have hh' := ih (Nat.le_trans hr (Nat.le_mul_of_pos_right r (by omega : 0<u)))
      (S:=S.erase u) (by rw [Nat.mul_assoc,he',he])
      (fun v hv=>hl v (Finset.mem_erase.mp hv).2)
      (by rw [Finset.card_erase_of_mem hu];omega)
    have hp : 0<∏ u∈S,u := Nat.pos_of_mul_pos_left (by have := h.base;omega : 0<r*(∏ u∈S,u))
    refine .step hh' ?_ ?_ (h.tie_projection hp (by omega) (fun ht=>ho (by
      rw [he];exact Nat.dvd_trans ht (Nat.dvd_mul_right ..))) he)
    · rw [←he',Nat.mul_left_comm q]
      exact Nat.mul_le_mul_right _ (by omega : 64≤u)
    have hx' := Nat.mul_le_mul_right (q*(∏ u∈S,u)) hr
    have hu' := Nat.mul_pos (by have := h.pair.right.large;omega : 0<q) hp
    rw [he,Nat.mul_assoc,Nat.mul_left_comm q]
    omega

theorem Peak.return_rung_cost (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) (ho : ¬2∣z) (hr : s*x=z) (hl : s=z.minFac) (h₀ : 64≤s) (ht : t=6 ∨ 131≤s ∧ t=5)
    (hm : 7+m=(x.primeFactors.erase s).card)
    (hd : 1<d) (hw : 512*d≤q*2^(Nat.log 2 s*m)) :
    Q 2 d^12 ≤ Q 2 z^8*packCeiling z^t := by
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
  exact h.return_rung_pay hz hb hs hf hq hd hu (h.return_rung_centers ho hr'
    (Nat.pow_log_le_self 2 (by omega : s≠0)) h₀ he hh hm hw) he hr' (ht.imp_right fun h=>
      ⟨Nat.le_trans h.1 (Nat.le_mul_of_pos_right s hv'),h.2⟩)

theorem Peak.return_rung_cheap (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) (ho : ¬2∣z) (hr : s*x=z) (hl : s=z.minFac) (h₀ : 64≤s) (ht : t=6 ∨ 131≤s ∧ t=5)
    (hm : 7+m=(x.primeFactors.erase s).card)
    (hc : 12*k+8≤Nat.log 2 s*m) :
    a (2^(12*k)*q) ≤ (Q 2 z^8*packCeiling z^t)^k*a q := by
  have hh : (a (2^(12*k)*q))^12 ≤
      (Q 2 z^8*packCeiling z^t)^(12*k)*(a q)^12 := by
    generalize he : 12*k=l
    rw [he] at hc
    clear he
    induction l with
    | zero => simp
    | succ i ih =>
      have h₁ := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i+9≤Nat.log 2 s*m)
      have h₂ := Nat.mul_le_mul_left q h₁
      rw [Nat.pow_add,Nat.mul_comm _ (2^9),Nat.mul_left_comm q,Nat.mul_comm q (2^i)] at h₂
      have h₃ := Nat.le_mul_of_pos_left q (Nat.two_pow_pos i)
      have h₄ := h.return_rung_cost hz hb hs hf hq ho hr hl h₀ ht hm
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
#print axioms A211384Rounding.Peak.return_rung_centers
#print axioms A211384Rounding.Peak.return_rung_cost
#print axioms A211384Rounding.Peak.return_rung_cheap
