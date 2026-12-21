import A211384Track22FiniteReturnLogSteps

/-!
# Building low centers from successive prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_ladder_centers (h : Peak 2 q z) (ho : ¬2∣z)
    (hr : 4096≤r) (hs : 2^i≤s) (hh : 4096≤s)
    {S : Finset Nat} (he : z=r*(∏ u∈S,u))
    (hl : ∀ u∈S, s≤u) (hk : k+m=S.card)
    (hd : 4096*d≤q*2^(i*m)) :
    ReturnLadder (2*q*z) (Q 2 z) d k (q*(∏ u∈S,u)) := by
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
      exact Nat.mul_le_mul_right _ (by omega : 4096≤u)
    have hx' := Nat.mul_le_mul_right (q*(∏ u∈S,u)) hr
    have hu' := Nat.mul_pos (by have := h.pair.right.large;omega : 0<q) hp
    rw [he,Nat.mul_assoc,Nat.mul_left_comm q]
    omega

end A211384Rounding
#print axioms A211384Rounding.Peak.return_ladder_centers
