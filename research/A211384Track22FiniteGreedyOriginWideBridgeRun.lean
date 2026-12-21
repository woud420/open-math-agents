import A211384Track22FiniteGreedyOriginWideBridge

/-!
# Repeating the gain on a fixed odd multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_wide_bridge_run (h : Peak p p z)
    (hz : 2<z) (hc : 0<c) (hk : 0<k) (ht : ¬2∣k)
    (he : ∀ j,c≤j → j<c+i → ∃ u v,0<u ∧ 0<v ∧ (¬2∣u ∨ ¬2∣v) ∧
      p*z≤u*((j+1)*(z-1)) ∧ p*z≤v*((j+1)*(z-1)) ∧ j*(u*(v*(j+1))+2*k)≤p*p)
    (hl : (c+i)*(k*(z-1))<p*p*z) :
    a z^i*a (c*(k*(z-1)))≤a (z-1)^i*a ((c+i)*(k*(z-1))) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh := ih (fun j hu hv=>he j hu (by omega)) (lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (show c+i≤c+i.succ by omega)) hl)
    obtain ⟨u,v,hu,hv,ho,ha,hb,hd⟩ := he (c+i) (by omega) (by omega)
    have h₁ := Nat.mul_le_mul hd (Nat.sub_le z 1)
    rw [Nat.mul_assoc (c+i),Nat.add_mul _ (2*k),Nat.mul_assoc u,Nat.mul_assoc v,Nat.mul_assoc 2] at h₁
    have h₂ := h.origin_wide_bridge hz (by omega : 0<c+i) hk (.inr ht)
      hu hv ho ha hb h₁ hl
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc (a (z-1))]
    refine le_trans (Nat.mul_le_mul_left _ hh) ?_
    rw [Nat.mul_left_comm,Nat.mul_left_comm (a (z-1))]
    exact Nat.mul_le_mul_left _ h₂.le

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_wide_bridge_run
