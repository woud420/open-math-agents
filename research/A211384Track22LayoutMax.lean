import A211384Track22LayoutRoom

/-!
# Cancel the endpoint quotients against all four deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option exponentiation.threshold 130000
variable {l : List Nat}

theorem Prior.layout_max (h : Prior n) (hd : HighAt x d)
    (hl : ∀ i∈l, 1<i ∧ i≤x) (hs : l.length≤32)
    (hk : 100000≤k) (hp : 2^(10000*k+100)≤p) (hn : 2*(p*x)<n) (hb : 0<b)
    (hc : Q p x≤b*(fee (2^11000+1) l*(b^12*Q 2 d)^(9995*k))) :
    Q 2 d≤b^120000 := by
  have hu : 0<2^11000+1 := Nat.succ_pos _
  have ho : ¬2∣2^11000+1 := by decide
  have hm := h.layout_insert hd hu ho hl (layout_room hs hk hp) hn
  have hv := hd.large
  exact layout_bound hb (q_pos (by decide) (by omega)) hk
    (tri_fee_cancel (fee_pos_of_bounds hu hl) hm hc)

theorem log2_threshold (t : Nat) : ∃ w, ∀ p : Nat, w≤p → t≤p.log2 := by
  refine ⟨2^t,?_⟩
  intro p hp
  exact Nat.le_of_not_lt fun hs => Nat.not_le_of_lt (Nat.lt_of_lt_of_le
    (Nat.lt_log2_self (n:=p)) (Nat.pow_le_pow_of_le (by decide : 1<2)
      (by omega : p.log2+1≤t))) hp

end A211384Rounding
#print axioms A211384Rounding.Prior.layout_max
#print axioms A211384Rounding.log2_threshold
