import A211384Track22RecoverLogVector

/-!
# Smooth close integers of uniformly bounded prime support
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset
variable {L E F G H Y M : ℕ}

theorem log_anchor (hn : 0 < n) (he : Even n)
    (hb : 2^4096 ≤ b) (hb' : b+33 ≤ 2^4097)
    (hx : E ≤ 2^n) (hf : 2 ≤ F) (hg : 2^(540000*n) ≤ G)
    (hh : (2^4097)^(E*32) < 2^H) (hm : (2^4097)^(E*32) ≤ M)
    (ht : H*(2*F+1) < E^32) :
    ∃ A B, Anchor A B F G (2^4097) M := by
  have hb₀ : 0 < b := lt_of_lt_of_le (Nat.pow_pos (by decide)) hb
  obtain ⟨S,hs,hs'⟩ := power_box (range 32) E
  rw [card_range] at hs
  have hh' (v) (hv : v ∈ S) := logNumber_bound hb₀ hb' (hs' v hv)
  obtain ⟨U,hu,hu',ht'⟩ := step_cluster (logNumber b E)
    (fun v hv => ⟨(hh' v hv).1,(hh' v hv).2.1.trans_lt hh⟩)
    (F:=F) (R:=1) (by rw [hs,Nat.mul_one];exact ht)
  obtain ⟨v,hv,hv'⟩ := U.exists_max_image (logNumber b E)
    (card_pos.mp (Nat.zero_lt_of_lt hu'))
  obtain ⟨w,hw,hw'⟩ := exists_mem_ne hu' v
  have hw₀ := hh' w (hu hw)
  have hv₀ := hh' v (hu hv)
  have hsep := logNumber_sep hn he hb hb' hx (hs' v (hu hv)) (hs' w (hu hw)) (Ne.symm hw')
  have hsep' : 1/(G:ℝ) ≤ 1/2^(540000*n) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hg)
  have ht₀ := log_anchor_ordered hv₀.1 hw₀.1 hf (lt_of_lt_of_le (Nat.two_pow_pos _) hg)
    (ht' v hv w hw) (hv' w hw) (hsep'.trans hsep)
  exact ⟨_,_,hv₀.1,hw₀.1,⟨hv₀.2.1.trans hm,hw₀.2.1.trans hm⟩,
    ⟨hv₀.2.2,hw₀.2.2⟩,ht₀.1,ht₀.2⟩

theorem log_anchor_height (hl : 1024 ≤ L) :
    (2^4097)^(2^(L/2)*32) ≤ (2:ℕ)^(2^(3*L/4)) := by
  rw [←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm _ 32,←Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (by decide : 4097*32 ≤ 2^18)).trans
    (by rw [←Nat.pow_add];exact Nat.pow_le_pow_right (by decide) (by omega))

theorem log_anchor_many (hl : 1024 ≤ L) :
    (2^(3*L/4)+1)*(2*2^(8*L)+1) < ((2:ℕ)^(L/2))^32 := by
  have h₁ := Nat.two_pow_pos (3*L/4)
  have h₂ := Nat.two_pow_pos (8*L)
  have h₃ := Nat.mul_le_mul (show 2^(3*L/4)+1 ≤ 2^(3*L/4+1) by
    rw [Nat.pow_succ];omega) (show 2*2^(8*L)+1 ≤ 2^(8*L+2) by
      rw [Nat.pow_add];omega)
  rw [←Nat.pow_add] at h₃
  exact h₃.trans_lt (by rw [←Nat.pow_mul];exact Nat.pow_lt_pow_right (by decide) (by omega))

theorem log_anchor_room (hn : 6 ≤ n) : 2^n+33 ≤ (2:ℕ)^(n+1) := by
  rw [Nat.pow_succ,Nat.mul_two]
  exact Nat.add_le_add_left ((show 33 ≤ 2^6 by decide).trans
    (Nat.pow_le_pow_right (by decide) hn)) _

theorem log_anchor_fixed (hl : 1024 ≤ L) :
    ∃ A B, Anchor A B (2^(8*L)) (2^(2097152*L)) (2^4097) (2^(2^(3*L/4))) := by
  have h₀ : 0 < 2 := by decide
  have hb := log_anchor_room (n:=4096) (by decide)
  norm_num only [show (4096:ℕ)+1=4097 by rfl] at hb
  apply log_anchor (show 0 < 2*L by omega) (even_two_mul L) le_rfl hb
    (Nat.pow_le_pow_right h₀ (by omega : L/2 ≤ 2*L))
    (Nat.pow_le_pow_right h₀ (by omega : 1 ≤ 8*L))
    (Nat.pow_le_pow_right h₀ (by omega)) _ (log_anchor_height hl) (log_anchor_many hl)
  exact (log_anchor_height hl).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.log_anchor
#print axioms A211384Rounding.LastFall.log_anchor_height
#print axioms A211384Rounding.LastFall.log_anchor_many
#print axioms A211384Rounding.LastFall.log_anchor_fixed
#print axioms A211384Rounding.LastFall.log_anchor_room
