import A211384Track22FiniteGreedyOriginParallelRow

/-!
# The total column ratio has to overcome the size of the previous term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originBoard (p : Nat) (l : Finset Nat) := l.biUnion (originRows p)

theorem origin_board_all (hp : IsPrime p) (hz : 0<z) :
    originBoard p (originCaps p z)=(originRows p z).erase z := by
  ext j
  rw [originBoard,Finset.mem_biUnion,Finset.mem_erase]
  constructor
  · rintro ⟨i,hi,hj⟩
    obtain ⟨⟨hi,_⟩,hh⟩ := (origin_caps_iff hz).mp hi
    exact ⟨(lt_of_le_of_lt (Nat.le_of_dvd hi.1 ((origin_rows_iff hi.1).mp hj).1)
      hi.2.1).ne,origin_rows_child hz hi.2.2 hh hp hj⟩
  rintro ⟨he,hj⟩
  obtain ⟨hd,hn⟩ := (origin_rows_iff hz).mp hj
  exact origin_cap_above hz ⟨origin_rows_pos hj,Nat.lt_of_le_of_ne (Nat.le_of_dvd hz hd) he,hd⟩ hn

theorem Peak.origin_board_total (h : Peak p p z) (hm : OriginLaminar (p*p*z) b)
    (hb : 0<b) (he : a (p*z)=modulus (p*z)) (hh : a (z-1)<2*(slots p p z+1))
    (hw : 4*originToll p z b*w≤a (z-1)) :
    w * ∏ j∈originBoard p (originCaps p z),originHigh b p j <
      ∏ j∈originBoard p (originCaps p z),originLow b p j := by
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz := Nat.zero_lt_of_lt h.base
  have ht := Nat.mul_pos hp' hz
  have hu := Nat.mul_pos (Nat.mul_pos hp' hp') hz
  have hd : p*z∣p*p*z := by rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..
  have h₁ := (hm.stem hb hp hz hd).2
  have h₂ := (hm.stem hb hp ht (dvd_of_eq (Nat.mul_assoc p p z).symm)).1
  have h₃ := origin_level_mono hb (Nat.le_of_dvd hu hd)
  have h₄ : 0<originStem b p z := Finset.prod_pos fun _ hj=>origin_pure_pos
    (Nat.mul_pos hp' (origin_rows_pos (Finset.mem_erase.mp hj).2)) _
  have hv := le_trans (Nat.le_of_dvd (Nat.mul_pos h₄ (Nat.pow_pos hb)) h₁)
    (Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_right hb (Nat.le_succ _)) h₃))
  have hk := pitch_pos hp.large ht
  have hx := le_trans (Nat.le_of_dvd (Nat.mul_pos hk (Nat.pow_pos hb)) h₂) (Nat.mul_le_mul_left _ h₃)
  have hg : Q p z=K p z := by rw [Q,K,he]
  have hl := lt_of_le_of_lt (Nat.mul_le_mul_right _ hw)
    (lt_of_lt_of_le (h.origin_parallel_slots hh) (Nat.mul_le_mul_left 4 (le_trans hg.le hv)))
  rw [origin_board_all hp hz,←origin_parallel_stem hp hz]
  change w*originStem b p (p*z)<originStem b p z
  apply Nat.lt_of_mul_lt_mul_left (a:=4*originLevel p z b)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx))
  rw [originToll,pow_two] at hl
  convert hl using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_board_total
