import A211384Bit19Sum

/-!
# Reading one point of a run and bounding each word
-/
namespace A211384Bit19
open A211384Short
set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

variable {r : Row} {n m i k f x : ℕ} {L : List Row}

theorem get_word (h : Good r) (n : ℕ) : get r n < word := by
  have hh := h.2.2.2.2.1 ⟨n%480,by omega⟩
  change get r (n%480)<word at hh
  have he : point (n%480)=point n := by unfold point;omega
  unfold get Row.get at *
  rw [he, show (n%480+1)%32=(n+1)%32 by omega] at hh
  exact hh

theorem span_read (h : Good r) (hi : i<k) (hf : k≤f) :
    read word (span r n k f) i = r.item (n+i) := by
  induction f generalizing i k n with
  | zero => omega
  | succ f ih =>
    let u := r.d-n%r.d
    have hd := h.1
    have hu : 0<u := Nat.sub_pos_of_lt (Nat.mod_lt _ hd)
    have same (hi' : i<u) : (n+i)/r.d=n/r.d := by
      have hx : i<r.d := by unfold u at hi';omega
      rw [Nat.add_div hd,Nat.div_eq_of_lt hx,Nat.mod_eq_of_lt hx,if_neg (by unfold u at hi';omega)]
      omega
    rw [span]
    split
    · rename_i hk
      rw [read_pad (get_word h _) hi,Row.item,same (lt_of_lt_of_le hi hk)]
    rename_i hk
    rw [Nat.shiftLeft_eq,pow_mul,←show word=2^680 from rfl]
    by_cases ha : i<u
    · rw [read_run (get_word h _) ha,Row.item,same ha]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp ha)
    rw [read_rest (get_word h _) u j,ih (by omega) (by omega),add_assoc]

theorem read_lt (x i : ℕ) : read base x i < base := by
  rw [read_div]
  exact Nat.mod_lt _ (by decide)

theorem via_words (x i j : ℕ) (hj : j<17) :
    pick (read word x i) j = read base x (17*i+j) := by
  have hw : word = base^17 := by decide
  rw [pick,read_div,read_div,read_div,hw,pow_add,pow_mul,←Nat.div_div_eq_div_mul]
  rw [←Nat.mod_mul_right_div_self,show base^j*base=base^(j+1) by rw [pow_succ],
    Nat.mod_mod_of_dvd _ (pow_dvd_pow base hj)]
  rw [pow_succ base j,Nat.mod_mul_right_div_self]

theorem pack_read (h : clean L) (hl : bias L + totalCap L < base)
    (n j : ℕ) (hj : j<17) : pick (pack n L) j ≤ bias L + totalCap L := by
  obtain ⟨t,rfl⟩ := col_surj hj
  have h₀ := (from_pack h hl n t).trans_le (add_le_add_left (value_bound h n t) _)
  rw [add_comm] at h₀
  exact_mod_cast h₀

end A211384Bit19
#print axioms A211384Bit19.span_read
#print axioms A211384Bit19.via_words
#print axioms A211384Bit19.pack_read
