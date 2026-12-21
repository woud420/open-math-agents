import A211384Track22FiniteReturnBandSplit

/-!
# Excess over the logarithm of the least divisor in one or two dyadic bands
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_band_sum {S : Finset Nat}
    (hp : ∀ r∈S, 2^i≤r ∧ 1<r ∧ ¬2∣r ∧ r∣z)
    (ho : ∀ k<v, ¬ReturnOctave z (2^(i+k+1)) b)
    (hv : v≤2) :
    (i+v)*S.card≤(∑ r∈S, min (Nat.log 2 r) (i+v))+b*(v*(v+1)/2) := by
  have hi (r : Nat) (h : r∈S) := Nat.le_log_of_pow_le (by decide : 1<2) (hp r h).1
  have hb (k : Nat) (hk : k<v) :
      (S.filter (fun r=>Nat.log 2 r=i+k)).card≤b := by
    by_contra! hh
    apply ho k hk
    apply return_octave_sort hh
    intro r hr
    obtain ⟨h,he⟩ := Finset.mem_filter.mp hr
    exact ⟨(hp _ h).2.1,(hp _ h).2.2.1,(hp _ h).2.2.2,he⟩
  have hu : ∀ k<v, (∑ r∈S, (if Nat.log 2 r=i+k then 1 else 0))≤b := by
    intro k hk
    rw [Finset.sum_boole,Nat.cast_id]
    exact hb k hk
  interval_cases v
  · have he := Finset.sum_le_sum (s:=S) (fun r h =>
      show i+0≤min (Nat.log 2 r) (i+0) from le_min (hi r h) le_rfl)
    simpa [Nat.mul_comm i] using he
  · have he := Finset.sum_le_sum (s:=S) (fun r h =>
      show i+1≤min (Nat.log 2 r) (i+1)+(if Nat.log 2 r=i+0 then 1 else 0) from
        by have := hi r h;split <;> omega)
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm S.card,Finset.sum_add_distrib] at he
    have := hu 0 (by decide)
    omega
  have he := Finset.sum_le_sum (s:=S) (fun r h =>
    show i+2≤min (Nat.log 2 r) (i+2)+(if Nat.log 2 r=i+0 then 1 else 0)+
      (if Nat.log 2 r=i+0 then 1 else 0)+(if Nat.log 2 r=i+1 then 1 else 0) from
      by have := hi r h;split_ifs <;> omega)
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm S.card,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_add_distrib] at he
  have := hu 0 (by decide)
  have := hu 1 (by decide)
  omega

theorem return_band_get {S : Finset Nat}
    (hp : ∀ r∈S, 2^i≤r ∧ 1<r ∧ ¬2∣r ∧ r∣z)
    (hh : (∏ r∈S,r)≤z) (hm : m+1=S.card) (hv : v≤2)
    (hc : ReturnBand i (Nat.log 2 z) m v b) :
    ∃ w, ReturnOctave z w b ∧ w≤2^(i+v) := by
  by_contra! hn
  have hw := return_band_sum hp (fun k hk hk' =>Nat.not_lt_of_ge
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : i+k+1≤ i+v))
    (hn _ hk')) hv
  have hi : 2^(∑ r∈S, min (Nat.log 2 r) (i+v))≤∏ r∈S, r := by
    rw [←Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro r hr
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (min_le_left ..))
      (Nat.pow_log_le_self _ (by have := (hp r hr).2.1;omega))
  have := Nat.le_log_of_pow_le (by decide : 1<2) (Nat.le_trans hi hh)
  rw [←hm,Nat.add_mul,Nat.mul_succ i] at hw
  have := hc.1
  omega

end A211384Rounding
#print axioms A211384Rounding.return_band_sum
#print axioms A211384Rounding.return_band_get
