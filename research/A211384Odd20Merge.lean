import A211384Odd20Cover

namespace A211384Odd20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 500

set_option maxRecDepth 120000
variable {d p q r t k x y z i u v m n : ℕ}


private def lim : ℕ := 97301577764381948734868316916891200

private theorem divisor (hi : 0< i) (hu : i≤82) : i ∣ lim :=
  (by decide +kernel : ∀ y : Fin 83, 0<y.val → y.val ∣ lim) ⟨i,by omega⟩ hi

theorem nearby (hb : ¬BinaryLoss (2*d)) (hk : 1<k) (ho : ¬2∣k)
    (hx : 2*k≤x) (hd : x+2*k<d) (hm : 9*m≤2*mult 2 k) :
    m*a x < a (2*d) := by
  let i := x/k
  have h₀ : k*i ≤ x := Nat.mul_div_le _ _
  have h₁ : x < k*(i+1) := Nat.lt_mul_div_succ x (by omega)
  have h₂ : 2≤ i := (Nat.le_div_iff_mul_le (by omega : 0<k)).mpr hx
  rw [mul_add,mul_one] at h₁
  have ht : ∃ t, 1<t ∧ ¬2∣t ∧ x<k*t ∧ k*t<d := by
    by_cases h : 2∣i
    · exact ⟨i+1,by omega,by omega,by rw [mul_add,mul_one];omega,by rw [mul_add,mul_one];omega⟩
    exact ⟨i+2,by omega,by omega,by rw [mul_add,mul_two];omega,by rw [mul_add,mul_two];omega⟩
  obtain ⟨t,ht,ho',ha,hb'⟩ := ht
  have h₃ := binary_bound hk ht ho ho' hb' hb
  have h₄ := (Nat.mul_le_mul_left (mult 2 k) (mult_lower (show 0<t by omega) 2)).trans h₃
  rw [mul_comm _ 2] at h₄
  have h₅ : m≤ mult 2 (k*t) := by omega
  have h₆ := Nat.mul_le_mul h₅ (increasing ha).le
  rw [←mult_eq] at h₆
  exact h₆.trans_lt (increasing (Nat.mul_lt_mul_of_pos_left hb' (by decide)))

/-- Both terms divide the same bounded quantity. For a large deletion
use the term at twice the probe. Otherwise charge its doubling quotient. -/
theorem bundle (hb : ¬BinaryLoss (2*d)) (hd : 8≤d)
    (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hp : p∈d.primeFactors) (hp' : 3≤p) :
    ∃ z : ℕ, 0<z ∧ a (strideHalf p*(d/p))∣z ∧ a (2*(d/p))∣z ∧ lim*z<M d := by
  have hn := low_double (by omega) hv
  let x := d/p
  let w := strideHalf p*x
  have hx : 0<x := row_pos hp
  have h₁ := Nat.mul_le_mul_right x
    (show 2*strideHalf p+1≤p by
      have := (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd
      unfold strideHalf;omega)
  rw [Nat.add_mul,one_mul,mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)] at h₁
  change 2*w+x≤d at h₁
  have h₂ := Nat.mul_le_mul_right x (show p≤3*strideHalf p by unfold strideHalf;omega)
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp),mul_assoc] at h₂
  change d≤3*w at h₂
  have h₃ : a (2*d)≤4*M d := by
    rw [mult_eq 2 d,hv]
    rcases (drop_two hd hv hw).2.1 with h|h <;> omega
  by_cases h : 270002<x
  · have h₄ := nearby hb (by decide : 1<135001) (by decide)
      (by omega : 2*135001≤2*w) (by omega) (m:=4*lim) (by have := seed135;unfold lim;omega)
    rw [mul_assoc] at h₄
    exact ⟨a (2*w),pos _ (by omega),term_dvd (dvd_mul_left ..),
      term_dvd (Nat.mul_dvd_mul_left _ (dvd_mul_left ..)),by omega⟩
  let y := max w 1200002
  have hg : w≤y ∧ 1200002≤y ∧ y+1200002<d := by unfold y;omega
  have h₄ := cap202 hx (by omega)
  have h₅ := nearby hb (by decide : 1<600001) (by decide)
    (by omega : 2*600001≤y) (by omega) (m:=4*lim*mult 2 x)
    (by have := seed600;unfold lim;omega)
  have h₆ := (Nat.mul_le_mul_left _ (increasing.monotone hg.1)).trans_lt h₅
  rw [mul_assoc,mul_assoc] at h₆
  refine ⟨mult 2 x*a w,Nat.mul_pos ((by decide : 0<2).trans_le (mult_lower hx 2))
    (pos _ (by omega)),dvd_mul_left ..,?_,by omega⟩
  rw [mult_eq 2 (d/p)]
  exact Nat.mul_dvd_mul_left _ (term_dvd (dvd_mul_left ..))


theorem together (hb : ¬BinaryLoss (2*d)) (hd : 8≤d)
    (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hp : p∈d.primeFactors) (hp' : 3≤p) :
    ∃ r i : ℕ, r.Prime ∧ ∀ q∈d.primeFactors, (a (d/q)).factorization r=(M d).factorization r →
      p≠q ∧ Transfer d p q r i ∧ r^i∣shared d p q ∧ 82<r^i := by
  obtain ⟨z,hx,hprobe,hdouble,hs⟩ := bundle hb hd hv hw hp hp'
  have hm := modulus_pos (show 3≤d by omega)
  have hc : 0<lim := by decide
  have h₀ : ¬M d∣lim*z := fun ht => hs.not_ge (Nat.le_of_dvd (Nat.mul_pos hc hx) ht)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at h₀
  push Not at h₀
  obtain ⟨r,j,hr,hj,hj'⟩ := h₀
  have h₁ := (hr.pow_dvd_iff_le_factorization hm.ne').mp hj
  have h₂ := (hr.pow_dvd_iff_le_factorization (Nat.mul_pos hc hx).ne').not.mp hj'
  rw [Nat.factorization_mul hc.ne' hx.ne',Finsupp.add_apply] at h₂
  let i := (M d).factorization r-z.factorization r
  have hi : ¬r^i∣lim := by
    rw [hr.pow_dvd_iff_le_factorization hc.ne']
    unfold i
    omega
  have hu : 82<r^i := lt_of_not_ge (fun hle => hi (divisor (pow_pos hr.pos _) hle))
  refine ⟨r,i,hr,?_⟩
  intro q hq hq'
  have hy := pos _ (row_pos hq)
  have hr₀ := (hr.pow_dvd_iff_le_factorization (missing_pos z hy).ne').mpr
    (show i≤(missing (a (d/q)) z).factorization r by rw [val_missing hy hx,hq'])
  have h₃ (b : ℕ) (hz : b∣z) : r^i∣missing (a (d/q)) b :=
    hr₀.trans ((lift_iff hy).mp (((lift_iff hy).mpr (dvd_refl _)).trans
      (Nat.mul_dvd_mul_right hz _)))
  have h₄ := (h₃ _ hdouble).trans (shared_dvd hp hq)
  have hs' : p≠q := by
    rintro rfl
    have h₅ := (h₃ (a (d/p)) ((term_dvd (dvd_mul_left ..)).trans hdouble))
    rw [missing,Nat.gcd_self,Nat.div_self hy] at h₅
    have := Nat.le_of_dvd (by decide : 0<1) h₅
    omega
  have ht : a (2*d) ∣ 4*M d := by
    rw [mult_eq 2 d,hv]
    rcases (drop_two (by omega) hv hw).2.1 with hh|hh
    · rw [hh];exact ⟨2,by ring⟩
    rw [hh];exact dvd_of_eq (by ring)
  have h₅ := (term_dvd (Nat.mul_dvd_mul_left 2
    (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)))).trans ht
  have h₆ := (Nat.factorization_le_iff_dvd (pos _ (Nat.mul_pos (by decide : 0<2)
    (row_pos hq))).ne' (Nat.mul_pos (by decide : 0<4) hm).ne').mpr h₅ r
  have h₇ := (by decide : 0<2).trans_le (mult_lower (row_pos hq) 2)
  rw [mult_eq,Nat.factorization_mul h₇.ne' hy.ne',Nat.factorization_mul (by decide : (4:ℕ)≠0)
    hm.ne',Finsupp.add_apply,Finsupp.add_apply,hq'] at h₆
  exact ⟨hs',⟨hp,hq,hs',hr,by omega,h₃ _ hprobe,hq',by omega⟩,h₄,hu⟩

theorem merged_cycle (hb : ¬BinaryLoss (2*d)) (hd : 8≤d)
    (hv : mult 2 d=2) (hw : 2< mult 2 (d-1)) (ho : ¬2∣d) :
    ∃ k f g e, Circuit d k f g e ∧ Set.InjOn g (Set.Iio k) ∧
      ∀ i, (g i)^(e i)∣shared d (f i) (f (i+1)) ∧ 82<(g i)^(e i) := by
  have step (p) (hp : p∈d.primeFactors) := together hb hd hv hw hp
    (by
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      by_contra! h
      exact ho ((show p=2 by omega) ▸ Nat.dvd_of_mem_primeFactors hp))
  obtain ⟨k,f,g,e,h₁,h₂,h₃,h₄,h₅⟩ := loop hd
    (fun p q r i => Transfer d p q r i ∧ r^i∣shared d p q ∧ 82<r^i) step
  exact ⟨k,f,g,e,⟨h₁,h₂,h₃,fun i => (h₅ i).1,fun i => (h₅ i).1.next (h₅ (i+1)).1⟩,
    h₄,fun i => (h₅ i).2⟩

end A211384Odd20
#print axioms A211384Odd20.together
#print axioms A211384Odd20.merged_cycle
