import A211384Odd20Circuit

namespace A211384Odd20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 500
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


/-- A single nearby odd multiple suffices for the absolute bound. -/
private theorem big : 2^270 ≤ mult 2 416501 := by
  have hm : 2^270*a 416501 ≤ a (2*416501) := by
    rw [←table_eq 416501 (by decide) (by decide),
      ←table_eq (2*416501) (by decide) (by decide)]
    decide +kernel
  rw [mult_eq] at hm
  exact Nat.le_of_mul_le_mul_right hm (pos _ (by decide))

private def limit180 : ℕ :=
  1289494614414635084884678239799219980907919666679843581569982055265585117488000

private theorem up_to (hi : 0< i) (hu : i≤180) : i ∣ limit180 :=
  (by decide +kernel : ∀ y : Fin 181, 0<y.val → y.val ∣ limit180) ⟨i,by omega⟩ hi

theorem large_window (hb : ¬BinaryLoss (2*d)) (hd : 2500000<d)
    (hu : 3*x≤2*d) : 2^267*a x < a (2*d) := by
  let w := 2*d/3
  let y := w/416501
  have hy : 4≤y := by unfold y w;omega
  have ht : ∃ t, 4≤t ∧ ¬2∣t ∧ x<416501*t ∧ 416501*t<d := by
    by_cases h : 2∣y
    · exact ⟨y+1,by omega,by omega,by unfold y w;omega,by unfold y w;omega⟩
    exact ⟨y+2,by omega,by omega,by unfold y w;omega,by unfold y w;omega⟩
  obtain ⟨t,ht,ho,h₁,h₂⟩ := ht
  have h₃ := binary_bound (by decide : 1<416501) (by omega : 1<t) (by decide) ho h₂ hb
  have h₄ := (Nat.mul_le_mul big (mult_lower (show 0<t by omega) 2)).trans h₃
  have h₅ : 2^267≤ mult 2 (416501*t) := by omega
  have h₆ := Nat.mul_le_mul h₅ (increasing h₁).le
  rw [←mult_eq] at h₆
  exact h₆.trans_lt (increasing (Nat.mul_lt_mul_of_pos_left h₂ (by decide)))

structure Pass (d w p q r i : ℕ) : Prop where
  start : p∈d.primeFactors
  finish : q∈d.primeFactors
  different : p≠q
  prime : r.Prime
  size : 180<r^i
  remains : r^i∣missing (a (d/q)) (a (w*(d/p)))
  reaches : (a (d/q)).factorization r=(M d).factorization r
  limited : (mult 2 (d/q)).factorization r≤(4:ℕ).factorization r

theorem Pass.transfer (h : Pass d (strideHalf p) p q r i) : Transfer d p q r i :=
  ⟨h.start,h.finish,h.different,h.prime,by have := h.size;omega,h.remains,h.reaches,h.limited⟩

theorem Pass.common (h : Pass d 2 p q r i) : r^i∣shared d p q :=
  h.remains.trans (shared_dvd h.start h.finish)

theorem route (hb : ¬BinaryLoss (2*d)) (hd : 8≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hp : p∈d.primeFactors) (hu : 0<u) (hu' : 3*u≤2*p) :
    ∃ r i : ℕ, r.Prime ∧ ∀ q∈d.primeFactors, (a (d/q)).factorization r=(M d).factorization r →
      p≠q ∧ Pass d u p q r i := by
  have h₁ := Nat.mul_le_mul_right (d/p) hu'
  rw [mul_assoc,mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)] at h₁
  have h₂ := large_window hb (low_double (by omega) hv) h₁
  have hg := (Nat.mul_le_mul_right _ (by decide : 4*limit180≤2^267)).trans_lt h₂
  obtain ⟨t,ht,_,r,i,hr,hi,hs,_,he,_⟩ := drop_survivor hd hv hw hp hu
    (by decide : 0<limit180) hg
  have hn : 180<r^i := lt_of_not_ge (fun hle => hi (up_to (pow_pos hr.pos _) hle))
  have h₃ := (hr.pow_dvd_iff_le_factorization (missing_pos _ (pos _ (row_pos ht))).ne').mp hs
  rw [val_missing (pos _ (row_pos ht)) (pos _ (Nat.mul_pos hu (row_pos hp))),he] at h₃
  refine ⟨r,i,hr,?_⟩
  intro q hq hq'
  have hy := pos _ (row_pos hq)
  have hh : r^i∣missing (a (d/q)) (a (u*(d/p))) := by
    rw [hr.pow_dvd_iff_le_factorization (missing_pos _ hy).ne',val_missing hy (pos _ (Nat.mul_pos hu (row_pos hp))),hq']
    exact h₃
  have h₄ : p≠q := by
    rintro rfl
    exact hi (hh.trans ((lift_iff hy).mp (dvd_mul_of_dvd_left (term_dvd (dvd_mul_left ..)) _)))
  have hm := modulus_pos (by omega : 3≤d)
  have h₅ : a (2*d)∣4*M d := by
    rw [mult_eq,hv]
    rcases (drop_two hd hv hw).2.1 with hh|hh
    · rw [hh];exact ⟨2,by ring⟩
    rw [hh];exact dvd_of_eq (by ring)
  have h₆ := (term_dvd (Nat.mul_dvd_mul_left 2
    (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)))).trans h₅
  have h₇ := (Nat.factorization_le_iff_dvd (pos _ (Nat.mul_pos (by decide : 0<2)
    (row_pos hq))).ne' (Nat.mul_pos (by decide : 0<4) hm).ne').mpr h₆ r
  have h₈ := (by decide : 0<2).trans_le (mult_lower (row_pos hq) 2)
  rw [mult_eq,Nat.factorization_mul h₈.ne' hy.ne',Nat.factorization_mul (by decide : (4:ℕ)≠0)
    hm.ne',Finsupp.add_apply,Finsupp.add_apply,hq'] at h₇
  exact ⟨h₄,⟨hp,hq,h₄,hr,hn,hh,hq',by omega⟩⟩

theorem broad_cycle (hb : ¬BinaryLoss (2*d)) (hd : 8≤d)
    (hv : mult 2 d=2) (hw : 2< mult 2 (d-1)) :
    ∃ k f g e, Circuit d k f g e ∧ Set.InjOn g (Set.Iio k) ∧
      ∀ i, 180<(g i : ℕ)^(e i) := by
  have step (p) (hp : p∈d.primeFactors) := route hb hd hv hw hp
    (show 0<strideHalf p by unfold strideHalf;omega)
    (by have := (Nat.prime_of_mem_primeFactors hp).two_le;unfold strideHalf;omega)
  obtain ⟨k,f,g,e,h₁,h₂,h₃,h₄,h₅⟩ := loop hd
    (fun p q r i => Pass d (strideHalf p) p q r i) step
  exact ⟨k,f,g,e,⟨h₁,h₂,h₃,fun i => (h₅ i).transfer,fun i =>
    (h₅ i).transfer.next (h₅ (i+1)).transfer⟩,h₄,fun i => (h₅ i).size⟩

theorem shared_cycle (hb : ¬BinaryLoss (2*d)) (hd : 8≤d)
    (hv : mult 2 d=2) (hw : 2< mult 2 (d-1)) (ho : ¬2∣d) :
    ∃ k, ∃ f g e : ℕ → ℕ, 1<k ∧ f k=f 0 ∧ Set.InjOn f (Set.Iio k) ∧
      Set.InjOn g (Set.Iio k) ∧ ∀ i, Pass d 2 (f i) (f (i+1)) (g i) (e i) ∧
        (g i)^(e i)∣shared d (f i) (f (i+1)) := by
  have step (p) (hp : p∈d.primeFactors) := route hb hd hv hw hp
    (show 0<(2:ℕ) by decide)
    (by
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      by_contra! h
      exact ho ((show p=2 by omega) ▸ Nat.dvd_of_mem_primeFactors hp))
  obtain ⟨k,f,g,e,h₁,h₂,h₃,h₄,h₅⟩ := loop hd (Pass d 2) step
  exact ⟨k,f,g,e,h₁,h₂,h₃,h₄,fun i => ⟨h₅ i,(h₅ i).common⟩⟩

end A211384Odd20
#print axioms A211384Odd20.broad_cycle
#print axioms A211384Odd20.shared_cycle
