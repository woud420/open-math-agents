import A211384LowIntersection

/-!
# Low primes outside the whole left endpoint

Set X=a(p), Y=a(p−1), A=a(p²), B=A−1, C=a(p(p−1))=XYL.
Write A−C=X(Yw+1), B−C=Y(Xw+1). The product of the low primes
outside XY inherited from C divides gcd(L,(Yw+1)(Xw+1)). In a short
interval none are inherited. The mass outside C then keeps the full
lower bound. In a wide interval the same argument separates inherited
primes, new primes of A, and new primes of B.
-/

namespace A211384LowMass
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research Finset

set_option maxHeartbeats 1400000
set_option exponentiation.threshold 400

theorem extend {T S L k : ℕ} (hs : 0 < S) (hl : 0 < L) :
    mass T S k = (mass T S k).gcd L * mass T (S*L) k := by
  have ht : (light T S k).filter (fun i => ¬i ∣ L) = light T (S*L) k := by
    ext r
    constructor
    · intro h
      obtain ⟨hr,hno⟩ := mem_filter.mp h
      obtain ⟨hp,_,ho,hk⟩ := mem hs hr
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp hr).1).1,
        fun h' => hno ((hp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors h')).resolve_left ho)⟩,hk⟩
    intro hr
    obtain ⟨_,_,ho,hk⟩ := mem (Nat.mul_pos hs hl) hr
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp
      (mem_filter.mp hr).1).1,fun h => ho (dvd_mul_of_dvd_left
        (Nat.dvd_of_mem_primeFactors h) _)⟩,hk⟩,fun h => ho (dvd_mul_of_dvd_right h _)⟩
  have h₀ := Finset.prod_filter_mul_prod_filter_not (light T S k) (· ∣ L) (fun i => i)
  rw [ht] at h₀
  have hm : (mass T S k).gcd L = ∏ r ∈ (light T S k).filter (· ∣ L), r := by
    let v := (light T S k).filter (· ∣ L)
    have hd : (∏ i ∈ v, i) ∣ L := by
      apply dvd_trans _ (Nat.prod_primeFactors_dvd L)
      apply Finset.prod_dvd_prod_of_subset
      intro r hmem
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hmem
      exact Nat.mem_primeFactors.mpr ⟨(mem hs h₁).1,h₂,hl.ne'⟩
    have hc : L.Coprime (mass T (S*L) k) := by
      apply Nat.coprime_of_dvd
      intro r hp hd hv
      exact (mem (Nat.mul_pos hs hl) (light_of_dvd hp hv)).2.2.1 (dvd_mul_of_dvd_right hd _)
    have he : mass T S k = (∏ i ∈ v, i)*mass T (S*L) k := h₀.symm
    conv_lhs => rw [he]
    apply Nat.dvd_antisymm
    · exact (hc.of_dvd_left (Nat.gcd_dvd_right ..)).dvd_of_dvd_mul_right (Nat.gcd_dvd_left ..)
    exact Nat.dvd_gcd (dvd_mul_right ..) hd
  rw [hm]
  exact h₀.symm

theorem inherits {T S L W D k : ℕ} (hs : 0 < S)
    (h : T = S*(L*W+D)) :
    Nat.gcd (mass T S k) L ∣ Nat.gcd L D := by
  have hc : (mass T S k).Coprime S := by
    apply Nat.coprime_of_dvd
    intro r hp hd
    exact (mem hs (light_of_dvd hp hd)).2.2.1
  have hd := mass_self T S k
  conv_rhs at hd => rw [h]
  have hd' := hc.dvd_of_dvd_mul_left hd
  have hg : Nat.gcd (mass T S k) L ∣ L := Nat.gcd_dvd_right ..
  exact Nat.dvd_gcd hg ((Nat.dvd_add_right
    (dvd_mul_of_dvd_left hg W)).mp ((Nat.gcd_dvd_left ..).trans hd'))

theorem inherited {A B X Y L w k : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (ha : A = X*(Y*(L+w)+1)) (hb : B = Y*(X*(L+w)+1)) :
    (mass (A*B) (X*Y) k).gcd L ∣ Nat.gcd L ((Y*w+1)*(X*w+1)) := by
  apply inherits (W:=X*Y*L+2*X*Y*w+X+Y) (Nat.mul_pos hx hy)
  rw [ha,hb]
  ring

theorem short {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hw : a (p^2) = a (p*(p-1))+a p) :
    mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) k =
      mass (a (p^2)*a (p^2-1)) (a (p*(p-1))) k := by
  obtain ⟨L,w,hL,hC,hB,hW,hA⟩ := A211384SquareInterval.decomposition hp hp3 hu
  have hx := positive p hp.pos
  have hy := positive (p-1) (by omega)
  have hw' : w = 0 := by
    rw [mul_add,mul_one] at hW
    by_contra! h
    have := Nat.mul_pos hx (Nat.mul_pos hy (Nat.pos_of_ne_zero h))
    omega
  have hi := inherited (k:=k) hx hy hA hB
  rw [hw',mul_zero,mul_zero,zero_add,one_mul,Nat.gcd_one_right] at hi
  conv_lhs => rw [extend (Nat.mul_pos hx hy) hL,Nat.eq_one_of_dvd_one hi,one_mul]
  rw [hC,← mul_assoc,mul_comm (a (p-1))]


theorem outside_pair {A B S k : ℕ} (hs : 0 < S) (hb : 0 < B) (hu : A = B+1) :
    mass (A*B) S k = mass A S k * mass B S k := by
  have h := outside_eq (k:=k) (show 0 < A by omega) hb (show 0 < 1 by omega)
    hs (one_mul A).symm hu
  simpa only [one_mul] using h

theorem fresh_bound {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1)
    (h : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) k ^ 100) :
    let A := a (p^2)
    let B := a (p^2-1)
    let C := a (p*(p-1))
    let X := a p
    let Y := a (p-1)
    ∃ L w : ℕ, 0 < L ∧ C = X*Y*L ∧ A = C+X*(Y*w+1) ∧
      (A < (mass A C k)^300 ∨ A < (mass B C k)^300 ∨
        (0 < w ∧ A < (Nat.gcd L ((Y*w+1)*(X*w+1)))^300)) := by
  intro A B C X Y
  obtain ⟨L,w,hL,hC,hB,hW,hA⟩ := A211384SquareInterval.decomposition hp hp3 hu
  have hx := positive p hp.pos
  have hy := positive (p-1) (by omega)
  have hp₂ : 9 ≤ p^2 := by nlinarith
  have hb := positive (p^2-1) (by omega)
  have hc : C = X*Y*L := by unfold C X Y; rw [hC]; ring
  have hc' : 0 < C := by rw [hc]; exact Nat.mul_pos (Nat.mul_pos hx hy) hL
  refine ⟨L,w,hL,hc,hW,?_⟩
  have h₀ : A < ((mass (A*B) (X*Y) k).gcd L * (mass A C k * mass B C k))^100 := by
    rw [← outside_pair hc' hb hu,hc,← extend (Nat.mul_pos hx hy) hL]
    exact h
  rcases independent h₀ with h₁|h₁|h₁
  · right; right
    have h₂ : A < (Nat.gcd L ((Y*w+1)*(X*w+1)))^300 :=
      h₁.trans_le (Nat.pow_le_pow_left (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left _ hL) (inherited hx hy hA hB)) _)
    refine ⟨?_,h₂⟩
    by_contra! he
    rw [show w=0 by omega,mul_zero,mul_zero,zero_add,one_mul,Nat.gcd_one_right,one_pow] at h₂
    change a (p^2) < 1 at h₂
    omega
  · exact Or.inl h₁
  exact Or.inr (Or.inl h₁)

theorem short_bound {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hw : a (p^2) = a (p*(p-1))+a p)
    (h : a (p^2) < mass (a (p^2)*a (p^2-1)) (a p*a (p-1)) k ^ 100) :
    a (p^2) < (mass (a (p^2)) (a (p*(p-1))) k)^200 ∨
    a (p^2) < (mass (a (p^2-1)) (a (p*(p-1))) k)^200 := by
  have hp₂ : 9 ≤ p^2 := by nlinarith
  have hc := positive _ (Nat.mul_pos hp.pos (show 0 < p-1 by omega))
  rw [short hp hp3 hu hw,outside_pair hc (positive (p^2-1) (by omega)) hu] at h
  by_contra! hn
  have hh := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  rw [← pow_mul,mul_pow,sq] at hh
  exact hh.not_ge (Nat.mul_le_mul hn.1 hn.2)

end A211384LowMass
