import A211384ABCPellDivABC

/-!
# Linear forms on a fixed Pell curve

The height lower bound excludes the singular choices of the linear
form by factoring the quadratic after a change of coordinates.
The discriminant identity then yields the radical estimate.
-/

namespace A211384ABC.DivGap
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2500000
set_option exponentiation.threshold 120000000

variable {a b c u v m n t P Q Y : ℤ} {M H : ℕ}

private theorem shape (hm : 100≤M) (ha : a.natAbs≤M) (hb : b.natAbs≤M)
    (hc : c.natAbs≤M) (hm₁ : m.natAbs≤M) (hn₁ : n.natAbs≤M) :
    (b*m-2*a*n).natAbs ≤ 3*M^2 ∧
    (a*n^2-b*m*n+c*m^2).natAbs ≤ M^4 ∧
    (b^2-4*a*c).natAbs ≤ M^8 := by
  refine ⟨?_,?_,?_⟩
  · apply (Int.natAbs_sub_le ..).trans
    simp only [Int.natAbs_mul]
    norm_num
    calc
      _ ≤ M*M+2*M*M := by gcongr
      _ = _ := by ring
  · apply (Int.natAbs_add_le ..).trans
    apply (Nat.add_le_add_right (Int.natAbs_sub_le ..) _).trans
    simp only [Int.natAbs_mul,Int.natAbs_pow]
    calc
      _ ≤ M*M^2+M*M*M+M*M^2 := by gcongr
      _ = 3*M^3 := by ring
      _ ≤ _ := by rw [pow_succ' M 3];gcongr;omega
  apply (Int.natAbs_sub_le ..).trans
  simp only [Int.natAbs_mul,Int.natAbs_pow]
  norm_num
  calc
    _ ≤ M^2+4*M*M := by gcongr
    _ = 5*M^2 := by ring
    _ ≤ M^3 := by rw [pow_succ' M 2];gcongr;omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)



private theorem limit (hm : 100≤M) (hm' : M^100000≤H)
    (huv : H≤M*(u.natAbs^2+v.natAbs^2))
    (hu : u.natAbs≤M^6) (hv : v.natAbs≤M^6) : False := by
  have h : H ≤ M^14 := calc
    _ ≤ M*((M^6)^2+(M^6)^2) := by
      apply huv.trans
      gcongr
    _ = 2*M^13 := by ring
    _ ≤ M^14 := by rw [pow_succ' M 13];gcongr;omega
  exact (Nat.pow_lt_pow_right (show 1<M by omega) (by decide : 14<100000)).not_ge (hm'.trans h)

private theorem avoid (hm : 100≤M) (hm' : M^100000≤H)
    (ha : a≠0) (ha' : a.natAbs≤M) (hm₁ : m.natAbs≤M) (hn₁ : n.natAbs≤M)
    (huv : H≤M*(u.natAbs^2+v.natAbs^2)) (hQ : Q = a*u^2+b*u*v+c*v^2)
    (hq : 0<Q.natAbs) (hq' : Q.natAbs ≤ M) (h₀ : m≠0 ∨ n≠0) (hΔ : b^2-4*a*c≠0) :
    a*n^2-b*m*n+c*m^2 ≠ 0 := by
  intro h
  have hm₀ : m≠0 := by
    intro he
    apply mul_ne_zero ha (pow_ne_zero 2 (h₀.resolve_left (not_not.mpr he)))
    simpa [he] using h
  let R := b*m-2*a*n
  have hr₀ : R ≠ 0 := by
    have he : R^2=(b^2-4*a*c)*m^2 := by
      unfold R
      linear_combination 4*a*h
    intro h₁
    exact mul_ne_zero hΔ (pow_ne_zero 2 hm₀) (by rw [←he,h₁];simp)
  let Y := m*u+n*v
  let T := a*Y+R*v
  have he : Y*T=m^2*Q := by
    unfold T Y R
    rw [hQ]
    linear_combination -v^2*h
  have h₁ : 0<Y.natAbs*T.natAbs := by
    rw [←Int.natAbs_mul,he,Int.natAbs_mul,Int.natAbs_pow]
    exact Nat.mul_pos (pow_pos (Int.natAbs_pos.mpr hm₀) _) hq
  have h₂ : Y.natAbs*T.natAbs≤M^3 := by
    rw [←Int.natAbs_mul,he,Int.natAbs_mul,Int.natAbs_pow,pow_succ M 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hm₁ _) hq'
  have hy := (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left h₁)).trans h₂
  have ht := (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right h₁)).trans h₂
  have hv₁ : v.natAbs ≤ M^3+M*M^3 := calc
    _ ≤ (R*v).natAbs := by rw [Int.natAbs_mul]; exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hr₀)
    _ = (T-a*Y).natAbs := by rw [show T-a*Y=R*v by unfold T;ring]
    _ ≤ T.natAbs+(a*Y).natAbs := Int.natAbs_sub_le ..
    _ ≤ M^3+M*M^3 := by rw [Int.natAbs_mul];gcongr
  have hv : v.natAbs ≤ M^5 := calc
    _ ≤ M^3+M*M^3 := hv₁
    _ = (1+M)*M^3 := by ring
    _ ≤ M^5 := by rw [show M^5=M^2*M^3 by ring];gcongr;nlinarith
  have hu : u.natAbs ≤ M^6 := by
    calc
      _ ≤ (m*u).natAbs := by rw [Int.natAbs_mul];exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hm₀)
      _ = (Y-n*v).natAbs := by rw [show Y-n*v=m*u by unfold Y;ring]
      _ ≤ Y.natAbs+(n*v).natAbs := Int.natAbs_sub_le ..
      _ ≤ M^3+M*(M^3+M*M^3) := by rw [Int.natAbs_mul];gcongr
      _ = (1+M+M^2)*M^3 := by ring
      _ ≤ M^6 := by
        rw [show M^6=M^3*M^3 by ring]
        apply Nat.mul_le_mul_right
        have := Nat.mul_le_mul_right (M^2) (by omega : 3 ≤ M)
        nlinarith
  exact limit hm hm' huv hu (hv.trans (Nat.pow_le_pow_right (by omega) (by decide)))


private theorem recover {G T w : ℤ} {W : ℕ}
    (hm : 100≤M) (hp : P≠0) (hy : Y.natAbs≤W) (hg : G.natAbs≤M^4*W)
    (ht : T.natAbs ≤ 3*M^2) (hn : n.natAbs ≤ M)
    (he : 2*P*w = T*Y-n*G) : w.natAbs ≤ M^6*W := by
  calc
    _ ≤ (2*P*w).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (mul_ne_zero (by decide) hp))
    _ ≤ (T*Y).natAbs+(n*G).natAbs := by rw [he];exact Int.natAbs_sub_le ..
    _ ≤ 3*M^2*W+M*(M^4*W) := by rw [Int.natAbs_mul,Int.natAbs_mul];gcongr
    _ ≤ M^5*W+M*(M^4*W) := by
      have h : 3*M^2≤M^5 := by
        rw [show M^5=M^3*M^2 by ring]
        exact Nat.mul_le_mul_right _ (le_trans (by omega : 3≤M) (Nat.le_self_pow (by decide) M))
      gcongr
    _ = 2*M^5*W := by ring
    _ ≤ M^6*W := by rw [pow_succ' M 5];gcongr;omega

theorem pell_linear {a b c u v m n : ℤ} {H M : ℕ}
    (hm : 100≤M) (hm' : M^100000≤H)
    (hη : (heightThreshold (1/1000):ℝ) ≤ L H / 10)
    (ha : a≠0) (ha' : a.natAbs≤M) (hb : b.natAbs≤M) (hc : c.natAbs≤M)
    (hm₁ : m.natAbs≤M) (hn₁ : n.natAbs≤M) (huv : H≤M*(u.natAbs^2+v.natAbs^2))
    (hq : 0<(a*u^2+b*u*v+c*v^2).natAbs) (hq' : (a*u^2+b*u*v+c*v^2).natAbs ≤ M)
    (h₀ : m≠0 ∨ n≠0) (hΔ : b^2-4*a*c≠0) :
    let Y := (m*u+n*v).natAbs
    H≤M^40*Y^2 ∧ 4*L (radical Y)>3*L Y := by
  let Q := a*u^2+b*u*v+c*v^2
  let P := a*n^2-b*m*n+c*m^2
  let Y := m*u+n*v
  let G := (b*m-2*a*n)*u+(2*c*m-b*n)*v
  let W := Y.natAbs+1
  have hp : P≠0 := avoid hm hm' ha ha' hm₁ hn₁ huv rfl hq hq' h₀ hΔ
  have he : G^2 = (b^2-4*a*c)*Y^2+4*P*Q := by unfold G Y P Q;ring
  obtain ⟨ht,hp',hδ⟩ := shape hm ha' hb hc hm₁ hn₁
  have hs : (2*c*m-b*n).natAbs≤3*M^2 := by
    have h := (shape hm hc hb ha' hn₁ hm₁).1
    rwa [←Int.natAbs_neg,neg_sub]
  have hb' : (4*P*Q).natAbs≤M^8 := calc
    _ ≤ 4*M^4*M := by
      rw [Int.natAbs_mul,Int.natAbs_mul]
      change 4*P.natAbs*Q.natAbs ≤ _
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hp') hq'
    _ = 4*M^5 := by ring
    _ ≤ M^8 := by
      rw [show M^8=M^3*M^5 by ring]
      exact Nat.mul_le_mul_right _ (le_trans (by omega : 4≤M) (Nat.le_self_pow (by decide) M))
  have hg : G.natAbs≤M^4*W := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [←Int.natAbs_pow,he,mul_pow,←pow_mul]
    apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_pow]
    apply (Nat.add_le_add (Nat.mul_le_mul_right _ hδ) hb').trans
    rw [←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by change Y.natAbs^2+1 ≤ (Y.natAbs+1)^2;nlinarith only [Nat.zero_le Y.natAbs])
  have hu := recover (w:=u) hm hp (show Y.natAbs ≤ W from Nat.le_succ _) hg hs hn₁
    (by unfold G Y P;ring)
  have hv := recover (w:=v) hm hp (show Y.natAbs ≤ W from Nat.le_succ _) hg
    (show (-(b*m-2*a*n)).natAbs≤3*M^2 by rwa [Int.natAbs_neg])
    (show (-m).natAbs≤M by rwa [Int.natAbs_neg]) (by unfold G Y P;ring)
  have hy : Y≠0 := by
    intro hy
    have hw : W=1 := by simp [W,hy]
    rw [hw,mul_one] at hu hv
    exact limit hm hm' huv hu hv
  have hy' : W ≤ M*Y.natAbs := by
    have h := Int.natAbs_pos.mpr hy
    exact le_trans (by unfold W;omega : W≤2*Y.natAbs) (Nat.mul_le_mul_right _ (by omega))
  have hy'' : H≤M^40*Y.natAbs^2 := calc
    _ ≤ M*((M^6*W)^2+(M^6*W)^2) := huv.trans (by gcongr)
    _ ≤ M*((M^6*(M*Y.natAbs))^2+(M^6*(M*Y.natAbs))^2) := by gcongr
    _ = 2*M^15*Y.natAbs^2 := by ring
    _ ≤ M^40*Y.natAbs^2 := by
      rw [show M^40=M^25*M^15 by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (le_trans (by omega : 2≤M) (Nat.le_self_pow (by decide) M)))
  exact ⟨hy'',pell_abc hm hm' hη
    (mul_ne_zero (mul_ne_zero (by decide) hp) (Int.natAbs_pos.mp hq)) hy hδ hb' hy'' he hΔ⟩

end A211384ABC.DivGap

#print axioms A211384ABC.DivGap.pell_linear
