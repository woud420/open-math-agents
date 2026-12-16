import A211384MidGrid
import A211384Jump17Ratio

/-!
# Telescoping a negative mixed third difference to three prime scales
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

variable {d b s t : ℕ}

noncomputable def F (x : ℕ) := Real.log (a x)
noncomputable def third (x y z d : ℕ) : ℝ :=
  F (x*y*z*d) + F (x*d) + F (y*d) + F (z*d) -
  (F (x*y*d) + F (x*z*d) + F (y*z*d) + F d)

theorem third_rotate (x y z d : ℕ) : third x y z d = third y z x d := by
  unfold third
  rw [show y*z*x=x*y*z by ring,mul_comm y x,mul_comm z x]
  ring

theorem third_split (x u y z d : ℕ) :
    third (x*u) y z d = third x y z (u*d) + third u y z d := by
  unfold third
  rw [show x*u*y*z*d=x*y*z*(u*d) by ring,show x*u*y*d=x*y*(u*d) by ring,
    show x*u*z*d=x*z*(u*d) by ring,show u*y*z*d=y*z*(u*d) by ring,
    mul_assoc x u,show u*y*d=y*(u*d) by ring,show u*z*d=z*(u*d) by ring]
  ring

theorem third_restrict (hx : 0<x) (hd : 0<d)
    (h : third x y z d < 0) :
    ∃ p b, p.Prime ∧ p∣x ∧ 0<b ∧ b∣x*d ∧ p*y*z*b≤x*y*z*d ∧ third p y z b < 0 := by
  induction x using Nat.strong_induction_on generalizing d with
  | h x ih =>
    have h₀ : x≠1 := by
      intro h₀
      rw [h₀,third,one_mul,one_mul,one_mul] at h
      linarith
    obtain ⟨p,hp,u,rfl⟩ := Nat.exists_prime_and_dvd h₀
    have hu := Nat.pos_of_mul_pos_left hx
    have hl := Nat.le_mul_of_pos_left u hp.pos
    rw [third_split p u] at h
    by_cases h₁ : third p y z (u*d) < 0
    · exact ⟨p,u*d,hp,dvd_mul_right ..,Nat.mul_pos hu hd,by rw [mul_assoc];exact dvd_mul_left ..,by ring_nf;exact le_rfl,h₁⟩
    have hu' : u<p*u := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hu
    obtain ⟨q,b,hq,hq',hb,hdv,ht,hs⟩ := ih u hu' hu hd (by linarith)
    exact ⟨q,b,hq,hq'.trans (dvd_mul_left ..),hb,
      hdv.trans (by rw [mul_assoc];exact dvd_mul_left ..),ht.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl))),hs⟩

def ThirdLoss (N : ℕ) : Prop :=
  ∃ p q r d, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧ ¬2∣p ∧ ¬2∣q ∧ ¬2∣r ∧
    p∣support1 ∧ q∣support2 ∧ r∣support3 ∧
    (∃ e, d∣(support1*support2*support3)^e) ∧ 0<d ∧ p*q*r*d<N ∧
    a (p*q*r*d)*a (p*d)*a (q*d)*a (r*d) < a (p*q*d)*a (p*r*d)*a (q*r*d)*a d

theorem F4 (hx : 0<x) (hy : 0<y) (hz : 0<z) (hd : 0<d) :
    Real.log ((a x*a y*a z*a d : ℕ) : ℝ) = F x + F y + F z + F d := by
  have hx' := pos _ hx
  have hy' := pos _ hy
  have hz' := pos _ hz
  have hd' := pos _ hd
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  rfl

theorem third_neg (hx : 0<x) (hy : 0<y) (hz : 0<z) (hd : 0<d) :
    third x y z d < 0 ↔
    a (x*y*z*d)*a (x*d)*a (y*d)*a (z*d) < a (x*y*d)*a (x*z*d)*a (y*z*d)*a d := by
  rw [third,sub_neg,← F4 (by positivity) (by positivity) (by positivity) (by positivity),
    ← F4 (by positivity) (by positivity) (by positivity) hd]
  have hp (k : ℕ) (h : 0<k) : 0<a k := pos k h
  rw [Real.log_lt_log_iff (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (hp _ (by positivity)) (hp _ (by positivity))) (hp _ (by positivity))) (hp _ (by positivity)))
    (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (hp _ (by positivity)) (hp _ (by positivity))) (hp _ (by positivity))) (hp _ hd))]
  exact_mod_cast Iff.rfl


theorem third_balance (ht : ¬ThirdLoss N)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (hx' : ∃ e, x∣support1^e) (hy' : ∃ e, y∣support2^e) (hz' : ∃ e, z∣support3^e)
    (h₁ : ¬2∣x) (h₂ : ¬2∣y) (h₃ : ¬2∣z) (h₀ : x*y*z<N) :
    Balanced x y z := by
  by_contra h
  have hh : third x y z 1 < 0 := by
    apply (third_neg hx hy hz (by decide)).mpr
    rw [mul_one,mul_one,mul_one,mul_one,mul_one,mul_one,mul_one,show a 1=1 by decide,mul_one]
    unfold A211384GrowthTriple.Balanced pairs singles at h
    convert lt_of_not_ge h using 1 <;> first | rfl | ring
  obtain ⟨p,d,hp,hpx,hd,hxd,hl,hpd⟩ := third_restrict hx (by decide : 0<1) hh
  rw [mul_one] at hl
  rw [third_rotate p] at hpd
  obtain ⟨q,b,hq,hqy,hb,hyb,hl',hqb⟩ := third_restrict hy hd hpd
  rw [third_rotate q] at hqb
  obtain ⟨r,c,hr,hrz,hc,hzc,hl'',hrc⟩ := third_restrict hz hb hqb
  have hpq := (hp.coprime_iff_not_dvd.mp (hxy.of_dvd_left hpx))
  have hpr := (hp.coprime_iff_not_dvd.mp (hxz.of_dvd_left hpx))
  have hqr := (hq.coprime_iff_not_dvd.mp (hyz.of_dvd_left hqy))
  obtain ⟨i,hi⟩ := hx'
  obtain ⟨j,hj⟩ := hy'
  obtain ⟨k,hk⟩ := hz'
  have hxyz : c∣x*y*z := by
    rw [mul_one] at hxd
    exact hzc.trans ((mul_dvd_mul_left z (hyb.trans (mul_dvd_mul_left y hxd))).trans
      (by rw [show z*(y*x)=x*y*z by ring]))
  apply ht
  refine ⟨p,q,r,c,hp,hq,hr,fun hh => hpq (hh.symm ▸ hqy),
    fun hh => hpr (hh.symm ▸ hrz),fun hh => hqr (hh.symm ▸ hrz),
    fun h => h₁ (h.trans hpx),fun h => h₂ (h.trans hqy),fun h => h₃ (h.trans hrz),
    hp.dvd_of_dvd_pow (hpx.trans hi),hq.dvd_of_dvd_pow (hqy.trans hj),
    hr.dvd_of_dvd_pow (hrz.trans hk),⟨i+j+k,?_⟩,hc,?_,?_⟩
  · rw [mul_pow,mul_pow]
    exact hxyz.trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (hi.trans (pow_dvd_pow _ (by omega))) (hj.trans (pow_dvd_pow _ (by omega))))
      (hk.trans (pow_dvd_pow _ (by omega))))
  · rw [show y*z*p=p*y*z by ring] at hl'
    rw [show z*p*q=q*z*p by ring,show r*p*q=p*q*r by ring] at hl''
    exact hl''.trans_lt (hl'.trans_lt (hl.trans_lt h₀))
  rw [third_rotate r] at hrc
  exact (third_neg hp.pos hq.pos hr.pos hc).mp hrc

end A211384Short.Mid
#print axioms A211384Short.Mid.third_balance
#print axioms A211384Short.Mid.third_restrict
#print axioms A211384Short.Mid.third_neg
