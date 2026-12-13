import Mathlib.Tactic

/-!
# A linear form against a binary cubic at primitive arguments

Expand m³F in powers of ℓ=mu+nv. At the first nonzero coefficient,
the gcd of ℓ with the remaining factor divides that coefficient times
a small power of m, since u and v are coprime. If the constant
coefficient is nonzero, expanding in both directions avoids losing m³.
-/

namespace A211384ABC.CubicSplit
set_option maxHeartbeats 1500000

def cubic (A B C D u v : ℤ) := A*u^3+B*u^2*v+C*u*v^2+D*v^3

variable {A B C D u v m n L F G R : ℤ} {M : ℕ}

private theorem gcd_scale {d : ℕ} (he : m^3*F=L^d*G)
    (h : Nat.gcd L.natAbs G.natAbs ∣ R.natAbs) :
    Nat.gcd (L.natAbs^6) F.natAbs ∣ R.natAbs^6 * L.natAbs^d := by
  have h₁ : F.natAbs ∣ L.natAbs^d*G.natAbs := by
    have h₁ := Int.natAbs_dvd_natAbs.mpr (show F ∣ L^d*G by rw [←he];exact dvd_mul_left ..)
    rwa [Int.natAbs_mul,Int.natAbs_pow] at h₁
  let N := Nat.gcd (L.natAbs^6) F.natAbs
  have h₂ : N ∣ Nat.gcd (L.natAbs^d*L.natAbs^6) (L.natAbs^d*G.natAbs^6) :=
    Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _)
      ((Nat.gcd_dvd_right ..).trans (h₁.trans
        (Nat.mul_dvd_mul dvd_rfl (dvd_pow_self _ (by decide)))))
  rw [Nat.gcd_mul_left,Nat.pow_gcd_pow] at h₂
  rw [mul_comm]
  exact h₂.trans (Nat.mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd h _))

private theorem gcd_lead {k : ℕ} (hco : IsCoprime u v) (hl : L=m*u+n*v)
    (hg : L ∣ G-R*v^k) : Nat.gcd L.natAbs G.natAbs ∣ (R*m^k).natAbs := by
  let d := (Nat.gcd L.natAbs G.natAbs : ℤ)
  have hd : d ∣ L :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..))
  have he : d ∣ G :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..))
  have hv : d ∣ R*v^k := (dvd_sub_right he).mp (hd.trans hg)
  have hv' : d ∣ R*m^k*v^k := by rw [mul_right_comm];exact dvd_mul_of_dvd_left hv _
  have hu : d ∣ R*m^k*u^k := by
    have h₁ : d ∣ m*u - (-n*v) := by rw [neg_mul,sub_neg_eq_add,←hl];exact hd
    have h₂ : d ∣ (m*u)^k - (-n*v)^k := h₁.trans (sub_dvd_pow_sub_pow ..)
    rw [mul_pow,mul_pow] at h₂
    have h₃ : d ∣ R*((-n)^k*v^k) := by
      rw [mul_left_comm]
      exact dvd_mul_of_dvd_right hv _
    rw [mul_assoc]
    exact (dvd_sub_left h₃).mp (by rw [←mul_sub];exact dvd_mul_of_dvd_right h₂ _)
  obtain ⟨r,s,hs⟩ := (show IsCoprime (u^k) (v^k) from hco.pow)
  have h₀ : d ∣ R*m^k := by
    rw [←mul_one (R*m^k),←hs,mul_add,mul_left_comm _ r,mul_left_comm _ s]
    exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv' _)
  exact Int.natAbs_dvd_natAbs.mpr h₀

private theorem pack {d k t : ℕ} (hco : IsCoprime u v) (hl : L=m*u+n*v)
    (he : m^3*F=L^d*G) (hg : L ∣ G-R*v^k) (hr : R≠0) (hm : m≠0)
    (hM : 100≤M) (hm' : m.natAbs≤M) (hr' : R.natAbs≤M^t) (hkt : t+k≤6) :
    ∃ J : ℕ, 0<J ∧ J≤M^40 ∧ (0<d → L.natAbs ∣ J*F.natAbs) ∧
      Nat.gcd (L.natAbs^6) F.natAbs ∣ J*L.natAbs^d := by
  have hm₀ := Int.natAbs_pos.mpr hm
  have hr₀ := Int.natAbs_pos.mpr hr
  have h₁ := gcd_scale he (gcd_lead hco hl hg)
  rw [Int.natAbs_mul,Int.natAbs_pow] at h₁
  refine ⟨m.natAbs^3 * (R.natAbs*m.natAbs^k)^6,by positivity,?_,?_,?_⟩
  · apply (Nat.mul_le_mul (Nat.pow_le_pow_left hm' 3)
      (Nat.pow_le_pow_left (Nat.mul_le_mul hr' (Nat.pow_le_pow_left hm' k)) 6)).trans
    rw [←pow_add,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · intro hd
    have h₂ : L ∣ m^3*F := by rw [he];exact dvd_mul_of_dvd_left (dvd_pow_self _ hd.ne') _
    have h₃ := Int.natAbs_dvd_natAbs.mpr h₂
    rw [Int.natAbs_mul,Int.natAbs_pow] at h₃
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left h₃ _
  rw [mul_assoc]
  exact dvd_mul_of_dvd_right h₁ _


private theorem gcd_nonroot (hco : IsCoprime u v) (hl : L=m*u+n*v)
    (hF : F=cubic A B C D u v) (hR : R=cubic A B C D (-n) m) :
    Nat.gcd L.natAbs F.natAbs ∣ R.natAbs := by
  let d := (Nat.gcd L.natAbs F.natAbs : ℤ)
  have hd : d ∣ L :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..))
  have he : d ∣ F :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..))
  have hv : d ∣ R*v^3 := by
    have hh : m^3*F = R*v^3 + L*(A*(m^2*u^2-m*n*u*v+n^2*v^2)
        +B*m*v*(m*u-n*v)+C*m^2*v^2) := by rw [hF,hR,hl];unfold cubic;ring
    exact (dvd_add_left (dvd_mul_of_dvd_left hd _)).mp (by rw [←hh];exact dvd_mul_of_dvd_right he _)
  have hu : d ∣ R*u^3 := by
    have hh : -n^3*F = R*u^3 + L*(-D*(m^2*u^2-m*n*u*v+n^2*v^2)
        +C*n*u*(m*u-n*v)-B*n^2*u^2) := by rw [hF,hR,hl];unfold cubic;ring
    exact (dvd_add_left (dvd_mul_of_dvd_left hd _)).mp (by rw [←hh];exact dvd_mul_of_dvd_right he _)
  obtain ⟨r,s,hs⟩ := (show IsCoprime (u^3) (v^3) from hco.pow)
  have h₀ : d ∣ R := by
    rw [←mul_one R,←hs,mul_add,mul_left_comm _ r,mul_left_comm _ s]
    exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
  exact Int.natAbs_dvd_natAbs.mpr h₀

private theorem sizes (hM : 100≤M)
    (ha : A.natAbs≤M) (hb : B.natAbs≤M) (hc : C.natAbs≤M) (hd : D.natAbs≤M)
    (hm : m.natAbs≤M) (hn : n.natAbs≤M) :
    (cubic A B C D (-n) m).natAbs≤M^5 ∧
      (3*A*n^2-2*B*m*n+C*m^2).natAbs≤M^4 ∧ (B*m-3*A*n).natAbs≤M^3 := by
  refine ⟨?_,?_,?_⟩
  · unfold cubic
    apply (Int.natAbs_add_le ..).trans
    apply (Nat.add_le_add_right (Int.natAbs_add_le ..) _).trans
    apply (Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le ..) _) _).trans
    simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_pow]
    calc
      _ ≤ M*M^3+M*M^2*M+M*M*M^2+M*M^3 := by gcongr
      _ = 4*M^4 := by ring
      _ ≤ _ := by rw [pow_succ' M 4];gcongr;omega
  · apply (Int.natAbs_add_le ..).trans
    apply (Nat.add_le_add_right (Int.natAbs_sub_le ..) _).trans
    simp only [Int.natAbs_mul,Int.natAbs_pow]
    norm_num
    calc
      _ ≤ 3*M*M^2+2*M*M*M+M*M^2 := by gcongr
      _ = 6*M^3 := by ring
      _ ≤ _ := by rw [pow_succ' M 3];gcongr;omega
  apply (Int.natAbs_sub_le ..).trans
  simp only [Int.natAbs_mul]
  norm_num
  calc
    _ ≤ M*M+3*M*M := by gcongr
    _ = 4*M^2 := by ring
    _ ≤ _ := by rw [pow_succ' M 2];gcongr;omega

private theorem main (hco : IsCoprime u v) (hF : F=cubic A B C D u v)
    (hl : L=m*u+n*v) (hf : F ≠ 0) (hm₀ : m≠0)
    (hM : 100≤M) (ha : A.natAbs≤M) (hb : B.natAbs≤M) (hc : C.natAbs≤M)
    (hd : D.natAbs≤M) (hm : m.natAbs≤M) (hn : n.natAbs≤M) :
    ∃ d J : ℕ, d≤3 ∧ 0<J ∧ J≤M^40 ∧
      (cubic A B C D (-n) m=0 → L.natAbs ∣ J*F.natAbs) ∧
      Nat.gcd (L.natAbs^6) F.natAbs ∣ J*L.natAbs^d ∧
      (cubic A B C D (-n) m≠0 → d=0) ∧
      (d=3 → B*m=3*A*n ∧ 3*A*n^2-2*B*m*n+C*m^2=0 ∧ A≠0) := by
  let R := cubic A B C D (-n) m
  let S := 3*A*n^2-2*B*m*n+C*m^2
  let T := B*m-3*A*n
  obtain ⟨hr,hs,ht⟩ := sizes hM ha hb hc hd hm hn
  have h₀ : m^3*F = R*v^3 + L*(S*v^2 + L*(T*v + L*A)) := by
    rw [hF,hl]
    unfold R S T cubic
    ring
  by_cases hr₀ : R≠0
  · have h₁ : Nat.gcd L.natAbs F.natAbs ∣ R.natAbs :=
      gcd_nonroot hco hl hF rfl
    have h₂ := Nat.gcd_dvd_gcd_of_dvd_right (L.natAbs^6)
      (dvd_pow_self F.natAbs (by decide : 6≠0))
    rw [Nat.pow_gcd_pow] at h₂
    refine ⟨0,R.natAbs^6,by decide,pow_pos (Int.natAbs_pos.mpr hr₀) _,?_,
      fun h => (hr₀ h).elim,?_,fun _ => rfl,by omega⟩
    · apply (Nat.pow_le_pow_left hr 6).trans
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_zero,mul_one]
    exact h₂.trans (pow_dvd_pow_of_dvd h₁ 6)
  have he : m^3*F = L*(S*v^2 + L*(T*v + L*A)) := by
    rw [h₀,not_not.mp hr₀,zero_mul,zero_add]
  by_cases hs₀ : S≠0
  · obtain ⟨J,hj,hj',h₁,h₂⟩ := pack hco hl (by rw [pow_one];exact he :
      m^3*F=L^1*(S*v^2 + L*(T*v + L*A))) (by rw [add_sub_cancel_left];exact dvd_mul_right .. :
        L ∣ (S*v^2 + L*(T*v + L*A))-S*v^2) hs₀ hm₀ hM hm hs (by decide)
    exact ⟨1,J,by decide,hj,hj',fun _ => h₁ (by decide),h₂,fun h => (hr₀ h).elim,by omega⟩
  have he' : m^3*F = L^2*(T*v + L*A) := by rw [he,not_not.mp hs₀];ring
  by_cases ht₀ : T≠0
  · obtain ⟨J,hj,hj',h₁,h₂⟩ := pack hco hl he'
      (by rw [pow_one,add_sub_cancel_left];exact dvd_mul_right .. :
        L ∣ (T*v + L*A)-T*v^1) ht₀ hm₀ hM hm ht (by decide)
    exact ⟨2,J,by decide,hj,hj',fun _ => h₁ (by decide),h₂,fun h => (hr₀ h).elim,by omega⟩
  have he'' : m^3*F = L^3*A := by rw [he',not_not.mp ht₀];ring
  have ha₀ : A≠0 := by
    intro h
    exact mul_ne_zero (pow_ne_zero _ hm₀) hf (by rw [he'',h,mul_zero])
  obtain ⟨J,hj,hj',h₁,h₂⟩ := pack hco hl he''
    (by simp : L ∣ A-A*v^0) ha₀ hm₀ hM hm (by simpa : A.natAbs ≤ M^1) (by decide)
  exact ⟨3,J,by decide,hj,hj',fun _ => h₁ (by decide),h₂,fun h => (hr₀ h).elim,
    fun _ => ⟨sub_eq_zero.mp (not_not.mp ht₀),not_not.mp hs₀,ha₀⟩⟩


theorem strong {A B C D u v m n : ℤ} {M : ℕ} (hco : IsCoprime u v)
    (hf : cubic A B C D u v ≠ 0) (hl : m*u+n*v ≠ 0) (hM : 100≤M)
    (ha : A.natAbs≤M) (hb : B.natAbs≤M) (hc : C.natAbs≤M) (hd : D.natAbs≤M)
    (hm : m.natAbs≤M) (hn : n.natAbs≤M) :
    ∃ d J : ℕ, d≤3 ∧ 0<J ∧ J≤M^40 ∧
      (cubic A B C D (-n) m=0 → (m*u+n*v).natAbs ∣ J*(cubic A B C D u v).natAbs) ∧
      Nat.gcd ((m*u+n*v).natAbs^6) (cubic A B C D u v).natAbs ∣ J*(m*u+n*v).natAbs^d ∧
      (cubic A B C D (-n) m≠0 → d=0) ∧
      (B=0 → A≠0 → m≠0 → n≠0 → d≤2) ∧ (B=0 → C≠0 → d≤2) := by
  by_cases h : m=0
  · subst m
    have hn₀ : n≠0 := by intro h; apply hl;simp [h]
    have hf' : cubic D C B A v u ≠ 0 := by
      rwa [show cubic D C B A v u = cubic A B C D u v by unfold cubic;ring]
    obtain ⟨d,J,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := main hco.symm rfl rfl hf' hn₀ hM hd hc hb ha hn hm
    have h₈ : cubic D C B A v u = cubic A B C D u v := by unfold cubic;ring
    have h₉ : cubic D C B A (-0) n = -cubic A B C D (-n) 0 := by unfold cubic;ring
    rw [h₈,h₉,neg_eq_zero] at h₄
    rw [h₈] at h₅
    rw [h₉,Ne,neg_eq_zero] at h₆
    rw [add_comm (0*u)]
    refine ⟨d,J,h₁,h₂,h₃,h₄,h₅,h₆,fun _ _ h => (h rfl).elim,?_⟩
    intro _ hc₀
    by_contra! he
    have h₁₀ := (h₇ (by omega)).1
    exact mul_ne_zero hc₀ hn₀ (by rw [h₁₀,mul_zero])
  obtain ⟨d,J,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := main hco rfl rfl hf h hM ha hb hc hd hm hn
  refine ⟨d,J,h₁,h₂,h₃,h₄,h₅,h₆,?_,?_⟩
  · intro hb₀ ha₀ _ hn₀
    by_contra! he
    have h₈ := (h₇ (by omega)).1
    exact mul_ne_zero (mul_ne_zero (by decide : (3:ℤ)≠0) ha₀) hn₀ (by rw [←h₈,hb₀,zero_mul])
  intro hb₀ hc₀
  by_contra! he
  obtain ⟨h₈,h₉,ha₀⟩ := h₇ (by omega)
  have hn₀ : n=0 := by
    exact (mul_eq_zero.mp (show 3*A*n=0 by rw [←h₈,hb₀,zero_mul])).resolve_left
      (mul_ne_zero (by decide : (3:ℤ)≠0) ha₀)
  exact mul_ne_zero hc₀ (pow_ne_zero 2 h) (by simpa [hn₀] using h₉)

theorem bound {A B C D u v m n : ℤ} {M : ℕ} (hco : IsCoprime u v)
    (hf : cubic A B C D u v ≠ 0) (hl : m*u+n*v ≠ 0) (hM : 100≤M)
    (ha : A.natAbs≤M) (hb : B.natAbs≤M) (hc : C.natAbs≤M) (hd : D.natAbs≤M)
    (hm : m.natAbs≤M) (hn : n.natAbs≤M) :
    ∃ d J : ℕ, d≤3 ∧ 0<J ∧ J≤M^40 ∧
      (cubic A B C D (-n) m=0 → (m*u+n*v).natAbs ∣ J*(cubic A B C D u v).natAbs) ∧
      Nat.gcd ((m*u+n*v).natAbs^6) (cubic A B C D u v).natAbs ∣ J*(m*u+n*v).natAbs^d ∧
      (cubic A B C D (-n) m≠0 → d=0) ∧ (B=0 → A≠0 → m≠0 → n≠0 → d≤2) := by
  obtain ⟨d,J,h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := strong hco hf hl hM ha hb hc hd hm hn
  exact ⟨d,J,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end A211384ABC.CubicSplit

#print axioms A211384ABC.CubicSplit.bound
