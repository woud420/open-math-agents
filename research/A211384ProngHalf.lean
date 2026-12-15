import A211384ProngDrop

/-!
# A jump in the half interval without any power assumptions

At a bad prime square, choose j=(p−1)/2, b=pj, e=b+j, X=a(p),
Y=X−1=KF with F=a(j), and C=a(p(p−1))=YXc.  If the upper
doubling quotient v equals the lower one then v divides c gcd(K,H+1).
Otherwise either B−C>a(e) or some n in (b,e] has H M(n)>F².
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

theorem limits {p j c : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hc : a (p*(p-1))=a (p-1)*(a p*c)) :
    let b := p*j
    let e := b+j
    let u := mult 2 b
    let v := mult 2 e
    let K := mult 2 j
    let H := scale p
    a j*a p≤a b ∧ u∣K*c ∧ v≤K*H ∧
      (u=v → v∣K.gcd (H+1)*c) := by
  intro b e u v K H
  have h₀ : 0<j := by omega
  have h₁ := pos _ h₀
  have h₂ : a (p-1)=K*a j := by rw [hj];exact mult_eq ..
  have h₃ := OMA.A211384.prime_increment p hp₀ hp
  have h₄ : (a j).Coprime (a p) := by
    apply Nat.Coprime.of_dvd_left (term_dvd (show j∣p-1 by rw [hj];exact dvd_mul_left ..))
    rw [h₃];simp
  have h₅ : a j*a p∣a b :=
    h₄.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_left ..)) (term_dvd (dvd_mul_right ..))
  have h₆ := Nat.le_of_dvd (pos b (Nat.mul_pos hp.pos h₀)) h₅
  obtain ⟨hb,he,_⟩ := half_indices hp₀ hj
  have h₇ : u∣K*c := by
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos h₁ (pos _ hp.pos))
    rw [show K*c*(a j*a p)=K*a j*(a p*c) by ring,←h₂,←hc,←hb,mult_eq 2 (p*j)]
    exact mul_dvd_mul dvd_rfl h₅
  have h₈ : v*(a j*a p)<K*a j*(a p*H+1) := by
    rw [←h₂,←(scale_eq hp hp₀ hu).2,←he,mult_eq 2 (p*j+j)]
    have hv : 0<v := lt_of_lt_of_le (by decide) (mult_lower (by omega : 0<p*j+j) 2)
    exact Nat.mul_lt_mul_of_pos_left (h₆.trans_lt (increasing (by unfold b;omega))) hv
  have h₉ : v*a p<K*(a p*H+1) := by
    rw [mul_left_comm,mul_comm K (a j),mul_assoc (a j) K] at h₈
    exact Nat.lt_of_mul_lt_mul_left h₈
  have h₁₀ : v≤K*H := by
    have h₁₁ := Nat.le_mul_of_pos_right K h₁
    by_contra! h
    have h₁₂ := Nat.mul_le_mul_right (a p) (show K*H+1≤v by omega)
    rw [mul_add,mul_one,mul_comm (a p) H,←mul_assoc] at h₉
    rw [add_mul,one_mul] at h₁₂
    omega
  refine ⟨h₆,h₇,h₁₀,fun h => ?_⟩
  rw [h] at h₇
  have h₁₁ : v∣(H+1)*c := by
    have h₁₂ : v∣(a p*H+1)*c := dvd_mul_of_dvd_left (top_dvd hp hp₀ hu hj) c
    rw [h₃,h₂,add_mul (K*a j) 1,one_mul,add_assoc,add_mul,
      show K*a j*H*c=K*c*(a j*H) by ring] at h₁₂
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h₇ _)).mp h₁₂
  simpa only [Nat.gcd_mul_right] using Nat.dvd_gcd h₇ h₁₁

theorem half_jump {p j c : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hc : a (p*(p-1))=a (p-1)*(a p*c)) :
    let b := p*j
    let e := b+j
    let u := mult 2 b
    let v := mult 2 e
    let K := mult 2 j
    let H := scale p
    (u=v ∧ v∣K.gcd (H+1)*c) ∨
      a (p*(p-1))+a e<a (p^2-1) ∨
      ∃ n, b<n ∧ n≤e ∧ v<mult 2 (n-1) ∧
        a j^2<H*(a n-a (n-1)) ∧ a j^2<H*M n ∧ a n≤v*M n ∧
        (∀ t, n≤t → t≤e → mult 2 t=v) := by
  intro b e u v K H
  obtain ⟨h₀,_,h₁,h₂⟩ := limits hp hp₀ hu hj hc
  by_cases h : u=v
  · exact .inl ⟨h,h₂ h⟩
  right
  have h₃ : 3≤b := hp₀.trans (Nat.le_mul_of_pos_right p (by omega : 0<j))
  rcases change h₃ (show b≤e by unfold e;omega) rfl h with h'|⟨n,hn,hn',h₄,h₅,_,h₆,h₇⟩
  · left
    obtain ⟨hb,he,_⟩ := half_indices hp₀ hj
    rw [←hb,←he]
    exact h'
  have h₈ : a (p-1)=K*a j := by rw [hj];exact mult_eq ..
  have h₉ := increasing (show p-1<p by omega)
  have h₁₀ : K*a j^2<a j*a p := by
    rw [sq,←mul_assoc,←h₈,mul_comm (a j)]
    exact Nat.mul_lt_mul_of_pos_right h₉ (pos _ (by omega))
  have h₁₁ := increasing.monotone (show b≤n-1 by omega)
  have h₁₂ : a j^2<H*(a n-a (n-1)) := by
    have h₁₃ := Nat.mul_le_mul_right (a n-a (n-1)) h₁
    rw [mul_assoc] at h₁₃
    apply Nat.lt_of_mul_lt_mul_left (a:=K)
    exact h₁₀.trans_le (h₀.trans (h₁₁.trans
      ((Nat.le_add_right _ 2).trans (h₅.trans h₁₃))))
  exact .inr ⟨n,hn,hn',h₄,h₁₂,h₁₂.trans_le (Nat.mul_le_mul_left H (greedy n (by omega))),h₆,h₇⟩

#print axioms limits
#print axioms half_jump
end A211384Prong
