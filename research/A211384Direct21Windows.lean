import A211384Direct21Record
import A211384GreedyBlock

/-!
# Two growth tests at a bad step

Let kp be the odd member of the adjacent pair, and p=2j+1 prime.
All tests use only values at indices below the bad step. The first
test concerns a(kp−1) or a(kp), and the second concerns half
that index. When both tests
hold the earlier doubling quotient loses every common factor with
a(k), unless it was already coprime to a(k).
-/

namespace A211384Direct21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}


variable {j m e w : ℕ}

private theorem steady (hp : a p=a (p-1)+1)
    (hk : 0<k) (hp' : 1<p) (hw : a (k*p)≤a (k*(p-1))+w)
    (hb : mult k (p-1)≤a p) (hw' : w≤a p) :
    mult k (p-1)=mult k p := by
  have h₀ := increasing (Nat.mul_lt_mul_of_pos_left (show p-1<p by omega) hk)
  rw [mult_eq k p,mult_eq k (p-1)] at hw h₀
  have h₁ := Nat.mul_le_mul_left (mult k (p-1)) (show a (p-1)+1=a p from hp.symm).le
  rw [mul_add,mul_one] at h₁
  have h₂ : mult k (p-1)*a p=mult k (p-1)*a (p-1)+mult k (p-1) := by
    rw [hp,mul_add,mul_one]
  have h₃ := hk.trans_le (mult_lower (show 0<p-1 by omega) k)
  apply le_antisymm
  · by_contra! hh
    have h₄ := Nat.mul_le_mul_right (a p) hh
    rw [Nat.succ_mul] at h₄
    omega
  by_contra! hh
  have h₄ := Nat.mul_le_mul_right (a p) hh
  rw [Nat.succ_mul] at h₄
  omega

theorem endpoint_test (hp : a p=a (p-1)+1) (hk : 0<k)
    (hj : 2≤j) (hd : d*j=p-1) (hd' : 0<d) (hs : k*j<e)
    (hu : a (d*e)+1=a (k*p) ∨ a (d*e)=a (k*p)+1)
    (hw : a (k*p)≤a (k*(p-1))+w) (hb : mult k (p-1)≤a p) (hw' : w≤a p)
    (ht : mult d (k*j)≤a (p-1))
    (hc : mult d (k*j)^2*cost (k*j) (e-k*j) ≤ a (k*(p-1))) :
    Endpoints k p d j e ∧ mult d (k*j)=mult d e := by
  have h₀ := hj.trans (Nat.le_mul_of_pos_left _ hd')
  have h₁ := steady hp hk (by omega) hw hb hw'
  have h₂ : Endpoints k p d j e := ⟨hj,hd',hk,by rw [hd,hp],by rw [hd,h₁],hs,hu⟩
  refine ⟨h₂,?_⟩
  rcases lt_trichotomy (mult d (k*j)) (mult d e) with h|h|h
  · have := h₂.top h
    rw [hd] at this
    omega
  · exact h
  have h₃ := cost_bound (hj.trans (Nat.le_mul_of_pos_left _ hk)) (e-k*j)
  rw [Nat.add_sub_of_le hs.le] at h₃
  have h₄ := (h₂.bottom h).trans_le (Nat.mul_le_mul_left _
    (show a e-a (k*j)≤cost (k*j) (e-k*j) by omega))
  rw [←h₂.width.1,mul_left_comm,hd] at h₄
  exact (h₄.not_ge hc).elim

theorem odd_test (hu : Bad (k*p)) (hp : p.Prime) (hk : 3≤k)
    (hj : 2≤j) (hd : 2*j=p-1) (he : 2*e=k*p-1)
    (hb : mult k (p-1)≤a p) (hw : a (k*p-1)+1≤a (k*(p-1))+a p)
    (ht : mult 2 (k*j)≤a (p-1))
    (hc : mult 2 (k*j)^2*cost (k*j) (e-k*j) ≤ a (k*(p-1))) :
    Endpoints k p 2 j e ∧ mult 2 (k*j)=mult 2 e := by
  have h₀ := hu.2.2.2.2
  have h₁ : 2*(k*j)+k=k*p := by rw [mul_left_comm,hd,←Nat.mul_succ];congr 1;omega
  exact endpoint_test (OMA.A211384.prime_increment p (by omega) hp) (by omega)
    hj hd (by decide) (by omega) (.inl (by rw [he,hu.2.2.2.2])) (by omega) hb le_rfl ht hc

theorem even_test (hu : Bad (2*e)) (hp : p.Prime) (hk : 1≤k)
    (hj : 2≤j) (hd : 2*j=p-1) (he : 2*e=k*p+1)
    (hb : mult k (p-1)≤a p) (hw : a (k*p)≤a (k*(p-1))+a p)
    (ht : mult 2 (k*j)≤a (p-1))
    (hc : mult 2 (k*j)^2*cost (k*j) (e-k*j) ≤ a (k*(p-1))) :
    Endpoints k p 2 j e ∧ mult 2 (k*j)=mult 2 e := by
  have h₁ : 2*(k*j)+k=k*p := by rw [mul_left_comm,hd,←Nat.mul_succ];congr 1;omega
  have h₂ : a (2*e)=a (k*p)+1 := by rw [hu.2.2.2.2,he,Nat.add_sub_cancel]
  exact endpoint_test (OMA.A211384.prime_increment p (by omega) hp) hk hj hd (by decide)
    (by omega) (.inr h₂) hw hb le_rfl ht hc

end A211384Direct21
#print axioms A211384Direct21.odd_test
#print axioms A211384Direct21.even_test
