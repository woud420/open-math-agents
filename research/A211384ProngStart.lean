import A211384ProngFall
import A211384ChebPrime

/-!
# A forced large rise before a constant doubling interval at an exact square
-/
namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem start_bound {e n : ℕ} (he : 315000000≤e)
    (h : ∀ t, n≤t → t≤e → ¬t.Prime) : 2*e<3*n := by
  obtain ⟨t,hp,hl,hu⟩ := A211384Cheb.between (show 210000000≤2*e/3 by omega)
  by_contra! hn
  exact h t (by omega) (by omega) hp

theorem exact_drop {p j : ℕ} (hp : p.Prime) (hj₀ : 2≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j) (ha : a (p^2)=a p^2)
    (h : mult 2 (p*j)=mult 2 (p*j+j)) :
    let e := p*j+j
    ∃ n, 8≤n ∧ n≤p*j ∧ 2 < mult 2 (n-1) ∧ (315000000≤e → 2*e<3*n) ∧
      3*a (n-1)<2*a n ∧ (a n=M n ∨ a n=2*M n) ∧
      (∀ r k, Nat.Prime r → n≠r^k) ∧
      (∀ r s, Nat.Prime r → Nat.Prime s → n=r*s → 2∣n) ∧
      (∀ t, n≤t → t≤e → mult 2 t=2 ∧ 3∣a t ∧ ¬t.Prime) := by
  intro e
  have hp₀ : 3≤p := by omega
  have h₀ := OMA.A211384.prime_increment p hp₀ hp
  have hw : a (p*(p-1))+a p=a (p^2) := by
    rw [ha,exact_start hp hp₀ ha,h₀];ring
  obtain ⟨hv,hv',_,ht⟩ := constant hp hp₀ hu hj hw h
  have h₁ := hv.trans (Nat.gcd_dvd_right ..)
  rw [one_scale hp hp₀ hu ha] at h₁
  have h₂ := Nat.le_of_dvd (by decide : 0<1+1) h₁
  have hv₀ : mult 2 e=2 := by unfold e;omega
  have he : 8≤p*j := (show 8≤5*2 by decide).trans (Nat.mul_le_mul (by omega) hj₀)
  obtain ⟨n,hn,hn',hh,hv₁⟩ := entry (show 8≤e by unfold e;omega) hv₀
  have hn₀ : n≤p*j := by
    by_contra! h'
    have := ht (n-1) (by omega) (by unfold e at hn';omega)
    unfold e at hv₀
    omega
  obtain ⟨hg,hM,hr,hs⟩ := drop_two hn (hv₁ n le_rfl hn').1 hh
  exact ⟨n,hn,hn₀,hh,fun hl => start_bound hl (fun t l u => (hv₁ t l u).2.2),
    hg,hM,hr,hs,hv₁⟩

#print axioms start_bound
#print axioms exact_drop
end A211384Prong
