import A211384GreedyCancel

/-!
# Dividing the half-index equation by the whole missing factor
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem reduce {d t G c H r : ℕ} (hd : 0<d) (ht : 0<t)
    (hr : 0<r) (hg : 0<G) (hh : 0<H) (hc : c∣G)
    (hrc : r∣c) (hcp : H.Coprime r)
    (he : d*(t*(G*H))=t*(r*(H+1))+c*d^2*H) (h₀ : H∣t*r)
    (hb : d*G*H≤(d+1)*(r*(H+1))) :
    H≤5 ∧ G≤4*r ∧ (4≤H → G=r ∧ c=r) := by
  obtain ⟨C,rfl⟩ := hrc
  obtain ⟨g,hg'⟩ := (dvd_mul_right r C).trans hc
  rw [hg'] at hg hc he hb
  have hcg := Nat.dvd_of_mul_dvd_mul_left hr hc
  have he' : d*(t*(g*H))=t*(H+1)+C*d^2*H := by
    apply Nat.eq_of_mul_eq_mul_left hr
    linear_combination he
  have hb' : d*g*H≤(d+1)*(H+1) := by
    apply Nat.le_of_mul_le_mul_left _ hr
    linear_combination hb
  have ht' := hcp.dvd_of_dvd_mul_right h₀
  have hg₀ := Nat.pos_of_mul_pos_left hg
  have hg₁ : g≤4 := by
    by_contra! hn
    have h₁ := Nat.mul_le_mul_right H (Nat.mul_le_mul_left d (show 5≤g by omega))
    have h₂ := Nat.mul_le_mul (show d+1≤2*d by omega) (show H+1≤2*H by omega)
    nlinarith only [hb',h₁,h₂,Nat.mul_pos hd hh]
  refine ⟨?_,by rw [hg',mul_comm 4];gcongr,?_⟩
  · rcases le_or_gt 4 H with h|h
    · have hG := small hg₀ hd ht h hcg he' ht' hb'
      have hu := uniform hd ht (by decide : 0<1) hg₀ hcg (Nat.coprime_one_right _)
        (by simpa using he') (by simpa using ht')
      rw [hG,mul_one,one_mul] at hu
      rcases hu with hu|hu
      · omega
      have := hu.1
      norm_num at this
      omega
    omega
  intro h
  have hG := small hg₀ hd ht h hcg he' ht' hb'
  rw [hG] at hcg
  rw [hg',hG,Nat.eq_one_of_dvd_one hcg,mul_one]
  exact ⟨rfl,rfl⟩

#print axioms reduce
end A211384Greedy
