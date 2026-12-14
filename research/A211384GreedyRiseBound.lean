import A211384GreedyRiseException

/-!
# The strengthened descent and the growth alternative for all even powers
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem square_or_large {p k : ℕ} (hp : p.Prime) (hp₀ : 41≤p) (hk : 2≤k)
    (hu : Bad (k*p^2)) (hd : p^2-1∣k*p^2-1) :
    (Bad (p^2) ∧ Earlier (k*p^2)) ∨
    37*a p≤(rise k (p^2)-(a (p-1)+a p))^2+1 ∨ special p := by
  rcases rise_square hp (by omega) hk hu hd with h|⟨l,e,hl,hg,hgy,ha,hb,hw,hs,_,he⟩
  · exact .inl h
  exact .inr ((split_at_square hp hp₀ hl hg hgy ha hb hw hs he).imp_right And.left)

theorem cost_square_descent {p k z : ℕ} (hp : p.Prime) (hp₀ : 41≤p) (hk : 2≤k)
    (hu : Bad (k*p^2)) (hd : p^2-1∣k*p^2-1) (hz : z^2+1<37*a p)
    (hs : cost ((k-1)*p^2) (p^2-1)+1 < (a (p-1)+a p+z+1)*a (p^2))
    (he : ¬special p) : Bad (p^2) ∧ Earlier (k*p^2) := by
  have h₀ : 26≤p^2 := by nlinarith
  have h₁ : (k-1)*p^2+p^2=k*p^2 := by
    rw [←Nat.succ_mul,show (k-1).succ=k by omega]
  have h₂ := Nat.le_mul_of_pos_left (p^2) (by omega : 0<k-1)
  have h₃ := greedy_ceiling (by omega : 2≤(k-1)*p^2) (by omega) hu
  rw [show k*p^2-1-(k-1)*p^2=p^2-1 by omega] at h₃
  have h₄ := (rise_facts hk (by omega : 1<p^2)).2.1
  have h₅ := Nat.lt_of_mul_lt_mul_right
    (show rise k (p^2)*a (p^2)<(a (p-1)+a p+z+1)*a (p^2) by omega)
  have h₆ := Nat.pow_le_pow_left (show rise k (p^2)-(a (p-1)+a p)≤z by omega) 2
  exact (square_or_large hp hp₀ hk hu hd).resolve_right (fun h => (h.resolve_right he).not_gt (by omega))

theorem even_strong {p k t z : ℕ} (hp : p.Prime) (hp₀ : 41≤p)
    (hk : 1≤k) (hu : Bad (p^(2*(k+1)))) (hm : ¬Earlier (p^(2*(k+1))))
    (ht : 0<t) (hz : z^2+1≤37*a p) (hs : t^k≤a (p-1)+a p+z) :
    special p ∨ a (p^2)*(a (p^2-1)+t)^k≤a (p^(2*(k+1))) := by
  rw [pow_mul] at hu hm ⊢
  obtain ⟨l,e,hl,hg,hgy,ha,hb,hw,hs',_,he⟩ := tail_root hp (by omega) hk hu hm
  rcases split_at_square hp hp₀ hl hg hgy ha hb hw hs' he with h|h
  · have h₀ : z≤offsets (p^2) (p^2) k-(a (p-1)+a p) := by nlinarith
    have h₁ := Nat.le_mul_of_pos_right (a p) hl
    have hd : p^2-1∣(p^2)^(k+1)-1 := by
      simpa using Nat.pow_sub_one_dvd_pow_sub_one (p^2) (one_dvd (k+1))
    have h₂ := mean_bound (by nlinarith : 2≤p^2) (by nlinarith : 0<p^2) hu hd
      (show (p^2)^k*p^2∣(p^2)^(k+1) by rw [pow_succ (p^2) k]) ht (by omega)
    right
    rwa [←pow_succ] at h₂
  exact Or.inl h.1

#print axioms square_or_large
#print axioms cost_square_descent
#print axioms even_strong
end A211384Greedy
