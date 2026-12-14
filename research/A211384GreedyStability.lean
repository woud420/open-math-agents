import A211384GreedyResiduals

/-!
# The two adjacent quotients in a short window
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem stable_quotients {d q k : ℕ} (hk : 2≤k) (hd : 3≤d)
    (he : k*d-1=(k-1)*q) (hu : Bad (k*d)) :
    let K := mult k d
    let L := mult k (d-1)
    let U := mult (k-1) (q-1)
    let V := mult (k-1) q
    let G := a d-a (d-1)
    let D := a q-a (q-1)
    window k d≤a d → L*G<a d+k → U*D<a q+k-1 →
    K=L ∧ U=V ∧ L*G=U*D+1 ∧ L.gcd U=1 ∧ G.Coprime D ∧
      a (left k d)=(a (d-1)).lcm (a (q-1)) := by
  intro K L U V G D hw hg hD
  have h₀ : K=L := (unchanged hk hd hu hw (by change L*G≤a d+k-1;omega)).2.1
  obtain ⟨_,_,h₁,h₂,_,h₃,_,h₄⟩ := shared_terms hk hd he hu
  have h₅ := increasing (factor_indices hk (by omega) he).1
  change U*a q+_=V*a q+U*D+1 at h₃
  have h₆ : U=V := by
    rcases lt_trichotomy U V with h|h|h
    · have := h₄ h
      omega
    · exact h
    have h₇ := Nat.mul_le_mul_right (a q) (show V+1≤U by omega)
    rw [add_mul,one_mul] at h₇
    omega
  exact ⟨h₀,h₆,(common_residual hk hd he hu).2 ⟨h₀,h₆⟩⟩

theorem window_escape {d q k : ℕ} (hk : 2≤k) (hd : 3≤d)
    (he : k*d-1=(k-1)*q) (hu : Bad (k*d)) :
    let Y := a (d-1)
    let R := a (q-1)
    let G := a d-Y
    let D := a q-R
    let L := mult k (d-1)
    let U := mult (k-1) (q-1)
    Y.lcm R<a (left k d) ∨ ¬G.Coprime D ∨ L*G≠U*D+1 →
    a d<window k d ∨ a d+k≤L*M d ∨ a q+k-1≤U*M q := by
  intro Y R G D L U h
  by_contra! hn
  have h₀ := (factor_indices hk (by omega) he).1
  have h₁ : G≤M d := greedy d hd
  have h₂ : D≤M q := greedy q (by omega)
  obtain ⟨_,_,h₃,_,h₄,h₅⟩ := stable_quotients hk hd he hu hn.1
    ((Nat.mul_le_mul_left L h₁).trans_lt hn.2.1)
    ((Nat.mul_le_mul_left U h₂).trans_lt hn.2.2)
  rcases h with h|h|h
  · exact h.ne h₅.symm
  · exact h h₄
  exact h h₃

#print axioms stable_quotients
#print axioms window_escape
end A211384Greedy
