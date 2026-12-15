import A211384GlobalOrbit

/-!
# Applying the residue table for a mixed prime power
-/
namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

theorem orbit_exclude {g p d e k : ℕ} {S D T : List ℕ} {L : List OrbitRow}
    (h : Small131 S D T g) (hc : coversRow S T L=true)
    (hr : (L.all (viableRow T d p))=true)
    (hk : 3≤k) (he : 5000000≤e) (hh : 2∣e) (hs : Smooth 131 e) (hg : (a e).Coprime g)
    (hi : d*p^k+1=e ∨ e+1=d*p^k) : False := by
  obtain ⟨v,hv,u,hu,ht⟩ := even_tail h (by omega) hh hs hg
  rw [hu] at he hi
  exact all_incompatible (k:=k-3) hc hr hv he ht (by rwa [Nat.add_sub_of_le hk])

theorem orbit_witness {g p d e k : ℕ} {S D T : List ℕ} {L : List OrbitRow}
    (h : Small131 S D T g) (hc : coversRow S T L=true)
    (hr : (L.all (viableRow T d p))=true)
    (hk : 3≤k) (he : 5000000≤e) (hh : 2∣e) (hs : Smooth 131 e)
    (ha : (a (d*p^k)).Coprime (a e))
    (hi : d*p^k+1=e ∨ e+1=d*p^k)
    (hw : 0<p^3 ∧ p^3≤2500000 ∧ 0<d*p^2 ∧ d*p^2≤2500000 ∧
      g∣(table5 (p^3)).lcm (table5 (d*p^2))) : False := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hw
  rw [table_eq _ h₀ h₁,table_eq _ h₂ h₃] at h₄
  have hv : g∣a (d*p^k) := h₄.trans (Nat.lcm_dvd
    (term_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ hk) d))
    (term_dvd (Nat.mul_dvd_mul_left d (pow_dvd_pow _ (by omega)))))
  exact orbit_exclude h hc hr hk he hh hs (ha.symm.of_dvd_right hv) hi

#print axioms orbit_witness
end A211384GreedyTable.Fifth
