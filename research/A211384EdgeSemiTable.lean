import A211384EdgeSemiGcd
import A211384ScaleLucas

/-!
# Checking small prime factors via earlier prime terms
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

open A211384Global
set_option maxHeartbeats 120000000

private def certs : List Lucas.Witness := [
  (7,3,3,[(2,1),(3,1)]),
  (73,5,7,[(2,3),(3,2)]),
  (937,5,10,[(2,3),(3,2),(13,1)]),
  (14401,11,14,[(2,6),(3,2),(5,2)]),
  (183877,5,18,[(2,2),(3,1),(7,1),(11,1),(199,1)]),
  (1088641,17,21,[(2,7),(3,5),(5,1),(7,1)]),
  (13759201,43,24,[(2,5),(3,3),(5,2),(7,2),(13,1)]),
  (42456961,33,26,[(2,7),(3,6),(5,1),(7,1),(13,1)]),
  (191394001,26,28,[(2,4),(3,2),(5,3),(7,3),(31,1)]),
  (2383045921,17,32,[(2,5),(3,4),(5,1),(183877,1)]),
  (41296306801,11,36,[(2,4),(3,1),(5,2),(7,1),(23,1),(37,1),(53,1),(109,1)]),
  (366168773881,41,39,[(2,3),(3,3),(5,1),(7,2),(13,1),(17,1),(131,1),(239,1)]),
  (6914163110401,11,43,[(2,9),(3,4),(5,2),(7,2),(13,1),(19,2),(29,1)]),
  (21801280410001,17,45,[(2,4),(3,4),(5,4),(7,2),(13,1),(29,1),(31,1),(47,1)]),
  (83676429553891,2,47,[(2,1),(3,1),(5,1),(59,1),(317,1),(491,1),(303731,1)]),
  (2511369371871361,37,52,[(2,7),(3,4),(5,1),(7,2),(11,1),(13,1),(17,2),(47,1),(509,1)]),
  (8427951219916801,21,53,[(2,14),(3,4),(5,2),(11,3),(13,1),(53,1),(277,1)]),
  (56315714856408001,13,56,[(2,6),(3,4),(5,3),(7,2),(41,1),(181,1),(199,1),(1201,1)]),
  (292261396118625649,29,59,[(2,4),(3,2),(11,1),(13,2),(89,1),(277,1),(1013,1),(43717,1)]),
  (2878521996422310787,3,62,[(2,1),(3,5),(17,2),(29,1),(809,1),(859,1),(1016941,1)]),
  (44781436900158806251,2,66,[(2,1),(3,3),(5,5),(13,1),(41,1),(449,1),(479,1),(2314969,1)]),
  (153319363243010907697,5,68,[(2,4),(3,2),(13,1),(17,1),(29,1),(47,1),(541,1),(739,1),(1223,1),(7229,1)]),
  (1445344042264475087071,6,71,[(2,1),(3,3),(5,1),(7,1),(433,1),(727,1),(562897,1),(4315769,1)]),
  (5669332090402780800001,17,73,[(2,10),(3,3),(5,5),(7,2),(11,2),(13,1),(19,1),(23,1),(47,1),(181,1),(229,1)]),
  (29254059828927647558461,6,75,[(2,2),(3,2),(5,1),(7,1),(11,1),(17,1),(19,1),(79,1),(149,1),(421,1),(1951,1),(675877,1)]),
  (24217519,3,25,[(2,1),(3,1),(13,1),(310481,1)]),
  (2262901496990307461799001,22,81,[(2,3),(3,1),(5,3),(7,3),(17,1),(19,1),(37,1),(79,1),(96181,1),(24217519,1)])]

private theorem certs_ok : Lucas.verify [] certs=true := by decide +kernel

private def hint (p : ℕ) : ℕ :=
  if p<17 then 5 else if p<43 then 17 else if p<79 then 43 else
  if p<139 then 79 else if p<193 then 139 else if p<281 then 193 else
  if p<337 then 281 else if p<401 then 337 else if p<557 then 401 else
  if p<733 then 557 else if p<941 then 733 else if p<1171 then 941 else
  if p<1301 then 1171 else if p<1487 then 1301 else if p<1889 then 1487 else
  if p<2129 then 1889 else if p<2393 then 2129 else if p<2609 then 2393 else
  if p<2837 then 2609 else if p<2957 then 2837 else if p<3739 then 2957 else
  if p<4211 then 3739 else if p<4447 then 4211 else if p<5119 then 4447 else
  if p<5471 then 5119 else 5471

private def test (i : ℕ) :=
  let z := hint i
  let v := table5 z
  let x := table5 i
  decide (2 ≤ z ∧ z ≤ i ∧ v ∈ certs.map Prod.fst ∧ x < 34*v ∧
    ∀ g : Fin 34, g.val%6=5 → g.val∣x → x < g.val*v)

private theorem checked_semi :
    ∀ i : Fin 6269, 5 ≤ i.val → A211384GreedyTable.prime i.val=true →
      (table5 i.val).Coprime 6 → test i.val=true := by decide +kernel

theorem lower_table {p q g : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ho : 5 ≤ p) (hl : p < q) (hc : (a p).Coprime 6)
    (hg : g%6=5) (he : a p=g*mult p q) : 6269 ≤ p := by
  by_contra! h
  have hx := table_eq p (by omega) (by omega)
  have h₀ := checked_semi ⟨p,h⟩ ho ((A211384GreedyTable.prime_iff (by omega)).mpr hp)
    (by simpa only [hx])
  change test p=true at h₀
  simp only [test,decide_eq_true_eq] at h₀
  obtain ⟨hi,hj,hw,hb,hh⟩ := h₀
  have hy := table_eq (hint p) (by omega) (by omega)
  have h₁ := Lucas.verify_sound (l:=[]) (by simp [Lucas.Certified]) certs_ok _ hw
  rw [hy] at h₁
  rw [hy,hx] at hb hh
  have h₂ := preceding_floor (d:=p) hi (by omega : 3 ≤ q) hq (by omega) hj h₁
    (j:=1) (by simp)
  rw [pow_one] at h₂
  have h₃ := Nat.mul_le_mul_left g (show a (hint p) ≤ mult p q by omega)
  have h₄ : g < 34 := Nat.lt_of_mul_lt_mul_right (h₃.trans_lt (by omega))
  exact (hh ⟨g,h₄⟩ hg ⟨_,he⟩).not_ge (by simpa only [he] using h₃)

end A211384Edge
#print axioms A211384Edge.lower_table
