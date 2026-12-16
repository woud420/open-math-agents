import A211384SuperTripleChartData

/-!
# Multiplying weighted comparisons on the rows of a certificate
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Chart

theorem row_bound (ht : 0<t) (hb : 0<B) (hp : p.Prime) (hq : q.Prime)
    (ho : p≠2 ∨ q≠2) (hd : t≤d) (h₀ : Q p d ≤ B * Q p (q*d)) :
    W t B (p*d)*W t B (q*d) ≤ W t B (p*q*d)*W t B d := by
  have h₁ := Nat.mul_le_mul_right (a (q*d)) (Nat.mul_le_mul_right (a d) h₀)
  rw [mul_Q, mul_right_comm (B*_),mul_assoc B, mul_Q, ←mul_assoc p q] at h₁
  have h₂ := Nat.pow_le_pow_right hb (power_gap hp.two_le hq.two_le ho ht hd)
  unfold W
  calc
    _ = a (p*d)*a (q*d)*B^(p*d/t+q*d/t) := by rw [pow_add]; ring
    _ ≤ B*a (p*q*d)*a d*B^(p*d/t+q*d/t) := Nat.mul_le_mul_right _ h₁
    _ = a (p*q*d)*a d*B^(p*d/t+q*d/t+1) := by rw [pow_succ];ring
    _ ≤ a (p*q*d)*a d*B^(p*q*d/t+d/t) := Nat.mul_le_mul_left _ h₂
    _ = _ := by rw [pow_add];ring


theorem rows_bound (ht : 0<t) (ht' : t≤r) (hb : 0<B) {l : List Row}
    (hs : ∀ u∈l, good p q u)
    (hn : ∀ u∈l, Q u.s (u.k*r) ≤ B * Q u.s (u.u*(u.k*r))) :
    total t B r (l.map (fun u => u.s*u.k)) * total t B r (l.map (fun u => u.u*u.k)) ≤
      total t B r (l.map (fun u => u.s*u.u*u.k)) * total t B r (l.map (fun u => u.k)) := by
  induction l with
  | nil => simp [total]
  | cons u l ih =>
    obtain ⟨hs₀,hu,ho,_,_,hk,_⟩ := hs u List.mem_cons_self
    have h := row_bound ht hb hs₀ hu ho (ht'.trans (Nat.le_mul_of_pos_left _ hk))
      (hn u List.mem_cons_self)
    have h₀ := ih (fun v hv => hs v (List.mem_cons_of_mem _ hv))
      (fun v hv => hn v (List.mem_cons_of_mem _ hv))
    rw [←mul_assoc u.s u.k,←mul_assoc u.u u.k,←mul_assoc (u.s*u.u) u.k] at h
    unfold total at h₀ ⊢
    simp only [List.map_cons,List.prod_cons]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (W t B (u.s*u.u*u.k*r))]
    exact Nat.mul_le_mul h h₀

theorem rows_positive (hr : 0<r) (hb : 0<B) {l : List Row}
    (hs : ∀ u∈l, good p q u) :
    0 < total t B r (l.map (fun u => u.s*u.u*u.k)) * total t B r (l.map (fun u => u.k)) := by
  apply Nat.mul_pos <;> apply List.prod_pos <;> intro n hn <;>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn <;>
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi <;>
    obtain ⟨hs₀,hu₀,_,_,_,hk,_⟩ := hs u hu
  · exact wpos hb (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hs₀.pos hu₀.pos) hk) hr)
  exact wpos hb (Nat.mul_pos hk hr)

end Chart
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Chart.rows_bound
#print axioms SuperGrowth.Triple.Chart.rows_positive
