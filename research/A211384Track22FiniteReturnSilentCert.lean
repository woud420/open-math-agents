import A211384Track22FiniteReturnSilent

/-!
# Parity certificates for possible omissions from the doubling row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def returnSilentSheet (f : Nat → Nat) : Prop :=
  (List.range 181).all (fun r=>decide (
    Nat.Prime r → 2<r → (f (r*2)/3)%2 = 1 → (f (r*4)/6)%2 = 1 →
    (r=5 ∨ r=53 ∨ r=61 ∨ r=103 ∨ 167≤r) ∧
      (r<478 → 2∣(f (r*3)/4) ∨ 2∣(f (r*6)/12) ∨ 181≤r) ∧
      (r<172 → 2∣(f (r*5)/7) ∨ 2∣(f (r*10)/21)) ∧
      (r<103 → 2∣(f (r*7)/13) ∨ 2∣(f (r*14)/39) ∨ r=5)
    ))=true

set_option maxRecDepth 50000 in
set_option maxHeartbeats 180000000 in
theorem return_silent_certificate : returnSilentSheet (psget (pscompute 2866)) := by
  unfold returnSilentSheet
  decide +kernel

end A211384Rounding
#print axioms A211384Rounding.return_silent_certificate
