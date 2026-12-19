import A211384Track22InterpPackCompute

/-!
# Finite doubling and tripling certificates for the induction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def psbounds (f : Nat → Nat) : Prop :=
  571536*f 796 < f 2388 ∧ 571536*f 956 < f 2868 ∧
  37*f 2387 ≤ f 2820 ∧ 37*f 1749 ≤ f 2280 ∧ 36*f 95*f 95 < f 1000 ∧
  (List.range 1140).all (fun i=>decide (96≤i → 37*f i≤f (2*i)))=true ∧
  (List.range 96).all (fun i=>decide (26≤i → f i≤2*f (i-1)))=true ∧
  (List.range 48).all (fun i=>decide (f (2*i)≤21*f i))=true ∧
  (List.range 24).all (fun i=>decide (3≤i → ¬2∣i → f (2*i)≤37*(f (i/2)+i/2)))=true

set_option maxRecDepth 50000 in
set_option maxHeartbeats 180000000 in
theorem pack_certificate :
    0<pscompute 2866 ∧ psbounds (psget (pscompute 2866)) := by
  unfold psbounds
  decide +kernel

end A211384Rounding
#print axioms A211384Rounding.pack_certificate
