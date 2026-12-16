import A211384MidAPData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.MidAP
set_option maxHeartbeats 70000000
set_option maxRecDepth 25000

theorem sample_4000 : ∀ n : Fin 100,
    passes (9*(4000+n.val)) && passes (10*(4000+n.val)) := by decide +kernel

theorem sample_4100 : ∀ n : Fin 100,
    passes (9*(4100+n.val)) && passes (10*(4100+n.val)) := by decide +kernel

theorem sample_4200 : ∀ n : Fin 100,
    passes (9*(4200+n.val)) && passes (10*(4200+n.val)) := by decide +kernel

theorem sample_4300 : ∀ n : Fin 100,
    passes (9*(4300+n.val)) && passes (10*(4300+n.val)) := by decide +kernel

theorem sample_4400 : ∀ n : Fin 100,
    passes (9*(4400+n.val)) && passes (10*(4400+n.val)) := by decide +kernel

theorem sample_4500 : ∀ n : Fin 100,
    passes (9*(4500+n.val)) && passes (10*(4500+n.val)) := by decide +kernel

theorem sample_4600 : ∀ n : Fin 100,
    passes (9*(4600+n.val)) && passes (10*(4600+n.val)) := by decide +kernel

theorem sample_4700 : ∀ n : Fin 100,
    passes (9*(4700+n.val)) && passes (10*(4700+n.val)) := by decide +kernel

end A211384AP.MidAP
