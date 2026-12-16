import A211384MidAPData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.MidAP
set_option maxHeartbeats 70000000
set_option maxRecDepth 25000

theorem sample_6400 : ∀ n : Fin 100,
    passes (9*(6400+n.val)) && passes (10*(6400+n.val)) := by decide +kernel

theorem sample_6500 : ∀ n : Fin 100,
    passes (9*(6500+n.val)) && passes (10*(6500+n.val)) := by decide +kernel

theorem sample_6600 : ∀ n : Fin 100,
    passes (9*(6600+n.val)) && passes (10*(6600+n.val)) := by decide +kernel

theorem sample_6700 : ∀ n : Fin 100,
    passes (9*(6700+n.val)) && passes (10*(6700+n.val)) := by decide +kernel

theorem sample_6800 : ∀ n : Fin 100,
    passes (9*(6800+n.val)) && passes (10*(6800+n.val)) := by decide +kernel

theorem sample_6900 : ∀ n : Fin 100,
    passes (9*(6900+n.val)) && passes (10*(6900+n.val)) := by decide +kernel

theorem sample_7000 : ∀ n : Fin 100,
    passes (9*(7000+n.val)) && passes (10*(7000+n.val)) := by decide +kernel

theorem sample_7100 : ∀ n : Fin 100,
    passes (9*(7100+n.val)) && passes (10*(7100+n.val)) := by decide +kernel

end A211384AP.MidAP
