/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 table-free 256-point prime-field / circle-group NTT module.
-/
import ZKFieldOMMABB256InvDefs

namespace ZKFieldOMMABB256Inv

open ZKFieldOMMA

theorem delta_split : ∀ (i : Fin 256) (n1 n2 : Fin 16),
    (if i = idx n1 n2 then (1 : Int) else 0) =
      (if lo i = n2 then (1 : Int) else 0) * (if hi i = n1 then (1 : Int) else 0) := by
  decide +kernel

end ZKFieldOMMABB256Inv
