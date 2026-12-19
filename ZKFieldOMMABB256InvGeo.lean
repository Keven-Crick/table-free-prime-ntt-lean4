/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 table-free 256-point prime-field / circle-group NTT module.
-/
import ZKFieldOMMABB256InvDefs

namespace ZKFieldOMMABB256Inv

open ZKFieldOMMA

theorem geo256 : ∀ d : Fin 256,
    (sum256 (fun k => pow256 ((d.val * k.val) % 256))) % pBBInt =
      if d.val = 0 then 256 % pBBInt else 0 := by
  decide +kernel

end ZKFieldOMMABB256Inv
