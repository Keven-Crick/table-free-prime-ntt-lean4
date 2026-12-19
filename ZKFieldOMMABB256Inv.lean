/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 table-free 256-point prime-field / circle-group NTT module.
-/
import ZKFieldOMMABB256InvPowAdd
import ZKFieldOMMABB256InvGeo
import ZKFieldOMMABB256InvDelta

namespace ZKFieldOMMABB256Inv

open ZKFieldOMMA

def iexp (r c : Fin 256) : Nat := (256 - (r.val * c.val) % 256) % 256
def intt256 (r c : Fin 256) : Int := (inv256 * pow256 (iexp r c)) % pBBInt

def dft256 (x : Fin 256 → Int) (k : Fin 256) : Int := (sum256 (fun n => ntt256 k n * x n)) % pBBInt
def idft256 (y : Fin 256 → Int) (i : Fin 256) : Int := (sum256 (fun k => intt256 i k * y k)) % pBBInt

/-! ### Helpers (adapted, with attribution, from private lemmas of ZKFieldOMMA/Radix16NTT.lean) -/

theorem sum16_congr_c {f g : Fin 16 → Int} (h : ∀ i : Fin 16, f i = g i) :
    sum16 f = sum16 g := by
  unfold sum16
  simp only [h]

theorem sum16_mul_left_c (c : Int) (f : Fin 16 → Int) :
    sum16 (fun i => c * f i) = c * sum16 f := by
  unfold sum16; dsimp only
  simp only [Int.mul_add]

theorem sum16_mul_right_c (f : Fin 16 → Int) (c : Int) :
    sum16 (fun i => f i * c) = sum16 f * c := by
  unfold sum16; dsimp only
  simp only [Int.add_mul]

theorem sum16_sum16_swap_c (F : Fin 16 → Fin 16 → Int) :
    sum16 (fun i => sum16 (fun j => F i j)) = sum16 (fun j => sum16 (fun i => F i j)) := by
  unfold sum16; dsimp only; omega

theorem sum16_delta_select_c (i : Fin 16) (x : Fin 16 → Int) :
    sum16 (fun j => (if i = j then (1 : Int) else 0) * x j) = x i := by
  unfold sum16
  rcases i with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => simp
  | _ + 16 => omega

theorem mod_sum16_congr_c (p : Int) (f g : Fin 16 → Int)
    (hfg : ∀ k : Fin 16, f k % p = g k % p) :
    (sum16 f) % p = (sum16 g) % p := by
  unfold sum16
  have h0 := hfg ⟨0, by omega⟩; have h1 := hfg ⟨1, by omega⟩
  have h2 := hfg ⟨2, by omega⟩; have h3 := hfg ⟨3, by omega⟩
  have h4 := hfg ⟨4, by omega⟩; have h5 := hfg ⟨5, by omega⟩
  have h6 := hfg ⟨6, by omega⟩; have h7 := hfg ⟨7, by omega⟩
  have h8 := hfg ⟨8, by omega⟩; have h9 := hfg ⟨9, by omega⟩
  have h10 := hfg ⟨10, by omega⟩; have h11 := hfg ⟨11, by omega⟩
  have h12 := hfg ⟨12, by omega⟩; have h13 := hfg ⟨13, by omega⟩
  have h14 := hfg ⟨14, by omega⟩; have h15 := hfg ⟨15, by omega⟩
  have step : ∀ a b c d : Int, a % p = c % p → b % p = d % p → (a + b) % p = (c + d) % p := by
    intro a b c d hac hbd
    rw [Int.add_emod, hac, hbd, ← Int.add_emod]
  exact step _ _ _ _
    (step _ _ _ _
      (step _ _ _ _
        (step _ _ _ _
          (step _ _ _ _
            (step _ _ _ _
              (step _ _ _ _
                (step _ _ _ _
                  (step _ _ _ _
                    (step _ _ _ _
                      (step _ _ _ _
                        (step _ _ _ _
                          (step _ _ _ _
                            (step _ _ _ _
                              (step _ _ _ _ h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15

/-! ### Modular and Nat helpers (new) -/

theorem mul_emod_inner (a s p : Int) : (a * (s % p)) % p = (a * s) % p := by
  rw [Int.mul_emod a (s % p) p, Int.emod_emod, ← Int.mul_emod a s p]

theorem emod_mul_left_c (a b p : Int) : (a % p * b) % p = (a * b) % p := by
  rw [Int.mul_emod (a % p) b p, Int.emod_emod, ← Int.mul_emod a b p]

theorem term_mul_congr {s d p : Int} (xv : Int) (h : s % p = d) : (s * xv) % p = (d * xv) % p := by
  rw [Int.mul_emod s xv p, h, mul_emod_inner]

theorem exp_combine (i j k : Nat) (hi : i < 256) :
    ((256 - (i * k) % 256) % 256 + (k * j) % 256) % 256 = (((j + 256 - i) % 256) * k) % 256 := by
  rw [Nat.mul_mod ((j + 256 - i) % 256) k 256, Nat.mod_mod, ← Nat.mul_mod (j + 256 - i) k 256,
    Nat.sub_mul, Nat.add_mul, Nat.mul_comm k j]
  have h : i * k ≤ 256 * k := Nat.mul_le_mul_right k (Nat.le_of_lt hi)
  generalize i * k = a at h ⊢
  generalize j * k = b
  omega

/-! ### sum256 algebra -/

theorem sum256_congr {f g : Fin 256 → Int} (h : ∀ n : Fin 256, f n = g n) : sum256 f = sum256 g := by
  unfold sum256
  apply sum16_congr_c; intro n2
  apply sum16_congr_c; intro n1
  exact h _

theorem mod_sum256_congr (p : Int) (f g : Fin 256 → Int) (h : ∀ n : Fin 256, f n % p = g n % p) :
    (sum256 f) % p = (sum256 g) % p := by
  unfold sum256
  apply mod_sum16_congr_c; intro n2
  apply mod_sum16_congr_c; intro n1
  exact h _

theorem sum256_mul_left (c : Int) (f : Fin 256 → Int) : sum256 (fun k => c * f k) = c * sum256 f := by
  unfold sum256
  rw [← sum16_mul_left_c]
  apply sum16_congr_c; intro n2
  exact sum16_mul_left_c c _

theorem sum256_mul_right (f : Fin 256 → Int) (c : Int) : sum256 (fun k => f k * c) = sum256 f * c := by
  unfold sum256
  rw [← sum16_mul_right_c]
  apply sum16_congr_c; intro n2
  exact sum16_mul_right_c _ c

theorem sum256_swap (F : Fin 256 → Fin 256 → Int) :
    sum256 (fun k => sum256 (fun n => F k n)) = sum256 (fun n => sum256 (fun k => F k n)) := by
  unfold sum256
  calc sum16 (fun k2 => sum16 (fun k1 => sum16 (fun n2 => sum16 (fun n1 => F (idx k1 k2) (idx n1 n2)))))
      = sum16 (fun k2 => sum16 (fun n2 => sum16 (fun k1 => sum16 (fun n1 => F (idx k1 k2) (idx n1 n2))))) :=
        sum16_congr_c (fun k2 => sum16_sum16_swap_c _)
    _ = sum16 (fun k2 => sum16 (fun n2 => sum16 (fun n1 => sum16 (fun k1 => F (idx k1 k2) (idx n1 n2))))) :=
        sum16_congr_c (fun k2 => sum16_congr_c (fun n2 => sum16_sum16_swap_c _))
    _ = sum16 (fun n2 => sum16 (fun k2 => sum16 (fun n1 => sum16 (fun k1 => F (idx k1 k2) (idx n1 n2))))) :=
        sum16_sum16_swap_c _
    _ = sum16 (fun n2 => sum16 (fun n1 => sum16 (fun k2 => sum16 (fun k1 => F (idx k1 k2) (idx n1 n2))))) :=
        sum16_congr_c (fun n2 => sum16_sum16_swap_c _)

theorem sum256_delta (i : Fin 256) (x : Fin 256 → Int) :
    sum256 (fun n => (if i = n then (1 : Int) else 0) * x n) = x i := by
  unfold sum256
  calc sum16 (fun n2 => sum16 (fun n1 => (if i = idx n1 n2 then (1 : Int) else 0) * x (idx n1 n2)))
      = sum16 (fun n2 => (if lo i = n2 then (1 : Int) else 0) *
          sum16 (fun n1 => (if hi i = n1 then (1 : Int) else 0) * x (idx n1 n2))) := by
        apply sum16_congr_c; intro n2
        rw [← sum16_mul_left_c]
        apply sum16_congr_c; intro n1
        rw [delta_split i n1 n2, Int.mul_assoc]
    _ = sum16 (fun n2 => (if lo i = n2 then (1 : Int) else 0) * x (idx (hi i) n2)) := by
        apply sum16_congr_c; intro n2
        rw [sum16_delta_select_c (hi i) (fun n1 => x (idx n1 n2))]
    _ = x (idx (hi i) (lo i)) := sum16_delta_select_c (lo i) (fun n2 => x (idx (hi i) n2))
    _ = x i := by rw [idx_hi_lo i]

/-! ### Orthogonality and round-trip -/

/-- **Exact 256-point inverse:** `Σ_k intt256(i,k) · ntt256(k,j) ≡ δ_ij (mod p_BB)` for all i, j < 256. -/
theorem bb256_orthogonality : ∀ i j : Fin 256,
    (sum256 (fun k => intt256 i k * ntt256 k j)) % pBBInt = (if i = j then 1 else 0) := by
  intro i j
  have hterm : ∀ k : Fin 256, (intt256 i k * ntt256 k j) % pBBInt =
      (inv256 * pow256 ((((j.val + 256 - i.val) % 256) * k.val) % 256)) % pBBInt := by
    intro k
    have e1lt : iexp i k < 256 := by unfold iexp; exact Nat.mod_lt _ (by decide)
    have e2lt : (k.val * j.val) % 256 < 256 := Nat.mod_lt _ (by decide)
    have hadd : (pow256 (iexp i k) * pow256 ((k.val * j.val) % 256)) % pBBInt =
        pow256 ((iexp i k + (k.val * j.val) % 256) % 256) % pBBInt :=
      pow256_add ⟨iexp i k, e1lt⟩ ⟨(k.val * j.val) % 256, e2lt⟩
    have hexp : (iexp i k + (k.val * j.val) % 256) % 256 =
        (((j.val + 256 - i.val) % 256) * k.val) % 256 :=
      exp_combine i.val j.val k.val i.isLt
    unfold intt256 ntt256
    rw [emod_mul_left_c, Int.mul_assoc,
      ← mul_emod_inner inv256 (pow256 (iexp i k) * pow256 ((k.val * j.val) % 256)) pBBInt,
      hadd, hexp, mul_emod_inner]
  have hg : (sum256 (fun k => pow256 ((((j.val + 256 - i.val) % 256) * k.val) % 256))) % pBBInt =
      if (j.val + 256 - i.val) % 256 = 0 then 256 % pBBInt else 0 :=
    geo256 ⟨(j.val + 256 - i.val) % 256, Nat.mod_lt _ (by decide)⟩
  rw [mod_sum256_congr pBBInt _ _ hterm, sum256_mul_left,
    ← mul_emod_inner inv256 (sum256 (fun k => pow256 ((((j.val + 256 - i.val) % 256) * k.val) % 256))) pBBInt,
    hg]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i = j
  · have h0 : (j.val + 256 - i.val) % 256 = 0 := by rw [h]; omega
    rw [if_pos h0, if_pos h, mul_emod_inner, Int.mul_comm]
    exact inv256_ok
  · have h0 : (j.val + 256 - i.val) % 256 ≠ 0 := by
      intro h1; apply h; apply Fin.ext; omega
    rw [if_neg h0, if_neg h, Int.mul_zero, Int.zero_emod]

/-- **256-point round-trip:** `idft256 (dft256 x) = x` for every canonical input. -/
theorem bb256_roundtrip (x : Fin 256 → Int) (hx : ∀ n : Fin 256, 0 ≤ x n ∧ x n < pBBInt) (i : Fin 256) :
    idft256 (dft256 x) i = x i := by
  unfold idft256 dft256
  calc (sum256 (fun k => intt256 i k * ((sum256 (fun n => ntt256 k n * x n)) % pBBInt))) % pBBInt
      = (sum256 (fun k => intt256 i k * sum256 (fun n => ntt256 k n * x n))) % pBBInt :=
        mod_sum256_congr pBBInt _ _ (fun k => mul_emod_inner _ _ _)
    _ = (sum256 (fun k => sum256 (fun n => intt256 i k * (ntt256 k n * x n)))) % pBBInt :=
        congrArg (· % pBBInt)
          (sum256_congr (fun k => (sum256_mul_left (intt256 i k) (fun n => ntt256 k n * x n)).symm))
    _ = (sum256 (fun n => sum256 (fun k => intt256 i k * (ntt256 k n * x n)))) % pBBInt :=
        congrArg (· % pBBInt) (sum256_swap (fun k n => intt256 i k * (ntt256 k n * x n)))
    _ = (sum256 (fun n => (sum256 (fun k => intt256 i k * ntt256 k n)) * x n)) % pBBInt :=
        congrArg (· % pBBInt)
          (sum256_congr (fun n =>
            (sum256_congr (fun k => (Int.mul_assoc (intt256 i k) (ntt256 k n) (x n)).symm)).trans
              (sum256_mul_right (fun k => intt256 i k * ntt256 k n) (x n))))
    _ = (sum256 (fun n => (if i = n then (1 : Int) else 0) * x n)) % pBBInt :=
        mod_sum256_congr pBBInt _ _ (fun n => term_mul_congr (x n) (bb256_orthogonality i n))
    _ = x i := by
        rw [sum256_delta i x]
        exact Int.emod_eq_of_lt (hx i).1 (hx i).2

end ZKFieldOMMABB256Inv
