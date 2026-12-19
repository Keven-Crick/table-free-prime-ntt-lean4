/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 table-free 256-point prime-field / circle-group NTT module.
-/
import ZKFieldOMMAM31C256Geo
import ZKFieldOMMAM31C256Delta

/-!
# Exact inverse for the stated circle DFT over F_p[i], p = 2^31 − 1, 256 points

* `m31c256_orthogonality` (T1): with `ntt(r,c) = ζ^(r c)` and `intt(r,c) = 256⁻¹ · ζ^(-(r c))` (entries reduced mod p),
  `Σ_k intt(i,k) · ntt(k,j) ≡ δ_ij` in `F_p[i]` for all i, j < 256.
* `m31c256_roundtrip` (T2): `idft (dft x) = x` for every canonical complex vector `x ∈ ([0,p-1]²)^256`.
-/

namespace ZKFieldOMMAM31C256

open ZKFieldOMMA

/-! ### The transform -/

def nttRe256 (r c : Fin 256) : Int := (cPowM31 zeta256M31 ((r.val * c.val) % 256)).1
def nttIm256 (r c : Fin 256) : Int := (cPowM31 zeta256M31 ((r.val * c.val) % 256)).2

/-- Exponent of `ζ^(-(r c))`: `(256 - (r c mod 256)) mod 256`. -/
def iexp256 (r c : Fin 256) : Nat := (256 - (r.val * c.val) % 256) % 256

def inttRe256 (r c : Fin 256) : Int := (inv256M31 * (cPowM31 zeta256M31 (iexp256 r c)).1) % pM31Int
def inttIm256 (r c : Fin 256) : Int := (inv256M31 * (cPowM31 zeta256M31 (iexp256 r c)).2) % pM31Int

def dftRe256 (xRe xIm : Fin 256 → Int) (r : Fin 256) : Int :=
  (sum256 (fun c => nttRe256 r c * xRe c - nttIm256 r c * xIm c)) % pM31Int
def dftIm256 (xRe xIm : Fin 256 → Int) (r : Fin 256) : Int :=
  (sum256 (fun c => nttRe256 r c * xIm c + nttIm256 r c * xRe c)) % pM31Int
def idftRe256 (yRe yIm : Fin 256 → Int) (r : Fin 256) : Int :=
  (sum256 (fun c => inttRe256 r c * yRe c - inttIm256 r c * yIm c)) % pM31Int
def idftIm256 (yRe yIm : Fin 256 → Int) (r : Fin 256) : Int :=
  (sum256 (fun c => inttRe256 r c * yIm c + inttIm256 r c * yRe c)) % pM31Int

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

theorem sum256_add (f g : Fin 256 → Int) : sum256 (fun k => f k + g k) = sum256 f + sum256 g := by
  unfold sum256
  rw [← sum16_add_c]
  apply sum16_congr_c; intro n2
  exact sum16_add_c _ _

theorem sum256_sub (f g : Fin 256 → Int) : sum256 (fun k => f k - g k) = sum256 f - sum256 g := by
  unfold sum256
  rw [← sum16_sub_c]
  apply sum16_congr_c; intro n2
  exact sum16_sub_c _ _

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

theorem pull_in256 (a b : Int) (f g : Fin 256 → Int) :
    a * sum256 f - b * sum256 g = sum256 (fun j => a * f j - b * g j) := by
  rw [sum256_sub, sum256_mul_left, sum256_mul_left]

theorem pull_in_add256 (a b : Int) (f g : Fin 256 → Int) :
    a * sum256 f + b * sum256 g = sum256 (fun j => a * f j + b * g j) := by
  rw [sum256_add, sum256_mul_left, sum256_mul_left]

theorem pull_out256 (f g : Fin 256 → Int) (x y : Int) :
    sum256 (fun k => f k * x - g k * y) = sum256 f * x - sum256 g * y := by
  rw [sum256_sub, sum256_mul_right, sum256_mul_right]

theorem pull_out_add256 (f g : Fin 256 → Int) (x y : Int) :
    sum256 (fun k => f k * x + g k * y) = sum256 f * x + sum256 g * y := by
  rw [sum256_add, sum256_mul_right, sum256_mul_right]

/-! ### Exponent and modular helpers -/

theorem exp_combine (i j k : Nat) (hi : i < 256) :
    ((256 - (i * k) % 256) % 256 + (k * j) % 256) % 256 = (((j + 256 - i) % 256) * k) % 256 := by
  rw [Nat.mul_mod ((j + 256 - i) % 256) k 256, Nat.mod_mod, ← Nat.mul_mod (j + 256 - i) k 256,
    Nat.sub_mul, Nat.add_mul, Nat.mul_comm k j]
  have h : i * k ≤ 256 * k := Nat.mul_le_mul_right k (Nat.le_of_lt hi)
  generalize i * k = a at h ⊢
  generalize j * k = b
  omega

theorem scal_re (s a b c e p : Int) :
    ((s * a) % p * b - (s * c) % p * e) % p = (s * ((a * b - c * e) % p)) % p := by
  rw [cm_sub_congr (cm_emod_mul_left _ _ _) (cm_emod_mul_left _ _ _), cm_mul_emod_inner, Int.mul_sub,
    Int.mul_assoc, Int.mul_assoc]

theorem scal_im (s a b c e p : Int) :
    ((s * a) % p * b + (s * c) % p * e) % p = (s * ((a * b + c * e) % p)) % p := by
  rw [cm_add_congr (cm_emod_mul_left _ _ _) (cm_emod_mul_left _ _ _), cm_mul_emod_inner, Int.mul_add,
    Int.mul_assoc, Int.mul_assoc]

theorem term_congr_sub {c1 c2 d p : Int} (xr xi : Int) (h1 : c1 % p = d) (h2 : c2 % p = 0) :
    (c1 * xr - c2 * xi) % p = (d * xr) % p := by
  have e1 : (c1 * xr) % p = (d * xr) % p := by
    rw [Int.mul_emod c1 xr p, h1, cm_mul_emod_inner]
  have e2 : (c2 * xi) % p = 0 := by
    rw [Int.mul_emod c2 xi p, h2, Int.zero_mul, Int.zero_emod]
  rw [Int.sub_emod (c1 * xr) (c2 * xi) p, e1, e2, Int.sub_zero, Int.emod_emod]

theorem term_congr_add {c1 c2 d p : Int} (xr xi : Int) (h1 : c1 % p = d) (h2 : c2 % p = 0) :
    (c2 * xr + c1 * xi) % p = (d * xi) % p := by
  have e1 : (c1 * xi) % p = (d * xi) % p := by
    rw [Int.mul_emod c1 xi p, h1, cm_mul_emod_inner]
  have e2 : (c2 * xr) % p = 0 := by
    rw [Int.mul_emod c2 xr p, h2, Int.zero_mul, Int.zero_emod]
  rw [Int.add_emod (c2 * xr) (c1 * xi) p, e2, e1, Int.zero_add, Int.emod_emod]

/-! ### Orthogonality -/

theorem hXY (i j k : Fin 256) :
    cMulM31 (cPowM31 zeta256M31 (iexp256 i k)) (cPowM31 zeta256M31 ((k.val * j.val) % 256)) =
      cPowM31 zeta256M31 (((j.val + 256 - i.val) % 256 * k.val) % 256) := by
  rw [← cPow_add, z_mod256 (iexp256 i k + (k.val * j.val) % 256)]
  exact congrArg (cPowM31 zeta256M31) (exp_combine i.val j.val k.val i.isLt)

theorem hterm_re (i j : Fin 256) : ∀ k : Fin 256,
    (inttRe256 i k * nttRe256 k j - inttIm256 i k * nttIm256 k j) % pM31Int =
      (inv256M31 * (cPowM31 zeta256M31 (((j.val + 256 - i.val) % 256 * k.val) % 256)).1) % pM31Int := by
  intro k
  rw [← hXY i j k]
  unfold inttRe256 inttIm256 nttRe256 nttIm256
  rw [scal_re]
  try rfl

theorem hterm_im (i j : Fin 256) : ∀ k : Fin 256,
    (inttRe256 i k * nttIm256 k j + inttIm256 i k * nttRe256 k j) % pM31Int =
      (inv256M31 * (cPowM31 zeta256M31 (((j.val + 256 - i.val) % 256 * k.val) % 256)).2) % pM31Int := by
  intro k
  rw [← hXY i j k]
  unfold inttRe256 inttIm256 nttRe256 nttIm256
  rw [scal_im]
  try rfl

/-- **T1.** `Σ_k intt(i,k) · ntt(k,j) ≡ δ_ij` in `F_p[i]` (real part δ, imaginary part 0), all i, j < 256. -/
theorem m31c256_orthogonality : ∀ i j : Fin 256,
    (sum256 (fun k => inttRe256 i k * nttRe256 k j - inttIm256 i k * nttIm256 k j)) % pM31Int =
        (if i = j then 1 else 0) ∧
      (sum256 (fun k => inttRe256 i k * nttIm256 k j + inttIm256 i k * nttRe256 k j)) % pM31Int = 0 := by
  intro i j
  have hg := geo256 ((j.val + 256 - i.val) % 256) (Nat.mod_lt _ (by decide))
  constructor
  · rw [mod_sum256_congr pM31Int _ _ (hterm_re i j), sum256_mul_left,
      ← cm_mul_emod_inner inv256M31
        (sum256 (fun k => (cPowM31 zeta256M31 (((j.val + 256 - i.val) % 256 * k.val) % 256)).1)) pM31Int,
      hg.1]
    by_cases h : i = j
    · have h0 : (j.val + 256 - i.val) % 256 = 0 := by rw [h]; omega
      rw [if_pos h0, if_pos h]
      first
        | (rw [Int.mul_comm]; exact inv256_ok)
        | decide +kernel
    · have h0 : (j.val + 256 - i.val) % 256 ≠ 0 := by
        intro h1; apply h; apply Fin.ext; have := i.isLt; have := j.isLt; omega
      rw [if_neg h0, if_neg h, Int.mul_zero, Int.zero_emod]
  · rw [mod_sum256_congr pM31Int _ _ (hterm_im i j), sum256_mul_left,
      ← cm_mul_emod_inner inv256M31
        (sum256 (fun k => (cPowM31 zeta256M31 (((j.val + 256 - i.val) % 256 * k.val) % 256)).2)) pM31Int,
      hg.2, Int.mul_zero, Int.zero_emod]

/-! ### T2: exact round trip -/

theorem point_re (a b n m xr xi : Int) :
    a * (n * xr - m * xi) - b * (n * xi + m * xr) = (a * n - b * m) * xr - (a * m + b * n) * xi := by
  simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul, Int.mul_assoc]
  omega

theorem point_im (a b n m xr xi : Int) :
    a * (n * xi + m * xr) + b * (n * xr - m * xi) = (a * m + b * n) * xr + (a * n - b * m) * xi := by
  simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul, Int.mul_assoc]
  omega

theorem expand_re256 (A B N M : Fin 256 → Fin 256 → Int) (xr xi : Fin 256 → Int) (i : Fin 256) :
    sum256 (fun k => A i k * sum256 (fun j => N k j * xr j - M k j * xi j)
                  - B i k * sum256 (fun j => N k j * xi j + M k j * xr j)) =
    sum256 (fun j => sum256 (fun k => A i k * N k j - B i k * M k j) * xr j
                  - sum256 (fun k => A i k * M k j + B i k * N k j) * xi j) := by
  calc sum256 (fun k => A i k * sum256 (fun j => N k j * xr j - M k j * xi j)
                  - B i k * sum256 (fun j => N k j * xi j + M k j * xr j))
      = sum256 (fun k => sum256 (fun j => A i k * (N k j * xr j - M k j * xi j)
                  - B i k * (N k j * xi j + M k j * xr j))) :=
        sum256_congr (fun k => pull_in256 _ _ _ _)
    _ = sum256 (fun j => sum256 (fun k => A i k * (N k j * xr j - M k j * xi j)
                  - B i k * (N k j * xi j + M k j * xr j))) := sum256_swap _
    _ = sum256 (fun j => sum256 (fun k => (A i k * N k j - B i k * M k j) * xr j
                  - (A i k * M k j + B i k * N k j) * xi j)) :=
        sum256_congr (fun j => sum256_congr (fun k => point_re _ _ _ _ _ _))
    _ = sum256 (fun j => sum256 (fun k => A i k * N k j - B i k * M k j) * xr j
                  - sum256 (fun k => A i k * M k j + B i k * N k j) * xi j) :=
        sum256_congr (fun j => pull_out256 _ _ _ _)

theorem expand_im256 (A B N M : Fin 256 → Fin 256 → Int) (xr xi : Fin 256 → Int) (i : Fin 256) :
    sum256 (fun k => A i k * sum256 (fun j => N k j * xi j + M k j * xr j)
                  + B i k * sum256 (fun j => N k j * xr j - M k j * xi j)) =
    sum256 (fun j => sum256 (fun k => A i k * M k j + B i k * N k j) * xr j
                  + sum256 (fun k => A i k * N k j - B i k * M k j) * xi j) := by
  calc sum256 (fun k => A i k * sum256 (fun j => N k j * xi j + M k j * xr j)
                  + B i k * sum256 (fun j => N k j * xr j - M k j * xi j))
      = sum256 (fun k => sum256 (fun j => A i k * (N k j * xi j + M k j * xr j)
                  + B i k * (N k j * xr j - M k j * xi j))) :=
        sum256_congr (fun k => pull_in_add256 _ _ _ _)
    _ = sum256 (fun j => sum256 (fun k => A i k * (N k j * xi j + M k j * xr j)
                  + B i k * (N k j * xr j - M k j * xi j))) := sum256_swap _
    _ = sum256 (fun j => sum256 (fun k => (A i k * M k j + B i k * N k j) * xr j
                  + (A i k * N k j - B i k * M k j) * xi j)) :=
        sum256_congr (fun j => sum256_congr (fun k => point_im _ _ _ _ _ _))
    _ = sum256 (fun j => sum256 (fun k => A i k * M k j + B i k * N k j) * xr j
                  + sum256 (fun k => A i k * N k j - B i k * M k j) * xi j) :=
        sum256_congr (fun j => pull_out_add256 _ _ _ _)

/-- **T2.** For every canonical complex input, `idft (dft x) = x` exactly (256 points over F_p[i]). -/
theorem m31c256_roundtrip (xRe xIm : Fin 256 → Int)
    (hRe : ∀ c : Fin 256, 0 ≤ xRe c ∧ xRe c < pM31Int)
    (hIm : ∀ c : Fin 256, 0 ≤ xIm c ∧ xIm c < pM31Int) (i : Fin 256) :
    idftRe256 (dftRe256 xRe xIm) (dftIm256 xRe xIm) i = xRe i ∧
    idftIm256 (dftRe256 xRe xIm) (dftIm256 xRe xIm) i = xIm i := by
  have horth := m31c256_orthogonality
  unfold idftRe256 idftIm256 dftRe256 dftIm256
  constructor
  · rw [mod_sum256_congr pM31Int _
          (fun k => inttRe256 i k * sum256 (fun j => nttRe256 k j * xRe j - nttIm256 k j * xIm j)
                  - inttIm256 i k * sum256 (fun j => nttRe256 k j * xIm j + nttIm256 k j * xRe j))
          (fun k => cm_sub_congr (cm_mul_emod_inner _ _ _) (cm_mul_emod_inner _ _ _)),
        expand_re256 inttRe256 inttIm256 nttRe256 nttIm256 xRe xIm i,
        mod_sum256_congr pM31Int _ (fun j => (if i = j then (1 : Int) else 0) * xRe j)
          (fun j => term_congr_sub (xRe j) (xIm j) (horth i j).1 (horth i j).2),
        sum256_delta i xRe]
    exact Int.emod_eq_of_lt (hRe i).1 (hRe i).2
  · rw [mod_sum256_congr pM31Int _
          (fun k => inttRe256 i k * sum256 (fun j => nttRe256 k j * xIm j + nttIm256 k j * xRe j)
                  + inttIm256 i k * sum256 (fun j => nttRe256 k j * xRe j - nttIm256 k j * xIm j))
          (fun k => cm_add_congr (cm_mul_emod_inner _ _ _) (cm_mul_emod_inner _ _ _)),
        expand_im256 inttRe256 inttIm256 nttRe256 nttIm256 xRe xIm i,
        mod_sum256_congr pM31Int _ (fun j => (if i = j then (1 : Int) else 0) * xIm j)
          (fun j => term_congr_add (xRe j) (xIm j) (horth i j).1 (horth i j).2),
        sum256_delta i xIm]
    exact Int.emod_eq_of_lt (hIm i).1 (hIm i).2

end ZKFieldOMMAM31C256
