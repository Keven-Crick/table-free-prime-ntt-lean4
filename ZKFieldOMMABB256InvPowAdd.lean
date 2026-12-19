/-
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 table-free 256-point prime-field / circle-group NTT module.
-/
import ZKFieldOMMABB256InvDefs

namespace ZKFieldOMMABB256Inv

open ZKFieldOMMA

/-- Plain (unreduced) power; used only as the specification of `fastPowAux`. -/
def npow (b : Int) : Nat → Int
  | 0 => 1
  | e + 1 => npow b e * b

theorem npow_zero (b : Int) : npow b 0 = 1 := rfl

theorem npow_succ (b : Int) (e : Nat) : npow b (e + 1) = npow b e * b := rfl

theorem npow_two (b : Int) : npow b 2 = b * b := by
  show 1 * b * b = b * b
  rw [Int.one_mul]

theorem npow_add (b : Int) (m n : Nat) : npow b (m + n) = npow b m * npow b n := by
  induction n with
  | zero => rw [Nat.add_zero, npow_zero, Int.mul_one]
  | succ n ih => rw [← Nat.add_assoc, npow_succ b (m + n), npow_succ b n, ih, Int.mul_assoc]

theorem npow_mul (b : Int) (m n : Nat) : npow b (m * n) = npow (npow b m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, npow_zero b, npow_zero (npow b m)]
  | succ n ih =>
    rw [show m * (n + 1) = m * n + m by rw [Nat.mul_add, Nat.mul_one], npow_add b (m * n) m, ih, npow_succ (npow b m) n]

theorem npow_one_base (q : Nat) : npow 1 q = 1 := by
  induction q with
  | zero => exact npow_zero 1
  | succ q ih => rw [npow_succ, ih, Int.mul_one]

theorem pa_mul_emod_inner (a s p : Int) : (a * (s % p)) % p = (a * s) % p := by
  rw [Int.mul_emod a (s % p) p, Int.emod_emod, ← Int.mul_emod a s p]

theorem pa_emod_mul_left (a b p : Int) : (a % p * b) % p = (a * b) % p := by
  rw [Int.mul_emod (a % p) b p, Int.emod_emod, ← Int.mul_emod a b p]

theorem npow_emod (p b : Int) (e : Nat) : npow (b % p) e % p = npow b e % p := by
  induction e with
  | zero => rw [npow_zero, npow_zero]
  | succ e ih =>
    rw [npow_succ (b % p) e, npow_succ b e, Int.mul_emod (npow (b % p) e) (b % p) p, ih, Int.emod_emod,
      ← Int.mul_emod (npow b e) b p]

/-- Specification of the square-and-multiply loop: it computes acc * b^e modulo p while the fuel suffices. -/
theorem fastPowAux_spec : ∀ (fuel : Nat) (b : Int) (e : Nat) (acc : Int), e < 2 ^ fuel →
    fastPowAux fuel b e acc % pBBInt = (acc * npow b e) % pBBInt := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc h
    have he : e = 0 := by rw [Nat.pow_zero] at h; omega
    subst he
    first | simp [fastPowAux, npow_zero] | rfl
  | succ fuel ih =>
    intro b e acc h
    by_cases he : e = 0
    · subst he
      first | simp [fastPowAux, npow_zero] | exact if_pos rfl
    · have h2 : e / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at h; omega
      have hunf : fastPowAux (fuel + 1) b e acc =
          fastPowAux fuel ((b * b) % pBBInt) (e / 2) (if e % 2 = 1 then (acc * b) % pBBInt else acc) := by
        first
          | (show (if e = 0 then acc else
              fastPowAux fuel ((b * b) % pBBInt) (e / 2) (if e % 2 = 1 then (acc * b) % pBBInt else acc)) = _
             exact if_neg he)
          | simp [fastPowAux, he]
      have hsq : npow ((b * b) % pBBInt) (e / 2) % pBBInt = npow b (2 * (e / 2)) % pBBInt := by
        rw [npow_emod, ← npow_two b, ← npow_mul b 2 (e / 2)]
      rw [hunf, ih _ _ _ h2]
      by_cases ho : e % 2 = 1
      · have he' : e = 2 * (e / 2) + 1 := by omega
        have hpe : npow b e = npow b (2 * (e / 2)) * b := by
          rw [← npow_succ]; exact congrArg (npow b) he'
        rw [if_pos ho, pa_emod_mul_left, ← pa_mul_emod_inner (acc * b), hsq, pa_mul_emod_inner, hpe,
          Int.mul_assoc, Int.mul_comm b (npow b (2 * (e / 2)))]
      · have he' : e = 2 * (e / 2) := by omega
        have hpe : npow b e = npow b (2 * (e / 2)) := congrArg (npow b) he'
        rw [if_neg ho, ← pa_mul_emod_inner acc (npow ((b * b) % pBBInt) (e / 2)), hsq, pa_mul_emod_inner, hpe]

theorem pow256_spec (e : Nat) (he : e < 2 ^ 64) : pow256 e % pBBInt = npow omega256 e % pBBInt := by
  unfold pow256 fastPowBB
  rw [fastPowAux_spec 64 _ _ _ (Nat.lt_of_lt_of_le he (by decide +kernel)), pa_emod_mul_left, Int.one_mul, npow_emod]

/-- The one closed kernel fact: omega256 has order dividing 256. -/
theorem omega256_pow256 : pow256 256 = 1 := by
  decide +kernel

theorem npow_mod_order (e : Nat) : npow omega256 e % pBBInt = npow omega256 (e % 256) % pBBInt := by
  have hw : npow omega256 256 % pBBInt = 1 := by
    rw [← pow256_spec 256 (by decide +kernel), omega256_pow256] <;> decide +kernel
  calc npow omega256 e % pBBInt
      = npow omega256 (256 * (e / 256) + e % 256) % pBBInt := by rw [Nat.div_add_mod]
    _ = (npow omega256 (256 * (e / 256)) * npow omega256 (e % 256)) % pBBInt := by rw [npow_add]
    _ = ((npow omega256 (256 * (e / 256)) % pBBInt) * npow omega256 (e % 256)) % pBBInt :=
        (pa_emod_mul_left _ _ _).symm
    _ = ((npow (npow omega256 256) (e / 256) % pBBInt) * npow omega256 (e % 256)) % pBBInt := by rw [npow_mul]
    _ = ((npow (npow omega256 256 % pBBInt) (e / 256) % pBBInt) * npow omega256 (e % 256)) % pBBInt := by
        rw [npow_emod]
    _ = ((npow 1 (e / 256) % pBBInt) * npow omega256 (e % 256)) % pBBInt := by rw [hw]
    _ = npow omega256 (e % 256) % pBBInt := by rw [npow_one_base, pa_emod_mul_left, Int.one_mul]

theorem pow256_add : ∀ a b : Fin 256,
    (pow256 a.val * pow256 b.val) % pBBInt = pow256 ((a.val + b.val) % 256) % pBBInt := by
  intro a b
  have ha := pow256_spec a.val (Nat.lt_trans a.isLt (by decide +kernel))
  have hb := pow256_spec b.val (Nat.lt_trans b.isLt (by decide +kernel))
  rw [Int.mul_emod, ha, hb, ← Int.mul_emod, ← npow_add, npow_mod_order,
    pow256_spec ((a.val + b.val) % 256) (Nat.lt_trans (Nat.mod_lt _ (by decide +kernel)) (by decide +kernel))]

end ZKFieldOMMABB256Inv
