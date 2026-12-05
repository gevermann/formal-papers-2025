module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Tippeconnic, "Breaking a 5-Bit
   Elliptic Curve Key using a 133-Qubit Quantum Computer", arXiv:2507.10592,
   https://arxiv.org/abs/2507.10592. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Register
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Nat.Totient
import CslibFrontier.Foundations.Quantum.Bipartite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 3–10: Shor ECDLP Quantum States, Interference Pattern, and Key Recovery

Formalizes the register-level quantum algorithm, Fourier interference analysis, measurement
distribution, and classical modular-inversion post-processing of Steve Tippeconnic,
*Breaking a 5-Bit Elliptic Curve Key using a 133-Qubit Quantum Computer* (`arXiv:2507.10592`,
`paper.md:55-122, 145-175, 233-239`), building directly on `Cslib.Quantum` (`CslibFrontier`)
and `Mathlib`.

## Main definitions

* `Papers.arxiv_2507_10592.twoRegQFT`: tensor product `F_N ⊗ F_N` of two `Cslib.Quantum.qft N`
  unitaries on `ZMod N × ZMod N`.
* `Papers.arxiv_2507_10592.ecdlpOracleUnitary`: the reversible unitary oracle
  `|a, b, y⟩ ↦ |a, b, y + a * pIdx + b * qIdx⟩` on `(ZMod N × ZMod N) × ZMod N`.
* `Papers.arxiv_2507_10592.shorSuperpositionState`, `shorOracleState`, `shorFinalState`:
  the states after Steps 3, 5, and 7 of the algorithm.
* `Papers.arxiv_2507_10592.shorOutcome`: marginal measurement distribution (`PMF`) on
  `ZMod N × ZMod N` after isolating and tracing out the point register (Steps 6 and 9).
* `Papers.arxiv_2507_10592.ridgeFinset`: the `N`-element constructive interference ridge
  `{(u, v) : ZMod N × ZMod N | v = k * u}`.
* `Papers.arxiv_2507_10592.recoverKey` and `paperRecoverKey`: classical modular-inversion key
  recovery formulas `v * u⁻¹` (for the true ridge `v = k * u`) and `(-a) * b⁻¹` (`paper.md:111`).

## Main results

* `Papers.arxiv_2507_10592.unitaryEquiv_twoRegQFT_ket_zero`: Step 3 uniform superposition.
* `Papers.arxiv_2507_10592.unitaryEquiv_ecdlpOracle_superposition`: Step 5 entangled state.
* `Papers.arxiv_2507_10592.shorFinalState_apply_of_unit`: exact Step 8 Fourier interference
  amplitude `N⁻¹ * stdAddChar (p * (pIdx⁻¹ * u))` on `v = k * u`, and `0` off the ridge.
* `Papers.arxiv_2507_10592.shorOutcome_eq_uniformOfFinset`: exact Step 6 & 9 marginal
  distribution — uniform over the `N` pairs of `ridgeFinset N k`, independent of register `p`.
* `Papers.arxiv_2507_10592.shorOutcome_recover_prob`,
  `Papers.arxiv_2507_10592.shorOutcome_recover_prob_pow_two`, and
  `Papers.arxiv_2507_10592.shorOutcome_multiShot_recover_prob_pow_two`: exact single-shot
  key-recovery probability `φ(N) / N` (`1 / 2` for `N = 2 ^ n`, `n ≥ 1`) and `S`-shot independent
  recovery probability `1 - (1 / 2) ^ S` via `iidShots`.
* `Papers.arxiv_2507_10592.paperRecoverKey_eq_of_add_mul_eq_zero`: algebraic validity of the
  Step 10 formula `(-a) * b⁻¹ = k` whenever `a + k * b = 0` and `gcd(b, N) = 1`, together with
  verification of the concrete `ZMod 32` recovery rows reported in `paper.md:148-174`.
-/

public section

namespace Papers.arxiv_2507_10592

open Matrix Finset ZMod Cslib.Quantum

section TwoRegisterQFT

variable (N : ℕ) [NeZero N]

/-- The two-register Quantum Fourier Transform `F_N ⊗ F_N` on `ZMod N × ZMod N` (`paper.md:87-93`),
built from `Cslib.Quantum.qft`, `onFirst`, and `onSecond`. -/
noncomputable def twoRegQFT : unitaryGroup (ZMod N × ZMod N) ℂ :=
  onFirst (qft N) * onSecond (qft N)

/-- Entry formula for `twoRegQFT N`:
`(F_N ⊗ F_N)((u, v), (a, b)) = N⁻¹ * stdAddChar (u * a + v * b)`. -/
theorem twoRegQFT_apply (x y : ZMod N × ZMod N) :
    (twoRegQFT N : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ) x y =
      (N : ℂ)⁻¹ * stdAddChar (x.1 * y.1 + x.2 * y.2) := by
  rw [twoRegQFT, Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [onFirst_apply, onSecond_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_eq_single y.1 (fun a ha ↦ sum_eq_zero fun _ _ ↦ by simp [ha])]
  rw [Fintype.sum_eq_single x.2 (fun b hb ↦ by simp [Ne.symm hb])]
  simp only [ite_true, qft_apply]
  rw [mul_mul_mul_comm, sqrt_inv_mul_sqrt_inv, ← AddChar.map_add_eq_mul]

open scoped Real in
/-- Explicit exponential entry formula for `twoRegQFT N` (`paper.md:90-91`):
`(F_N ⊗ F_N)((u, v), (a, b)) = N⁻¹ * exp (2πi * (a u + b v) / N)`. -/
theorem twoRegQFT_apply_eq_exp (u v a b : ZMod N) :
    (twoRegQFT N : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ) (u, v) (a, b) =
      (N : ℂ)⁻¹ * Complex.exp (2 * π * Complex.I * (a.val * u.val + b.val * v.val) / N) := by
  have hcast : u * a + v * b = ((a.val * u.val + b.val * v.val : ℕ) : ZMod N) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  rw [twoRegQFT_apply, hcast, stdAddChar_apply, toCircle_natCast]
  push_cast
  congr 2

end TwoRegisterQFT

section StatesAndOracle

variable (N : ℕ) [NeZero N]

/-- Step 3 ("Superposition Preparation", `paper.md:55-60`): the uniform superposition over
`a, b ∈ ZMod N` with point register initialized to `0`:
`N⁻¹ ∑_{a, b} |a, b, 0⟩`. -/
noncomputable def shorSuperpositionState :
    EuclideanSpace ℂ ((ZMod N × ZMod N) × ZMod N) :=
  WithLp.toLp 2 fun x ↦ if x.2 = 0 then (N : ℂ)⁻¹ else 0

omit [NeZero N] in
theorem shorSuperpositionState_apply (x : (ZMod N × ZMod N) × ZMod N) :
    (shorSuperpositionState N).ofLp x = if x.2 = 0 then (N : ℂ)⁻¹ else 0 := by
  rfl

/-- Applying `F_N ⊗ F_N ⊗ I` to `|0, 0, 0⟩` produces the uniform superposition
`shorSuperpositionState N` (`paper.md:57-60`). -/
theorem unitaryEquiv_twoRegQFT_ket_zero :
    unitaryEquiv (onFirst (twoRegQFT N)) (ket (((0 : ZMod N), (0 : ZMod N)), (0 : ZMod N))) =
      shorSuperpositionState N := by
  ext ⟨⟨a, b⟩, p⟩
  rw [unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type, shorSuperpositionState_apply]
  simp only [onFirst_apply, ket_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single (0, 0) (fun x hx ↦ sum_eq_zero fun q _ ↦ by
      have hne : x ≠ (0, 0) := hx
      simp [hne])]
  rw [Fintype.sum_eq_single (0 : ZMod N) (fun q hq ↦ by simp [hq])]
  simp [twoRegQFT_apply]

theorem norm_shorSuperpositionState : ‖shorSuperpositionState N‖ = 1 := by
  rw [← unitaryEquiv_twoRegQFT_ket_zero, LinearIsometryEquiv.norm_map, norm_ket]

/-- Step 4 ("Oracle construction `U_f`", `paper.md:62-74`): the reversible unitary shear
`|a, b, y⟩ ↦ |a, b, y + a * pIdx + b * qIdx⟩` on `(ZMod N × ZMod N) × ZMod N`. -/
noncomputable def ecdlpOracleUnitary (pIdx qIdx : ZMod N) :
    unitaryGroup ((ZMod N × ZMod N) × ZMod N) ℂ :=
  let σ : Equiv.Perm ((ZMod N × ZMod N) × ZMod N) :=
    Equiv.prodShear (Equiv.refl _) fun x ↦ Equiv.addRight (x.1 * pIdx + x.2 * qIdx)
  ⟨σ⁻¹.permMatrix ℂ, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul,
      inv_mul_cancel, permMatrix_one]⟩

/-- Basis-state action of `ecdlpOracleUnitary`:
`U_f |a, b, y⟩ = |a, b, y + a * pIdx + b * qIdx⟩` (`paper.md:66`). -/
theorem unitaryEquiv_ecdlpOracle_ket (pIdx qIdx a b y : ZMod N) :
    unitaryEquiv (ecdlpOracleUnitary N pIdx qIdx) (ket ((a, b), y)) =
      ket ((a, b), y + (a * pIdx + b * qIdx)) := by
  ext ⟨⟨a', b'⟩, y'⟩
  rw [unitaryEquiv_apply, ecdlpOracleUnitary, permMatrix_mulVec]
  simp only [Function.comp_apply, ket_apply, Equiv.Perm.inv_eq_iff_eq, Equiv.prodShear_apply,
    Equiv.refl_apply, Equiv.coe_addRight, Prod.mk.injEq]

/-- Step 5 ("Global State after Oracle", `paper.md:76-81`):
`N⁻¹ ∑_{a, b} |a, b, a * pIdx + b * qIdx⟩`. -/
noncomputable def shorOracleState (pIdx qIdx : ZMod N) :
    EuclideanSpace ℂ ((ZMod N × ZMod N) × ZMod N) :=
  WithLp.toLp 2 fun x ↦ if x.1.1 * pIdx + x.1.2 * qIdx = x.2 then (N : ℂ)⁻¹ else 0

omit [NeZero N] in
theorem shorOracleState_apply (pIdx qIdx : ZMod N) (x : (ZMod N × ZMod N) × ZMod N) :
    (shorOracleState N pIdx qIdx).ofLp x =
      if x.1.1 * pIdx + x.1.2 * qIdx = x.2 then (N : ℂ)⁻¹ else 0 := by
  rfl

/-- Applying `ecdlpOracleUnitary` to `shorSuperpositionState` yields `shorOracleState`
(`paper.md:78-80`). -/
theorem unitaryEquiv_ecdlpOracle_superposition (pIdx qIdx : ZMod N) :
    unitaryEquiv (ecdlpOracleUnitary N pIdx qIdx) (shorSuperpositionState N) =
      shorOracleState N pIdx qIdx := by
  ext ⟨⟨a, b⟩, p⟩
  rw [unitaryEquiv_apply, ecdlpOracleUnitary, permMatrix_mulVec, Function.comp_apply,
    shorSuperpositionState_apply, shorOracleState_apply]
  let σ : Equiv.Perm ((ZMod N × ZMod N) × ZMod N) :=
    Equiv.prodShear (Equiv.refl _) fun x ↦ Equiv.addRight (x.1 * pIdx + x.2 * qIdx)
  have hinv : (σ.symm ((a, b), p)).2 = p - (a * pIdx + b * qIdx) := by
    have h1 : σ ((a, b), p - (a * pIdx + b * qIdx)) = ((a, b), p) := by
      simp only [σ, Equiv.prodShear_apply, Equiv.refl_apply, Equiv.coe_addRight, Prod.mk.injEq,
        true_and]
      ring
    have h2 : σ.symm ((a, b), p) = ((a, b), p - (a * pIdx + b * qIdx)) :=
      (Equiv.symm_apply_eq σ).mpr h1.symm
    rw [h2]
  change (if (σ.symm ((a, b), p)).2 = 0 then (N : ℂ)⁻¹ else 0) =
    if a * pIdx + b * qIdx = p then (N : ℂ)⁻¹ else 0
  rw [hinv]
  exact if_congr (sub_eq_zero.trans eq_comm) rfl rfl

theorem norm_shorOracleState (pIdx qIdx : ZMod N) : ‖shorOracleState N pIdx qIdx‖ = 1 := by
  rw [← unitaryEquiv_ecdlpOracle_superposition, LinearIsometryEquiv.norm_map,
    norm_shorSuperpositionState]

/-- Steps 6–8: the global state after isolating register `p` and applying `QFT_N ⊗ QFT_N`
to registers `(a, b)` (`paper.md:83-101`). -/
noncomputable def shorFinalState (pIdx qIdx : ZMod N) :
    EuclideanSpace ℂ ((ZMod N × ZMod N) × ZMod N) :=
  unitaryEquiv (onFirst (twoRegQFT N)) (shorOracleState N pIdx qIdx)

theorem norm_shorFinalState (pIdx qIdx : ZMod N) : ‖shorFinalState N pIdx qIdx‖ = 1 := by
  rw [shorFinalState, LinearIsometryEquiv.norm_map, norm_shorOracleState]

/-- Exact sum representation of every amplitude of `shorFinalState N pIdx qIdx`:
`⟨u, v, p | ψ_final⟩ = N⁻² ∑_{a, b : a * pIdx + b * qIdx = p} stdAddChar (a * u + b * v)`. -/
theorem shorFinalState_apply (pIdx qIdx u v p : ZMod N) :
    (shorFinalState N pIdx qIdx).ofLp ((u, v), p) =
      (N : ℂ)⁻¹ * (N : ℂ)⁻¹ *
        ∑ a : ZMod N, ∑ b : ZMod N,
          if a * pIdx + b * qIdx = p then stdAddChar (a * u + b * v) else 0 := by
  rw [shorFinalState, unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [onFirst_apply, shorOracleState_apply, twoRegQFT_apply, mul_ite, mul_one, mul_zero]
  rw [mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_eq_single p (fun q hq ↦ by simp [hq.symm])]
  simp only [ite_true]
  split_ifs
  · ring_nf
  · simp

end StatesAndOracle

section Interference

variable (N : ℕ) [NeZero N]

/-- Orthogonality of `ZMod.stdAddChar`:
`∑ b : ZMod N, stdAddChar (b * w) = if w = 0 then N else 0`. -/
private lemma sum_stdAddChar_mul (w : ZMod N) :
    ∑ b : ZMod N, (stdAddChar (b * w) : ℂ) = if w = 0 then (N : ℂ) else 0 := by
  simpa only [ZMod.card, apply_ite Nat.cast, Nat.cast_zero] using
    AddChar.sum_mulShift w (isPrimitive_stdAddChar N)

/-- Exact general interference exponential sum for `a * pIdx + b * qIdx = p` when `pIdx` is a
unit and `qIdx = k * pIdx`:
`N⁻¹ ∑_{a, b : a * pIdx + b * (k * pIdx) = p} stdAddChar (a * u + b * v)
   = if v = k * u then stdAddChar (p * (pIdx⁻¹ * u)) else 0`. -/
theorem interference_char_sum_of_unit (pIdx : (ZMod N)ˣ) (k u v p : ZMod N) :
    (N : ℂ)⁻¹ *
        ∑ a : ZMod N, ∑ b : ZMod N,
          (if a * (pIdx : ZMod N) + b * (k * (pIdx : ZMod N)) = p then
            (stdAddChar (a * u + b * v) : ℂ) else 0) =
      if v = k * u then
        (stdAddChar (p * (((pIdx⁻¹ : (ZMod N)ˣ) : ZMod N) * u)) : ℂ)
      else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hswap :
      (∑ a : ZMod N, ∑ b : ZMod N,
          if a * (pIdx : ZMod N) + b * (k * (pIdx : ZMod N)) = p then
            (stdAddChar (a * u + b * v) : ℂ) else 0) =
        ∑ b : ZMod N, ∑ a : ZMod N,
          if a * (pIdx : ZMod N) + b * (k * (pIdx : ZMod N)) = p then
            (stdAddChar (a * u + b * v) : ℂ) else 0 := Finset.sum_comm
  rw [hswap]
  have hinner : ∀ b : ZMod N,
      (∑ a : ZMod N,
          if a * (pIdx : ZMod N) + b * (k * (pIdx : ZMod N)) = p then
            (stdAddChar (a * u + b * v) : ℂ) else 0) =
        (stdAddChar (p * (((pIdx⁻¹ : (ZMod N)ˣ) : ZMod N) * u)) : ℂ) *
          (stdAddChar (b * (v - k * u)) : ℂ) := fun b ↦ by
    have ha_iff : ∀ a : ZMod N,
        a * (pIdx : ZMod N) + b * (k * (pIdx : ZMod N)) = p ↔
          a = p * ((pIdx⁻¹ : (ZMod N)ˣ) : ZMod N) - k * b := fun a ↦ by
      constructor
      · intro h
        have h1 : (a + b * k) * (pIdx : ZMod N) = p := by
          calc
            (a + b * k) * (pIdx : ZMod N)
                = a * (pIdx : ZMod N) + b * (k * (pIdx : ZMod N)) := by ring
            _ = p := h
        have h2 := congrArg (· * ((pIdx⁻¹ : (ZMod N)ˣ) : ZMod N)) h1
        simp only [mul_assoc, Units.mul_inv, mul_one] at h2
        rw [← h2]
        ring
      · intro h
        rw [h]
        calc
          (p * ((pIdx⁻¹ : (ZMod N)ˣ) : ZMod N) - k * b) * (pIdx : ZMod N) +
              b * (k * (pIdx : ZMod N))
              = p * (((pIdx⁻¹ : (ZMod N)ˣ) : ZMod N) * (pIdx : ZMod N)) := by ring
          _ = p := by rw [Units.inv_mul, mul_one]
    simp_rw [ha_iff]
    rw [Finset.sum_ite_eq' univ (p * ((pIdx⁻¹ : (ZMod N)ˣ) : ZMod N) - k * b),
      ite_eq_left (mem_univ _), ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hinner]
  rw [← Finset.mul_sum, sum_stdAddChar_mul, if_congr sub_eq_zero rfl rfl]
  split_ifs
  · field_simp
  · simp

/-- Exact Step 8 character-sum interference identity for `f(a, b) = a + k * b`
(`pIdx = 1, qIdx = k`, `p = 0`):
`N⁻¹ ∑_{a, b : a + k * b = 0} stdAddChar (a * u + b * v) = if v = k * u then 1 else 0`. -/
theorem interference_char_sum_zero (k u v : ZMod N) :
    (N : ℂ)⁻¹ *
        ∑ a : ZMod N, ∑ b : ZMod N,
          (if a + k * b = 0 then (stdAddChar (a * u + b * v) : ℂ) else 0) =
      if v = k * u then 1 else 0 := by
  have h := interference_char_sum_of_unit N (1 : (ZMod N)ˣ) k u v 0
  simpa only [Units.val_one, mul_one, mul_comm _ k, zero_mul, AddChar.map_zero_eq_one] using h

/-- **Exact Step 8 final amplitude** for general invertible `pIdx` and `qIdx = k * pIdx`:
`⟨u, v, p | ψ_final⟩ = N⁻¹ * stdAddChar (p * (pIdx⁻¹ * u))` if `v = k * u`, and `0` otherwise. -/
theorem shorFinalState_apply_of_unit (pIdx : (ZMod N)ˣ) (k u v p : ZMod N) :
    (shorFinalState N (pIdx : ZMod N) (k * (pIdx : ZMod N))).ofLp ((u, v), p) =
      if v = k * u then
        (N : ℂ)⁻¹ * stdAddChar (p * (((pIdx⁻¹ : (ZMod N)ˣ) : ZMod N) * u))
      else 0 := by
  rw [shorFinalState_apply, mul_assoc, interference_char_sum_of_unit]
  split_ifs <;> simp

/-- **Exact Step 8 final amplitude** for `pIdx = 1, qIdx = k` (`f(a, b) = a + k * b`):
`⟨u, v, p | ψ_final⟩ = N⁻¹ * stdAddChar (p * u)` if `v = k * u`, and `0` otherwise. -/
theorem shorFinalState_apply_of_one (k u v p : ZMod N) :
    (shorFinalState N 1 k).ofLp ((u, v), p) =
      if v = k * u then (N : ℂ)⁻¹ * stdAddChar (p * u) else 0 := by
  have h := shorFinalState_apply_of_unit N 1 k u v p
  simpa only [Units.val_one, mul_one, inv_one, one_mul] using h

/-- **Signed oracle variant** (`f(a, b) = a - k * b`, i.e., `pIdx = 1, qIdx = -k`):
the constructive interference ridge is `v + k * u = 0`. -/
theorem shorFinalState_apply_neg (k u v p : ZMod N) :
    (shorFinalState N 1 (-k)).ofLp ((u, v), p) =
      if v + k * u = 0 then (N : ℂ)⁻¹ * stdAddChar (p * u) else 0 := by
  rw [shorFinalState_apply_of_one]
  have hiff : v = (-k) * u ↔ v + k * u = 0 := by
    rw [neg_mul, eq_neg_iff_add_eq_zero]
  rw [if_congr hiff rfl rfl]

/-- **Swapped-sign oracle variant** (`f(a, b) = k * a - b`, i.e., `pIdx = k, qIdx = -1`):
the constructive interference ridge is `u + k * v = 0`, matching the literal ridge constraint
assumed in Step 10 (`paper.md:105-112`). -/
theorem shorFinalState_apply_swap_neg (k u v p : ZMod N) :
    (shorFinalState N k (-1)).ofLp ((u, v), p) =
      if u + k * v = 0 then (N : ℂ)⁻¹ * stdAddChar ((-p) * v) else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [shorFinalState_apply, mul_assoc]
  have hinner : ∀ a : ZMod N,
      (∑ b : ZMod N,
          if a * k + b * (-1) = p then (stdAddChar (a * u + b * v) : ℂ) else 0) =
        (stdAddChar ((-p) * v) : ℂ) * (stdAddChar (a * (u + k * v)) : ℂ) := fun a ↦ by
    have hb_iff : ∀ b : ZMod N, a * k + b * (-1) = p ↔ b = a * k - p := fun b ↦ by
      constructor <;> intro h
      · rw [← h]; ring
      · rw [h]; ring
    simp_rw [hb_iff]
    rw [Finset.sum_ite_eq' univ (a * k - p), ite_eq_left (mem_univ _), ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hinner]
  rw [← Finset.mul_sum, sum_stdAddChar_mul]
  split_ifs
  · field_simp
  · simp

/-- Step 6 ("Isolate Point Register", `paper.md:83-85`): the squared modulus of the final
amplitude is completely independent of the point-register value `p`. -/
theorem norm_shorFinalState_apply_sq_of_unit (pIdx : (ZMod N)ˣ) (k u v p : ZMod N) :
    ‖(shorFinalState N (pIdx : ZMod N) (k * (pIdx : ZMod N))).ofLp ((u, v), p)‖ ^ 2 =
      if v = k * u then ((N : ℝ) ^ 2)⁻¹ else 0 := by
  rw [shorFinalState_apply_of_unit]
  split_ifs
  · rw [norm_mul, stdAddChar_apply, Circle.norm_coe, mul_one, norm_inv, Complex.norm_natCast,
      inv_pow]
  · simp

theorem norm_shorFinalState_apply_sq_of_one (k u v p : ZMod N) :
    ‖(shorFinalState N 1 k).ofLp ((u, v), p)‖ ^ 2 =
      if v = k * u then ((N : ℝ) ^ 2)⁻¹ else 0 := by
  have h := norm_shorFinalState_apply_sq_of_unit N 1 k u v p
  simpa only [Units.val_one, mul_one] using h

end Interference

section MeasurementAndRecovery

variable (N : ℕ) [NeZero N]

/-- Step 9 ("Measurement", `paper.md:103-105`): the marginal probability distribution (`PMF`)
on `ZMod N × ZMod N` obtained by measuring the two logical registers `(a, b)` of `shorFinalState`
and discarding the isolated point register `p`. -/
noncomputable def shorOutcome (pIdx qIdx : ZMod N) : PMF (ZMod N × ZMod N) :=
  (Cslib.Quantum.measure (shorFinalState N pIdx qIdx)
    (norm_shorFinalState N pIdx qIdx)).map Prod.fst

/-- Marginal probability formula for `shorOutcome N pIdx qIdx` as a `tsum` over all basis states
of the three-register space. -/
theorem shorOutcome_apply_tsum (pIdx qIdx : ZMod N) (uv : ZMod N × ZMod N) :
    shorOutcome N pIdx qIdx uv =
      ∑' x : (ZMod N × ZMod N) × ZMod N,
        if uv = x.1 then ENNReal.ofReal (‖(shorFinalState N pIdx qIdx).ofLp x‖ ^ 2) else 0 := by
  rw [shorOutcome, PMF.map_apply]
  refine tsum_congr fun x ↦ ?_
  by_cases h : uv = x.1
  · simp [h, Cslib.Quantum.measure_apply]
  · simp [h]

/-- Marginal probability formula for `shorOutcome N pIdx qIdx` obtained by summing squared
amplitudes over the isolated point register `p : ZMod N` (Step 6, `paper.md:83-85`). -/
theorem shorOutcome_apply_eq_sum_norm_sq (pIdx qIdx u v : ZMod N) :
    shorOutcome N pIdx qIdx (u, v) =
      ENNReal.ofReal (∑ p : ZMod N, ‖(shorFinalState N pIdx qIdx).ofLp ((u, v), p)‖ ^ 2) := by
  rw [shorOutcome, measure_map_fst_apply, EuclideanSpace.norm_sq_eq]
  simp only [condState_apply]

/-- The constructive interference ridge `R_k = {(u, v) ∈ ZMod N × ZMod N | v = k * u}`. -/
def ridgeFinset (k : ZMod N) : Finset (ZMod N × ZMod N) :=
  univ.filter fun x ↦ x.2 = k * x.1

theorem mem_ridgeFinset_iff (k : ZMod N) (x : ZMod N × ZMod N) :
    x ∈ ridgeFinset N k ↔ x.2 = k * x.1 := by
  simp [ridgeFinset]

/-- The diagonal ridge `R_k` contains exactly `N` distinct pairs (`32` for `N = 32`,
`paper.md:105`). -/
theorem card_ridgeFinset (k : ZMod N) : (ridgeFinset N k).card = N := by
  have hbij : (ridgeFinset N k).card = (univ : Finset (ZMod N)).card := by
    refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro x hx y hy hxy
      rw [mem_ridgeFinset_iff] at hx hy
      exact Prod.ext hxy (by rw [hx, hy, hxy])
    · intro u _
      exact ⟨(u, k * u), (mem_ridgeFinset_iff N k (u, k * u)).mpr rfl, rfl⟩
  rw [hbij, card_univ, ZMod.card]

theorem ridgeFinset_nonempty (k : ZMod N) : (ridgeFinset N k).Nonempty := by
  refine ⟨(0, 0), ?_⟩
  rw [mem_ridgeFinset_iff]
  simp

/-- Exact marginal measurement probability of `(u, v)` for any unit `pIdx` and `qIdx = k * pIdx`:
`1 / N` if `v = k * u`, and `0` otherwise. -/
theorem shorOutcome_apply_of_unit (pIdx : (ZMod N)ˣ) (k u v : ZMod N) :
    shorOutcome N (pIdx : ZMod N) (k * (pIdx : ZMod N)) (u, v) =
      if v = k * u then (N : ENNReal)⁻¹ else 0 := by
  rw [shorOutcome, measure_map_fst_apply, EuclideanSpace.norm_sq_eq]
  simp only [condState_apply, norm_shorFinalState_apply_sq_of_unit, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul]
  have hNpos : 0 < N := NeZero.pos N
  have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  split_ifs
  · rw [show (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ = (N : ℝ)⁻¹ by field_simp,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hNpos), ENNReal.ofReal_natCast]
  · simp

/-- Exact marginal measurement probability of `(u, v)` for `f(a, b) = a + k * b`:
`1 / N` if `v = k * u`, and `0` otherwise. -/
theorem shorOutcome_apply_of_one (k u v : ZMod N) :
    shorOutcome N 1 k (u, v) = if v = k * u then (N : ENNReal)⁻¹ else 0 := by
  have h := shorOutcome_apply_of_unit N 1 k u v
  simpa only [Units.val_one, mul_one] using h

/-- **Exact distribution theorem**: measuring registers `(a, b)` yields the uniform distribution
over the `N`-element diagonal ridge `ridgeFinset N k`. -/
theorem shorOutcome_eq_uniformOfFinset_of_unit (pIdx : (ZMod N)ˣ) (k : ZMod N) :
    shorOutcome N (pIdx : ZMod N) (k * (pIdx : ZMod N)) =
      Cslib.Probability.PMF.uniformOfFinset (ridgeFinset N k) (ridgeFinset_nonempty N k) := by
  ext ⟨u, v⟩
  rw [shorOutcome_apply_of_unit, Cslib.Probability.PMF.uniformOfFinset_apply, card_ridgeFinset]
  by_cases h : v = k * u
  · rw [ite_eq_left h, ite_eq_left ((mem_ridgeFinset_iff N k (u, v)).mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hm ↦ h ((mem_ridgeFinset_iff N k (u, v)).mp hm))]

theorem shorOutcome_eq_uniformOfFinset (k : ZMod N) :
    shorOutcome N 1 k =
      Cslib.Probability.PMF.uniformOfFinset (ridgeFinset N k) (ridgeFinset_nonempty N k) := by
  have h := shorOutcome_eq_uniformOfFinset_of_unit N 1 k
  simpa only [Units.val_one, mul_one] using h

/-- Classical key recovery formula on the true interference ridge `v = k * u`:
`recoverKey u v = v * u⁻¹`. -/
def recoverKey (u v : ZMod N) : ZMod N :=
  v * u⁻¹

/-- The paper's literal Step 10 classical post-processing formula (`paper.md:111`):
`paperRecoverKey a b = (-a) * b⁻¹`. -/
def paperRecoverKey (a b : ZMod N) : ZMod N :=
  (-a) * b⁻¹

omit [NeZero N] in
/-- Negation identity for `paperRecoverKey`: `paperRecoverKey N a b = -(a * b⁻¹)`. -/
theorem paperRecoverKey_eq_neg_mul (a b : ZMod N) :
    paperRecoverKey N a b = -(a * b⁻¹) := by
  rw [paperRecoverKey, neg_mul]

/-- Modular inversion is an involution on invertible residues (`paper.md:235`). -/
theorem zmod_inv_inv_of_coprime {b : ZMod N} (hb : Nat.Coprime b.val N) :
    b⁻¹⁻¹ = b := by
  have hu : IsUnit b := by
    rw [← ZMod.natCast_zmod_val b]
    exact (ZMod.isUnit_iff_coprime b.val N).mpr hb
  obtain ⟨u, rfl⟩ := hu
  have hmul : (u : ZMod N) * (u : ZMod N)⁻¹ = 1 := by
    rw [ZMod.mul_inv_eq_gcd]
    have hcop : Nat.Coprime (u : ZMod N).val N :=
      (ZMod.isUnit_iff_coprime (u : ZMod N).val N).mp
        (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    rw [hcop.gcd_eq_one, Nat.cast_one]
  have hinv_eq : (u : ZMod N)⁻¹ = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    calc
      (u : ZMod N)⁻¹ = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((u : ZMod N) * (u : ZMod N)⁻¹) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by rw [hmul, mul_one]
  have hinv_inv : ((u⁻¹ : (ZMod N)ˣ) : ZMod N)⁻¹ = (u : ZMod N) := by
    have hmul' : ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)⁻¹ = 1 := by
      rw [ZMod.mul_inv_eq_gcd]
      have hcop' : Nat.Coprime ((u⁻¹ : (ZMod N)ˣ) : ZMod N).val N :=
        (ZMod.isUnit_iff_coprime _ N).mp (by rw [ZMod.natCast_zmod_val]; exact u⁻¹.isUnit)
      rw [hcop'.gcd_eq_one, Nat.cast_one]
    calc
      ((u⁻¹ : (ZMod N)ˣ) : ZMod N)⁻¹
          = (u : ZMod N) * (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N)⁻¹) := by
            rw [← mul_assoc, Units.mul_inv, one_mul]
      _ = (u : ZMod N) := by rw [hmul', mul_one]
  rw [hinv_eq, hinv_inv]

omit [NeZero N] in
/-- Fundamental congruence satisfied by `recoverKey`: multiplying by `u` clears `u⁻¹` to
`gcd(u, N)` in `ZMod N`. -/
theorem mul_recoverKey (u v : ZMod N) :
    u * recoverKey N u v = v * (Nat.gcd u.val N : ZMod N) := by
  rw [recoverKey, ← mul_assoc, mul_comm u v, mul_assoc, ZMod.mul_inv_eq_gcd]

omit [NeZero N] in
/-- Exact algebraic key recovery on the true ridge `v = k * u`: whenever `gcd(u, N) = 1`,
`recoverKey u v = v * u⁻¹ = k`. -/
theorem recoverKey_eq_of_ridge {k u v : ZMod N} (hridge : v = k * u)
    (hu : Nat.Coprime u.val N) : recoverKey N u v = k := by
  rw [recoverKey, hridge, mul_assoc, ZMod.mul_inv_eq_gcd, hu.gcd_eq_one, Nat.cast_one, mul_one]

omit [NeZero N] in
/-- Exact algebraic validity of Step 10 (`paper.md:109-112`): whenever `a + k * b = 0` in `ZMod N`
and `gcd(b, N) = 1`, `paperRecoverKey a b = (-a) * b⁻¹ = k`. -/
theorem paperRecoverKey_eq_of_add_mul_eq_zero {k a b : ZMod N} (heq : a + k * b = 0)
    (hb : Nat.Coprime b.val N) : paperRecoverKey N a b = k := by
  have ha : -a = k * b := by
    have h := eq_neg_of_add_eq_zero_left heq
    rw [h, neg_neg]
  rw [paperRecoverKey, ha, mul_assoc, ZMod.mul_inv_eq_gcd, hb.gcd_eq_one, Nat.cast_one, mul_one]

/-- **Single-shot key-recovery probability**: measuring registers `(a, b)` of the ideal Shor
circuit yields an invertible `u` that recovers `k` via `v * u⁻¹` with exact probability
`φ(N) / N`. -/
theorem shorOutcome_recover_prob_of_unit (pIdx : (ZMod N)ˣ) (k : ZMod N) :
    (shorOutcome N (pIdx : ZMod N) (k * (pIdx : ZMod N))).toOuterMeasure
        {x | Nat.Coprime x.1.val N ∧ recoverKey N x.1 x.2 = k} =
      (Nat.totient N : ENNReal) * (N : ENNReal)⁻¹ := by
  classical
  rw [shorOutcome_eq_uniformOfFinset_of_unit, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset,
    card_ridgeFinset]
  congr 2
  have hcard :
      ((ridgeFinset N k).filter fun x ↦ x ∈ {x : ZMod N × ZMod N |
          Nat.Coprime x.1.val N ∧ recoverKey N x.1 x.2 = k}).card =
        (Finset.filter (Nat.Coprime · N) (Finset.range N)).card := by
    refine Finset.card_bij (fun x _ ↦ x.1.val) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, Set.mem_ofPred_eq] at hx
      exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt x.1), hx.2.1⟩
    · intro x hx y hy hxy
      simp only [mem_filter, mem_ridgeFinset_iff] at hx hy
      have hx1 : x.1 = y.1 := ZMod.val_injective N hxy
      exact Prod.ext hx1 (by rw [hx.1, hy.1, hx1])
    · intro m hm
      simp only [mem_filter, mem_range] at hm
      let u : ZMod N := (m : ZMod N)
      have huval : u.val = m := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm.1]
      have hcop : Nat.Coprime u.val N := huval ▸ hm.2
      refine ⟨(u, k * u), ?_, huval⟩
      rw [mem_filter, mem_ridgeFinset_iff, Set.mem_ofPred_eq]
      exact ⟨rfl, hcop, recoverKey_eq_of_ridge N rfl hcop⟩
  rw [hcard, Nat.totient_eq_card_coprime]
  refine congrArg Finset.card ?_
  ext m
  simp only [mem_filter, mem_range, Nat.coprime_comm]

theorem shorOutcome_recover_prob (k : ZMod N) :
    (shorOutcome N 1 k).toOuterMeasure
        {x | Nat.Coprime x.1.val N ∧ recoverKey N x.1 x.2 = k} =
      (Nat.totient N : ENNReal) * (N : ENNReal)⁻¹ := by
  have h := shorOutcome_recover_prob_of_unit N 1 k
  simpa only [Units.val_one, mul_one] using h

end MeasurementAndRecovery

section PowerOfTwoAndConcrete32

/-- For any `n ≥ 1`, an element of `ZMod (2 ^ n)` is coprime to `2 ^ n` iff its canonical
representative is odd (`paper.md:233, 239`). -/
theorem coprime_pow_two_iff {n : ℕ} (hn : 1 ≤ n) (x : ZMod (2 ^ n)) :
    Nat.Coprime x.val (2 ^ n) ↔ Odd x.val := by
  rw [Nat.coprime_pow_right_iff (by omega : 0 < n), Nat.coprime_comm,
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two, Nat.two_dvd_ne_zero, Nat.odd_iff]

/-- For any `n ≥ 1`, `φ(2 ^ n) = 2 ^ (n - 1)`, so exactly half of `ZMod (2 ^ n)` is invertible. -/
theorem totient_pow_two {n : ℕ} (hn : 1 ≤ n) :
    Nat.totient (2 ^ n) = 2 ^ (n - 1) := by
  have h := Nat.totient_prime_pow Nat.prime_two (by omega : 0 < n)
  simpa using h

/-- **Power-of-two single-shot recovery probability**: for every `n ≥ 1` (in particular `n = 5`,
`N = 32`), a single ideal measurement of the Shor ECDLP circuit yields an invertible `u` and
uniquely recovers `k` with exact probability `1 / 2`. -/
theorem shorOutcome_recover_prob_pow_two {n : ℕ} (hn : 1 ≤ n) (pIdx : (ZMod (2 ^ n))ˣ)
    (k : ZMod (2 ^ n)) :
    (shorOutcome (2 ^ n) (pIdx : ZMod (2 ^ n)) (k * (pIdx : ZMod (2 ^ n)))).toOuterMeasure
        {x | Nat.Coprime x.1.val (2 ^ n) ∧ recoverKey (2 ^ n) x.1 x.2 = k} =
      (2 : ENNReal)⁻¹ := by
  rw [shorOutcome_recover_prob_of_unit, totient_pow_two hn]
  have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [hpow, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]
  norm_num

/-- Product `PMF` of `S` independent draws from a single-shot distribution `μ`. -/
noncomputable def iidShots {α : Type*} (μ : PMF α) : (S : ℕ) → PMF (Fin S → α)
  | 0 => PMF.pure Fin.elim0
  | S + 1 => μ.bind fun x ↦ (iidShots μ S).map fun xs ↦ Fin.cons x xs

private lemma toOuterMeasure_compl_eq {α : Type*} (ν : PMF α) (A : Set α) :
    ν.toOuterMeasure Aᶜ = 1 - ν.toOuterMeasure A := by
  have hadd : ν.toOuterMeasure A + ν.toOuterMeasure Aᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    have hpt : ∀ x : α, A.indicator ν x + Aᶜ.indicator ν x = ν x := fun x ↦ by
      by_cases hx : x ∈ A
      · have hxc : x ∉ Aᶜ := not_not.mpr hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hxc, add_zero]
      · have hxc : x ∈ Aᶜ := hx
        rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hxc, zero_add]
    simp_rw [hpt]
    exact ν.tsum_coe
  have hle : ν.toOuterMeasure A ≤ 1 := by
    calc
      ν.toOuterMeasure A ≤ ν.toOuterMeasure A + ν.toOuterMeasure Aᶜ := le_self_add
      _ = 1 := hadd
  have hne : ν.toOuterMeasure A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  exact ENNReal.eq_sub_of_add_eq hne (by rw [add_comm]; exact hadd)

/-- Over `S` independent draws from `μ`, the probability that every draw lies in `A` is
`(μ.toOuterMeasure A) ^ S`. -/
theorem iidShots_toOuterMeasure_forall {α : Type*} (μ : PMF α) (A : Set α) (S : ℕ) :
    (iidShots μ S).toOuterMeasure {ω | ∀ i : Fin S, ω i ∈ A} = (μ.toOuterMeasure A) ^ S := by
  induction S with
  | zero =>
    rw [iidShots, pow_zero]
    have huniv : ({ω : Fin 0 → α | ∀ i : Fin 0, ω i ∈ A} : Set (Fin 0 → α)) = Set.univ := by
      ext ω
      simp
    rw [huniv, PMF.toOuterMeasure_apply]
    simp [PMF.pure_apply, Subsingleton.elim (default : Fin 0 → α) Fin.elim0]
  | succ S ih =>
    rw [iidShots, PMF.toOuterMeasure_bind_apply, pow_succ']
    have hinner : ∀ x : α,
        ((iidShots μ S).map fun xs ↦ Fin.cons x xs).toOuterMeasure
            {ω | ∀ i : Fin (S + 1), ω i ∈ A} =
          A.indicator (fun _ ↦ (μ.toOuterMeasure A) ^ S) x := fun x ↦ by
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, ← ih]
        congr 1
        ext xs
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · intro h i
          simpa using h i.succ
        · intro h i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simpa using hx
          · simpa using h j
      · rw [Set.indicator_of_notMem hx]
        have hempty :
            ((fun xs ↦ Fin.cons x xs) ⁻¹' {ω | ∀ i : Fin (S + 1), ω i ∈ A}) = ∅ := by
          ext xs
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          exact hx (by simpa using h 0)
        rw [hempty]
        simp
    simp_rw [hinner]
    have hterm : ∀ x : α,
        μ x * A.indicator (fun _ ↦ (μ.toOuterMeasure A) ^ S) x =
          A.indicator μ x * (μ.toOuterMeasure A) ^ S := fun x ↦ by
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, zero_mul]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, PMF.toOuterMeasure_apply]

/-- Over `S` independent draws from `μ`, the probability that at least one draw lies in `A` is
`1 - (1 - μ.toOuterMeasure A) ^ S`. -/
theorem iidShots_toOuterMeasure_exists {α : Type*} (μ : PMF α) (A : Set α) (S : ℕ) :
    (iidShots μ S).toOuterMeasure {ω | ∃ i : Fin S, ω i ∈ A} =
      1 - (1 - μ.toOuterMeasure A) ^ S := by
  have hcompl :
      ({ω : Fin S → α | ∃ i : Fin S, ω i ∈ A} : Set (Fin S → α)) =
        {ω : Fin S → α | ∀ i : Fin S, ω i ∈ Aᶜ}ᶜ := by
    ext ω
    simp
  rw [hcompl, toOuterMeasure_compl_eq, iidShots_toOuterMeasure_forall, toOuterMeasure_compl_eq]

/-- **Multi-shot recovery probability**: over `S` independent ideal shots of an `n`-bit (`n ≥ 1`)
Shor ECDLP circuit, the probability that at least one shot yields an invertible `u` recovering
`k` is exactly `1 - (1 / 2) ^ S`. -/
theorem shorOutcome_multiShot_recover_prob_pow_two {n : ℕ} (hn : 1 ≤ n)
    (pIdx : (ZMod (2 ^ n))ˣ) (k : ZMod (2 ^ n)) (S : ℕ) :
    (iidShots (shorOutcome (2 ^ n) (pIdx : ZMod (2 ^ n)) (k * (pIdx : ZMod (2 ^ n))))
        S).toOuterMeasure
        {ω | ∃ i : Fin S,
          Nat.Coprime (ω i).1.val (2 ^ n) ∧ recoverKey (2 ^ n) (ω i).1 (ω i).2 = k} =
      1 - (2 : ENNReal)⁻¹ ^ S := by
  have h := iidShots_toOuterMeasure_exists
    (shorOutcome (2 ^ n) (pIdx : ZMod (2 ^ n)) (k * (pIdx : ZMod (2 ^ n))))
    {x | Nat.Coprime x.1.val (2 ^ n) ∧ recoverKey (2 ^ n) x.1 x.2 = k} S
  rw [shorOutcome_recover_prob_pow_two hn pIdx k] at h
  have hhalf : (1 : ENNReal) - (2 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ := by
    have hadd : (2 : ENNReal)⁻¹ + (2 : ENNReal)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
    exact (ENNReal.eq_sub_of_add_eq (by simp) hadd).symm
  rw [hhalf] at h
  exact h

private lemma zmod32_inv_eq {b c : ZMod 32} (h : b * c = 1) : b⁻¹ = c := by
  have hcop : Nat.Coprime b.val 32 := by
    have hu : IsUnit b := ⟨⟨b, c, h, mul_comm b c ▸ h⟩, rfl⟩
    rw [← ZMod.natCast_zmod_val b] at hu
    exact (ZMod.isUnit_iff_coprime b.val 32).mp hu
  calc
    b⁻¹ = c * (b * b⁻¹) := by rw [← mul_assoc, mul_comm c b, h, one_mul]
    _ = c := by rw [ZMod.mul_inv_eq_gcd, hcop.gcd_eq_one, Nat.cast_one, mul_one]

private lemma paperRecoverKey32_eq {a b c k : ZMod 32} (hinv : b * c = 1) (hk : (-a) * c = k) :
    paperRecoverKey 32 a b = k := by
  rw [paperRecoverKey, zmod32_inv_eq hinv, hk]

/-- Verification of the concrete modular-inversion recovery examples reported in
`paper.md:148-174` for `N = 32` (`paperRecoverKey a b = (-a) * b⁻¹ mod 32`). -/
theorem paper_reported_postprocessing_arithmetic :
    (9 : ZMod 32)⁻¹ = 25 ∧
    paperRecoverKey 32 1 9 = 7 ∧
    paperRecoverKey 32 11 3 = 7 ∧
    paperRecoverKey 32 25 1 = 7 ∧
    paperRecoverKey 32 8 11 = 8 ∧
    paperRecoverKey 32 12 9 = 20 ∧
    paperRecoverKey 32 0 3 = 0 ∧
    paperRecoverKey 32 28 1 = 4 ∧
    paperRecoverKey 32 0 11 = 0 ∧
    paperRecoverKey 32 8 9 = 24 ∧
    paperRecoverKey 32 8 3 = 8 :=
  ⟨zmod32_inv_eq (by decide),
   paperRecoverKey32_eq (c := 25) (by decide) (by decide),
   paperRecoverKey32_eq (c := 11) (by decide) (by decide),
   paperRecoverKey32_eq (c := 1) (by decide) (by decide),
   paperRecoverKey32_eq (c := 3) (by decide) (by decide),
   paperRecoverKey32_eq (c := 25) (by decide) (by decide),
   paperRecoverKey32_eq (c := 11) (by decide) (by decide),
   paperRecoverKey32_eq (c := 1) (by decide) (by decide),
   paperRecoverKey32_eq (c := 3) (by decide) (by decide),
   paperRecoverKey32_eq (c := 25) (by decide) (by decide),
   paperRecoverKey32_eq (c := 11) (by decide) (by decide)⟩

end PowerOfTwoAndConcrete32

end Papers.arxiv_2507_10592
