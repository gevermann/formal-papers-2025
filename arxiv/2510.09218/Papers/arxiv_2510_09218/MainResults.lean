module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic J. Williamson, "Partial
   Self-Correction in Layer Codes", arXiv:2510.09218, https://arxiv.org/abs/2510.09218. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09218.DecoderBounds
public import Papers.arxiv_2510_09218.ThermalMemoryBound

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Results: Partial Self-Correction, Energy Barrier, Distance, and Memory Time in Layer Codes

This module assembles the Layer Code construction (`LayerCodeProps`), the 4-stage Concatenated
Matching Decoder and its energy-barrier and distance bounds (`DecoderBounds`), and the
Bravyi–Haah thermal memory-error bound (`ThermalMemoryBound`) to prove all headline results of
`arXiv:2510.09218` unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2510_09218.GoodQuantumTannerFamily`: a family of LDPC CSS codes with linear
  encoding rate, linear $X$- and $Z$-confinement, linear-distance Pauli decoder `QTCD`, and
  bounding-box coordinate embeddings `LayerCoords`.
* `Papers.arxiv_2510_09218.layerCodeBarrierConst`,
  `Papers.arxiv_2510_09218.layerCodeMinSize`,
  `Papers.arxiv_2510_09218.layerCodeErrorPrefactor`: explicit universal constants for Lemma 1,
  Theorem 1, and the memory-time corollaries.

## Main results

* `layerCode_numLogicalQubits_linear`: linear logical-qubit scaling `r₀ L ≤ k_LC ≤ 2 L`
  (`arXiv:2510.09218`, L183 & L206).
* `layerCode_card_checks_le_cube`: cubic check-count bound `N_LC ≤ 28 L^3`
  (`arXiv:2510.09218`, L183 & L215).
* `cmd_energy_barrier` (**Lemma 1**, `arXiv:2510.09218`, L359–370): Algorithm 1 achieves linear
  decoder energy barrier `m = ⌊c L⌋₊` on Layer Codes based on good Quantum Tanner Codes.
* `cmd_distance` (**Lemma 2**, `arXiv:2510.09218`, Appendix B, L475–495): Algorithm 1 achieves
  quadratic decoder distance `d_CMD = ⌊α L^2⌋₊` on extended Layer Codes based on good Quantum
  Tanner Codes.
* `partial_self_correction_layer_codes` (**Theorem 1**, `arXiv:2510.09218`, L171–184):
  `‖ρ₀ - Φ_ec(ρ(t))‖₁ ≤ C₀ t exp(-(a c β - r log 2) L + 3 log L)` for
  `L ≤ v^{-1/3} exp((1 - a) β / 3)`.
* `layer_code_memory_time` (**Corollary, Eq. (191)**, `arXiv:2510.09218`, L188–194):
  memory time `T_mem ≥ (ε / C₀) exp((a c β - r log 2) L - 3 log L)`.
* `layer_code_memory_time_optimal` (**Corollary, Eq. (198)**, `arXiv:2510.09218`, L195–201):
  optimal-size memory time `T_mem• ≥ (ε / C₀) exp(c₁ a c β exp((1 - a) β / 3))`.
* `layer_code_memory_time_improved` (**Looser-regime scaling, Eqs. (213)–(226)**,
  `arXiv:2510.09218`, L210–227): improved memory time
  `T_mem• ≥ (ε / C₀) exp(c₂ √(v⁻¹ (a c)^3) β^{3/2} exp((1 - a) β / 2))` for
  `L = Θ(√(a c β / v) exp((1 - a) β / 2))`.
-/

public section

namespace Papers.arxiv_2510_09218

open InformationTheory.Coding

section Family

/-- A family of good qLDPC CSS codes (such as good Quantum Tanner Codes) equipped with linear
encoding rate, linear $X$- and $Z$-confinement, a linear-distance Pauli decoder `QTCD`, and
cubic bounding-box Layer Code coordinate embeddings (`arXiv:2510.09218`, L172, L359–369,
L475–495). -/
structure GoodQuantumTannerFamily {ι : Type*}
    (rowX : ι → Type*) (rowZ : ι → Type*) (Q : ι → Type*)
    [∀ i, Fintype (rowX i)] [∀ i, Fintype (rowZ i)] [∀ i, Fintype (Q i)]
    [∀ i, DecidableEq (rowX i)] [∀ i, DecidableEq (rowZ i)] [∀ i, DecidableEq (Q i)] where
  /-- Linear system size `L_i ≥ 1` of the `i`-th Layer Code bounding box. -/
  L : ι → ℕ
  /-- Each linear system size is positive. -/
  L_pos : ∀ i, 1 ≤ L i
  /-- The `i`-th input CSS code. -/
  code : ∀ i, CSSCode (rowX i) (rowZ i) (Q i)
  /-- Coordinate embedding of the `i`-th input code into the `(L i) × (L i) × (L i)` grid. -/
  coords : ∀ i, LayerCoords (rowX i) (Q i) (rowZ i) (L i) (L i) (L i)
  /-- Uniform check-weight upper bound `w`. -/
  w : ℕ
  /-- Uniform qubit-degree upper bound `w'`. -/
  w' : ℕ
  /-- Uniform $X$-check weight bound. -/
  xCheckWeight_le : ∀ i (a : rowX i), hammingNorm ((code i).hX.row a) ≤ w
  /-- Uniform $Z$-check weight bound. -/
  zCheckWeight_le : ∀ i (b : rowZ i), hammingNorm ((code i).hZ.row b) ≤ w
  /-- Uniform $X$-check qubit degree bound. -/
  xCheckDegree_le : ∀ i (q : Q i), hammingNorm ((code i).hX.col q) ≤ w'
  /-- Uniform $Z$-check qubit degree bound. -/
  zCheckDegree_le : ∀ i (q : Q i), hammingNorm ((code i).hZ.col q) ≤ w'
  /-- Positive asymptotic encoding rate lower bound `r₀` (`k_i ≥ r₀ L_i`). -/
  rateLower : ℝ
  /-- The encoding rate lower bound is strictly positive. -/
  rateLower_pos : 0 < rateLower
  /-- Linear number of encoded logical qubits (`arXiv:2510.09218`, L183 & L206). -/
  numLogicalQubits_ge : ∀ i, rateLower * (L i : ℝ) ≤
    ((code i).toStabilizerCode.numLogicalQubits : ℝ)
  /-- Linear confinement slope `γ > 0` (`arXiv:2510.09218`, L368). -/
  confSlope : ℝ
  /-- The confinement slope is strictly positive. -/
  confSlope_pos : 0 < confSlope
  /-- Linear confinement radius coefficient `η > 0` (`d₀(i) ≥ η L_i`). -/
  confRange : ℝ
  /-- The confinement radius coefficient is strictly positive. -/
  confRange_pos : 0 < confRange
  /-- Confinement radius `d₀(i)` for the `i`-th instance. -/
  dConf : ι → ℕ
  /-- Linear lower bound on the confinement radius. -/
  dConf_ge : ∀ i, confRange * (L i : ℝ) ≤ (dConf i : ℝ)
  /-- Linear $X$-confinement of `code i`. -/
  xConfinement : ∀ i, HasLinearXConfinement (code i) confSlope (dConf i)
  /-- Linear $Z$-confinement of `code i`. -/
  zConfinement : ∀ i, HasLinearXConfinement (code i).swapXZ confSlope (dConf i)
  /-- Input CSS Pauli decoder `QTCD` (`arXiv:2510.09218`, Algorithm 1, L261). -/
  qtcd : ∀ i, CSSPauliDecoder (code i)
  /-- Linear decoder-distance constant `δ > 0` (`d_QTCD(i) ≥ δ L_i`, L493). -/
  decDistConst : ℝ
  /-- The decoder-distance constant is strictly positive. -/
  decDistConst_pos : 0 < decDistConst
  /-- Explicit decoder distance `d_QTCD(i)` of `qtcd i`. -/
  dDec : ι → ℕ
  /-- Linear lower bound on the input decoder distance. -/
  dDec_ge : ∀ i, decDistConst * (L i : ℝ) ≤ (dDec i : ℝ)
  /-- `qtcd i` achieves $X$-decoder distance `dDec i`. -/
  qtcd_xDistance : ∀ i, (qtcd i).xDec.HasDistance (dDec i)
  /-- `qtcd i` achieves $Z$-decoder distance `dDec i`. -/
  qtcd_zDistance : ∀ i, (qtcd i).zDec.HasDistance (dDec i)

variable {ι : Type*}
  {rowX : ι → Type*} {rowZ : ι → Type*} {Q : ι → Type*}
  [∀ i, Fintype (rowX i)] [∀ i, Fintype (rowZ i)] [∀ i, Fintype (Q i)]
  [∀ i, DecidableEq (rowX i)] [∀ i, DecidableEq (rowZ i)] [∀ i, DecidableEq (Q i)]

/-- Universal cubic volume constant `v = 28` such that `N_LC ≤ v L^3` for all `L ≥ 1`. -/
@[expose] def layerCodeVolumeConst : ℝ := 28

/-- Universal logical-qubit rate upper bound `r = 2` such that `k_LC ≤ r L` for all `L ≥ 1`. -/
@[expose] def layerCodeRateUpperConst : ℝ := 2

/-- Energy-penalty inflation factor `K = max(1, w', ⌊w w' / 2⌋)` of Algorithm 1. -/
@[expose] def layerCodePenaltyInflation (fam : GoodQuantumTannerFamily rowX rowZ Q) : ℕ :=
  max 1 (max fam.w' (fam.w * fam.w' / 2))

/-- Explicit linear energy-barrier slope `c > 0` achieved by Algorithm 1 on `fam`. -/
@[expose] noncomputable def layerCodeBarrierConst (fam : GoodQuantumTannerFamily rowX rowZ Q) : ℝ :=
  fam.confSlope * min fam.decDistConst fam.confRange /
    (4 * (layerCodePenaltyInflation fam : ℝ))

/-- Explicit threshold system size `L₀` above which the additive shift `f` and locality `s₀` are
absorbed into `layerCodeBarrierConst fam * L`. -/
@[expose] noncomputable def layerCodeMinSize (fam : GoodQuantumTannerFamily rowX rowZ Q)
    (s₀ f : ℕ) : ℕ :=
  max 1 (max
    ⌈2 * ((max 1 fam.w * s₀ : ℕ) : ℝ) / min fam.decDistConst fam.confRange⌉₊
    ⌈((f + 1 : ℕ) : ℝ) / layerCodeBarrierConst fam⌉₊)

/-- Explicit positive prefactor `C₀` in Theorem 1 and the memory-time corollaries. -/
@[expose] noncomputable def layerCodeErrorPrefactor (f : ℕ) (hMax bathDensity : ℝ) : ℝ :=
  max 1 (4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * bathDensity * layerCodeVolumeConst * Real.exp 1)

/-- The linear energy-barrier slope `layerCodeBarrierConst fam` is strictly positive. -/
theorem layerCodeBarrierConst_pos (fam : GoodQuantumTannerFamily rowX rowZ Q) :
    0 < layerCodeBarrierConst fam := by
  have hK : (0 : ℝ) < (layerCodePenaltyInflation fam : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _) :
      0 < layerCodePenaltyInflation fam)
  have hη : 0 < min fam.decDistConst fam.confRange :=
    lt_min fam.decDistConst_pos fam.confRange_pos
  exact div_pos (mul_pos fam.confSlope_pos hη) (mul_pos (by norm_num) hK)

/-- The Theorem 1 error prefactor `layerCodeErrorPrefactor f hMax bathDensity` is strictly
positive. -/
theorem layerCodeErrorPrefactor_pos (f : ℕ) (hMax bathDensity : ℝ) :
    0 < layerCodeErrorPrefactor f hMax bathDensity :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- **Linear logical-qubit scaling (`arXiv:2510.09218`, L183 & L206)**: every Layer Code in the
family encodes `k_LC = k_in` logical qubits satisfying `r₀ L ≤ k_LC ≤ 2 L`. -/
theorem layerCode_numLogicalQubits_linear (fam : GoodQuantumTannerFamily rowX rowZ Q) (i : ι) :
    fam.rateLower * (fam.L i : ℝ) ≤
      ((layerCode (fam.code i) (fam.coords i)).toStabilizerCode.numLogicalQubits : ℝ) ∧
    ((layerCode (fam.code i) (fam.coords i)).toStabilizerCode.numLogicalQubits : ℝ) ≤
      layerCodeRateUpperConst * (fam.L i : ℝ) := by
  rw [layerCode_numLogicalQubits]
  refine ⟨fam.numLogicalQubits_ge i, ?_⟩
  have hcardQ : Fintype.card (Q i) ≤ fam.L i + 1 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ (fam.coords i).yGrey_inj
  have hk_le : (fam.code i).toStabilizerCode.numLogicalQubits ≤ Fintype.card (Q i) := by
    rw [CSSCode.numLogicalQubits_toStabilizerCode]
    exact le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hL1 : 1 ≤ fam.L i := fam.L_pos i
  have hk_2L : (fam.code i).toStabilizerCode.numLogicalQubits ≤ 2 * fam.L i := by omega
  have hcast : ((fam.code i).toStabilizerCode.numLogicalQubits : ℝ) ≤
      ((2 * fam.L i : ℕ) : ℝ) := by exact_mod_cast hk_2L
  simpa [layerCodeRateUpperConst, Nat.cast_mul, Nat.cast_ofNat] using hcast

/-- **Cubic check-count bound (`arXiv:2510.09218`, L183 & L215)**: the total number of stabilizer
checks `N_LC = |LayerZCheck| + |LayerXCheck|` satisfies `N_LC ≤ 28 L^3`. -/
theorem layerCode_card_checks_le_cube (fam : GoodQuantumTannerFamily rowX rowZ Q) (i : ι) :
    ((Fintype.card (LayerZCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) +
      Fintype.card (LayerXCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) : ℕ) : ℝ) ≤
      layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) := by
  have hX : Fintype.card (rowX i) ≤ fam.L i + 1 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ (fam.coords i).zBlue_inj
  have hQ : Fintype.card (Q i) ≤ fam.L i + 1 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ (fam.coords i).yGrey_inj
  have hZ : Fintype.card (rowZ i) ≤ fam.L i + 1 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ (fam.coords i).xRed_inj
  have hL : 1 ≤ fam.L i := fam.L_pos i
  have hsum :
      Fintype.card (LayerZCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) +
        Fintype.card (LayerXCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) ≤
      28 * (fam.L i) ^ 3 := by
    rw [add_comm, layerCode_card_checks_eq]
    have h1 : fam.L i + 1 ≤ 2 * fam.L i := by omega
    have h2 : (fam.L i + 1) * (fam.L i + 1) + fam.L i * fam.L i ≤ 5 * (fam.L i) ^ 2 := by
      nlinarith
    have h3 : (fam.L i + 1) * fam.L i + fam.L i * (fam.L i + 1) ≤ 4 * (fam.L i) ^ 2 := by
      nlinarith
    have h4 : fam.L i * fam.L i + (fam.L i + 1) * (fam.L i + 1) ≤ 5 * (fam.L i) ^ 2 := by
      nlinarith
    have hA : Fintype.card (rowX i) * ((fam.L i + 1) * (fam.L i + 1) + fam.L i * fam.L i) ≤
        (2 * fam.L i) * (5 * (fam.L i) ^ 2) :=
      Nat.mul_le_mul (le_trans hX h1) h2
    have hB : Fintype.card (Q i) * ((fam.L i + 1) * fam.L i + fam.L i * (fam.L i + 1)) ≤
        (2 * fam.L i) * (4 * (fam.L i) ^ 2) :=
      Nat.mul_le_mul (le_trans hQ h1) h3
    have hC : Fintype.card (rowZ i) * (fam.L i * fam.L i + (fam.L i + 1) * (fam.L i + 1)) ≤
        (2 * fam.L i) * (5 * (fam.L i) ^ 2) :=
      Nat.mul_le_mul (le_trans hZ h1) h4
    calc
      Fintype.card (rowX i) * ((fam.L i + 1) * (fam.L i + 1) + fam.L i * fam.L i) +
          Fintype.card (Q i) * ((fam.L i + 1) * fam.L i + fam.L i * (fam.L i + 1)) +
          Fintype.card (rowZ i) * (fam.L i * fam.L i + (fam.L i + 1) * (fam.L i + 1))
        ≤ (2 * fam.L i) * (5 * (fam.L i) ^ 2) + (2 * fam.L i) * (4 * (fam.L i) ^ 2) +
            (2 * fam.L i) * (5 * (fam.L i) ^ 2) := by omega
      _ = 28 * (fam.L i) ^ 3 := by ring
  have hcast : ((Fintype.card (LayerZCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) +
      Fintype.card (LayerXCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) : ℕ) : ℝ) ≤
      ((28 * (fam.L i) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hsum
  simpa [layerCodeVolumeConst, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast

/-- Explicit shifted energy-barrier construction for Algorithm 1: for
`L_i ≥ layerCodeMinSize fam s₀ f`, there is `m : ℕ` with `layerCodeBarrierConst fam * L_i ≤ m`
such that Algorithm 1 achieves `s₀`-local Pauli energy barrier `m + f` (`arXiv:2510.09218`,
Lemma 1 & Appendix A L442). -/
theorem cmd_energy_barrier_with_shift (fam : GoodQuantumTannerFamily rowX rowZ Q)
    (s₀ f : ℕ) {i : ι} (hi : layerCodeMinSize fam s₀ f ≤ fam.L i) :
    ∃ m : ℕ,
      layerCodeBarrierConst fam * (fam.L i : ℝ) ≤ (m : ℝ) ∧
      (cmdPauliDecoder (fam.code i) (fam.coords i) (fam.qtcd i)).HasEnergyBarrier s₀ (m + f) := by
  let K : ℕ := layerCodePenaltyInflation fam
  let η : ℝ := min fam.decDistConst fam.confRange
  let c : ℝ := layerCodeBarrierConst fam
  have hK_pos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hγ_pos : 0 < fam.confSlope := fam.confSlope_pos
  have hη_pos : 0 < η := lt_min fam.decDistConst_pos fam.confRange_pos
  have hc_pos : 0 < c := layerCodeBarrierConst_pos fam
  have hL_loc : 2 * ((max 1 fam.w * s₀ : ℕ) : ℝ) / η ≤ (fam.L i : ℝ) := by
    have h1 : ⌈2 * ((max 1 fam.w * s₀ : ℕ) : ℝ) / η⌉₊ ≤ fam.L i :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hi
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hL_shift : ((f + 1 : ℕ) : ℝ) / c ≤ (fam.L i : ℝ) := by
    have h1 : ⌈((f + 1 : ℕ) : ℝ) / c⌉₊ ≤ fam.L i :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hi
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  let m_in : ℕ := ⌊fam.confSlope * η * (fam.L i : ℝ) / 2⌋₊
  have hm_in_le : (m_in : ℝ) ≤ fam.confSlope * η * (fam.L i : ℝ) / 2 :=
    Nat.floor_le (by positivity)
  have hm_in_gt : fam.confSlope * η * (fam.L i : ℝ) / 2 - 1 < (m_in : ℝ) := by
    have hlt := Nat.lt_floor_add_one (fam.confSlope * η * (fam.L i : ℝ) / 2)
    linarith
  have hm_dec : (m_in : ℝ) ≤ fam.confSlope * (fam.dDec i : ℝ) := by
    have h1 : η * (fam.L i : ℝ) ≤ (fam.dDec i : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) (fam.dDec_ge i)
    have h2 : fam.confSlope * η * (fam.L i : ℝ) / 2 ≤ fam.confSlope * (η * (fam.L i : ℝ)) := by
      have hnonneg : 0 ≤ fam.confSlope * (η * (fam.L i : ℝ)) := by positivity
      linarith
    exact le_trans hm_in_le (le_trans h2 (mul_le_mul_of_nonneg_left h1 hγ_pos.le))
  have hm_conf : (m_in : ℝ) + fam.confSlope * ((max 1 fam.w * s₀ : ℕ) : ℝ) ≤
      fam.confSlope * (fam.dConf i : ℝ) := by
    have h1 : η * (fam.L i : ℝ) ≤ (fam.dConf i : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)) (fam.dConf_ge i)
    have h2 : 2 * ((max 1 fam.w * s₀ : ℕ) : ℝ) ≤ η * (fam.L i : ℝ) := by
      have := (div_le_iff₀ hη_pos).mp hL_loc
      linarith
    have h3 : fam.confSlope * ((max 1 fam.w * s₀ : ℕ) : ℝ) ≤
        fam.confSlope * η * (fam.L i : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_left h2 hγ_pos.le
      linarith
    have h4 : fam.confSlope * η * (fam.L i : ℝ) ≤ fam.confSlope * (fam.dConf i : ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hγ_pos.le
    linarith
  have hX_in : (fam.qtcd i).xDec.HasEnergyBarrier (max 1 fam.w * s₀) m_in :=
    confinement_implies_xDecoderEnergyBarrier hγ_pos (fam.xConfinement i)
      (fam.qtcd_xDistance i) hm_dec hm_conf
  have hZ_in : (fam.qtcd i).zDec.HasEnergyBarrier (max 1 fam.w * s₀) m_in :=
    confinement_implies_xDecoderEnergyBarrier hγ_pos (fam.zConfinement i)
      (fam.qtcd_zDistance i) hm_dec hm_conf
  have hdiv_ge : 2 * c * (fam.L i : ℝ) - 1 ≤ ((m_in / K : ℕ) : ℝ) := by
    have hmod : m_in = K * (m_in / K) + m_in % K := (Nat.div_add_mod m_in K).symm
    have hrem : m_in % K ≤ K - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt m_in hK_pos)
    have hK_mul : (m_in : ℝ) ≤ (K : ℝ) * ((m_in / K : ℕ) : ℝ) + ((K : ℝ) - 1) := by
      have h1 : m_in ≤ K * (m_in / K) + (K - 1) := by omega
      have h1R : (m_in : ℝ) ≤ ((K * (m_in / K) + (K - 1) : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.succ_le_of_lt hK_pos), Nat.cast_one] at h1R
      exact h1R
    have hcK : 2 * c * (fam.L i : ℝ) * (K : ℝ) = fam.confSlope * η * (fam.L i : ℝ) / 2 := by
      have hKne : (layerCodePenaltyInflation fam : ℝ) ≠ 0 := hK_posR.ne'
      simp only [c, layerCodeBarrierConst, K, η]
      field_simp [hKne]
      ring
    have hmul : (2 * c * (fam.L i : ℝ) - 1) * (K : ℝ) ≤ ((m_in / K : ℕ) : ℝ) * (K : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hK_posR
  have hf1_le : ((f + 1 : ℕ) : ℝ) ≤ c * (fam.L i : ℝ) := by
    have := (div_le_iff₀ hc_pos).mp hL_shift
    linarith
  have hf_le_div : f ≤ m_in / K := by
    have hfR : (f : ℝ) ≤ ((m_in / K : ℕ) : ℝ) := by
      have : ((f + 1 : ℕ) : ℝ) = (f : ℝ) + 1 := by norm_cast
      linarith
    exact_mod_cast hfR
  refine ⟨m_in / K - f, ?_, ?_⟩
  · have hsub : ((m_in / K - f : ℕ) : ℝ) = ((m_in / K : ℕ) : ℝ) - (f : ℝ) :=
      Nat.cast_sub hf_le_div
    have : ((f + 1 : ℕ) : ℝ) = (f : ℝ) + 1 := by norm_cast
    linarith
  · have hadd : m_in / K - f + f = m_in / K := Nat.sub_add_cancel hf_le_div
    have hKmul : K * (m_in / K - f + f) ≤ m_in := by
      rw [hadd]
      exact Nat.mul_div_le m_in K
    exact cmdPauliDecoder_energyBarrier (fam.code i) (fam.coords i) (fam.qtcd i)
      (fam.xCheckWeight_le i) (fam.zCheckWeight_le i) (fam.xCheckDegree_le i)
      (fam.zCheckDegree_le i) hX_in hZ_in hKmul

/-- **Lemma 1 (Concatenated matching decoder energy barrier)** (`arXiv:2510.09218`, L359–370):
for Layer Codes based on a family of good Quantum Tanner Codes and any locality `s₀`, there exist
`c > 0` and `L₀ : ℕ` such that Algorithm 1 achieves `s₀`-local Pauli energy barrier `⌊c L_i⌋₊` for
every instance with `L₀ ≤ L_i`. -/
theorem cmd_energy_barrier (fam : GoodQuantumTannerFamily rowX rowZ Q) (s₀ : ℕ) :
    ∃ c > 0, ∃ L₀ : ℕ, ∀ i, L₀ ≤ fam.L i →
      (cmdPauliDecoder (fam.code i) (fam.coords i) (fam.qtcd i)).HasEnergyBarrier s₀
        ⌊c * (fam.L i : ℝ)⌋₊ := by
  refine ⟨layerCodeBarrierConst fam, layerCodeBarrierConst_pos fam,
    layerCodeMinSize fam s₀ 0, fun i hi ↦ ?_⟩
  obtain ⟨m, hm_ge, hbar⟩ := cmd_energy_barrier_with_shift fam s₀ 0 hi
  have hle : ⌊layerCodeBarrierConst fam * (fam.L i : ℝ)⌋₊ ≤ m := Nat.floor_le_of_le hm_ge
  intro steps hloc hpen
  exact hbar steps hloc fun j hj ↦ lt_of_lt_of_le (hpen j hj) (by omega)

/-- **Lemma 2 (Concatenated matching decoder distance)** (`arXiv:2510.09218`, Appendix B,
L475–495): for extended Layer Codes based on a family of good Quantum Tanner Codes, there exists
`α > 0` such that Algorithm 1 achieves quadratic Pauli decoder distance `⌊α L_i^2⌋₊` for every
instance `i`. -/
theorem cmd_distance (fam : GoodQuantumTannerFamily rowX rowZ Q) :
    ∃ α > 0, ∀ i,
      (cmdPauliDecoder (fam.code i) (fam.coords i) (fam.qtcd i)).HasDistance
        ⌊α * ((fam.L i : ℝ) ^ 2)⌋₊ := by
  let w1 : ℕ := max 1 fam.w
  have hw1_pos : (0 : ℝ) < (w1 : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _) : 0 < w1)
  let α : ℝ := fam.decDistConst / (4 * (w1 : ℝ))
  have hα_pos : 0 < α := div_pos fam.decDistConst_pos (mul_pos (by norm_num) hw1_pos)
  refine ⟨α, hα_pos, fun i ↦ ?_⟩
  have hfloor : (⌊α * ((fam.L i : ℝ) ^ 2)⌋₊ : ℝ) ≤ α * ((fam.L i : ℝ) ^ 2) :=
    Nat.floor_le (by positivity)
  have hmulR : (4 * w1 * ⌊α * ((fam.L i : ℝ) ^ 2)⌋₊ : ℝ) ≤
      (((fam.L i + 1 : ℕ) * fam.dDec i : ℕ) : ℝ) := by
    have h1 : (4 * (w1 : ℝ)) * α = fam.decDistConst := by
      simp only [α]; field_simp [hw1_pos.ne']
    have h2 : (4 * (w1 : ℝ)) * (⌊α * ((fam.L i : ℝ) ^ 2)⌋₊ : ℝ) ≤
        fam.decDistConst * ((fam.L i : ℝ) ^ 2) := by
      calc
        (4 * (w1 : ℝ)) * (⌊α * ((fam.L i : ℝ) ^ 2)⌋₊ : ℝ)
          ≤ (4 * (w1 : ℝ)) * (α * ((fam.L i : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hfloor (by positivity)
        _ = ((4 * (w1 : ℝ)) * α) * ((fam.L i : ℝ) ^ 2) := by ring
        _ = fam.decDistConst * ((fam.L i : ℝ) ^ 2) := by rw [h1]
    have h3 : fam.decDistConst * ((fam.L i : ℝ) ^ 2) ≤ (fam.L i : ℝ) * (fam.dDec i : ℝ) := by
      have hd := fam.dDec_ge i
      calc
        fam.decDistConst * ((fam.L i : ℝ) ^ 2)
          = (fam.L i : ℝ) * (fam.decDistConst * (fam.L i : ℝ)) := by ring
        _ ≤ (fam.L i : ℝ) * (fam.dDec i : ℝ) :=
            mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
    have h4 : (fam.L i : ℝ) * (fam.dDec i : ℝ) ≤ ((fam.L i + 1 : ℕ) : ℝ) * (fam.dDec i : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (fam.L i)) (Nat.cast_nonneg _)
    have hcast : (4 * w1 * ⌊α * ((fam.L i : ℝ) ^ 2)⌋₊ : ℝ) =
        (4 * (w1 : ℝ)) * (⌊α * ((fam.L i : ℝ) ^ 2)⌋₊ : ℝ) := by ring
    rw [hcast, Nat.cast_mul]
    exact le_trans h2 (le_trans h3 h4)
  have hmulN : 4 * max 1 fam.w * ⌊α * ((fam.L i : ℝ) ^ 2)⌋₊ ≤
      min (min (fam.L i + 1) (fam.L i + 1)) (fam.L i + 1) * fam.dDec i := by
    simp only [min_self]
    exact_mod_cast hmulR
  exact cmdPauliDecoder_distance (fam.code i) (fam.coords i) (fam.qtcd i)
    (fam.xCheckWeight_le i) (fam.zCheckWeight_le i)
    (fam.qtcd_xDistance i) (fam.qtcd_zDistance i) hmulN

/-- Core unified exponential bound on Layer Codes before specializing the upper bound on `L`:
for `L_i ≥ layerCodeMinSize fam s₀ f`,
`‖ρ₀ - Φ_ec(ρ(t))‖₁ ≤ 4 (2 f + 1) hMax bathDensity v t`
`· exp(-(a c β - r log 2 - v L^2 e^{-(1-a) β}) L + 3 log L)`. -/
private lemma layerCode_unified_memory_error_bound
    (fam : GoodQuantumTannerFamily rowX rowZ Q)
    {s₀ f : ℕ} {hMax bathDensity β a : ℝ}
    (hhMax : 0 ≤ hMax) (hDens : 0 ≤ bathDensity) (hβ : 0 ≤ β) (ha : 0 ≤ a)
    {i : ι} (hi : layerCodeMinSize fam s₀ f ≤ fam.L i)
    {α : Type*} [Fintype α]
    (bath : DaviesBath (layerCode (fam.code i) (fam.coords i)) β s₀ f hMax α)
    (hcard : (Fintype.card α : ℝ) ≤ bathDensity *
      ((Fintype.card (LayerZCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) +
        Fintype.card (LayerXCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) : ℕ) :
        ℝ))
    {ρ₀ : Matrix (LayerQubit (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i) → ZMod 2)
      (LayerQubit (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i) → ZMod 2) ℂ}
    (hρ₀ : Cslib.Quantum.IsDensityMatrix ρ₀)
    (hcode : syndromeProj (layerCode (fam.code i) (fam.coords i)) (0, 0) * ρ₀ *
      syndromeProj (layerCode (fam.code i) (fam.coords i)) (0, 0) = ρ₀)
    {t : ℝ} (ht : 0 ≤ t) :
    (ρ₀ - recoveryMap (layerCode (fam.code i) (fam.coords i))
      (cmdPauliDecoder (fam.code i) (fam.coords i) (fam.qtcd i))
      (evolveState bath ρ₀ t)).traceNorm ≤
      4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * bathDensity * layerCodeVolumeConst * t *
        Real.exp (-(a * layerCodeBarrierConst fam * β - layerCodeRateUpperConst * Real.log 2) *
          (fam.L i : ℝ) +
          layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) * Real.exp (-(1 - a) * β) +
          3 * Real.log (fam.L i : ℝ)) := by
  let C_LC := layerCode (fam.code i) (fam.coords i)
  let dec := cmdPauliDecoder (fam.code i) (fam.coords i) (fam.qtcd i)
  let N_LC : ℕ :=
    Fintype.card (LayerZCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) +
      Fintype.card (LayerXCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i))
  obtain ⟨m, hm_ge, hbar⟩ := cmd_energy_barrier_with_shift fam s₀ f hi
  have hraw := bravyi_haah_chernoff_memory_error_bound bath dec hbar hβ ha hρ₀ hcode ht hhMax
  have hN_le : (N_LC : ℝ) ≤ layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) :=
    layerCode_card_checks_le_cube fam i
  have hL_pos : (0 : ℝ) < (fam.L i : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (fam.L_pos i))
  have hcard_le : (Fintype.card α : ℝ) ≤
      bathDensity * layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) := by
    calc
      (Fintype.card α : ℝ) ≤ bathDensity * (N_LC : ℝ) := hcard
      _ ≤ bathDensity * (layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left hN_le hDens
      _ = bathDensity * layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) := by ring
  have hk_le : (C_LC.toStabilizerCode.numLogicalQubits : ℝ) ≤
      layerCodeRateUpperConst * (fam.L i : ℝ) :=
    (layerCode_numLogicalQubits_linear fam i).2
  have h2k : (2 : ℝ) ^ C_LC.toStabilizerCode.numLogicalQubits ≤
      Real.exp (layerCodeRateUpperConst * Real.log 2 * (fam.L i : ℝ)) := by
    have hpow : ((2 : ℝ) ^ C_LC.toStabilizerCode.numLogicalQubits : ℝ) =
        Real.exp ((C_LC.toStabilizerCode.numLogicalQubits : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [hpow]
    apply Real.exp_le_exp.mpr
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc
      (C_LC.toStabilizerCode.numLogicalQubits : ℝ) * Real.log 2
        ≤ (layerCodeRateUpperConst * (fam.L i : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hk_le hlog2
      _ = layerCodeRateUpperConst * Real.log 2 * (fam.L i : ℝ) := by ring
  have hexp_m : Real.exp (-a * β * (m : ℝ)) ≤
      Real.exp (-a * layerCodeBarrierConst fam * β * (fam.L i : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h1 : a * β * (layerCodeBarrierConst fam * (fam.L i : ℝ)) ≤ a * β * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hm_ge (mul_nonneg ha hβ)
    linarith
  have hbinom : (1 + Real.exp (-(1 - a) * β)) ^ N_LC ≤
      Real.exp (layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) * Real.exp (-(1 - a) * β)) := by
    have h1 : 1 + Real.exp (-(1 - a) * β) ≤ Real.exp (Real.exp (-(1 - a) * β)) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    calc
      (1 + Real.exp (-(1 - a) * β)) ^ N_LC
        ≤ (Real.exp (Real.exp (-(1 - a) * β))) ^ N_LC :=
          pow_le_pow_left₀ (by positivity) h1 N_LC
      _ = Real.exp ((N_LC : ℝ) * Real.exp (-(1 - a) * β)) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) * Real.exp (-(1 - a) * β)) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right hN_le (Real.exp_pos _).le
  have hL3_exp : (fam.L i : ℝ) ^ 3 = Real.exp (3 * Real.log (fam.L i : ℝ)) := by
    rw [show (3 : ℝ) * Real.log (fam.L i : ℝ) = ((3 : ℕ) : ℝ) * Real.log (fam.L i : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hL_pos]
  have hv_nonneg : (0 : ℝ) ≤ layerCodeVolumeConst := by norm_num [layerCodeVolumeConst]
  have hprod_le :
      (Fintype.card α : ℝ) * ((2 : ℝ) ^ C_LC.toStabilizerCode.numLogicalQubits *
        Real.exp (-a * β * (m : ℝ)) * (1 + Real.exp (-(1 - a) * β)) ^ N_LC) ≤
      bathDensity * layerCodeVolumeConst *
        Real.exp (-(a * layerCodeBarrierConst fam * β - layerCodeRateUpperConst * Real.log 2) *
          (fam.L i : ℝ) +
          layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) * Real.exp (-(1 - a) * β) +
          3 * Real.log (fam.L i : ℝ)) := by
    calc
      (Fintype.card α : ℝ) * ((2 : ℝ) ^ C_LC.toStabilizerCode.numLogicalQubits *
          Real.exp (-a * β * (m : ℝ)) * (1 + Real.exp (-(1 - a) * β)) ^ N_LC)
        ≤ (bathDensity * layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3)) *
            (Real.exp (layerCodeRateUpperConst * Real.log 2 * (fam.L i : ℝ)) *
              Real.exp (-a * layerCodeBarrierConst fam * β * (fam.L i : ℝ)) *
              Real.exp (layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) * Real.exp (-(1 - a) * β))) :=
          mul_le_mul hcard_le
            (mul_le_mul (mul_le_mul h2k hexp_m (by positivity) (by positivity))
              hbinom (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = bathDensity * layerCodeVolumeConst *
            (Real.exp (layerCodeRateUpperConst * Real.log 2 * (fam.L i : ℝ)) *
              Real.exp (-a * layerCodeBarrierConst fam * β * (fam.L i : ℝ)) *
              Real.exp (layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) * Real.exp (-(1 - a) * β)) *
              Real.exp (3 * Real.log (fam.L i : ℝ))) := by
          rw [hL3_exp]; ring
      _ = bathDensity * layerCodeVolumeConst *
            Real.exp (-(a * layerCodeBarrierConst fam * β - layerCodeRateUpperConst * Real.log 2) *
              (fam.L i : ℝ) +
              layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) * Real.exp (-(1 - a) * β) +
              3 * Real.log (fam.L i : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
  have hstep :
      4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * (Fintype.card α : ℝ) * t *
        ((2 : ℝ) ^ C_LC.toStabilizerCode.numLogicalQubits * Real.exp (-a * β * (m : ℝ)) *
          (1 + Real.exp (-(1 - a) * β)) ^ N_LC) =
      (4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * t) *
        ((Fintype.card α : ℝ) * ((2 : ℝ) ^ C_LC.toStabilizerCode.numLogicalQubits *
          Real.exp (-a * β * (m : ℝ)) * (1 + Real.exp (-(1 - a) * β)) ^ N_LC)) := by ring
  calc
    (ρ₀ - recoveryMap C_LC dec (evolveState bath ρ₀ t)).traceNorm
      ≤ (4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * t) *
          ((Fintype.card α : ℝ) * ((2 : ℝ) ^ C_LC.toStabilizerCode.numLogicalQubits *
            Real.exp (-a * β * (m : ℝ)) * (1 + Real.exp (-(1 - a) * β)) ^ N_LC)) := by
          rw [← hstep]; exact hraw
    _ ≤ (4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * t) *
          (bathDensity * layerCodeVolumeConst *
            Real.exp (-(a * layerCodeBarrierConst fam * β - layerCodeRateUpperConst * Real.log 2) *
              (fam.L i : ℝ) +
              layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) * Real.exp (-(1 - a) * β) +
              3 * Real.log (fam.L i : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = 4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * bathDensity * layerCodeVolumeConst * t *
          Real.exp (-(a * layerCodeBarrierConst fam * β - layerCodeRateUpperConst * Real.log 2) *
            (fam.L i : ℝ) +
            layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) * Real.exp (-(1 - a) * β) +
            3 * Real.log (fam.L i : ℝ)) := by ring

/-- Explicit-constant form of **Theorem 1** (`arXiv:2510.09218`, L171–184): for any inverse
temperature `β ≥ 0`, any `0 < a < 1`, any Layer Code instance with
`layerCodeMinSize fam s₀ f ≤ L_i ≤ v^{-1/3} exp((1 - a) β / 3)`, any local Davies thermal bath,
any code-space density matrix `ρ₀`, and any `t ≥ 0`,
`‖ρ₀ - Φ_ec(ρ(t))‖₁ ≤ C₀ t exp(-(a c β - r log 2) L_i + 3 log L_i)`. -/
theorem partial_self_correction_layer_codes_explicit
    (fam : GoodQuantumTannerFamily rowX rowZ Q)
    {s₀ f : ℕ} {hMax bathDensity β a : ℝ}
    (hhMax : 0 ≤ hMax) (hDens : 0 ≤ bathDensity) (hβ : 0 ≤ β) (ha0 : 0 ≤ a)
    {i : ι} (hi : layerCodeMinSize fam s₀ f ≤ fam.L i)
    (hLmax : (fam.L i : ℝ) ≤
      layerCodeVolumeConst ^ (-(1 / 3 : ℝ)) * Real.exp ((1 - a) * β / 3))
    {α : Type*} [Fintype α]
    (bath : DaviesBath (layerCode (fam.code i) (fam.coords i)) β s₀ f hMax α)
    (hcard : (Fintype.card α : ℝ) ≤ bathDensity *
      ((Fintype.card (LayerZCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) +
        Fintype.card (LayerXCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) : ℕ) :
        ℝ))
    {ρ₀ : Matrix (LayerQubit (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i) → ZMod 2)
      (LayerQubit (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i) → ZMod 2) ℂ}
    (hρ₀ : Cslib.Quantum.IsDensityMatrix ρ₀)
    (hcode : syndromeProj (layerCode (fam.code i) (fam.coords i)) (0, 0) * ρ₀ *
      syndromeProj (layerCode (fam.code i) (fam.coords i)) (0, 0) = ρ₀)
    {t : ℝ} (ht : 0 ≤ t) :
    (ρ₀ - recoveryMap (layerCode (fam.code i) (fam.coords i))
      (cmdPauliDecoder (fam.code i) (fam.coords i) (fam.qtcd i))
      (evolveState bath ρ₀ t)).traceNorm ≤
      layerCodeErrorPrefactor f hMax bathDensity * t *
        Real.exp (-(a * layerCodeBarrierConst fam * β - layerCodeRateUpperConst * Real.log 2) *
          (fam.L i : ℝ) + 3 * Real.log (fam.L i : ℝ)) := by
  have hunif := layerCode_unified_memory_error_bound fam hhMax hDens hβ ha0 hi bath hcard hρ₀
    hcode ht
  have hv_pos : (0 : ℝ) < layerCodeVolumeConst := by norm_num [layerCodeVolumeConst]
  have hvL3 : layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) * Real.exp (-(1 - a) * β) ≤ 1 := by
    have hcube : (fam.L i : ℝ) ^ 3 ≤
        (layerCodeVolumeConst ^ (-(1 / 3 : ℝ)) * Real.exp ((1 - a) * β / 3)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hLmax 3
    have hrhs : (layerCodeVolumeConst ^ (-(1 / 3 : ℝ)) * Real.exp ((1 - a) * β / 3)) ^ 3 =
        layerCodeVolumeConst⁻¹ * Real.exp ((1 - a) * β) := by
      rw [mul_pow, ← Real.rpow_natCast (layerCodeVolumeConst ^ (-(1 / 3 : ℝ))) 3,
        ← Real.rpow_mul hv_pos.le, ← Real.exp_nat_mul]
      have h1 : (-(1 / 3 : ℝ)) * (3 : ℕ) = -1 := by norm_num
      have h2 : (3 : ℕ) * ((1 - a) * β / 3) = (1 - a) * β := by push_cast; ring
      rw [h1, h2, Real.rpow_neg_one]
    rw [hrhs] at hcube
    have hmul : layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) ≤ Real.exp ((1 - a) * β) := by
      calc
        layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3)
          ≤ layerCodeVolumeConst * (layerCodeVolumeConst⁻¹ * Real.exp ((1 - a) * β)) :=
            mul_le_mul_of_nonneg_left hcube hv_pos.le
        _ = (layerCodeVolumeConst * layerCodeVolumeConst⁻¹) * Real.exp ((1 - a) * β) := by ring
        _ = Real.exp ((1 - a) * β) := by rw [mul_inv_cancel₀ hv_pos.ne', one_mul]
    calc
      layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) * Real.exp (-(1 - a) * β)
        ≤ Real.exp ((1 - a) * β) * Real.exp (-(1 - a) * β) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = 1 := by
          rw [← Real.exp_add, show (1 - a) * β + -(1 - a) * β = 0 by ring, Real.exp_zero]
  have hexp_le :
      Real.exp (-(a * layerCodeBarrierConst fam * β - layerCodeRateUpperConst * Real.log 2) *
          (fam.L i : ℝ) +
          layerCodeVolumeConst * ((fam.L i : ℝ) ^ 3) * Real.exp (-(1 - a) * β) +
          3 * Real.log (fam.L i : ℝ)) ≤
      Real.exp 1 *
        Real.exp (-(a * layerCodeBarrierConst fam * β - layerCodeRateUpperConst * Real.log 2) *
          (fam.L i : ℝ) + 3 * Real.log (fam.L i : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hC0 : 4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * bathDensity * layerCodeVolumeConst * Real.exp 1 ≤
      layerCodeErrorPrefactor f hMax bathDensity :=
    le_max_right _ _
  calc
    (ρ₀ - recoveryMap (layerCode (fam.code i) (fam.coords i))
      (cmdPauliDecoder (fam.code i) (fam.coords i) (fam.qtcd i))
      (evolveState bath ρ₀ t)).traceNorm
      ≤ 4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * bathDensity * layerCodeVolumeConst * t *
          (Real.exp 1 *
            Real.exp (-(a * layerCodeBarrierConst fam * β - layerCodeRateUpperConst * Real.log 2) *
              (fam.L i : ℝ) + 3 * Real.log (fam.L i : ℝ))) :=
        le_trans hunif (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    _ = (4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * bathDensity * layerCodeVolumeConst * Real.exp 1) *
          (t * Real.exp (-(a * layerCodeBarrierConst fam * β -
            layerCodeRateUpperConst * Real.log 2) * (fam.L i : ℝ) +
            3 * Real.log (fam.L i : ℝ))) := by ring
    _ ≤ layerCodeErrorPrefactor f hMax bathDensity *
          (t * Real.exp (-(a * layerCodeBarrierConst fam * β -
            layerCodeRateUpperConst * Real.log 2) * (fam.L i : ℝ) +
            3 * Real.log (fam.L i : ℝ))) :=
        mul_le_mul_of_nonneg_right hC0 (by positivity)
    _ = layerCodeErrorPrefactor f hMax bathDensity * t *
          Real.exp (-(a * layerCodeBarrierConst fam * β - layerCodeRateUpperConst * Real.log 2) *
            (fam.L i : ℝ) + 3 * Real.log (fam.L i : ℝ)) := by ring

/-- **Theorem 1 (Partial Self-Correction in Layer Codes)** (`arXiv:2510.09218`, L171–184):
for any family of Layer Codes based on good Quantum Tanner Codes and local Davies bath parameters,
there exist constants `r, c, v, C₀ > 0` and `L₀ : ℕ` (independent of `β, a, i, ρ₀, t`) such that
for any `β ≥ 0`, `0 < a < 1`, any instance `i` with `L₀ ≤ L_i ≤ v^{-1/3} exp((1 - a) β / 3)`,
any local Davies thermal bath, any code-space state `ρ₀`, and any `t ≥ 0`,
`‖ρ₀ - Φ_ec(ρ(t))‖₁ ≤ C₀ t exp(-(a c β - r log 2) L_i + 3 log L_i)`. -/
theorem partial_self_correction_layer_codes (fam : GoodQuantumTannerFamily rowX rowZ Q)
    {s₀ f : ℕ} {hMax bathDensity : ℝ} (hhMax : 0 ≤ hMax) (hDens : 0 ≤ bathDensity) :
    ∃ r > 0, ∃ c > 0, ∃ v > 0, ∃ C₀ > 0, ∃ L₀ : ℕ,
      ∀ {β a : ℝ}, 0 ≤ β → 0 < a → a < 1 →
      ∀ {i : ι}, L₀ ≤ fam.L i →
        (fam.L i : ℝ) ≤ v ^ (-(1 / 3 : ℝ)) * Real.exp ((1 - a) * β / 3) →
      ∀ {α : Type*} [Fintype α]
        (bath : DaviesBath (layerCode (fam.code i) (fam.coords i)) β s₀ f hMax α),
        (Fintype.card α : ℝ) ≤ bathDensity *
          ((Fintype.card (LayerZCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) +
            Fintype.card (LayerXCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) :
            ℕ) : ℝ) →
      ∀ {ρ₀ : Matrix (LayerQubit (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i) → ZMod 2)
        (LayerQubit (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i) → ZMod 2) ℂ},
        Cslib.Quantum.IsDensityMatrix ρ₀ →
        syndromeProj (layerCode (fam.code i) (fam.coords i)) (0, 0) * ρ₀ *
          syndromeProj (layerCode (fam.code i) (fam.coords i)) (0, 0) = ρ₀ →
      ∀ {t : ℝ}, 0 ≤ t →
        (ρ₀ - recoveryMap (layerCode (fam.code i) (fam.coords i))
          (cmdPauliDecoder (fam.code i) (fam.coords i) (fam.qtcd i))
          (evolveState bath ρ₀ t)).traceNorm ≤
          C₀ * t * Real.exp (-(a * c * β - r * Real.log 2) * (fam.L i : ℝ) +
            3 * Real.log (fam.L i : ℝ)) :=
  ⟨layerCodeRateUpperConst, by norm_num [layerCodeRateUpperConst],
    layerCodeBarrierConst fam, layerCodeBarrierConst_pos fam,
    layerCodeVolumeConst, by norm_num [layerCodeVolumeConst],
    layerCodeErrorPrefactor f hMax bathDensity, layerCodeErrorPrefactor_pos f hMax bathDensity,
    layerCodeMinSize fam s₀ f,
    fun {_ _} hβ ha0 _ {_} hi hLmax {_ _} bath hcard {_} hρ₀ hcode {_} ht ↦
      partial_self_correction_layer_codes_explicit fam hhMax hDens hβ ha0.le hi hLmax bath hcard
        hρ₀ hcode ht⟩

/-- **Corollary (Layer Code memory time, Eq. (191))** (`arXiv:2510.09218`, L188–194):
under the hypotheses of Theorem 1, for any target infidelity `ε`, the memory error stays at
most `ε` for all times
`0 ≤ t ≤ (ε / C₀) exp((a c β - r log 2) L_i - 3 log L_i)`. -/
theorem layer_code_memory_time (fam : GoodQuantumTannerFamily rowX rowZ Q)
    {s₀ f : ℕ} {hMax bathDensity β a ε : ℝ}
    (hhMax : 0 ≤ hMax) (hDens : 0 ≤ bathDensity) (hβ : 0 ≤ β) (ha0 : 0 ≤ a)
    {i : ι} (hi : layerCodeMinSize fam s₀ f ≤ fam.L i)
    (hLmax : (fam.L i : ℝ) ≤
      layerCodeVolumeConst ^ (-(1 / 3 : ℝ)) * Real.exp ((1 - a) * β / 3))
    {α : Type*} [Fintype α]
    (bath : DaviesBath (layerCode (fam.code i) (fam.coords i)) β s₀ f hMax α)
    (hcard : (Fintype.card α : ℝ) ≤ bathDensity *
      ((Fintype.card (LayerZCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) +
        Fintype.card (LayerXCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) : ℕ) :
        ℝ))
    {ρ₀ : Matrix (LayerQubit (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i) → ZMod 2)
      (LayerQubit (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i) → ZMod 2) ℂ}
    (hρ₀ : Cslib.Quantum.IsDensityMatrix ρ₀)
    (hcode : syndromeProj (layerCode (fam.code i) (fam.coords i)) (0, 0) * ρ₀ *
      syndromeProj (layerCode (fam.code i) (fam.coords i)) (0, 0) = ρ₀)
    {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ (ε / layerCodeErrorPrefactor f hMax bathDensity) *
      Real.exp ((a * layerCodeBarrierConst fam * β - layerCodeRateUpperConst * Real.log 2) *
        (fam.L i : ℝ) - 3 * Real.log (fam.L i : ℝ))) :
    (ρ₀ - recoveryMap (layerCode (fam.code i) (fam.coords i))
      (cmdPauliDecoder (fam.code i) (fam.coords i) (fam.qtcd i))
      (evolveState bath ρ₀ t)).traceNorm ≤ ε := by
  have hthm := partial_self_correction_layer_codes_explicit fam hhMax hDens hβ ha0 hi hLmax
    bath hcard hρ₀ hcode ht0
  have hC0_pos : 0 < layerCodeErrorPrefactor f hMax bathDensity :=
    layerCodeErrorPrefactor_pos f hMax bathDensity
  calc
    (ρ₀ - recoveryMap (layerCode (fam.code i) (fam.coords i))
      (cmdPauliDecoder (fam.code i) (fam.coords i) (fam.qtcd i))
      (evolveState bath ρ₀ t)).traceNorm
      ≤ layerCodeErrorPrefactor f hMax bathDensity *
          ((ε / layerCodeErrorPrefactor f hMax bathDensity) *
            Real.exp ((a * layerCodeBarrierConst fam * β -
              layerCodeRateUpperConst * Real.log 2) * (fam.L i : ℝ) -
              3 * Real.log (fam.L i : ℝ))) *
          Real.exp (-(a * layerCodeBarrierConst fam * β - layerCodeRateUpperConst * Real.log 2) *
            (fam.L i : ℝ) + 3 * Real.log (fam.L i : ℝ)) :=
        le_trans hthm (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht hC0_pos.le) (Real.exp_pos _).le)
    _ = (layerCodeErrorPrefactor f hMax bathDensity *
          (ε / layerCodeErrorPrefactor f hMax bathDensity)) *
          (Real.exp ((a * layerCodeBarrierConst fam * β -
              layerCodeRateUpperConst * Real.log 2) * (fam.L i : ℝ) -
              3 * Real.log (fam.L i : ℝ)) *
            Real.exp (-(a * layerCodeBarrierConst fam * β -
              layerCodeRateUpperConst * Real.log 2) * (fam.L i : ℝ) +
              3 * Real.log (fam.L i : ℝ))) := by ring
    _ = ε := by
        rw [mul_div_cancel₀ _ hC0_pos.ne', ← Real.exp_add]
        have hzero :
            ((a * layerCodeBarrierConst fam * β - layerCodeRateUpperConst * Real.log 2) *
                (fam.L i : ℝ) - 3 * Real.log (fam.L i : ℝ)) +
              (-(a * layerCodeBarrierConst fam * β - layerCodeRateUpperConst * Real.log 2) *
                (fam.L i : ℝ) + 3 * Real.log (fam.L i : ℝ)) = 0 := by ring
        rw [hzero, Real.exp_zero, mul_one]

/-- **Corollary (Optimal-size double-exponential memory time, Eq. (198))** (`arXiv:2510.09218`,
L195–201): when the system size tracks the optimal scale
`κ₁ exp((1 - a) β / 3) ≤ L_i ≤ v^{-1/3} exp((1 - a) β / 3)`, there exists `β₀ : ℝ` such that
for all `β ≥ β₀` and target accuracy `ε > 0`, the memory error stays `≤ ε` for all times
`0 ≤ t ≤ (ε / C₀) exp((κ₁ / 2) a c β exp((1 - a) β / 3))`. -/
theorem layer_code_memory_time_optimal (fam : GoodQuantumTannerFamily rowX rowZ Q)
    {s₀ f : ℕ} {hMax bathDensity a κ₁ : ℝ}
    (hhMax : 0 ≤ hMax) (hDens : 0 ≤ bathDensity)
    (ha0 : 0 < a) (ha1 : a < 1) (hκ₁ : 0 < κ₁) :
    ∃ β₀ : ℝ, ∀ {β ε : ℝ}, β₀ ≤ β → 0 < ε →
      ∀ {i : ι},
        κ₁ * Real.exp ((1 - a) * β / 3) ≤ (fam.L i : ℝ) →
        (fam.L i : ℝ) ≤ layerCodeVolumeConst ^ (-(1 / 3 : ℝ)) * Real.exp ((1 - a) * β / 3) →
      ∀ {α : Type*} [Fintype α]
        (bath : DaviesBath (layerCode (fam.code i) (fam.coords i)) β s₀ f hMax α),
        (Fintype.card α : ℝ) ≤ bathDensity *
          ((Fintype.card (LayerZCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) +
            Fintype.card (LayerXCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) :
            ℕ) : ℝ) →
      ∀ {ρ₀ : Matrix (LayerQubit (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i) → ZMod 2)
        (LayerQubit (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i) → ZMod 2) ℂ},
        Cslib.Quantum.IsDensityMatrix ρ₀ →
        syndromeProj (layerCode (fam.code i) (fam.coords i)) (0, 0) * ρ₀ *
          syndromeProj (layerCode (fam.code i) (fam.coords i)) (0, 0) = ρ₀ →
      ∀ {t : ℝ}, 0 ≤ t →
        t ≤ (ε / layerCodeErrorPrefactor f hMax bathDensity) *
          Real.exp ((κ₁ / 2) * a * layerCodeBarrierConst fam * β *
            Real.exp ((1 - a) * β / 3)) →
        (ρ₀ - recoveryMap (layerCode (fam.code i) (fam.coords i))
          (cmdPauliDecoder (fam.code i) (fam.coords i) (fam.qtcd i))
          (evolveState bath ρ₀ t)).traceNorm ≤ ε := by
  let c := layerCodeBarrierConst fam
  let r := layerCodeRateUpperConst
  let L₀ := layerCodeMinSize fam s₀ f
  have hc_pos : 0 < c := layerCodeBarrierConst_pos fam
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  let β₀ : ℝ := max 0 (max
    (2 * (r * Real.log 2 + 3) / (a * c))
    ((3 / (1 - a)) * Real.log (max 1 ((L₀ : ℝ) / κ₁))))
  refine ⟨β₀, fun {β ε} hβ₀ hε {i} hLlo hLhi {_ _} bath hcard {ρ₀} hρ₀ hcode {t} ht0 ht ↦ ?_⟩
  have hβ_nonneg : 0 ≤ β := le_trans (le_max_left _ _) hβ₀
  have hβ_dom : 2 * (r * Real.log 2 + 3) / (a * c) ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₀
  have hβ_size : (3 / (1 - a)) * Real.log (max 1 ((L₀ : ℝ) / κ₁)) ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ₀
  have hi : L₀ ≤ fam.L i := by
    have hexp_ge : max 1 ((L₀ : ℝ) / κ₁) ≤ Real.exp ((1 - a) * β / 3) := by
      have harg : Real.log (max 1 ((L₀ : ℝ) / κ₁)) ≤ (1 - a) * β / 3 := by
        have hmul := mul_le_mul_of_nonneg_left hβ_size (by positivity : (0 : ℝ) ≤ (1 - a) / 3)
        have hcancel : (1 - a) / 3 * ((3 / (1 - a)) * Real.log (max 1 ((L₀ : ℝ) / κ₁))) =
            Real.log (max 1 ((L₀ : ℝ) / κ₁)) := by
          field_simp [h1a.ne']
        linarith
      calc
        max 1 ((L₀ : ℝ) / κ₁) = Real.exp (Real.log (max 1 ((L₀ : ℝ) / κ₁))) :=
          (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
        _ ≤ Real.exp ((1 - a) * β / 3) := Real.exp_le_exp.mpr harg
    have hL0R : (L₀ : ℝ) ≤ (fam.L i : ℝ) := by
      calc
        (L₀ : ℝ) = κ₁ * ((L₀ : ℝ) / κ₁) := by field_simp [hκ₁.ne']
        _ ≤ κ₁ * max 1 ((L₀ : ℝ) / κ₁) := mul_le_mul_of_nonneg_left (le_max_right _ _) hκ₁.le
        _ ≤ κ₁ * Real.exp ((1 - a) * β / 3) := mul_le_mul_of_nonneg_left hexp_ge hκ₁.le
        _ ≤ (fam.L i : ℝ) := hLlo
    exact_mod_cast hL0R
  have hL_pos : (0 : ℝ) < (fam.L i : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (fam.L_pos i))
  have hlogL : Real.log (fam.L i : ℝ) ≤ (fam.L i : ℝ) :=
    le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith)
  have hdom : r * Real.log 2 + 3 ≤ a * c * β / 2 := by
    have h1 := (div_le_iff₀ (mul_pos ha0 hc_pos)).mp hβ_dom
    linarith
  have hexp_cmp :
      (κ₁ / 2) * a * c * β * Real.exp ((1 - a) * β / 3) ≤
        (a * c * β - r * Real.log 2) * (fam.L i : ℝ) - 3 * Real.log (fam.L i : ℝ) := by
    calc
      (κ₁ / 2) * a * c * β * Real.exp ((1 - a) * β / 3)
        = (a * c * β / 2) * (κ₁ * Real.exp ((1 - a) * β / 3)) := by ring
      _ ≤ (a * c * β / 2) * (fam.L i : ℝ) :=
          mul_le_mul_of_nonneg_left hLlo (by positivity)
      _ ≤ (a * c * β - r * Real.log 2 - 3) * (fam.L i : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
      _ ≤ (a * c * β - r * Real.log 2) * (fam.L i : ℝ) - 3 * Real.log (fam.L i : ℝ) := by
          nlinarith
  have ht' : t ≤ (ε / layerCodeErrorPrefactor f hMax bathDensity) *
      Real.exp ((a * c * β - r * Real.log 2) * (fam.L i : ℝ) - 3 * Real.log (fam.L i : ℝ)) :=
    le_trans ht (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_cmp)
      (div_nonneg hε.le (layerCodeErrorPrefactor_pos f hMax bathDensity).le))
  exact layer_code_memory_time fam hhMax hDens hβ_nonneg ha0.le hi hLhi bath hcard hρ₀ hcode
    ht0 ht'

/-- **Improved Looser-Regime Memory-Time Scaling (`arXiv:2510.09218`, Eqs. (213)–(226))**:
allowing the looser system-size regime
`κ₁ √(a c β / v) exp((1 - a) β / 2) ≤ L_i ≤ κ₂ √(a c β / v) exp((1 - a) β / 2)`
with `0 < κ₁` and `κ₂ ≤ 1 / 2`, there exists `β₀ : ℝ` such that for all `β ≥ β₀` and target
accuracy `ε > 0`, the memory error stays `≤ ε` for all times
`0 ≤ t ≤ (ε / C₀) exp((κ₁ / 2) √(v⁻¹ (a c)^3) β^{3/2} exp((1 - a) β / 2))`. -/
theorem layer_code_memory_time_improved (fam : GoodQuantumTannerFamily rowX rowZ Q)
    {s₀ f : ℕ} {hMax bathDensity a κ₁ κ₂ : ℝ}
    (hhMax : 0 ≤ hMax) (hDens : 0 ≤ bathDensity)
    (ha0 : 0 < a) (ha1 : a < 1) (hκ₁ : 0 < κ₁) (hκ₂ : κ₂ ≤ 1 / 2) :
    ∃ β₀ : ℝ, ∀ {β ε : ℝ}, β₀ ≤ β → 0 < ε →
      ∀ {i : ι},
        κ₁ * Real.sqrt (a * layerCodeBarrierConst fam * β / layerCodeVolumeConst) *
            Real.exp ((1 - a) * β / 2) ≤ (fam.L i : ℝ) →
        (fam.L i : ℝ) ≤
          κ₂ * Real.sqrt (a * layerCodeBarrierConst fam * β / layerCodeVolumeConst) *
            Real.exp ((1 - a) * β / 2) →
      ∀ {α : Type*} [Fintype α]
        (bath : DaviesBath (layerCode (fam.code i) (fam.coords i)) β s₀ f hMax α),
        (Fintype.card α : ℝ) ≤ bathDensity *
          ((Fintype.card (LayerZCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) +
            Fintype.card (LayerXCheck (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i)) :
            ℕ) : ℝ) →
      ∀ {ρ₀ : Matrix (LayerQubit (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i) → ZMod 2)
        (LayerQubit (rowX i) (Q i) (rowZ i) (fam.L i) (fam.L i) (fam.L i) → ZMod 2) ℂ},
        Cslib.Quantum.IsDensityMatrix ρ₀ →
        syndromeProj (layerCode (fam.code i) (fam.coords i)) (0, 0) * ρ₀ *
          syndromeProj (layerCode (fam.code i) (fam.coords i)) (0, 0) = ρ₀ →
      ∀ {t : ℝ}, 0 ≤ t →
        t ≤ (ε / layerCodeErrorPrefactor f hMax bathDensity) *
          Real.exp ((κ₁ / 2) *
            Real.sqrt (layerCodeVolumeConst⁻¹ * (a * layerCodeBarrierConst fam) ^ 3) *
            β ^ (3 / 2 : ℝ) * Real.exp ((1 - a) * β / 2)) →
        (ρ₀ - recoveryMap (layerCode (fam.code i) (fam.coords i))
          (cmdPauliDecoder (fam.code i) (fam.coords i) (fam.qtcd i))
          (evolveState bath ρ₀ t)).traceNorm ≤ ε := by
  let c := layerCodeBarrierConst fam
  let r := layerCodeRateUpperConst
  let v := layerCodeVolumeConst
  let L₀ := layerCodeMinSize fam s₀ f
  have hc_pos : 0 < c := layerCodeBarrierConst_pos fam
  have hv_pos : (0 : ℝ) < v := by norm_num [v, layerCodeVolumeConst]
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  let β₀ : ℝ := max (v / (a * c)) (max
    (4 * (r * Real.log 2 + 3) / (a * c))
    ((2 / (1 - a)) * Real.log (max 1 ((L₀ : ℝ) / κ₁))))
  refine ⟨β₀, fun {β ε} hβ₀ hε {i} hLlo hLhi {_ _} bath hcard {ρ₀} hρ₀ hcode {t} ht0 ht ↦ ?_⟩
  have hβ_sqrt : v / (a * c) ≤ β := le_trans (le_max_left _ _) hβ₀
  have hβ_pos : 0 < β := lt_of_lt_of_le (div_pos hv_pos (mul_pos ha0 hc_pos)) hβ_sqrt
  have hβ_dom : 4 * (r * Real.log 2 + 3) / (a * c) ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₀
  have hβ_size : (2 / (1 - a)) * Real.log (max 1 ((L₀ : ℝ) / κ₁)) ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ₀
  have hsqrt_ge_one : 1 ≤ Real.sqrt (a * c * β / v) := by
    rw [Real.le_sqrt zero_le_one (by positivity), one_pow]
    have h1 := (div_le_iff₀ (mul_pos ha0 hc_pos)).mp hβ_sqrt
    exact (one_le_div hv_pos).mpr (by linarith)
  have hi : L₀ ≤ fam.L i := by
    have hexp_ge : max 1 ((L₀ : ℝ) / κ₁) ≤ Real.exp ((1 - a) * β / 2) := by
      have harg : Real.log (max 1 ((L₀ : ℝ) / κ₁)) ≤ (1 - a) * β / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hβ_size (by positivity : (0 : ℝ) ≤ (1 - a) / 2)
        have hcancel : (1 - a) / 2 * ((2 / (1 - a)) * Real.log (max 1 ((L₀ : ℝ) / κ₁))) =
            Real.log (max 1 ((L₀ : ℝ) / κ₁)) := by
          field_simp [h1a.ne']
        linarith
      calc
        max 1 ((L₀ : ℝ) / κ₁) = Real.exp (Real.log (max 1 ((L₀ : ℝ) / κ₁))) :=
          (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
        _ ≤ Real.exp ((1 - a) * β / 2) := Real.exp_le_exp.mpr harg
    have hL0R : (L₀ : ℝ) ≤ (fam.L i : ℝ) := by
      calc
        (L₀ : ℝ) = κ₁ * ((L₀ : ℝ) / κ₁) := by field_simp [hκ₁.ne']
        _ ≤ κ₁ * max 1 ((L₀ : ℝ) / κ₁) := mul_le_mul_of_nonneg_left (le_max_right _ _) hκ₁.le
        _ ≤ κ₁ * Real.exp ((1 - a) * β / 2) := mul_le_mul_of_nonneg_left hexp_ge hκ₁.le
        _ ≤ κ₁ * Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2) := by
            have := mul_le_mul_of_nonneg_left hsqrt_ge_one hκ₁.le
            nlinarith [Real.exp_pos ((1 - a) * β / 2)]
        _ ≤ (fam.L i : ℝ) := hLlo
    exact_mod_cast hL0R
  have hunif := layerCode_unified_memory_error_bound fam hhMax hDens hβ_pos.le ha0.le hi bath
    hcard hρ₀ hcode ht0
  have hL_pos : (0 : ℝ) < (fam.L i : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (fam.L_pos i))
  have hκ₂_nonneg : 0 ≤ κ₂ := by
    have hpos : 0 < Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2) :=
      mul_pos (lt_of_lt_of_le zero_lt_one hsqrt_ge_one) (Real.exp_pos _)
    have : 0 ≤ κ₂ * (Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2)) := by
      nlinarith
    exact nonneg_of_mul_nonneg_left this hpos
  have hvL2 : v * ((fam.L i : ℝ) ^ 2) * Real.exp (-(1 - a) * β) ≤ a * c * β / 4 := by
    have hsq : (fam.L i : ℝ) ^ 2 ≤
        (κ₂ * Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hLhi 2
    have hrhs : (κ₂ * Real.sqrt (a * c * β / v) * Real.exp ((1 - a) * β / 2)) ^ 2 =
        κ₂ ^ 2 * (a * c * β / v) * Real.exp ((1 - a) * β) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      have h2 : (2 : ℕ) * ((1 - a) * β / 2) = (1 - a) * β := by push_cast; ring
      rw [h2]
    rw [hrhs] at hsq
    have hκ2sq : κ₂ ^ 2 ≤ 1 / 4 := by nlinarith
    calc
      v * ((fam.L i : ℝ) ^ 2) * Real.exp (-(1 - a) * β)
        ≤ v * (κ₂ ^ 2 * (a * c * β / v) * Real.exp ((1 - a) * β)) * Real.exp (-(1 - a) * β) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hv_pos.le) (Real.exp_pos _).le
      _ = κ₂ ^ 2 * (a * c * β) * (Real.exp ((1 - a) * β) * Real.exp (-(1 - a) * β)) := by
          field_simp [hv_pos.ne']
      _ = κ₂ ^ 2 * (a * c * β) := by
          rw [← Real.exp_add, show (1 - a) * β + -(1 - a) * β = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ (1 / 4) * (a * c * β) := mul_le_mul_of_nonneg_right hκ2sq (by positivity)
      _ = a * c * β / 4 := by ring
  have hlogL : Real.log (fam.L i : ℝ) ≤ (fam.L i : ℝ) :=
    le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith)
  have hdom : r * Real.log 2 + 3 ≤ a * c * β / 4 := by
    have h1 := (div_le_iff₀ (mul_pos ha0 hc_pos)).mp hβ_dom
    linarith
  have hscale :
      a * c * β * Real.sqrt (a * c * β / v) =
        Real.sqrt (v⁻¹ * (a * c) ^ 3) * β ^ (3 / 2 : ℝ) := by
    have hβ_pow : β * Real.sqrt β = β ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      nth_rw 1 [← Real.rpow_one β]
      rw [← Real.rpow_add hβ_pos]
      norm_num
    have hsplit : Real.sqrt (a * c * β / v) = Real.sqrt (v⁻¹ * (a * c)) * Real.sqrt β := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have hac_sq : a * c * Real.sqrt (v⁻¹ * (a * c)) = Real.sqrt (v⁻¹ * (a * c) ^ 3) := by
      have h1 : a * c = Real.sqrt ((a * c) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      nth_rw 1 [h1]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    calc
      a * c * β * Real.sqrt (a * c * β / v)
        = (a * c * Real.sqrt (v⁻¹ * (a * c))) * (β * Real.sqrt β) := by rw [hsplit]; ring
      _ = Real.sqrt (v⁻¹ * (a * c) ^ 3) * β ^ (3 / 2 : ℝ) := by rw [hac_sq, hβ_pow]
  have hexp_cmp :
      -(a * c * β - r * Real.log 2) * (fam.L i : ℝ) +
          v * ((fam.L i : ℝ) ^ 3) * Real.exp (-(1 - a) * β) + 3 * Real.log (fam.L i : ℝ) ≤
        -((κ₁ / 2) * Real.sqrt (v⁻¹ * (a * c) ^ 3) * β ^ (3 / 2 : ℝ) *
          Real.exp ((1 - a) * β / 2)) := by
    have hcub : v * ((fam.L i : ℝ) ^ 3) * Real.exp (-(1 - a) * β) =
        (v * ((fam.L i : ℝ) ^ 2) * Real.exp (-(1 - a) * β)) * (fam.L i : ℝ) := by ring
    have hlow : (κ₁ / 2) * Real.sqrt (v⁻¹ * (a * c) ^ 3) * β ^ (3 / 2 : ℝ) *
          Real.exp ((1 - a) * β / 2) ≤ (a * c * β / 2) * (fam.L i : ℝ) := by
      calc
        (κ₁ / 2) * Real.sqrt (v⁻¹ * (a * c) ^ 3) * β ^ (3 / 2 : ℝ) *
            Real.exp ((1 - a) * β / 2)
          = (κ₁ / 2) * (Real.sqrt (v⁻¹ * (a * c) ^ 3) * β ^ (3 / 2 : ℝ)) *
              Real.exp ((1 - a) * β / 2) := by ring
        _ = (a * c * β / 2) * (κ₁ * Real.sqrt (a * c * β / v) *
              Real.exp ((1 - a) * β / 2)) := by rw [← hscale]; ring
        _ ≤ (a * c * β / 2) * (fam.L i : ℝ) := mul_le_mul_of_nonneg_left hLlo (by positivity)
    rw [hcub]
    nlinarith
  have hC0_pos : 0 < layerCodeErrorPrefactor f hMax bathDensity :=
    layerCodeErrorPrefactor_pos f hMax bathDensity
  have hC0_ge : 4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * bathDensity * v ≤
      layerCodeErrorPrefactor f hMax bathDensity := by
    have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    calc
      4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * bathDensity * v
        = 4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * bathDensity * v * 1 := (mul_one _).symm
      _ ≤ 4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * bathDensity * v * Real.exp 1 :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ ≤ layerCodeErrorPrefactor f hMax bathDensity := le_max_right _ _
  calc
    (ρ₀ - recoveryMap (layerCode (fam.code i) (fam.coords i))
      (cmdPauliDecoder (fam.code i) (fam.coords i) (fam.qtcd i))
      (evolveState bath ρ₀ t)).traceNorm
      ≤ (4 * ((2 * f + 1 : ℕ) : ℝ) * hMax * bathDensity * v) *
          (t * Real.exp (-(a * c * β - r * Real.log 2) * (fam.L i : ℝ) +
            v * ((fam.L i : ℝ) ^ 3) * Real.exp (-(1 - a) * β) +
            3 * Real.log (fam.L i : ℝ))) := by
        simpa [mul_assoc] using hunif
    _ ≤ layerCodeErrorPrefactor f hMax bathDensity *
          (((ε / layerCodeErrorPrefactor f hMax bathDensity) *
            Real.exp ((κ₁ / 2) * Real.sqrt (v⁻¹ * (a * c) ^ 3) * β ^ (3 / 2 : ℝ) *
              Real.exp ((1 - a) * β / 2))) *
          Real.exp (-((κ₁ / 2) * Real.sqrt (v⁻¹ * (a * c) ^ 3) * β ^ (3 / 2 : ℝ) *
            Real.exp ((1 - a) * β / 2)))) :=
        mul_le_mul hC0_ge (mul_le_mul ht (Real.exp_le_exp.mpr hexp_cmp) (Real.exp_pos _).le
          (by positivity)) (by positivity) hC0_pos.le
    _ = (layerCodeErrorPrefactor f hMax bathDensity *
          (ε / layerCodeErrorPrefactor f hMax bathDensity)) *
          (Real.exp ((κ₁ / 2) * Real.sqrt (v⁻¹ * (a * c) ^ 3) * β ^ (3 / 2 : ℝ) *
            Real.exp ((1 - a) * β / 2)) *
          Real.exp (-((κ₁ / 2) * Real.sqrt (v⁻¹ * (a * c) ^ 3) * β ^ (3 / 2 : ℝ) *
            Real.exp ((1 - a) * β / 2)))) := by ring
    _ = ε := by
        rw [mul_div_cancel₀ _ hC0_pos.ne', ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end Family

end Papers.arxiv_2510_09218
