module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Placke, Grace M. Sommers, Nikolas
   P. Breuckmann, Tibor Rakovszky, Vedika Khemani, "Expansion creates spin-glass order in
   finite-connectivity models: a rigorous and intuitive approach from the theory of LDPC codes",
   arXiv:2507.13342 (v1), https://arxiv.org/abs/2507.13342. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ExpanderCode
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Spin Glass Order in Classical Expander LDPC Codes

Core mathematical definitions and basic API for the formalization of Placke et al.,
"Expansion creates spin-glass order in finite-connectivity models: a rigorous and intuitive
approach from the theory of LDPC codes" (`arXiv:2507.13342v1`), stated on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- **Ising Hamiltonian, syndrome energy, and full-rank parity checks**: `spinOfBit`,
  `isingHamiltonian`, `syndromeEnergy`, `isingHamiltonian_spinOfBit_eq_syndromeEnergy`,
  `codeRate`, `IsFullRank`, `IsFullRank.le_card`, `IsFullRank.surjective_mulVecLin`,
  `IsFullRank.finrank_checkedBy`, `IsFullRank.card_fiber_eq`, `groundStateEntropyDensity`,
  `IsFullRank.groundStateEntropyDensity_eq_codeRate`.
- **Low-energy landscape, step connectivity, clusters, and landscape entropies**: `lowEnergySet`,
  `IsXiStepPath`, `XiConnected`, `xiCluster`, `clusterPartition`, `shannonTerm`,
  `landscapeClusterWeight`, `landscapeConfigEntropy`, `landscapeConfigEntropyDensity`,
  `landscapeMaxClusterWeight`, `landscapeConfigMinEntropy`, `landscapeConfigMinEntropyDensity`.
- **Gibbs distribution, microcanonical shell, Gibbs decomposition, and spin glass order**:
  `gibbsWeight`, `gibbsPartition`, `gibbsProb`, `gibbsSetProb`, `restrictedGibbsProb`,
  `gibbsMeanEnergy`, `gibbsMeanEnergyDensity`, `microcanonicalShell`, `IsTypicalSubset`,
  `IsAtypicalSubset`, `hammingBoundary`, `CodeFamily`, `ConfigPartition`,
  `ConfigPartition.gibbsProb_eq_sum_restricted`, `IsGibbsDecomposition`,
  `gibbsDecompConfigEntropy`, `gibbsDecompConfigEntropyDensity`, `gibbsDecompMaxWeight`,
  `gibbsDecompConfigMinEntropy`, `gibbsDecompConfigMinEntropyDensity`, `HasSpinGlassOrder`.
- **Sparsity and linear energy wells**: `IsSparseMatrix`, `IsBottomOfLinearEnergyWell`.

## Source correspondence

Corresponds to `main_classical_ldpc_arXiv.tex`
(`arXiv:2507.13342v1`):
- `\label{eq:Ising}` and Section 3.1: `spinOfBit`, `isingHamiltonian`, `syndromeEnergy`,
  `isingHamiltonian_spinOfBit_eq_syndromeEnergy`, `codeRate`, `IsFullRank`,
  `groundStateEntropyDensity`, `IsFullRank.groundStateEntropyDensity_eq_codeRate`.
- `\label{def:equiv_xi}`, `\label{def:landscape_cluster_decomposition}`, and
  `\label{def:landscape_sconf}`: `lowEnergySet`, `IsXiStepPath`, `XiConnected`, `xiCluster`,
  `clusterPartition`, `landscapeClusterWeight`, `landscapeConfigEntropy`,
  `landscapeConfigEntropyDensity`, `landscapeConfigMinEntropy`,
  `landscapeConfigMinEntropyDensity`.
- `\label{def:xi_beta}`, `\label{def:atypical_clusters}`, `\label{def:gibbs_decomposition}`,
  `\label{def:sconfig_gibbs}`, and `\label{def:spin_glass_order}`: `gibbsWeight`,
  `gibbsPartition`, `gibbsProb`, `gibbsSetProb`, `restrictedGibbsProb`, `gibbsMeanEnergy`,
  `gibbsMeanEnergyDensity`, `microcanonicalShell`, `IsTypicalSubset`, `IsAtypicalSubset`,
  `hammingBoundary`, `CodeFamily`, `ConfigPartition`, `IsGibbsDecomposition`,
  `gibbsDecompConfigEntropy`, `gibbsDecompConfigEntropyDensity`, `gibbsDecompConfigMinEntropy`,
  `gibbsDecompConfigMinEntropyDensity`, `HasSpinGlassOrder`.
- `\label{def:sparse}` and `\label{eqn:linear_well}`: `IsSparseMatrix`,
  `IsBottomOfLinearEnergyWell`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_13342

open Finset Function
open scoped Matrix

/-! ### 1. Ising Spin Hamiltonian, Syndrome Energy, Code Rate, and Full Rank -/

section IsingAndFullRank

variable {m n : ℕ}

/-- Maps a binary configuration `x : Fin n → ZMod 2` to Ising spins `±1` (`0 ↦ 1`, `1 ↦ -1`). -/
def spinOfBit (x : Fin n → ZMod 2) (j : Fin n) : ℝ :=
  if x j = 0 then 1 else -1

/-- Pointwise evaluation of `spinOfBit`. -/
@[simp]
theorem spinOfBit_apply (x : Fin n → ZMod 2) (j : Fin n) :
    spinOfBit x j = if x j = 0 then 1 else -1 := rfl

private theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Linear encoding identity `spinOfBit x j = 1 - 2 * (x j).val`. -/
theorem spinOfBit_eq_one_sub_two_val (x : Fin n → ZMod 2) (j : Fin n) :
    spinOfBit x j = 1 - 2 * ((x j).val : ℝ) := by
  rcases zmod2_eq_zero_or_one (x j) with h | h
  · rw [spinOfBit_apply, h]; simp
  · rw [spinOfBit_apply, h, ZMod.val_one]
    split_ifs with h0
    · exact absurd h0 one_ne_zero
    · norm_num

/-- Product of `spinOfBit x` over `S` equals `(-1)` to the number of nonzero entries in `S`. -/
theorem prod_spinOfBit_eq (x : Fin n → ZMod 2) (S : Finset (Fin n)) :
    ∏ j ∈ S, spinOfBit x j = (-1 : ℝ) ^ #(S.filter fun j ↦ x j ≠ 0) := by
  simp only [spinOfBit_apply]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]

/-- Classical Ising spin Hamiltonian associated to a binary parity-check matrix `H`. -/
noncomputable def isingHamiltonian (H : Matrix (Fin m) (Fin n) (ZMod 2)) (σ : Fin n → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (∑ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j ↦ H i j ≠ 0), σ j) +
    (m : ℝ) / 2

/-- Definitional equality for `isingHamiltonian`. -/
theorem isingHamiltonian_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (σ : Fin n → ℝ) :
    isingHamiltonian H σ =
      -(1 / 2 : ℝ) * (∑ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j ↦ H i j ≠ 0), σ j) +
        (m : ℝ) / 2 := rfl

/-- Syndrome energy `hammingNorm (H *ᵥ x)` of a binary configuration `x`. -/
def syndromeEnergy (H : Matrix (Fin m) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) : ℕ :=
  hammingNorm (H *ᵥ x)

/-- Definitional equality for `syndromeEnergy`. -/
theorem syndromeEnergy_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    syndromeEnergy H x = hammingNorm (H *ᵥ x) := rfl

/-- The all-zero configuration has zero syndrome energy. -/
@[simp]
theorem syndromeEnergy_zero (H : Matrix (Fin m) (Fin n) (ZMod 2)) : syndromeEnergy H 0 = 0 := by
  simp [syndromeEnergy]

/-- A binary configuration has zero syndrome energy iff it belongs to `H.checkedBy`. -/
theorem syndromeEnergy_eq_zero_iff_mem_checkedBy (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) : syndromeEnergy H x = 0 ↔ x ∈ H.checkedBy := by
  rw [syndromeEnergy_def, hammingNorm_eq_zero, Matrix.mem_checkedBy_iff]

private theorem neg_one_pow_eq_ite_zmod2 (k : ℕ) :
    (-1 : ℝ) ^ k = if (k : ZMod 2) = 0 then 1 else -1 := by
  have hev : (k : ZMod 2) = 0 ↔ Even k := by
    rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  split_ifs with h
  · exact (hev.mp h).neg_one_pow
  · exact (Nat.not_even_iff_odd.mp (hev.not.mp h)).neg_one_pow

/-- Exact equivalence between the Ising spin Hamiltonian at `spinOfBit x` and syndrome energy. -/
theorem isingHamiltonian_spinOfBit_eq_syndromeEnergy
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    isingHamiltonian H (spinOfBit x) = (syndromeEnergy H x : ℝ) := by
  rw [isingHamiltonian_def, syndromeEnergy_def, ← TauCeti.sum_val_eq_hammingNorm, Nat.cast_sum]
  have hsum_half : (m : ℝ) / 2 = ∑ _i : Fin m, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
  rw [hsum_half, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prod_spinOfBit_eq, Finset.filter_filter, neg_one_pow_eq_ite_zmod2]
  have hdot : (H *ᵥ x) i =
      ((#(Finset.univ.filter fun j : Fin n ↦ H i j ≠ 0 ∧ x j ≠ 0) : ℕ) : ZMod 2) :=
    TauCeti.dotProduct_eq_card_support_inter (H.row i) x
  rw [← hdot]
  rcases zmod2_eq_zero_or_one ((H *ᵥ x) i) with h | h
  · rw [h]; simp
  · rw [h, ZMod.val_one]
    split_ifs with h0
    · exact absurd h0 one_ne_zero
    · norm_num

/-- Nominal code rate `1 - m / n` for `m` parity checks on `n` bits. -/
noncomputable def codeRate (m n : ℕ) : ℝ :=
  1 - (m : ℝ) / (n : ℝ)

/-- Definitional equality for `codeRate`. -/
theorem codeRate_def (m n : ℕ) : codeRate m n = 1 - (m : ℝ) / (n : ℝ) := rfl

/-- The nominal code rate is nonnegative whenever `m ≤ n`. -/
theorem codeRate_nonneg {m n : ℕ} (hmn : m ≤ n) : 0 ≤ codeRate m n := by
  rw [codeRate_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.le_zero.mp hmn]
  · have hdiv : (m : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr (Nat.cast_le.mpr hmn)
    linarith

/-- A binary parity-check matrix `H : Matrix (Fin m) (Fin n) (ZMod 2)` has full row rank when
`H.rank = m`. -/
def IsFullRank (H : Matrix (Fin m) (Fin n) (ZMod 2)) : Prop :=
  H.rank = m

/-- Characterization of `IsFullRank`. -/
@[grind =]
theorem isFullRank_iff (H : Matrix (Fin m) (Fin n) (ZMod 2)) : IsFullRank H ↔ H.rank = m :=
  Iff.rfl

/-- A full-rank `m × n` parity-check matrix satisfies `m ≤ n`. -/
theorem IsFullRank.le_card {H : Matrix (Fin m) (Fin n) (ZMod 2)} (h : IsFullRank H) : m ≤ n :=
  h ▸ Matrix.rank_le_width H

/-- Every full-rank parity-check matrix has nonnegative code rate. -/
theorem IsFullRank.codeRate_nonneg {H : Matrix (Fin m) (Fin n) (ZMod 2)} (h : IsFullRank H) :
    0 ≤ codeRate m n :=
  Papers.arxiv_2507_13342.codeRate_nonneg h.le_card

/-- The syndrome map `H.mulVecLin` of a full-rank parity-check matrix is surjective. -/
theorem IsFullRank.surjective_mulVecLin {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : IsFullRank H) : Function.Surjective H.mulVecLin := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have hrank : Module.finrank (ZMod 2) (LinearMap.range H.mulVecLin) = m := h
  rw [hrank, Module.finrank_fin_fun]

/-- The code checked by a full-rank `m × n` parity-check matrix has dimension `n - m`. -/
theorem IsFullRank.finrank_checkedBy {H : Matrix (Fin m) (Fin n) (ZMod 2)} (h : IsFullRank H) :
    Module.finrank (ZMod 2) H.checkedBy = n - m := by
  rw [Matrix.finrank_checkedBy, Fintype.card_fin, h]

/-- Every syndrome fiber `{x | H *ᵥ x = s}` of a full-rank `m × n` binary parity-check matrix
has cardinality `2 ^ (n - m)`. -/
theorem IsFullRank.card_fiber_eq {H : Matrix (Fin m) (Fin n) (ZMod 2)} (h : IsFullRank H)
    (s : Fin m → ZMod 2) :
    #(Finset.univ.filter fun x : Fin n → ZMod 2 ↦ H *ᵥ x = s) = 2 ^ (n - m) := by
  obtain ⟨x₀, hx₀⟩ := h.surjective_mulVecLin s
  change H *ᵥ x₀ = s at hx₀
  have hbij : #(Finset.univ.filter fun x : Fin n → ZMod 2 ↦ H *ᵥ x = s) =
      #(Finset.univ.filter fun x : Fin n → ZMod 2 ↦ H *ᵥ x = 0) := by
    refine (Finset.card_bij (fun x _ ↦ x + x₀) ?_ ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [Matrix.mulVec_add, hx, hx₀, zero_add]
    · intro x₁ _ x₂ _ heq; exact add_right_cancel heq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y - x₀, ?_, sub_add_cancel y x₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Matrix.mulVec_sub, hy, hx₀, sub_self]
  rw [hbij]
  classical
  have hker : #(Finset.univ.filter fun x : Fin n → ZMod 2 ↦ H *ᵥ x = 0) =
      Fintype.card H.checkedBy := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun x _ ↦ Matrix.mem_checkedBy_iff.symm)
  rw [hker, Module.card_eq_pow_finrank (K := ZMod 2) (V := H.checkedBy), ZMod.card,
    h.finrank_checkedBy]

/-- Zero-temperature ground-state configurational entropy density `(dim ker H) / n`. -/
noncomputable def groundStateEntropyDensity (H : Matrix (Fin m) (Fin n) (ZMod 2)) : ℝ :=
  (Module.finrank (ZMod 2) H.checkedBy : ℝ) / (n : ℝ)

/-- Definitional equality for `groundStateEntropyDensity`. -/
theorem groundStateEntropyDensity_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    groundStateEntropyDensity H = (Module.finrank (ZMod 2) H.checkedBy : ℝ) / (n : ℝ) := rfl

/-- The ground-state entropy density is always nonnegative. -/
theorem groundStateEntropyDensity_nonneg (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    0 ≤ groundStateEntropyDensity H := by
  rw [groundStateEntropyDensity_def]
  positivity

/-- The ground-state entropy density equals `(1 / n) * log₂ |ker H|`. -/
theorem groundStateEntropyDensity_eq_logb_card_checkedBy
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    groundStateEntropyDensity H =
      Real.logb 2 (Nat.card H.checkedBy : ℝ) / (n : ℝ) := by
  rw [groundStateEntropyDensity_def]
  congr 1
  have hcard : Nat.card H.checkedBy = 2 ^ Module.finrank (ZMod 2) H.checkedBy := by
    classical
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := H.checkedBy),
      ZMod.card]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one]

/-- For a full-rank parity-check matrix with `0 < n`, `groundStateEntropyDensity H` equals
`codeRate m n`. -/
theorem IsFullRank.groundStateEntropyDensity_eq_codeRate
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (h : IsFullRank H) (hn : 0 < n) :
    groundStateEntropyDensity H = codeRate m n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [groundStateEntropyDensity_def, codeRate_def, h.finrank_checkedBy,
    Nat.cast_sub h.le_card, sub_div, div_self hn_pos.ne']

end IsingAndFullRank

/-! ### 2. Low-Energy Landscape, Step Connectivity, Clusters, and Landscape Entropies -/

section Landscape

variable {m n : ℕ}

/-- Set of low-energy configurations with syndrome energy at most `ε * n`. -/
noncomputable def lowEnergySet (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ε : ℝ) :
    Finset (Fin n → ZMod 2) := by
  classical
  exact Finset.univ.filter fun x ↦ (hammingNorm (H *ᵥ x) : ℝ) ≤ ε * (n : ℝ)

/-- Membership characterization for `lowEnergySet`. -/
@[simp, grind =]
theorem mem_lowEnergySet_iff (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ε : ℝ)
    (x : Fin n → ZMod 2) :
    x ∈ lowEnergySet H ε ↔ (hammingNorm (H *ᵥ x) : ℝ) ≤ ε * (n : ℝ) := by
  classical
  simp [lowEnergySet]

/-- The all-zero configuration belongs to `lowEnergySet H ε` for every `ε ≥ 0`. -/
theorem zero_mem_lowEnergySet (H : Matrix (Fin m) (Fin n) (ZMod 2)) {ε : ℝ} (hε : 0 ≤ ε) :
    (0 : Fin n → ZMod 2) ∈ lowEnergySet H ε := by
  rw [mem_lowEnergySet_iff, Matrix.mulVec_zero, hammingNorm_zero, Nat.cast_zero]
  positivity

/-- The low-energy set is nonempty whenever `0 ≤ ε`. -/
theorem lowEnergySet_nonempty (H : Matrix (Fin m) (Fin n) (ZMod 2)) {ε : ℝ} (hε : 0 ≤ ε) :
    (lowEnergySet H ε).Nonempty :=
  ⟨0, zero_mem_lowEnergySet H hε⟩

/-- Monotonicity of `lowEnergySet` in the energy-density cutoff `ε`. -/
theorem lowEnergySet_mono (H : Matrix (Fin m) (Fin n) (ZMod 2)) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    lowEnergySet H ε₁ ⊆ lowEnergySet H ε₂ := fun _ hx ↦
  (mem_lowEnergySet_iff H ε₂ _).mpr <|
    ((mem_lowEnergySet_iff H ε₁ _).mp hx).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))

/-- The zero-energy set coincides with the linear code `H.checkedBy`. -/
theorem lowEnergySet_zero_eq_checkedBy (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (lowEnergySet H 0 : Set (Fin n → ZMod 2)) = (H.checkedBy : Set (Fin n → ZMod 2)) := by
  ext x
  simp [Matrix.mem_checkedBy_iff]

/-- Cardinality of `lowEnergySet H 0` for a full-rank `m × n` matrix is `2 ^ (n - m)`. -/
theorem IsFullRank.card_lowEnergySet_zero {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : IsFullRank H) : #(lowEnergySet H 0) = 2 ^ (n - m) := by
  have heq : lowEnergySet H 0 = Finset.univ.filter fun x : Fin n → ZMod 2 ↦ H *ᵥ x = 0 := by
    ext x; simp
  rw [heq, h.card_fiber_eq 0]

/-- A nonempty list `v` in `Ω` is a `ξ`-step path if consecutive entries satisfy
`hammingDist a b < ξ * n`. -/
def IsXiStepPath (Ω : Finset (Fin n → ZMod 2)) (ξ : ℝ) (v : List (Fin n → ZMod 2)) : Prop :=
  v ≠ [] ∧ (∀ x ∈ v, x ∈ Ω) ∧ v.IsChain (fun a b ↦ (hammingDist a b : ℝ) < ξ * (n : ℝ))

/-- Characterization of `IsXiStepPath`. -/
@[grind =]
theorem isXiStepPath_iff (Ω : Finset (Fin n → ZMod 2)) (ξ : ℝ) (v : List (Fin n → ZMod 2)) :
    IsXiStepPath Ω ξ v ↔
      v ≠ [] ∧ (∀ x ∈ v, x ∈ Ω) ∧
        v.IsChain (fun a b ↦ (hammingDist a b : ℝ) < ξ * (n : ℝ)) := Iff.rfl

/-- Two configurations are `ξ`-connected in `Ω` if joined by a `ξ`-step path in `Ω`. -/
def XiConnected (Ω : Finset (Fin n → ZMod 2)) (ξ : ℝ) (x y : Fin n → ZMod 2) : Prop :=
  ∃ v : List (Fin n → ZMod 2), IsXiStepPath Ω ξ v ∧ v.head? = some x ∧ v.getLast? = some y

/-- Characterization of `XiConnected`. -/
@[grind =]
theorem xiConnected_iff (Ω : Finset (Fin n → ZMod 2)) (ξ : ℝ) (x y : Fin n → ZMod 2) :
    XiConnected Ω ξ x y ↔
      ∃ v : List (Fin n → ZMod 2),
        IsXiStepPath Ω ξ v ∧ v.head? = some x ∧ v.getLast? = some y := Iff.rfl

/-- The starting configuration of a `ξ`-connected pair belongs to `Ω`. -/
theorem XiConnected.left_mem {Ω : Finset (Fin n → ZMod 2)} {ξ : ℝ} {x y : Fin n → ZMod 2}
    (h : XiConnected Ω ξ x y) : x ∈ Ω := by
  obtain ⟨_, ⟨_, hvΩ, _⟩, hhead, _⟩ := h
  exact hvΩ x (List.mem_of_head? hhead)

/-- The ending configuration of a `ξ`-connected pair belongs to `Ω`. -/
theorem XiConnected.right_mem {Ω : Finset (Fin n → ZMod 2)} {ξ : ℝ} {x y : Fin n → ZMod 2}
    (h : XiConnected Ω ξ x y) : y ∈ Ω := by
  obtain ⟨_, ⟨_, hvΩ, _⟩, _, hlast⟩ := h
  exact hvΩ y (List.mem_of_getLast? hlast)

/-- Reflexivity of `XiConnected` on elements of `Ω`. -/
theorem xiConnected_refl {Ω : Finset (Fin n → ZMod 2)} {ξ : ℝ} {x : Fin n → ZMod 2}
    (hx : x ∈ Ω) : XiConnected Ω ξ x x :=
  ⟨[x], ⟨by simp, by simpa, by simp⟩, rfl, rfl⟩

/-- Configurations in `Ω` at Hamming distance `< ξ * n` are `ξ`-connected. -/
theorem xiConnected_of_hammingDist_lt {Ω : Finset (Fin n → ZMod 2)} {ξ : ℝ}
    {x y : Fin n → ZMod 2} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hd : (hammingDist x y : ℝ) < ξ * (n : ℝ)) : XiConnected Ω ξ x y := by
  refine ⟨[x, y], ⟨by simp, ?_, by simp [hd]⟩, rfl, rfl⟩
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl <;> assumption

/-- Symmetry of `XiConnected` via path reversal. -/
theorem xiConnected_symm {Ω : Finset (Fin n → ZMod 2)} {ξ : ℝ} {x y : Fin n → ZMod 2}
    (h : XiConnected Ω ξ x y) : XiConnected Ω ξ y x := by
  obtain ⟨v, ⟨hne, hvΩ, hch⟩, hhead, hlast⟩ := h
  refine ⟨v.reverse, ⟨by simpa, fun z hz ↦ hvΩ z (List.mem_reverse.mp hz), ?_⟩, ?_, ?_⟩
  · rw [List.isChain_reverse]
    exact hch.imp fun _ _ hab ↦ by rwa [hammingDist_comm]
  · rwa [List.head?_reverse]
  · rwa [List.getLast?_reverse]

/-- Transitivity of `XiConnected` via path concatenation. -/
theorem xiConnected_trans {Ω : Finset (Fin n → ZMod 2)} {ξ : ℝ} {x y z : Fin n → ZMod 2}
    (hxy : XiConnected Ω ξ x y) (hyz : XiConnected Ω ξ y z) : XiConnected Ω ξ x z := by
  obtain ⟨v₁, ⟨hne₁, hv₁Ω, hch₁⟩, hhead₁, hlast₁⟩ := hxy
  obtain ⟨v₂, ⟨hne₂, hv₂Ω, hch₂⟩, hhead₂, hlast₂⟩ := hyz
  cases v₂ with
  | nil => exact (hne₂ rfl).elim
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead₂
    subst hhead₂
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast₂
      subst hlast₂
      exact ⟨v₁, ⟨hne₁, hv₁Ω, hch₁⟩, hhead₁, hlast₁⟩
    | cons b t' =>
      refine ⟨v₁ ++ (b :: t'), ⟨by simp [hne₁], ?_, ?_⟩, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.mp hw with h1 | h2
        · exact hv₁Ω w h1
        · exact hv₂Ω w (List.mem_cons_of_mem _ h2)
      · rw [List.isChain_append]
        refine ⟨hch₁, hch₂.tail, fun u hu w hw ↦ ?_⟩
        rw [hlast₁] at hu
        simp only [Option.mem_def, Option.some.injEq] at hu
        subst hu
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
        subst hw
        exact (List.isChain_cons_cons.mp hch₂).1
      · rw [List.head?_append_of_ne_nil _ hne₁, hhead₁]
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b t')]
        simpa using hlast₂

/-- The `ξ`-connected cluster of `x` inside `Ω`. -/
noncomputable def xiCluster (Ω : Finset (Fin n → ZMod 2)) (ξ : ℝ) (x : Fin n → ZMod 2) :
    Finset (Fin n → ZMod 2) := by
  classical
  exact Ω.filter fun y ↦ XiConnected Ω ξ x y

/-- Membership in `xiCluster Ω ξ x` is equivalent to `XiConnected Ω ξ x y`. -/
@[simp, grind =]
theorem mem_xiCluster_iff (Ω : Finset (Fin n → ZMod 2)) (ξ : ℝ) (x y : Fin n → ZMod 2) :
    y ∈ xiCluster Ω ξ x ↔ XiConnected Ω ξ x y := by
  classical
  simp only [xiCluster, Finset.mem_filter, and_iff_right_iff_imp]
  exact XiConnected.right_mem

/-- Every element `x ∈ Ω` belongs to its own `ξ`-cluster. -/
theorem mem_xiCluster_self {Ω : Finset (Fin n → ZMod 2)} {ξ : ℝ} {x : Fin n → ZMod 2}
    (hx : x ∈ Ω) : x ∈ xiCluster Ω ξ x :=
  (mem_xiCluster_iff Ω ξ x x).mpr (xiConnected_refl hx)

/-- Connected configurations have identical `ξ`-clusters. -/
theorem xiCluster_eq_of_xiConnected {Ω : Finset (Fin n → ZMod 2)} {ξ : ℝ} {x y : Fin n → ZMod 2}
    (h : XiConnected Ω ξ x y) : xiCluster Ω ξ x = xiCluster Ω ξ y := by
  ext z
  simp only [mem_xiCluster_iff]
  exact ⟨fun hxz ↦ xiConnected_trans (xiConnected_symm h) hxz, fun hyz ↦ xiConnected_trans h hyz⟩

/-- Disconnected configurations have disjoint `ξ`-clusters. -/
theorem disjoint_xiCluster_of_not_xiConnected {Ω : Finset (Fin n → ZMod 2)} {ξ : ℝ}
    {x y : Fin n → ZMod 2} (h : ¬ XiConnected Ω ξ x y) :
    Disjoint (xiCluster Ω ξ x) (xiCluster Ω ξ y) :=
  Finset.disjoint_left.mpr fun z hzx hzy ↦
    h (xiConnected_trans ((mem_xiCluster_iff Ω ξ x z).mp hzx)
      (xiConnected_symm ((mem_xiCluster_iff Ω ξ y z).mp hzy)))

/-- Partition of `Ω` into its `ξ`-connected equivalence classes (clusters). -/
noncomputable def clusterPartition (Ω : Finset (Fin n → ZMod 2)) (ξ : ℝ) :
    Finset (Finset (Fin n → ZMod 2)) :=
  Ω.image (xiCluster Ω ξ)

/-- Membership characterization for `clusterPartition`. -/
@[simp, grind =]
theorem mem_clusterPartition_iff (Ω : Finset (Fin n → ZMod 2)) (ξ : ℝ)
    (C : Finset (Fin n → ZMod 2)) :
    C ∈ clusterPartition Ω ξ ↔ ∃ x ∈ Ω, xiCluster Ω ξ x = C :=
  Finset.mem_image

/-- Distinct clusters in `clusterPartition Ω ξ` are pairwise disjoint. -/
theorem clusterPartition_pairwiseDisjoint (Ω : Finset (Fin n → ZMod 2)) (ξ : ℝ) :
    (clusterPartition Ω ξ : Set (Finset (Fin n → ZMod 2))).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  obtain ⟨x₁, _, rfl⟩ := (mem_clusterPartition_iff Ω ξ C₁).mp hC₁
  obtain ⟨x₂, _, rfl⟩ := (mem_clusterPartition_iff Ω ξ C₂).mp hC₂
  exact disjoint_xiCluster_of_not_xiConnected fun hconn ↦ hne (xiCluster_eq_of_xiConnected hconn)

/-- The union of all clusters in `clusterPartition Ω ξ` equals `Ω`. -/
theorem biUnion_clusterPartition_eq (Ω : Finset (Fin n → ZMod 2)) (ξ : ℝ) :
    (clusterPartition Ω ξ).biUnion id = Ω := by
  ext y
  simp only [Finset.mem_biUnion, id_eq, mem_clusterPartition_iff]
  constructor
  · rintro ⟨_, ⟨x, _, rfl⟩, hyC⟩
    exact ((mem_xiCluster_iff Ω ξ x y).mp hyC).right_mem
  · intro hy
    exact ⟨xiCluster Ω ξ y, ⟨y, hy, rfl⟩, mem_xiCluster_self hy⟩

/-- Every cluster in `clusterPartition Ω ξ` is nonempty. -/
theorem clusterPartition_nonempty_mem {Ω : Finset (Fin n → ZMod 2)} {ξ : ℝ}
    {C : Finset (Fin n → ZMod 2)} (hC : C ∈ clusterPartition Ω ξ) : C.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := (mem_clusterPartition_iff Ω ξ C).mp hC
  exact ⟨x, mem_xiCluster_self hx⟩

/-- Every cluster in `clusterPartition Ω ξ` is a subset of `Ω`. -/
theorem clusterPartition_subset_mem {Ω : Finset (Fin n → ZMod 2)} {ξ : ℝ}
    {C : Finset (Fin n → ZMod 2)} (hC : C ∈ clusterPartition Ω ξ) : C ⊆ Ω := by
  obtain ⟨x, _, rfl⟩ := (mem_clusterPartition_iff Ω ξ C).mp hC
  exact fun y hy ↦ ((mem_xiCluster_iff Ω ξ x y).mp hy).right_mem

/-- The sum of cardinalities of clusters in `clusterPartition Ω ξ` equals `#Ω`. -/
theorem sum_card_clusterPartition (Ω : Finset (Fin n → ZMod 2)) (ξ : ℝ) :
    ∑ C ∈ clusterPartition Ω ξ, #C = #Ω := by
  calc
    ∑ C ∈ clusterPartition Ω ξ, #C = #((clusterPartition Ω ξ).biUnion id) :=
      (Finset.card_biUnion (clusterPartition_pairwiseDisjoint Ω ξ)).symm
    _ = #Ω := by rw [biUnion_clusterPartition_eq]

/-- Configurations belonging to the same cluster are `ξ`-connected in `Ω`. -/
theorem xiConnected_of_mem_cluster {Ω : Finset (Fin n → ZMod 2)} {ξ : ℝ}
    {C : Finset (Fin n → ZMod 2)} (hC : C ∈ clusterPartition Ω ξ)
    {x y : Fin n → ZMod 2} (hx : x ∈ C) (hy : y ∈ C) : XiConnected Ω ξ x y := by
  obtain ⟨a, _, rfl⟩ := (mem_clusterPartition_iff Ω ξ C).mp hC
  exact xiConnected_trans (xiConnected_symm ((mem_xiCluster_iff Ω ξ a x).mp hx))
    ((mem_xiCluster_iff Ω ξ a y).mp hy)

/-- Configurations in distinct clusters are separated by Hamming distance at least `ξ * n`. -/
theorem hammingDist_ge_of_mem_ne_cluster {Ω : Finset (Fin n → ZMod 2)} {ξ : ℝ}
    {C₁ C₂ : Finset (Fin n → ZMod 2)} (hC₁ : C₁ ∈ clusterPartition Ω ξ)
    (hC₂ : C₂ ∈ clusterPartition Ω ξ) (hne : C₁ ≠ C₂)
    {x y : Fin n → ZMod 2} (hx : x ∈ C₁) (hy : y ∈ C₂) :
    ξ * (n : ℝ) ≤ (hammingDist x y : ℝ) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, _, rfl⟩ := (mem_clusterPartition_iff Ω ξ C₁).mp hC₁
  obtain ⟨b, _, rfl⟩ := (mem_clusterPartition_iff Ω ξ C₂).mp hC₂
  have hax := (mem_xiCluster_iff Ω ξ a x).mp hx
  have hby := (mem_xiCluster_iff Ω ξ b y).mp hy
  have hxy := xiConnected_of_hammingDist_lt hax.right_mem hby.right_mem hlt
  exact hne (xiCluster_eq_of_xiConnected (xiConnected_trans (xiConnected_trans hax hxy)
    (xiConnected_symm hby)))

/-- Single base-2 Shannon entropy term `-p log₂ p`, extended by `0` on `p ≤ 0`. -/
noncomputable def shannonTerm (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else -(p * Real.logb 2 p)

/-- Definitional equality for `shannonTerm`. -/
theorem shannonTerm_def (p : ℝ) :
    shannonTerm p = if p ≤ 0 then 0 else -(p * Real.logb 2 p) := rfl

/-- Evaluation of `shannonTerm` at `0`. -/
@[simp]
theorem shannonTerm_zero : shannonTerm 0 = 0 := by simp [shannonTerm]

/-- Evaluation of `shannonTerm` at `1`. -/
@[simp]
theorem shannonTerm_one : shannonTerm 1 = 0 := by simp [shannonTerm]

/-- Evaluation of `shannonTerm` at a positive probability. -/
theorem shannonTerm_of_pos {p : ℝ} (hp : 0 < p) : shannonTerm p = -(p * Real.logb 2 p) := by
  rw [shannonTerm_def]
  split_ifs with h
  · linarith
  · rfl

/-- Nonnegativity of `shannonTerm p` for `p ∈ [0, 1]`. -/
theorem shannonTerm_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ shannonTerm p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp
  · simp
  · rw [shannonTerm_of_pos hp, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (Real.logb_nonpos (by norm_num) hp.le hp1)

/-- Pointwise min-entropy lower bound `p * log₂(1 / M) ≤ shannonTerm p` for `0 ≤ p ≤ M`. -/
private lemma mul_logb_inv_le_shannonTerm {p M : ℝ} (hp0 : 0 ≤ p) (hpM : p ≤ M) :
    p * Real.logb 2 (1 / M) ≤ shannonTerm p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp
  · simp
  · rw [shannonTerm_of_pos hp, one_div, Real.logb_inv, mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) hp hpM) hp.le

/-- Fractional weight `#C / #Ω(ε)` of a cluster `C` in `lowEnergySet H ε`. -/
noncomputable def landscapeClusterWeight (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ε : ℝ)
    (C : Finset (Fin n → ZMod 2)) : ℝ :=
  (#C : ℝ) / (#(lowEnergySet H ε) : ℝ)

/-- Definitional equality for `landscapeClusterWeight`. -/
theorem landscapeClusterWeight_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ε : ℝ)
    (C : Finset (Fin n → ZMod 2)) :
    landscapeClusterWeight H ε C = (#C : ℝ) / (#(lowEnergySet H ε) : ℝ) := rfl

/-- The landscape cluster weights sum to `1` whenever `0 ≤ ε`. -/
theorem sum_landscapeClusterWeight_eq_one (H : Matrix (Fin m) (Fin n) (ZMod 2)) {ε : ℝ}
    (hε : 0 ≤ ε) (ξ : ℝ) :
    ∑ C ∈ clusterPartition (lowEnergySet H ε) ξ, landscapeClusterWeight H ε C = 1 := by
  simp only [landscapeClusterWeight_def, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_card_clusterPartition]
  have hpos : (0 : ℝ) < (#(lowEnergySet H ε) : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (lowEnergySet_nonempty H hε))
  exact mul_inv_cancel₀ hpos.ne'

/-- Configurational Shannon entropy of the `ξ`-cluster decomposition of `lowEnergySet H ε`. -/
noncomputable def landscapeConfigEntropy (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ε ξ : ℝ) : ℝ :=
  ∑ C ∈ clusterPartition (lowEnergySet H ε) ξ, shannonTerm (landscapeClusterWeight H ε C)

/-- Definitional equality for `landscapeConfigEntropy`. -/
theorem landscapeConfigEntropy_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ε ξ : ℝ) :
    landscapeConfigEntropy H ε ξ =
      ∑ C ∈ clusterPartition (lowEnergySet H ε) ξ,
        shannonTerm (landscapeClusterWeight H ε C) := rfl

/-- Configurational entropy density `landscapeConfigEntropy H ε ξ / n`. -/
noncomputable def landscapeConfigEntropyDensity (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (ε ξ : ℝ) : ℝ :=
  landscapeConfigEntropy H ε ξ / (n : ℝ)

/-- Definitional equality for `landscapeConfigEntropyDensity`. -/
theorem landscapeConfigEntropyDensity_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ε ξ : ℝ) :
    landscapeConfigEntropyDensity H ε ξ = landscapeConfigEntropy H ε ξ / (n : ℝ) := rfl

/-- Maximum cluster weight in `clusterPartition (lowEnergySet H ε) ξ` (`0` if empty). -/
noncomputable def landscapeMaxClusterWeight (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (ε ξ : ℝ) : ℝ :=
  if h : (clusterPartition (lowEnergySet H ε) ξ).Nonempty then
    (clusterPartition (lowEnergySet H ε) ξ).sup' h (landscapeClusterWeight H ε)
  else 0

/-- Definitional equality for `landscapeMaxClusterWeight`. -/
theorem landscapeMaxClusterWeight_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ε ξ : ℝ) :
    landscapeMaxClusterWeight H ε ξ =
      if h : (clusterPartition (lowEnergySet H ε) ξ).Nonempty then
        (clusterPartition (lowEnergySet H ε) ξ).sup' h (landscapeClusterWeight H ε)
      else 0 := rfl

/-- Every cluster weight is bounded above by `landscapeMaxClusterWeight`. -/
theorem landscapeClusterWeight_le_max (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ε ξ : ℝ)
    {C : Finset (Fin n → ZMod 2)} (hC : C ∈ clusterPartition (lowEnergySet H ε) ξ) :
    landscapeClusterWeight H ε C ≤ landscapeMaxClusterWeight H ε ξ := by
  have hne : (clusterPartition (lowEnergySet H ε) ξ).Nonempty := ⟨C, hC⟩
  rw [landscapeMaxClusterWeight_def]
  split_ifs
  exact Finset.le_sup' (landscapeClusterWeight H ε) hC

/-- Upper bound on `landscapeMaxClusterWeight` from a uniform upper bound on cluster weights. -/
theorem landscapeMaxClusterWeight_le (H : Matrix (Fin m) (Fin n) (ZMod 2)) {ε : ℝ} (hε : 0 ≤ ε)
    (ξ b : ℝ) (hb : ∀ C ∈ clusterPartition (lowEnergySet H ε) ξ,
      landscapeClusterWeight H ε C ≤ b) :
    landscapeMaxClusterWeight H ε ξ ≤ b := by
  have hne : (clusterPartition (lowEnergySet H ε) ξ).Nonempty :=
    ⟨xiCluster (lowEnergySet H ε) ξ 0,
      (mem_clusterPartition_iff ..).mpr ⟨0, zero_mem_lowEnergySet H hε, rfl⟩⟩
  rw [landscapeMaxClusterWeight_def]
  split_ifs
  exact Finset.sup'_le hne _ hb

/-- Existence of a cluster achieving `landscapeMaxClusterWeight` when `0 ≤ ε`. -/
theorem exists_mem_clusterPartition_eq_maxWeight (H : Matrix (Fin m) (Fin n) (ZMod 2)) {ε : ℝ}
    (hε : 0 ≤ ε) (ξ : ℝ) :
    ∃ C ∈ clusterPartition (lowEnergySet H ε) ξ,
      landscapeClusterWeight H ε C = landscapeMaxClusterWeight H ε ξ := by
  have hne : (clusterPartition (lowEnergySet H ε) ξ).Nonempty :=
    ⟨xiCluster (lowEnergySet H ε) ξ 0,
      (mem_clusterPartition_iff ..).mpr ⟨0, zero_mem_lowEnergySet H hε, rfl⟩⟩
  rw [landscapeMaxClusterWeight_def]
  split_ifs
  obtain ⟨C, hC, hEq⟩ := Finset.exists_mem_eq_sup' hne (landscapeClusterWeight H ε)
  exact ⟨C, hC, hEq.symm⟩

/-- Positivity of `landscapeMaxClusterWeight` when `0 ≤ ε`. -/
theorem landscapeMaxClusterWeight_pos (H : Matrix (Fin m) (Fin n) (ZMod 2)) {ε : ℝ}
    (hε : 0 ≤ ε) (ξ : ℝ) : 0 < landscapeMaxClusterWeight H ε ξ := by
  obtain ⟨C, hC, hEq⟩ := exists_mem_clusterPartition_eq_maxWeight H hε ξ
  rw [← hEq, landscapeClusterWeight_def]
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (clusterPartition_nonempty_mem hC)))
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (lowEnergySet_nonempty H hε)))

/-- Configurational min-entropy `log₂ (1 / w_max)` of the `ξ`-cluster decomposition. -/
noncomputable def landscapeConfigMinEntropy (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (ε ξ : ℝ) : ℝ :=
  Real.logb 2 (1 / landscapeMaxClusterWeight H ε ξ)

/-- Definitional equality for `landscapeConfigMinEntropy`. -/
theorem landscapeConfigMinEntropy_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ε ξ : ℝ) :
    landscapeConfigMinEntropy H ε ξ = Real.logb 2 (1 / landscapeMaxClusterWeight H ε ξ) := rfl

/-- Configurational min-entropy density `landscapeConfigMinEntropy H ε ξ / n`. -/
noncomputable def landscapeConfigMinEntropyDensity (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (ε ξ : ℝ) : ℝ :=
  landscapeConfigMinEntropy H ε ξ / (n : ℝ)

/-- Definitional equality for `landscapeConfigMinEntropyDensity`. -/
theorem landscapeConfigMinEntropyDensity_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ε ξ : ℝ) :
    landscapeConfigMinEntropyDensity H ε ξ = landscapeConfigMinEntropy H ε ξ / (n : ℝ) := rfl

/-- The landscape configurational min-entropy is at most the configurational Shannon entropy. -/
theorem landscapeConfigMinEntropy_le_landscapeConfigEntropy (H : Matrix (Fin m) (Fin n) (ZMod 2))
    {ε : ℝ} (hε : 0 ≤ ε) (ξ : ℝ) :
    landscapeConfigMinEntropy H ε ξ ≤ landscapeConfigEntropy H ε ξ := by
  rw [landscapeConfigEntropy_def, landscapeConfigMinEntropy_def]
  calc
    Real.logb 2 (1 / landscapeMaxClusterWeight H ε ξ)
      = (∑ C ∈ clusterPartition (lowEnergySet H ε) ξ, landscapeClusterWeight H ε C) *
          Real.logb 2 (1 / landscapeMaxClusterWeight H ε ξ) := by
          rw [sum_landscapeClusterWeight_eq_one H hε ξ, one_mul]
    _ = ∑ C ∈ clusterPartition (lowEnergySet H ε) ξ,
          landscapeClusterWeight H ε C * Real.logb 2 (1 / landscapeMaxClusterWeight H ε ξ) :=
          Finset.sum_mul ..
    _ ≤ ∑ C ∈ clusterPartition (lowEnergySet H ε) ξ,
          shannonTerm (landscapeClusterWeight H ε C) :=
          Finset.sum_le_sum fun C hC ↦
            mul_logb_inv_le_shannonTerm (by rw [landscapeClusterWeight_def]; positivity)
              (landscapeClusterWeight_le_max H ε ξ hC)

/-- The landscape min-entropy density is at most the configurational entropy density. -/
theorem landscapeConfigMinEntropyDensity_le_landscapeConfigEntropyDensity
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) {ε : ℝ} (hε : 0 ≤ ε) (ξ : ℝ) :
    landscapeConfigMinEntropyDensity H ε ξ ≤ landscapeConfigEntropyDensity H ε ξ :=
  div_le_div_of_nonneg_right
    (landscapeConfigMinEntropy_le_landscapeConfigEntropy H hε ξ) (Nat.cast_nonneg n)

end Landscape

/-! ### 3. Gibbs Distribution, Microcanonical Shell, Decomposition, and Spin Glass Order -/

section GibbsAndSpinGlass

variable {m n : ℕ}

/-- Unnormalized Boltzmann weight `exp (-β * |H *ᵥ x|)` at inverse temperature `β`. -/
noncomputable def gibbsWeight (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (x : Fin n → ZMod 2) : ℝ :=
  Real.exp (-β * (hammingNorm (H *ᵥ x) : ℝ))

/-- Definitional equality for `gibbsWeight`. -/
theorem gibbsWeight_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ) (x : Fin n → ZMod 2) :
    gibbsWeight H β x = Real.exp (-β * (hammingNorm (H *ᵥ x) : ℝ)) := rfl

/-- Every Boltzmann weight is strictly positive. -/
theorem gibbsWeight_pos (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ) (x : Fin n → ZMod 2) :
    0 < gibbsWeight H β x := Real.exp_pos _

/-- Partition function `Z = ∑ x, exp (-β * |H *ᵥ x|)` of the parity-check Hamiltonian. -/
noncomputable def gibbsPartition (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ) : ℝ :=
  ∑ x : Fin n → ZMod 2, gibbsWeight H β x

/-- Definitional equality for `gibbsPartition`. -/
theorem gibbsPartition_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ) :
    gibbsPartition H β = ∑ x : Fin n → ZMod 2, gibbsWeight H β x := rfl

/-- The Gibbs partition function is strictly positive. -/
theorem gibbsPartition_pos (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ) :
    0 < gibbsPartition H β :=
  Finset.sum_pos (fun x _ ↦ gibbsWeight_pos H β x) ⟨0, Finset.mem_univ 0⟩

/-- Gibbs probability `p_G(x) = gibbsWeight H β x / gibbsPartition H β`. -/
noncomputable def gibbsProb (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (x : Fin n → ZMod 2) : ℝ :=
  gibbsWeight H β x / gibbsPartition H β

/-- Definitional equality for `gibbsProb`. -/
theorem gibbsProb_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ) (x : Fin n → ZMod 2) :
    gibbsProb H β x = gibbsWeight H β x / gibbsPartition H β := rfl

/-- Every configuration has strictly positive Gibbs probability. -/
theorem gibbsProb_pos (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ) (x : Fin n → ZMod 2) :
    0 < gibbsProb H β x :=
  div_pos (gibbsWeight_pos H β x) (gibbsPartition_pos H β)

/-- The Gibbs probabilities over all configurations sum to `1`. -/
theorem sum_gibbsProb_eq_one (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ) :
    ∑ x : Fin n → ZMod 2, gibbsProb H β x = 1 := by
  simp only [gibbsProb_def, div_eq_mul_inv, ← Finset.sum_mul, ← gibbsPartition_def]
  exact mul_inv_cancel₀ (gibbsPartition_pos H β).ne'

/-- Gibbs probability `p_G(S)` of a subset `S` of binary configurations. -/
noncomputable def gibbsSetProb (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (S : Finset (Fin n → ZMod 2)) : ℝ :=
  ∑ x ∈ S, gibbsProb H β x

/-- Definitional equality for `gibbsSetProb`. -/
theorem gibbsSetProb_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (S : Finset (Fin n → ZMod 2)) : gibbsSetProb H β S = ∑ x ∈ S, gibbsProb H β x := rfl

/-- The empty subset has Gibbs probability `0`. -/
@[simp]
theorem gibbsSetProb_empty (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ) :
    gibbsSetProb H β ∅ = 0 := by simp [gibbsSetProb]

/-- The full configuration space has Gibbs probability `1`. -/
@[simp]
theorem gibbsSetProb_univ (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ) :
    gibbsSetProb H β Finset.univ = 1 := sum_gibbsProb_eq_one H β

/-- The Gibbs probability of a singleton equals the point probability. -/
@[simp]
theorem gibbsSetProb_singleton (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (x : Fin n → ZMod 2) : gibbsSetProb H β {x} = gibbsProb H β x := by simp [gibbsSetProb]

/-- Gibbs subset probabilities are nonnegative. -/
theorem gibbsSetProb_nonneg (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (S : Finset (Fin n → ZMod 2)) : 0 ≤ gibbsSetProb H β S :=
  Finset.sum_nonneg fun x _ ↦ (gibbsProb_pos H β x).le

/-- A subset has strictly positive Gibbs probability iff it is nonempty. -/
theorem gibbsSetProb_pos_iff (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (S : Finset (Fin n → ZMod 2)) : 0 < gibbsSetProb H β S ↔ S.Nonempty := by
  constructor
  · intro h; by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, gibbsSetProb_empty] at h
    exact lt_irrefl 0 h
  · exact fun hne ↦ Finset.sum_pos (fun x _ ↦ gibbsProb_pos H β x) hne

/-- Monotonicity of `gibbsSetProb` under set inclusion. -/
theorem gibbsSetProb_mono (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    {S T : Finset (Fin n → ZMod 2)} (hST : S ⊆ T) :
    gibbsSetProb H β S ≤ gibbsSetProb H β T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun x _ _ ↦ (gibbsProb_pos H β x).le

/-- Every subset has Gibbs probability at most `1`. -/
theorem gibbsSetProb_le_one (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (S : Finset (Fin n → ZMod 2)) : gibbsSetProb H β S ≤ 1 :=
  (gibbsSetProb_mono H β (Finset.subset_univ S)).trans_eq (gibbsSetProb_univ H β)

/-- Additivity of `gibbsSetProb` on disjoint unions. -/
theorem gibbsSetProb_union_of_disjoint (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    {S T : Finset (Fin n → ZMod 2)} (h : Disjoint S T) :
    gibbsSetProb H β (S ∪ T) = gibbsSetProb H β S + gibbsSetProb H β T :=
  Finset.sum_union h

/-- Additivity of `gibbsSetProb` on pairwise disjoint finite unions. -/
theorem gibbsSetProb_biUnion {ι : Type*} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    {s : Finset ι} {f : ι → Finset (Fin n → ZMod 2)} (h : (s : Set ι).PairwiseDisjoint f) :
    gibbsSetProb H β (s.biUnion f) = ∑ i ∈ s, gibbsSetProb H β (f i) :=
  Finset.sum_biUnion h

/-- Splitting `gibbsSetProb H β S` into its intersection with and difference from `T`. -/
theorem gibbsSetProb_inter_add_sdiff (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (S T : Finset (Fin n → ZMod 2)) :
    gibbsSetProb H β (S ∩ T) + gibbsSetProb H β (S \ T) = gibbsSetProb H β S := by
  have hdisj : Disjoint (S ∩ T) (S \ T) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion : (S ∩ T) ∪ (S \ T) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hT : x ∈ T <;> simp [hT]
  rw [← gibbsSetProb_union_of_disjoint H β hdisj, hunion]

/-- Expected syndrome energy under the Gibbs distribution at inverse temperature `β`. -/
noncomputable def gibbsMeanEnergy (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ) : ℝ :=
  ∑ x : Fin n → ZMod 2, gibbsProb H β x * (hammingNorm (H *ᵥ x) : ℝ)

/-- Definitional equality for `gibbsMeanEnergy`. -/
theorem gibbsMeanEnergy_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ) :
    gibbsMeanEnergy H β = ∑ x : Fin n → ZMod 2, gibbsProb H β x * (hammingNorm (H *ᵥ x) : ℝ) :=
  rfl

/-- Expected syndrome energy density `gibbsMeanEnergy H β / n`. -/
noncomputable def gibbsMeanEnergyDensity (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ) : ℝ :=
  gibbsMeanEnergy H β / (n : ℝ)

/-- Definitional equality for `gibbsMeanEnergyDensity`. -/
theorem gibbsMeanEnergyDensity_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ) :
    gibbsMeanEnergyDensity H β = gibbsMeanEnergy H β / (n : ℝ) := rfl

/-- Microcanonical energy shell of relative width `ω` around the Gibbs mean energy. -/
noncomputable def microcanonicalShell (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β ω : ℝ) :
    Finset (Fin n → ZMod 2) := by
  classical
  exact Finset.univ.filter fun x ↦
    |gibbsMeanEnergy H β - (hammingNorm (H *ᵥ x) : ℝ)| ≤ ω * (n : ℝ)

/-- Membership characterization for `microcanonicalShell`. -/
@[simp, grind =]
theorem mem_microcanonicalShell_iff (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β ω : ℝ)
    (x : Fin n → ZMod 2) :
    x ∈ microcanonicalShell H β ω ↔
      |gibbsMeanEnergy H β - (hammingNorm (H *ᵥ x) : ℝ)| ≤ ω * (n : ℝ) := by
  classical
  simp [microcanonicalShell]

/-- A subset `S` is typical at `(β, ω)` if it has positive Gibbs weight and at least half of
its Gibbs weight lies in `microcanonicalShell H β ω`. -/
def IsTypicalSubset (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β ω : ℝ)
    (S : Finset (Fin n → ZMod 2)) : Prop :=
  0 < gibbsSetProb H β S ∧
    gibbsSetProb H β S ≤ 2 * gibbsSetProb H β (S ∩ microcanonicalShell H β ω)

/-- Characterization of `IsTypicalSubset`. -/
@[grind =]
theorem isTypicalSubset_iff (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β ω : ℝ)
    (S : Finset (Fin n → ZMod 2)) :
    IsTypicalSubset H β ω S ↔
      0 < gibbsSetProb H β S ∧
        gibbsSetProb H β S ≤ 2 * gibbsSetProb H β (S ∩ microcanonicalShell H β ω) := Iff.rfl

/-- Every typical subset meets the microcanonical shell nonemptily. -/
theorem IsTypicalSubset.nonempty_inter {H : Matrix (Fin m) (Fin n) (ZMod 2)} {β ω : ℝ}
    {S : Finset (Fin n → ZMod 2)} (h : IsTypicalSubset H β ω S) :
    (S ∩ microcanonicalShell H β ω).Nonempty := by
  rw [← gibbsSetProb_pos_iff H β]
  linarith [h.1, h.2]

/-- A subset `S` is atypical at `(β, ω)` if it is not typical. -/
def IsAtypicalSubset (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β ω : ℝ)
    (S : Finset (Fin n → ZMod 2)) : Prop :=
  ¬ IsTypicalSubset H β ω S

/-- Characterization of `IsAtypicalSubset`. -/
@[grind =]
theorem isAtypicalSubset_iff (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β ω : ℝ)
    (S : Finset (Fin n → ZMod 2)) :
    IsAtypicalSubset H β ω S ↔ ¬ IsTypicalSubset H β ω S := Iff.rfl

/-- An atypical subset has Gibbs probability at most twice that of its part outside the shell. -/
theorem IsAtypicalSubset.prob_le_two_mul_sdiff {H : Matrix (Fin m) (Fin n) (ZMod 2)} {β ω : ℝ}
    {S : Finset (Fin n → ZMod 2)} (h : IsAtypicalSubset H β ω S) :
    gibbsSetProb H β S ≤ 2 * gibbsSetProb H β (S \ microcanonicalShell H β ω) := by
  by_cases hpos : 0 < gibbsSetProb H β S
  · have hlt : 2 * gibbsSetProb H β (S ∩ microcanonicalShell H β ω) < gibbsSetProb H β S := by
      by_contra hle; exact h ⟨hpos, not_lt.mp hle⟩
    linarith [gibbsSetProb_inter_add_sdiff H β S (microcanonicalShell H β ω)]
  · have hzero : gibbsSetProb H β S = 0 :=
      le_antisymm (not_lt.mp hpos) (gibbsSetProb_nonneg H β S)
    rw [hzero]
    linarith [gibbsSetProb_nonneg H β (S \ microcanonicalShell H β ω)]

/-- Outer `η`-Hamming boundary of a subset `S` of binary configurations. -/
noncomputable def hammingBoundary (η : ℝ) (S : Finset (Fin n → ZMod 2)) :
    Finset (Fin n → ZMod 2) := by
  classical
  exact Finset.univ.filter fun x ↦ x ∉ S ∧ ∃ y ∈ S, (hammingDist x y : ℝ) ≤ η * (n : ℝ)

/-- Membership characterization for `hammingBoundary`. -/
@[simp, grind =]
theorem mem_hammingBoundary_iff (η : ℝ) (S : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    x ∈ hammingBoundary η S ↔ x ∉ S ∧ ∃ y ∈ S, (hammingDist x y : ℝ) ≤ η * (n : ℝ) := by
  classical
  simp [hammingBoundary]

/-- A sequence of binary parity-check matrices indexed by `k : ℕ`. -/
structure CodeFamily where
  /-- Block length `n_k` of the `k`-th parity-check matrix. -/
  blockLen : ℕ → ℕ
  /-- Number of parity checks `m_k` of the `k`-th parity-check matrix. -/
  checkCount : ℕ → ℕ
  /-- The `k`-th binary parity-check matrix. -/
  matrix : ∀ k, Matrix (Fin (checkCount k)) (Fin (blockLen k)) (ZMod 2)

/-- A partition of `Fin n → ZMod 2` into nonempty pairwise disjoint components together with a
disjoint junk set covering all configurations. -/
structure ConfigPartition (n : ℕ) where
  /-- Nonempty pairwise disjoint components `Ω_j`. -/
  components : Finset (Finset (Fin n → ZMod 2))
  /-- Residual junk subset `Λ`. -/
  junk : Finset (Fin n → ZMod 2)
  /-- Distinct components are disjoint. -/
  components_disjoint : (components : Set (Finset (Fin n → ZMod 2))).PairwiseDisjoint id
  /-- Every component is disjoint from the junk subset. -/
  disjoint_junk : ∀ Ω ∈ components, Disjoint Ω junk
  /-- Every component is nonempty. -/
  components_nonempty : ∀ Ω ∈ components, Ω.Nonempty
  /-- The components and junk subset cover all configurations. -/
  cover : components.biUnion id ∪ junk = Finset.univ

/-- The Gibbs probabilities of all components and the junk set sum to `1`. -/
theorem ConfigPartition.sum_gibbsSetProb_add_junk (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (P : ConfigPartition n) :
    (∑ Ω ∈ P.components, gibbsSetProb H β Ω) + gibbsSetProb H β P.junk = 1 := by
  have hbi : ∑ Ω ∈ P.components, gibbsSetProb H β Ω =
      gibbsSetProb H β (P.components.biUnion id) :=
    (gibbsSetProb_biUnion H β P.components_disjoint).symm
  have hdisj : Disjoint (P.components.biUnion id) P.junk := by
    rw [Finset.disjoint_biUnion_left]
    exact P.disjoint_junk
  rw [hbi, ← gibbsSetProb_union_of_disjoint H β hdisj, P.cover, gibbsSetProb_univ]

/-- Normalized restriction of the Gibbs distribution to a subset `S`, extended by `0` off `S`. -/
noncomputable def restrictedGibbsProb (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (S : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2) : ℝ :=
  if x ∈ S then gibbsProb H β x / gibbsSetProb H β S else 0

/-- Pointwise evaluation of `restrictedGibbsProb`. -/
@[simp]
theorem restrictedGibbsProb_apply (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (S : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    restrictedGibbsProb H β S x =
      if x ∈ S then gibbsProb H β x / gibbsSetProb H β S else 0 := rfl

/-- Convex decomposition of `gibbsProb` into restricted Gibbs state components and junk set. -/
theorem ConfigPartition.gibbsProb_eq_sum_restricted (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (P : ConfigPartition n) (x : Fin n → ZMod 2) :
    gibbsProb H β x =
      (∑ Ω ∈ P.components, gibbsSetProb H β Ω * restrictedGibbsProb H β Ω x) +
        gibbsSetProb H β P.junk * restrictedGibbsProb H β P.junk x := by
  have hmul : ∀ S : Finset (Fin n → ZMod 2),
      gibbsSetProb H β S * restrictedGibbsProb H β S x = if x ∈ S then gibbsProb H β x else 0 := by
    intro S
    rw [restrictedGibbsProb_apply]
    split_ifs with hx
    · have hpos : 0 < gibbsSetProb H β S := (gibbsSetProb_pos_iff H β S).mpr ⟨x, hx⟩
      exact mul_div_cancel₀ _ hpos.ne'
    · ring
  simp_rw [hmul]
  have hx_cov : x ∈ P.components.biUnion id ∪ P.junk := by rw [P.cover]; exact Finset.mem_univ x
  rcases Finset.mem_union.mp hx_cov with hx_bi | hx_junk
  · obtain ⟨Ω₀, hΩ₀, hxΩ₀⟩ := Finset.mem_biUnion.mp hx_bi
    simp only [id_eq] at hxΩ₀
    have hnot_junk : x ∉ P.junk :=
      Finset.disjoint_left.mp (P.disjoint_junk Ω₀ hΩ₀) hxΩ₀
    have hsum : ∑ Ω ∈ P.components, (if x ∈ Ω then gibbsProb H β x else 0) =
        gibbsProb H β x := by
      rw [Finset.sum_eq_single Ω₀]
      · simp [hxΩ₀]
      · intro Ω hΩ hne
        have hnot : x ∉ Ω :=
          Finset.disjoint_left.mp (P.components_disjoint hΩ₀ hΩ hne.symm) hxΩ₀
        simp [hnot]
      · intro hnot; exact (hnot hΩ₀).elim
    simp [hsum, hnot_junk]
  · have hsum : ∑ Ω ∈ P.components, (if x ∈ Ω then gibbsProb H β x else 0) = 0 := by
      refine Finset.sum_eq_zero fun Ω hΩ ↦ ?_
      have hnot : x ∉ Ω := Finset.disjoint_right.mp (P.disjoint_junk Ω hΩ) hx_junk
      simp [hnot]
    simp [hsum, hx_junk]

/-- A sequence of partitions `P` is a Gibbs state decomposition of a code family `F` at inverse
temperature `β` if every component satisfies a uniform vanishing `η`-boundary bottleneck bound
and the junk subset carries vanishing Gibbs weight. -/
def IsGibbsDecomposition (F : CodeFamily) (β : ℝ)
    (P : ∀ k, ConfigPartition (F.blockLen k)) : Prop :=
  (∃ η > 0, ∃ Δ : ℕ → ℝ, Filter.Tendsto Δ Filter.atTop (nhds 0) ∧
    ∀ k, ∀ Ω ∈ (P k).components,
      gibbsSetProb (F.matrix k) β (hammingBoundary η Ω) /
        gibbsSetProb (F.matrix k) β Ω ≤ Δ k) ∧
  Filter.Tendsto (fun k ↦ gibbsSetProb (F.matrix k) β (P k).junk) Filter.atTop (nhds 0)

/-- Characterization of `IsGibbsDecomposition`. -/
@[grind =]
theorem isGibbsDecomposition_iff (F : CodeFamily) (β : ℝ)
    (P : ∀ k, ConfigPartition (F.blockLen k)) :
    IsGibbsDecomposition F β P ↔
      (∃ η > 0, ∃ Δ : ℕ → ℝ, Filter.Tendsto Δ Filter.atTop (nhds 0) ∧
        ∀ k, ∀ Ω ∈ (P k).components,
          gibbsSetProb (F.matrix k) β (hammingBoundary η Ω) /
            gibbsSetProb (F.matrix k) β Ω ≤ Δ k) ∧
      Filter.Tendsto (fun k ↦ gibbsSetProb (F.matrix k) β (P k).junk) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Configurational Shannon entropy of a Gibbs state decomposition `P`. -/
noncomputable def gibbsDecompConfigEntropy (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (P : ConfigPartition n) : ℝ :=
  (∑ Ω ∈ P.components, shannonTerm (gibbsSetProb H β Ω)) +
    shannonTerm (gibbsSetProb H β P.junk)

/-- Definitional equality for `gibbsDecompConfigEntropy`. -/
theorem gibbsDecompConfigEntropy_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (P : ConfigPartition n) :
    gibbsDecompConfigEntropy H β P =
      (∑ Ω ∈ P.components, shannonTerm (gibbsSetProb H β Ω)) +
        shannonTerm (gibbsSetProb H β P.junk) := rfl

/-- Configurational entropy density `gibbsDecompConfigEntropy H β P / n`. -/
noncomputable def gibbsDecompConfigEntropyDensity (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (P : ConfigPartition n) : ℝ :=
  gibbsDecompConfigEntropy H β P / (n : ℝ)

/-- Definitional equality for `gibbsDecompConfigEntropyDensity`. -/
theorem gibbsDecompConfigEntropyDensity_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (P : ConfigPartition n) :
    gibbsDecompConfigEntropyDensity H β P = gibbsDecompConfigEntropy H β P / (n : ℝ) := rfl

/-- Maximum Gibbs probability among the components of `P` (`0` if there are no components). -/
noncomputable def gibbsDecompMaxWeight (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (P : ConfigPartition n) : ℝ :=
  if h : P.components.Nonempty then P.components.sup' h (gibbsSetProb H β) else 0

/-- Definitional equality for `gibbsDecompMaxWeight`. -/
theorem gibbsDecompMaxWeight_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (P : ConfigPartition n) :
    gibbsDecompMaxWeight H β P =
      if h : P.components.Nonempty then P.components.sup' h (gibbsSetProb H β) else 0 := rfl

/-- Every component weight is bounded above by `gibbsDecompMaxWeight`. -/
theorem gibbsSetProb_le_gibbsDecompMaxWeight (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (P : ConfigPartition n) {Ω : Finset (Fin n → ZMod 2)} (hΩ : Ω ∈ P.components) :
    gibbsSetProb H β Ω ≤ gibbsDecompMaxWeight H β P := by
  have hne : P.components.Nonempty := ⟨Ω, hΩ⟩
  rw [gibbsDecompMaxWeight_def]
  split_ifs
  exact Finset.le_sup' (gibbsSetProb H β) hΩ

/-- Upper bound on `gibbsDecompMaxWeight` from a uniform upper bound on component weights. -/
theorem gibbsDecompMaxWeight_le (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    {P : ConfigPartition n} (hP : P.components.Nonempty) {b : ℝ}
    (hb : ∀ Ω ∈ P.components, gibbsSetProb H β Ω ≤ b) :
    gibbsDecompMaxWeight H β P ≤ b := by
  rw [gibbsDecompMaxWeight_def]
  split_ifs
  exact Finset.sup'_le hP _ hb

/-- Existence of a component realizing `gibbsDecompMaxWeight`. -/
theorem exists_mem_components_eq_gibbsDecompMaxWeight (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (β : ℝ) {P : ConfigPartition n} (hP : P.components.Nonempty) :
    ∃ Ω ∈ P.components, gibbsSetProb H β Ω = gibbsDecompMaxWeight H β P := by
  rw [gibbsDecompMaxWeight_def]
  split_ifs
  obtain ⟨Ω, hΩ, hEq⟩ := Finset.exists_mem_eq_sup' hP (gibbsSetProb H β)
  exact ⟨Ω, hΩ, hEq.symm⟩

/-- Positivity of `gibbsDecompMaxWeight` when `P.components` is nonempty. -/
theorem gibbsDecompMaxWeight_pos (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    {P : ConfigPartition n} (hP : P.components.Nonempty) : 0 < gibbsDecompMaxWeight H β P := by
  obtain ⟨Ω, hΩ, hEq⟩ := exists_mem_components_eq_gibbsDecompMaxWeight H β hP
  rw [← hEq, gibbsSetProb_pos_iff]
  exact P.components_nonempty Ω hΩ

/-- Configurational min-entropy `log₂ (1 / w_max)` of a Gibbs state decomposition `P`. -/
noncomputable def gibbsDecompConfigMinEntropy (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (P : ConfigPartition n) : ℝ :=
  Real.logb 2 (1 / gibbsDecompMaxWeight H β P)

/-- Definitional equality for `gibbsDecompConfigMinEntropy`. -/
theorem gibbsDecompConfigMinEntropy_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (P : ConfigPartition n) :
    gibbsDecompConfigMinEntropy H β P = Real.logb 2 (1 / gibbsDecompMaxWeight H β P) := rfl

/-- Lower bound comparing `gibbsDecompConfigEntropy` to `gibbsDecompConfigMinEntropy` scaled by
the non-junk weight `1 - p_G(Λ)`. -/
theorem one_sub_junk_mul_gibbsDecompConfigMinEntropy_le (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (β : ℝ) (P : ConfigPartition n) :
    (1 - gibbsSetProb H β P.junk) * gibbsDecompConfigMinEntropy H β P ≤
      gibbsDecompConfigEntropy H β P := by
  rw [gibbsDecompConfigEntropy_def, gibbsDecompConfigMinEntropy_def]
  have hsum : ∑ Ω ∈ P.components, gibbsSetProb H β Ω = 1 - gibbsSetProb H β P.junk := by
    linarith [P.sum_gibbsSetProb_add_junk H β]
  have hjunk_nn : 0 ≤ shannonTerm (gibbsSetProb H β P.junk) :=
    shannonTerm_nonneg (gibbsSetProb_nonneg H β P.junk) (gibbsSetProb_le_one H β P.junk)
  calc
    (1 - gibbsSetProb H β P.junk) * Real.logb 2 (1 / gibbsDecompMaxWeight H β P)
      = (∑ Ω ∈ P.components, gibbsSetProb H β Ω) *
          Real.logb 2 (1 / gibbsDecompMaxWeight H β P) := by rw [hsum]
    _ = ∑ Ω ∈ P.components,
          gibbsSetProb H β Ω * Real.logb 2 (1 / gibbsDecompMaxWeight H β P) :=
          Finset.sum_mul ..
    _ ≤ ∑ Ω ∈ P.components, shannonTerm (gibbsSetProb H β Ω) :=
          Finset.sum_le_sum fun Ω hΩ ↦
            mul_logb_inv_le_shannonTerm (gibbsSetProb_nonneg H β Ω)
              (gibbsSetProb_le_gibbsDecompMaxWeight H β P hΩ)
    _ ≤ (∑ Ω ∈ P.components, shannonTerm (gibbsSetProb H β Ω)) +
          shannonTerm (gibbsSetProb H β P.junk) := le_add_of_nonneg_right hjunk_nn

/-- Configurational min-entropy density `gibbsDecompConfigMinEntropy H β P / n`. -/
noncomputable def gibbsDecompConfigMinEntropyDensity (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (β : ℝ) (P : ConfigPartition n) : ℝ :=
  gibbsDecompConfigMinEntropy H β P / (n : ℝ)

/-- Definitional equality for `gibbsDecompConfigMinEntropyDensity`. -/
theorem gibbsDecompConfigMinEntropyDensity_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (P : ConfigPartition n) :
    gibbsDecompConfigMinEntropyDensity H β P = gibbsDecompConfigMinEntropy H β P / (n : ℝ) := rfl

/-- A code family `F` realizes spin glass order at inverse temperature `β` if it admits a Gibbs
state decomposition with uniformly positive min-entropy density (shattering) and configurational
entropy density bounded strictly above the zero-temperature ground-state entropy density
(incongruence) for all large `k`. -/
def HasSpinGlassOrder (F : CodeFamily) (β : ℝ) : Prop :=
  ∃ P : ∀ k, ConfigPartition (F.blockLen k),
    IsGibbsDecomposition F β P ∧
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      c₁ ≤ gibbsDecompConfigMinEntropyDensity (F.matrix k) β (P k) ∧
      c₂ + groundStateEntropyDensity (F.matrix k) ≤
        gibbsDecompConfigEntropyDensity (F.matrix k) β (P k)

/-- Characterization of `HasSpinGlassOrder`. -/
@[grind =]
theorem hasSpinGlassOrder_iff (F : CodeFamily) (β : ℝ) :
    HasSpinGlassOrder F β ↔
      ∃ P : ∀ k, ConfigPartition (F.blockLen k),
        IsGibbsDecomposition F β P ∧
        ∃ c₁ > 0, ∃ c₂ > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀,
          c₁ ≤ gibbsDecompConfigMinEntropyDensity (F.matrix k) β (P k) ∧
          c₂ + groundStateEntropyDensity (F.matrix k) ≤
            gibbsDecompConfigEntropyDensity (F.matrix k) β (P k) := Iff.rfl

end GibbsAndSpinGlass

/-! ### 4. Sparsity and Linear Energy Wells -/

section SparsityAndWells

variable {m n : ℕ}

/-- A binary parity-check matrix `H` is `(w, b)`-sparse if every row has Hamming weight at most
`w` and every column has Hamming weight at most `b`. -/
def IsSparseMatrix (H : Matrix (Fin m) (Fin n) (ZMod 2)) (w b : ℕ) : Prop :=
  (∀ i : Fin m, hammingNorm (H.row i) ≤ w) ∧ (∀ j : Fin n, hammingNorm (H.col j) ≤ b)

/-- Characterization of `IsSparseMatrix`. -/
@[grind =]
theorem isSparseMatrix_iff (H : Matrix (Fin m) (Fin n) (ZMod 2)) (w b : ℕ) :
    IsSparseMatrix H w b ↔
      (∀ i : Fin m, hammingNorm (H.row i) ≤ w) ∧ (∀ j : Fin n, hammingNorm (H.col j) ≤ b) :=
  Iff.rfl

/-- A configuration `x` is the bottom of a `(δ, c)`-linear energy well for `H` if `0 < δ`,
`0 < c`, and every perturbation `dx` with `|dx| ≤ δ * n` raises syndrome energy by at least
`c * |dx|`. -/
def IsBottomOfLinearEnergyWell (H : Matrix (Fin m) (Fin n) (ZMod 2)) (δ c : ℝ)
    (x : Fin n → ZMod 2) : Prop :=
  0 < δ ∧ 0 < c ∧
    ∀ dx : Fin n → ZMod 2, (hammingNorm dx : ℝ) ≤ δ * (n : ℝ) →
      c * (hammingNorm dx : ℝ) ≤
        (hammingNorm (H *ᵥ (x + dx)) : ℝ) - (hammingNorm (H *ᵥ x) : ℝ)

/-- Characterization of `IsBottomOfLinearEnergyWell`. -/
@[grind =]
theorem isBottomOfLinearEnergyWell_iff (H : Matrix (Fin m) (Fin n) (ZMod 2)) (δ c : ℝ)
    (x : Fin n → ZMod 2) :
    IsBottomOfLinearEnergyWell H δ c x ↔
      0 < δ ∧ 0 < c ∧
        ∀ dx : Fin n → ZMod 2, (hammingNorm dx : ℝ) ≤ δ * (n : ℝ) →
          c * (hammingNorm dx : ℝ) ≤
            (hammingNorm (H *ᵥ (x + dx)) : ℝ) - (hammingNorm (H *ᵥ x) : ℝ) := Iff.rfl

/-- Every codeword of a `(δ, γ)`-code-expanding parity-check matrix is the bottom of a
`(δ, γ)`-linear energy well. -/
theorem isBottomOfLinearEnergyWell_of_isCodeExpanding {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ : ℝ} (h : H.IsCodeExpanding δ γ) {x : Fin n → ZMod 2} (hx : x ∈ H.checkedBy) :
    IsBottomOfLinearEnergyWell H δ γ x := by
  refine ⟨h.pos_delta, h.pos_gamma, fun dx hdx ↦ ?_⟩
  have hx0 : H *ᵥ x = 0 := Matrix.mem_checkedBy_iff.mp hx
  rw [Matrix.mulVec_add, hx0, zero_add, hammingNorm_zero, Nat.cast_zero, sub_zero]
  simpa [Fintype.card_fin] using h.bound (by simpa [Fintype.card_fin] using hdx)

end SparsityAndWells

end Papers.arxiv_2507_13342
