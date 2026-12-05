module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatsuaki Tsuruyama,
   "Kullback-Leibler Potential for Non-Ergodic Replication Dynamics:An Information-Theoretic Second
   Law", arXiv:2508.19894 (v2), https://arxiv.org/abs/2508.19894. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2508_19894.ImageReplication
public import Papers.arxiv_2508_19894.LyapunovPotential

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Kernel.Matrix.Basic
import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# DNA Replication as a Block-Diagonal Substitution Process

Formalizes Section 2.2 (`\label{subsec:dna}`) of Tatsuaki Tsuruyama (`arXiv:2508.19894v2`) under
standard Lean axioms. (The parameterized potential landscape $V(x,y)$, second-order Taylor
expansions, Appendices C–D parameter sets, and joint non-vacuity witnesses live in
`Papers.«arxiv-2508.19894».DNALandscape`.)

## Main declarations

* `Papers.«arxiv-2508.19894».Nucleotide`,
  `Papers.«arxiv-2508.19894».BasePairBlock`,
  `Papers.«arxiv-2508.19894».nucleotideBlock`:
  the nucleotide alphabet $\{\mathrm{A}, \mathrm{T}, \mathrm{C}, \mathrm{G}\}$ partitioned into
  base-pair blocks $\mathcal{X}_1 = \{\mathrm{A}, \mathrm{T}\}$ and
  $\mathcal{X}_2 = \{\mathrm{C}, \mathrm{G}\}$.
* `Papers.«arxiv-2508.19894».twoByTwoSubst`,
  `Papers.«arxiv-2508.19894».twoByTwoInvariantPMF`,
  `Papers.«arxiv-2508.19894».dnaBlockKernel`,
  `Papers.«arxiv-2508.19894».dnaProofreadMatrix`,
  `Papers.«arxiv-2508.19894».dnaProofreadKernel`:
  block-diagonal substitution kernel $T = \mathrm{diag}(T_1, T_2)$ (`\label{eq:T-block}`),
  proofreading mixture $\widetilde{T} = (1-\rho)T + \rho\mathcal{R}$ (`\label{eq:T-tilde}`,
  `\label{eq:dna-update}`), primitivity, and closed-form block invariants $\pi_1^\ast, \pi_2^\ast$.
* `Papers.«arxiv-2508.19894».kldPotential_dnaBlockKernel_eq`,
  `Papers.«arxiv-2508.19894».kldPotential_dnaBlockKernel_trajectory_antitone`,
  `Papers.«arxiv-2508.19894».tendsto_kldPotential_dnaBlockKernel_trajectory_zero`,
  `Papers.«arxiv-2508.19894».kldPotential_dnaProofreadKernel_trajectory_antitone`,
  `Papers.«arxiv-2508.19894».tendsto_kldPotential_dnaProofreadKernel_trajectory_zero`:
  explicit KLD potential $V(p_n) = \sum_{j=1}^2 w_j(p_0) D_{\mathrm{KL}}(p_n^{(j)} \| \pi_j^\ast)$
  (`\label{eq:V-dna-explicit}`), Lyapunov monotonicity, and convergence $V(p_n) \to 0$ for both
  baseline and proofreading-mixed DNA replication kernels.
* `Papers.«arxiv-2508.19894».proofreading_affinity_ratio`:
  energetic bias identity (`\label{eq:proofreading-affinity}`) relating proofreading selectivity
  to chemical affinity $\Delta\mu / k_{\mathrm{B}}T$.
* `Papers.«arxiv-2508.19894».blockErrorAT`,
  `Papers.«arxiv-2508.19894».blockErrorGC`,
  `Papers.«arxiv-2508.19894».coarseChannelMatrix`,
  `Papers.«arxiv-2508.19894».coarseJointPMF`,
  `Papers.«arxiv-2508.19894».map_compProd_nucleotideBlock_eq_coarseJointPMF`,
  `Papers.«arxiv-2508.19894».mutualInfo_coarseJointPMF_bits`,
  `Papers.«arxiv-2508.19894».mutualInfo_symmetricCoarse_bits`:
  AT/GC cross-block error rates (`\label{eq:e-AT}`, `\label{eq:e-GC}`), their vanishing under
  block invariance, the $2 \times 2$ coarse channel (`\label{eq:coarse-channel}`), exact pushforward
  equivalence $(p \otimes_m \kappa)_* = \text{coarseJointPMF}$, general block-level mutual
  information (`\label{eq:I-block}`), and symmetric specialization
  $I(\widetilde{X}; \widetilde{Y}) = 1 - h_b(\varepsilon)$ bits on $\varepsilon \in [0, 1]$
  (`\label{eq:I-symmetric}`).

## Source correspondence

* `iopjournal-template.tex` (v2), Section 2.2 (`\label{subsec:dna}`, `\label{eq:T-block}`,
  `\label{eq:R-block}`, `\label{eq:T-tilde}`, `\label{eq:dna-update}`,
  `\label{eq:V-dna-explicit}`, `\label{eq:LDB-shift}`, `\label{eq:proofreading-affinity-rewrite}`).
-/

@[expose] public section

namespace Papers.arxiv_2508_19894

open MeasureTheory ProbabilityTheory InformationTheory Finset Filter
open scoped ENNReal NNReal BigOperators Topology

section NucleotidesAndBlocks

/-- Nucleotide alphabet $\mathcal{X} = \{\mathrm{A}, \mathrm{T}, \mathrm{C}, \mathrm{G}\}$. -/
inductive Nucleotide : Type
  | A | T | C | G
  deriving DecidableEq, Repr

/-- `Fintype` instance on `Nucleotide`. -/
instance instFintypeNucleotide : Fintype Nucleotide where
  elems := {.A, .T, .C, .G}
  complete x := by cases x <;> decide

/-- Discrete measurable space on `Nucleotide`. -/
instance instMeasurableSpaceNucleotide : MeasurableSpace Nucleotide := ⊤
/-- Singleton measurability on `Nucleotide`. -/
instance instMeasurableSingletonClassNucleotide : MeasurableSingletonClass Nucleotide :=
  ⟨fun _ ↦ trivial⟩

/-- Compositional base-pair blocks $\mathcal{X}_1 = \{\mathrm{A}, \mathrm{T}\}$ and
$\mathcal{X}_2 = \{\mathrm{C}, \mathrm{G}\}$. -/
inductive BasePairBlock : Type
  | AT | GC
  deriving DecidableEq, Repr

/-- `Fintype` instance on `BasePairBlock`. -/
instance instFintypeBasePairBlock : Fintype BasePairBlock where
  elems := {.AT, .GC}
  complete b := by cases b <;> decide

/-- Discrete measurable space on `BasePairBlock`. -/
instance instMeasurableSpaceBasePairBlock : MeasurableSpace BasePairBlock := ⊤
/-- Singleton measurability on `BasePairBlock`. -/
instance instMeasurableSingletonClassBasePairBlock : MeasurableSingletonClass BasePairBlock :=
  ⟨fun _ ↦ trivial⟩

/-- Block assignment partitioning $\{\mathrm{A}, \mathrm{T}, \mathrm{C}, \mathrm{G}\}$ into
AT and GC blocks. -/
def nucleotideBlock : Nucleotide → BasePairBlock
  | .A | .T => .AT
  | .C | .G => .GC

@[simp] lemma nucleotideBlock_A : nucleotideBlock .A = .AT := rfl
@[simp] lemma nucleotideBlock_T : nucleotideBlock .T = .AT := rfl
@[simp] lemma nucleotideBlock_C : nucleotideBlock .C = .GC := rfl
@[simp] lemma nucleotideBlock_G : nucleotideBlock .G = .GC := rfl

/-- Surjectivity of `nucleotideBlock`. -/
lemma surjective_nucleotideBlock : Function.Surjective nucleotideBlock := by
  rintro (_ | _)
  · exact ⟨.A, rfl⟩
  · exact ⟨.C, rfl⟩

/-- Canonical coordinate equivalence `BlockState nucleotideBlock .AT ≃ Fin 2` (`0 ↦ A, 1 ↦ T`). -/
def atBlockEquiv : BlockState nucleotideBlock .AT ≃ Fin 2 where
  toFun x := if x.1 = .A then 0 else 1
  invFun i := if i = 0 then ⟨.A, rfl⟩ else ⟨.T, rfl⟩
  left_inv x := by
    rcases x with ⟨_ | _ | _ | _, hx⟩ <;> simp [nucleotideBlock] at hx ⊢ <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical coordinate equivalence `BlockState nucleotideBlock .GC ≃ Fin 2` (`0 ↦ C, 1 ↦ G`). -/
def gcBlockEquiv : BlockState nucleotideBlock .GC ≃ Fin 2 where
  toFun x := if x.1 = .C then 0 else 1
  invFun i := if i = 0 then ⟨.C, rfl⟩ else ⟨.G, rfl⟩
  left_inv x := by
    rcases x with ⟨_ | _ | _ | _, hx⟩ <;> simp [nucleotideBlock] at hx ⊢ <;> rfl
  right_inv i := by fin_cases i <;> rfl

end NucleotidesAndBlocks

section TwoByTwoSubstitution

/-- Two-state substitution matrix $\begin{pmatrix} 1-a & a \\ b & 1-b \end{pmatrix}$. -/
def twoByTwoSubst (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - a, a; b, 1 - b]

/-- `twoByTwoSubst a b` is row-stochastic when $a, b \in [0, 1]$. -/
lemma twoByTwoSubst_mem_rowStochastic {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : twoByTwoSubst a b ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun i j ↦ ?_, funext fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [twoByTwoSubst] <;> linarith
  · fin_cases i <;> simp [Matrix.mulVec, dotProduct, twoByTwoSubst]

/-- `twoByTwoSubst a b` is primitive when $a, b \in (0, 1)$. -/
lemma twoByTwoSubst_isPrimitive {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : (twoByTwoSubst a b).IsPrimitive := by
  refine ⟨(Matrix.mem_rowStochastic.mp
    (twoByTwoSubst_mem_rowStochastic ha0.le ha1.le hb0.le hb1.le)).1, 1, one_pos, fun i j ↦ ?_⟩
  rw [pow_one]
  fin_cases i <;> fin_cases j <;> simp [twoByTwoSubst] <;> linarith

/-- Exact invariant distribution $\pi^\ast = \bigl(\frac{b}{a+b}, \frac{a}{a+b}\bigr)$ of
`twoByTwoSubst a b` for $a, b > 0$. -/
noncomputable def twoByTwoInvariantPMF (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : PMF (Fin 2) :=
  PMF.ofFintype (fun i : Fin 2 ↦ ENNReal.ofReal (if i = 0 then b / (a + b) else a / (a + b))) (by
    have hab : 0 < a + b := by linarith
    have hsum1 : b / (a + b) + a / (a + b) = 1 := by field_simp [hab.ne']; ring
    rw [Fin.sum_univ_two, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
      ← ENNReal.ofReal_add (div_nonneg hb.le hab.le) (div_nonneg ha.le hab.le),
      hsum1, ENNReal.ofReal_one])

/-- Coordinate $0$ probability $b / (a + b)$ of `twoByTwoInvariantPMF`. -/
lemma twoByTwoInvariantPMF_apply_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (twoByTwoInvariantPMF a b ha hb 0).toReal = b / (a + b) := by
  have hab : 0 < a + b := by linarith
  simp [twoByTwoInvariantPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg hb.le hab.le)]

/-- Coordinate $1$ probability $a / (a + b)$ of `twoByTwoInvariantPMF`. -/
lemma twoByTwoInvariantPMF_apply_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (twoByTwoInvariantPMF a b ha hb 1).toReal = a / (a + b) := by
  have hab : 0 < a + b := by linarith
  simp [twoByTwoInvariantPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg ha.le hab.le)]

/-- Invariance of `twoByTwoInvariantPMF a b` under `twoByTwoSubst a b`. -/
theorem invariant_twoByTwoInvariantPMF {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb0 : 0 < b) (hb1 : b ≤ 1) :
    (Matrix.rowStochastic.toKernel
      (realRowStochasticToNNReal (twoByTwoSubst a b)
        (twoByTwoSubst_mem_rowStochastic ha0.le ha1 hb0.le hb1))).Invariant
      (twoByTwoInvariantPMF a b ha0 hb0).toMeasure := by
  have hab : (a + b) ≠ 0 := by linarith
  rw [Matrix.rowStochastic.invariant_toKernel_iff_vecMul]
  ext j
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change (twoByTwoInvariantPMF a b ha0 hb0 0).toReal *
        ((realRowStochasticToNNReal (twoByTwoSubst a b)
          (twoByTwoSubst_mem_rowStochastic ha0.le ha1 hb0.le hb1)).val 0 j : ℝ) +
      (twoByTwoInvariantPMF a b ha0 hb0 1).toReal *
        ((realRowStochasticToNNReal (twoByTwoSubst a b)
          (twoByTwoSubst_mem_rowStochastic ha0.le ha1 hb0.le hb1)).val 1 j : ℝ) =
    (twoByTwoInvariantPMF a b ha0 hb0 j).toReal
  rw [realRowStochasticToNNReal_toReal, realRowStochasticToNNReal_toReal,
    twoByTwoInvariantPMF_apply_zero, twoByTwoInvariantPMF_apply_one]
  fin_cases j <;> simp [twoByTwoSubst, twoByTwoInvariantPMF_apply_zero,
    twoByTwoInvariantPMF_apply_one] <;> field_simp [hab] <;> ring

/-- Effective substitution rate $r_{\mathrm{eff}} = (1 - \rho) r + \rho r'$ under proofreading
probability $\rho \in [0, 1]$. -/
def effRate (ρ r r' : ℝ) : ℝ := (1 - ρ) * r + ρ * r'

lemma effRate_def (ρ r r' : ℝ) : effRate ρ r r' = (1 - ρ) * r + ρ * r' := rfl

/-- When $r, r' \in [0, 1]$ and $\rho \in [0, 1]$, `effRate ρ r r'` lies in $[0, 1]$. -/
lemma effRate_mem_Icc {ρ r r' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr'0 : 0 ≤ r') (hr'1 : r' ≤ 1) :
    0 ≤ effRate ρ r r' ∧ effRate ρ r r' ≤ 1 := by
  unfold effRate
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  refine ⟨by positivity, ?_⟩
  calc (1 - ρ) * r + ρ * r' ≤ (1 - ρ) * 1 + ρ * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hr1 h1ρ) (mul_le_mul_of_nonneg_left hr'1 hρ0)
    _ = 1 := by ring

/-- When $r, r' \in (0, 1)$ and $\rho \in [0, 1]$, `effRate ρ r r'` lies in $(0, 1)$. -/
lemma effRate_pos_and_lt_one {ρ r r' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hr'0 : 0 < r') (hr'1 : r' < 1) :
    0 < effRate ρ r r' ∧ effRate ρ r r' < 1 := by
  unfold effRate
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hρ0 with rfl | hρpos
    · linarith
    · have h1 : 0 ≤ (1 - ρ) * r := mul_nonneg h1ρ hr0.le
      have h2 : 0 < ρ * r' := mul_pos hρpos hr'0
      linarith
  · rcases eq_or_lt_of_le hρ0 with rfl | hρpos
    · linarith
    · have h1 : (1 - ρ) * r ≤ (1 - ρ) * 1 := mul_le_mul_of_nonneg_left hr1.le h1ρ
      have h2 : ρ * r' < ρ * 1 := mul_lt_mul_of_pos_left hr'1 hρpos
      linarith

/-- Block-diagonal $4 \times 4$ substitution matrix $T = \mathrm{diag}(T_1, T_2)$ on
$\{\mathrm{A}, \mathrm{T}, \mathrm{C}, \mathrm{G}\}$. -/
def dnaBlockMatrix (α β γ δ : ℝ) : Matrix Nucleotide Nucleotide ℝ
  | .A, .A => 1 - α
  | .A, .T => α
  | .T, .A => β
  | .T, .T => 1 - β
  | .C, .C => 1 - γ
  | .C, .G => γ
  | .G, .C => δ
  | .G, .G => 1 - δ
  | _, _ => 0

lemma dnaBlockMatrix_def (α β γ δ : ℝ) (x y : Nucleotide) :
    dnaBlockMatrix α β γ δ x y = match x, y with
      | .A, .A => 1 - α
      | .A, .T => α
      | .T, .A => β
      | .T, .T => 1 - β
      | .C, .C => 1 - γ
      | .C, .G => γ
      | .G, .C => δ
      | .G, .G => 1 - δ
      | _, _ => 0 := by
  cases x <;> cases y <;> rfl

/-- Proofreading-mixed block-diagonal matrix $\widetilde{T} = (1 - \rho) T + \rho \mathcal{R}$. -/
def dnaProofreadMatrix (α β γ δ α' β' γ' δ' ρ : ℝ) : Matrix Nucleotide Nucleotide ℝ :=
  (1 - ρ) • dnaBlockMatrix α β γ δ + ρ • dnaBlockMatrix α' β' γ' δ'

/-- Convex mixture of two block-diagonal substitution matrices equals the block-diagonal
matrix with effective rates. -/
theorem dnaProofreadMatrix_eq_diag_effRate (α β γ δ α' β' γ' δ' ρ : ℝ) :
    dnaProofreadMatrix α β γ δ α' β' γ' δ' ρ =
      dnaBlockMatrix (effRate ρ α α') (effRate ρ β β') (effRate ρ γ γ') (effRate ρ δ δ') := by
  ext x y
  cases x <;> cases y <;> simp [dnaProofreadMatrix, dnaBlockMatrix, effRate] <;> ring

/-- `dnaBlockMatrix α β γ δ` is row-stochastic when $\alpha, \beta, \gamma, \delta \in [0, 1]$. -/
lemma dnaBlockMatrix_mem_rowStochastic {α β γ δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    dnaBlockMatrix α β γ δ ∈ Matrix.rowStochastic ℝ Nucleotide := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun x y ↦ ?_, funext fun x ↦ ?_⟩
  · cases x <;> cases y <;> simp [dnaBlockMatrix] <;> linarith
  · have huniv : (Finset.univ : Finset Nucleotide) = {.A, .T, .C, .G} := rfl
    cases x <;> simp [Matrix.mulVec, dotProduct, huniv, dnaBlockMatrix]

/-- `dnaProofreadMatrix` is row-stochastic when all substitution rates and proofreading
probability $\rho$ lie in $[0, 1]$. -/
lemma dnaProofreadMatrix_mem_rowStochastic {α β γ δ α' β' γ' δ' ρ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hα'0 : 0 ≤ α') (hα'1 : α' ≤ 1) (hβ'0 : 0 ≤ β') (hβ'1 : β' ≤ 1)
    (hγ'0 : 0 ≤ γ') (hγ'1 : γ' ≤ 1) (hδ'0 : 0 ≤ δ') (hδ'1 : δ' ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    dnaProofreadMatrix α β γ δ α' β' γ' δ' ρ ∈ Matrix.rowStochastic ℝ Nucleotide := by
  rw [dnaProofreadMatrix_eq_diag_effRate]
  exact dnaBlockMatrix_mem_rowStochastic
    (effRate_mem_Icc hρ0 hρ1 hα0 hα1 hα'0 hα'1).1
    (effRate_mem_Icc hρ0 hρ1 hα0 hα1 hα'0 hα'1).2
    (effRate_mem_Icc hρ0 hρ1 hβ0 hβ1 hβ'0 hβ'1).1
    (effRate_mem_Icc hρ0 hρ1 hβ0 hβ1 hβ'0 hβ'1).2
    (effRate_mem_Icc hρ0 hρ1 hγ0 hγ1 hγ'0 hγ'1).1
    (effRate_mem_Icc hρ0 hρ1 hγ0 hγ1 hγ'0 hγ'1).2
    (effRate_mem_Icc hρ0 hρ1 hδ0 hδ1 hδ'0 hδ'1).1
    (effRate_mem_Icc hρ0 hρ1 hδ0 hδ1 hδ'0 hδ'1).2

/-- Block-diagonal Markov kernel on nucleotides. -/
noncomputable def dnaBlockKernel {α β γ δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Kernel Nucleotide Nucleotide :=
  Matrix.rowStochastic.toKernel
    (realRowStochasticToNNReal (dnaBlockMatrix α β γ δ)
      (dnaBlockMatrix_mem_rowStochastic hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1))

/-- Singleton transition probability of `dnaBlockKernel`. -/
lemma dnaBlockKernel_apply_singleton {α β γ δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (x y : Nucleotide) :
    dnaBlockKernel hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1 x {y} =
      ENNReal.ofReal (dnaBlockMatrix α β γ δ x y) := by
  dsimp only [dnaBlockKernel]
  rw [Matrix.rowStochastic.toKernel_apply_singleton]
  rfl

/-- `dnaBlockKernel` is a Markov kernel. -/
instance instIsMarkovKernelDnaBlockKernel {α β γ δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsMarkovKernel (dnaBlockKernel hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1) := by
  unfold dnaBlockKernel; infer_instance

/-- `dnaBlockKernel` is block-invariant with respect to `nucleotideBlock`. -/
theorem isBlockInvariant_dnaBlockKernel {α β γ δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsBlockInvariant nucleotideBlock (dnaBlockKernel hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1) := by
  rw [isBlockInvariant_iff_toMatrix_eq_zero]
  intro x y hxy
  dsimp only [dnaBlockKernel]
  rw [Matrix.rowStochastic.toMatrix_toKernel]
  apply NNReal.coe_injective
  rw [realRowStochasticToNNReal_toReal, NNReal.coe_zero]
  cases x <;> cases y <;> simp [nucleotideBlock, dnaBlockMatrix] at hxy ⊢

/-- Block-wise invariant measures $\pi_1^\ast, \pi_2^\ast$ on `BlockState nucleotideBlock b`. -/
noncomputable def dnaBlockInvariantMeasure {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    (b : BasePairBlock) → Measure (BlockState nucleotideBlock b)
  | .AT => ((twoByTwoInvariantPMF α β hα hβ).map atBlockEquiv.symm).toMeasure
  | .GC => ((twoByTwoInvariantPMF γ δ hγ hδ).map gcBlockEquiv.symm).toMeasure

/-- `dnaBlockInvariantMeasure` is a probability measure on each block. -/
instance instIsProbabilityMeasureDnaBlockInvariantMeasure {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (b : BasePairBlock) :
    IsProbabilityMeasure (dnaBlockInvariantMeasure hα hβ hγ hδ b) := by
  cases b <;> dsimp only [dnaBlockInvariantMeasure] <;> infer_instance

lemma dnaBlockInvariantMeasure_AT_apply_A {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    dnaBlockInvariantMeasure hα hβ hγ hδ .AT {⟨.A, rfl⟩} =
      ENNReal.ofReal (β / (α + β)) := by
  simp only [dnaBlockInvariantMeasure,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.map_apply, tsum_fintype, Fin.sum_univ_two,
    show (⟨.A, rfl⟩ : BlockState nucleotideBlock .AT) = atBlockEquiv.symm 0 from rfl,
    show atBlockEquiv.symm 0 ≠ atBlockEquiv.symm 1 by decide,
    ↓reduceIte, add_zero, twoByTwoInvariantPMF, PMF.ofFintype_apply]

lemma dnaBlockInvariantMeasure_AT_apply_T {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    dnaBlockInvariantMeasure hα hβ hγ hδ .AT {⟨.T, rfl⟩} =
      ENNReal.ofReal (α / (α + β)) := by
  simp only [dnaBlockInvariantMeasure,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.map_apply, tsum_fintype, Fin.sum_univ_two,
    show (⟨.T, rfl⟩ : BlockState nucleotideBlock .AT) = atBlockEquiv.symm 1 from rfl,
    show atBlockEquiv.symm 1 ≠ atBlockEquiv.symm 0 by decide,
    ↓reduceIte, zero_add, twoByTwoInvariantPMF, PMF.ofFintype_apply,
    show (1 : Fin 2) ≠ 0 by decide]

lemma dnaBlockInvariantMeasure_GC_apply_C {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    dnaBlockInvariantMeasure hα hβ hγ hδ .GC {⟨.C, rfl⟩} =
      ENNReal.ofReal (δ / (γ + δ)) := by
  simp only [dnaBlockInvariantMeasure,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.map_apply, tsum_fintype, Fin.sum_univ_two,
    show (⟨.C, rfl⟩ : BlockState nucleotideBlock .GC) = gcBlockEquiv.symm 0 from rfl,
    show gcBlockEquiv.symm 0 ≠ gcBlockEquiv.symm 1 by decide,
    ↓reduceIte, add_zero, twoByTwoInvariantPMF, PMF.ofFintype_apply]

lemma dnaBlockInvariantMeasure_GC_apply_G {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    dnaBlockInvariantMeasure hα hβ hγ hδ .GC {⟨.G, rfl⟩} =
      ENNReal.ofReal (γ / (γ + δ)) := by
  simp only [dnaBlockInvariantMeasure,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.map_apply, tsum_fintype, Fin.sum_univ_two,
    show (⟨.G, rfl⟩ : BlockState nucleotideBlock .GC) = gcBlockEquiv.symm 1 from rfl,
    show gcBlockEquiv.symm 1 ≠ gcBlockEquiv.symm 0 by decide,
    ↓reduceIte, zero_add, twoByTwoInvariantPMF, PMF.ofFintype_apply,
    show (1 : Fin 2) ≠ 0 by decide]

/-- Each within-block transition matrix of `dnaBlockKernel` is primitive when
$\alpha, \beta, \gamma, \delta \in (0, 1)$. -/
theorem isPrimitive_blockKernel_dnaBlockKernel {α β γ δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (b : BasePairBlock) :
    ((blockKernel nucleotideBlock
      (dnaBlockKernel hα0.le hα1.le hβ0.le hβ1.le hγ0.le hγ1.le hδ0.le hδ1.le)
      b).toMatrix.map NNReal.toReal).IsPrimitive := by
  cases b
  · refine ⟨fun u v ↦ NNReal.coe_nonneg _, 1, one_pos, fun u v ↦ ?_⟩
    rw [pow_one, Matrix.map_apply, Kernel.toMatrix_apply, blockKernel_apply_singleton]
    dsimp only [dnaBlockKernel]
    rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.toNNReal_coe,
      realRowStochasticToNNReal_toReal]
    rcases u with ⟨_ | _ | _ | _, hu⟩ <;> rcases v with ⟨_ | _ | _ | _, hv⟩ <;>
      simp [nucleotideBlock, dnaBlockMatrix] at hu hv ⊢ <;> linarith
  · refine ⟨fun u v ↦ NNReal.coe_nonneg _, 1, one_pos, fun u v ↦ ?_⟩
    rw [pow_one, Matrix.map_apply, Kernel.toMatrix_apply, blockKernel_apply_singleton]
    dsimp only [dnaBlockKernel]
    rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.toNNReal_coe,
      realRowStochasticToNNReal_toReal]
    rcases u with ⟨_ | _ | _ | _, hu⟩ <;> rcases v with ⟨_ | _ | _ | _, hv⟩ <;>
      simp [nucleotideBlock, dnaBlockMatrix] at hu hv ⊢ <;> linarith

private noncomputable def dnaBlockRowStochastic {α β γ δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (b : BasePairBlock) :
    Matrix.rowStochastic ℝ≥0 (BlockState nucleotideBlock b) :=
  have := isMarkovKernel_blockKernel nucleotideBlock
    (dnaBlockKernel hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1)
    (isBlockInvariant_dnaBlockKernel hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1) b
  ⟨(blockKernel nucleotideBlock (dnaBlockKernel hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1) b).toMatrix,
    Kernel.toMatrix_mem_rowStochastic _⟩

private lemma dnaBlockRowStochastic_toKernel {α β γ δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (b : BasePairBlock) :
    Matrix.rowStochastic.toKernel
      (dnaBlockRowStochastic hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1 b) =
    blockKernel nucleotideBlock (dnaBlockKernel hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1) b := by
  let κ := dnaBlockKernel hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1
  have hblock := isBlockInvariant_dnaBlockKernel hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1
  have := isMarkovKernel_blockKernel nucleotideBlock κ hblock b
  have hsub : dnaBlockRowStochastic hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1 b =
      Kernel.rowStochasticEquiv.symm ⟨blockKernel nucleotideBlock κ b, inferInstance⟩ :=
    Subtype.ext (Kernel.rowStochasticEquiv_symm_apply
      ⟨blockKernel nucleotideBlock κ b, inferInstance⟩).symm
  rw [hsub, ← Kernel.rowStochasticEquiv_apply, Equiv.apply_symm_apply]

/-- `dnaBlockInvariantMeasure` is invariant under the restricted within-block kernel of
`dnaBlockKernel` for each block $b \in \{\mathrm{AT}, \mathrm{GC}\}$. -/
theorem invariant_dnaBlockInvariantMeasure {α β γ δ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (b : BasePairBlock) :
    (blockKernel nucleotideBlock
      (dnaBlockKernel hα0.le hα1 hβ0.le hβ1 hγ0.le hγ1 hδ0.le hδ1) b).Invariant
      (dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 b) := by
  let M := dnaBlockRowStochastic hα0.le hα1 hβ0.le hβ1 hγ0.le hγ1 hδ0.le hδ1 b
  have hM := dnaBlockRowStochastic_toKernel hα0.le hα1 hβ0.le hβ1 hγ0.le hγ1 hδ0.le hδ1 b
  rw [← hM, Matrix.rowStochastic.invariant_toKernel_iff_vecMul]
  ext v
  have hαβ : (α + β) ≠ 0 := by linarith
  have hγδ : (γ + δ) ≠ 0 := by linarith
  have hentry : ∀ u w : BlockState nucleotideBlock b,
      (M.val u w : ℝ) = dnaBlockMatrix α β γ δ u.1 w.1 := by
    intro u w
    dsimp only [M, dnaBlockRowStochastic]
    rw [Kernel.toMatrix_apply, blockKernel_apply_singleton]
    dsimp only [dnaBlockKernel]
    rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.toNNReal_coe,
      realRowStochasticToNNReal_toReal]
  have h_toNNReal : ∀ a : ℝ≥0∞, (a.toNNReal : ℝ) = a.toReal := fun _ ↦ rfl
  cases b
  · let xA : BlockState nucleotideBlock .AT := ⟨.A, rfl⟩
    let xT : BlockState nucleotideBlock .AT := ⟨.T, rfl⟩
    have huniv : (Finset.univ : Finset (BlockState nucleotideBlock .AT)) = {xA, xT} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases x
      · left; rfl
      · right; rfl
      · exfalso; revert hx; decide
      · exfalso; revert hx; decide
    have hpiA : ((dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 .AT) {xA}).toReal =
        (twoByTwoInvariantPMF α β hα0 hβ0 0).toReal := by
      simp only [dnaBlockInvariantMeasure,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.map_apply, tsum_fintype, Fin.sum_univ_two,
        show xA = atBlockEquiv.symm 0 from rfl,
        show atBlockEquiv.symm 0 ≠ atBlockEquiv.symm 1 by decide,
        ↓reduceIte, add_zero]
    have hpiT : ((dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 .AT) {xT}).toReal =
        (twoByTwoInvariantPMF α β hα0 hβ0 1).toReal := by
      simp only [dnaBlockInvariantMeasure,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.map_apply, tsum_fintype, Fin.sum_univ_two,
        show xT = atBlockEquiv.symm 1 from rfl,
        show atBlockEquiv.symm 1 ≠ atBlockEquiv.symm 0 by decide,
        ↓reduceIte, zero_add]
    simp only [Matrix.vecMul, dotProduct, huniv,
      Finset.sum_pair (by decide : xA ≠ xT),
      NNReal.coe_add, NNReal.coe_mul, h_toNNReal, hpiA, hpiT]
    rcases v with ⟨_ | _ | _ | _, hv⟩
    · rw [hpiA, hentry, hentry, twoByTwoInvariantPMF_apply_zero, twoByTwoInvariantPMF_apply_one]
      dsimp only [xA, xT, dnaBlockMatrix]
      field_simp [hαβ]; ring
    · rw [hpiT, hentry, hentry, twoByTwoInvariantPMF_apply_zero, twoByTwoInvariantPMF_apply_one]
      dsimp only [xA, xT, dnaBlockMatrix]
      field_simp [hαβ]; ring
    · exfalso; revert hv; decide
    · exfalso; revert hv; decide
  · let xC : BlockState nucleotideBlock .GC := ⟨.C, rfl⟩
    let xG : BlockState nucleotideBlock .GC := ⟨.G, rfl⟩
    have huniv : (Finset.univ : Finset (BlockState nucleotideBlock .GC)) = {xC, xG} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases x
      · exfalso; revert hx; decide
      · exfalso; revert hx; decide
      · left; rfl
      · right; rfl
    have hpiC : ((dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 .GC) {xC}).toReal =
        (twoByTwoInvariantPMF γ δ hγ0 hδ0 0).toReal := by
      simp only [dnaBlockInvariantMeasure,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.map_apply, tsum_fintype, Fin.sum_univ_two,
        show xC = gcBlockEquiv.symm 0 from rfl,
        show gcBlockEquiv.symm 0 ≠ gcBlockEquiv.symm 1 by decide,
        ↓reduceIte, add_zero]
    have hpiG : ((dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 .GC) {xG}).toReal =
        (twoByTwoInvariantPMF γ δ hγ0 hδ0 1).toReal := by
      simp only [dnaBlockInvariantMeasure,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.map_apply, tsum_fintype, Fin.sum_univ_two,
        show xG = gcBlockEquiv.symm 1 from rfl,
        show gcBlockEquiv.symm 1 ≠ gcBlockEquiv.symm 0 by decide,
        ↓reduceIte, zero_add]
    simp only [Matrix.vecMul, dotProduct, huniv,
      Finset.sum_pair (by decide : xC ≠ xG),
      NNReal.coe_add, NNReal.coe_mul, h_toNNReal, hpiC, hpiG]
    rcases v with ⟨_ | _ | _ | _, hv⟩
    · exfalso; revert hv; decide
    · exfalso; revert hv; decide
    · rw [hpiC, hentry, hentry, twoByTwoInvariantPMF_apply_zero, twoByTwoInvariantPMF_apply_one]
      dsimp only [xC, xG, dnaBlockMatrix]
      field_simp [hγδ]; ring
    · rw [hpiG, hentry, hentry, twoByTwoInvariantPMF_apply_zero, twoByTwoInvariantPMF_apply_one]
      dsimp only [xC, xG, dnaBlockMatrix]
      field_simp [hγδ]; ring

/-- Explicit KLD potential formula for block-diagonal DNA substitution:
$$V(p_n) = w_1(p_0)\, D_{\mathrm{KL}}(p_n^{(1)} \| \pi_1^\ast) +
w_2(p_0)\, D_{\mathrm{KL}}(p_n^{(2)} \| \pi_2^\ast).$$ -/
theorem kldPotential_dnaBlockKernel_eq {α β γ δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {p₀ p : Measure Nucleotide} [IsProbabilityMeasure p₀] [IsProbabilityMeasure p]
    (hw : ∀ b : BasePairBlock, blockMass nucleotideBlock p b = blockMass nucleotideBlock p₀ b) :
    let κ := dnaBlockKernel hα0.le hα1.le hβ0.le hβ1.le hγ0.le hγ1.le hδ0.le hδ1.le
    kldPotential nucleotideBlock κ p₀ p =
      blockMass nucleotideBlock p₀ .AT *
        klDiv (condBlockMeasure nucleotideBlock p .AT)
          (dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 .AT) +
      blockMass nucleotideBlock p₀ .GC *
        klDiv (condBlockMeasure nucleotideBlock p .GC)
          (dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 .GC) := by
  intro κ
  have hblock := isBlockInvariant_dnaBlockKernel
    hα0.le hα1.le hβ0.le hβ1.le hγ0.le hγ1.le hδ0.le hδ1.le
  have hprim : ∀ b : BasePairBlock,
      ((blockKernel nucleotideBlock κ b).toMatrix.map NNReal.toReal).IsPrimitive := fun b ↦
    isPrimitive_blockKernel_dnaBlockKernel hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1 b
  have hIrr : ∀ b : BasePairBlock,
      (blockKernel nucleotideBlock κ b).IsIrreducible Measure.count := fun b ↦ by
    rw [← dnaBlockRowStochastic_toKernel
      hα0.le hα1.le hβ0.le hβ1.le hγ0.le hγ1.le hδ0.le hδ1.le b]
    exact isIrreducible_toKernel_of_matrix _ (hprim b).isIrreducible
  rw [kldPotential_eq_sum_of_primitive nucleotideBlock surjective_nucleotideBlock
    hblock hIrr (p₀ := p₀) (p := p) hw,
    show (Finset.univ : Finset BasePairBlock) = {.AT, .GC} by decide,
    Finset.sum_pair (by decide)]
  congr 1
  · congr 2
    have : Nonempty (BlockState nucleotideBlock .AT) := ⟨⟨.A, rfl⟩⟩
    have := hIrr .AT
    exact (eq_uniqueBlockInvariant nucleotideBlock κ hblock .AT
      ⟨inferInstance, invariant_dnaBlockInvariantMeasure
        hα0 hα1.le hβ0 hβ1.le hγ0 hγ1.le hδ0 hδ1.le .AT⟩).symm
  · congr 2
    have : Nonempty (BlockState nucleotideBlock .GC) := ⟨⟨.C, rfl⟩⟩
    have := hIrr .GC
    exact (eq_uniqueBlockInvariant nucleotideBlock κ hblock .GC
      ⟨inferInstance, invariant_dnaBlockInvariantMeasure
        hα0 hα1.le hβ0 hβ1.le hγ0 hγ1.le hδ0 hδ1.le .GC⟩).symm

/-- Lyapunov monotonicity $V(p_{n+1}) \le V(p_n)$ along trajectories of `dnaBlockKernel`. -/
theorem kldPotential_dnaBlockKernel_trajectory_antitone {α β γ δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (p₀ : Measure Nucleotide) [IsProbabilityMeasure p₀] :
    let κ := dnaBlockKernel hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1
    Antitone (fun n : ℕ ↦ kldPotential nucleotideBlock κ p₀ (trajectory κ p₀ n)) :=
  kldPotential_trajectory_antitone nucleotideBlock
    (isBlockInvariant_dnaBlockKernel hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1) p₀

/-- Asymptotic vanishing $V(p_n) \to 0$ for block-diagonal DNA replication. -/
theorem tendsto_kldPotential_dnaBlockKernel_trajectory_zero {α β γ δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (p₀ : Measure Nucleotide) [IsProbabilityMeasure p₀] :
    let κ := dnaBlockKernel hα0.le hα1.le hβ0.le hβ1.le hγ0.le hγ1.le hδ0.le hδ1.le
    Tendsto (fun n : ℕ ↦ kldPotential nucleotideBlock κ p₀ (trajectory κ p₀ n)) atTop (𝓝 0) := by
  intro κ
  have hblock := isBlockInvariant_dnaBlockKernel
    hα0.le hα1.le hβ0.le hβ1.le hγ0.le hγ1.le hδ0.le hδ1.le
  have hprim : ∀ b : BasePairBlock,
      ((blockKernel nucleotideBlock κ b).toMatrix.map NNReal.toReal).IsPrimitive := fun b ↦
    isPrimitive_blockKernel_dnaBlockKernel hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1 b
  have hIrrAp : ∀ b : BasePairBlock,
      (blockKernel nucleotideBlock κ b).IsIrreducible Measure.count ∧
      (blockKernel nucleotideBlock κ b).IsAperiodic := fun b ↦ by
    rw [← dnaBlockRowStochastic_toKernel
      hα0.le hα1.le hβ0.le hβ1.le hγ0.le hγ1.le hδ0.le hδ1.le b]
    exact (isPrimitive_iff_isIrreducible_and_isAperiodic_toKernel _).mp (hprim b)
  exact tendsto_kldPotential_trajectory_zero nucleotideBlock surjective_nucleotideBlock
    hblock (fun b ↦ (hIrrAp b).1) (fun b ↦ (hIrrAp b).2) p₀

/-- Proofreading-mixed Markov kernel $\widetilde{T} = (1 - \rho) T + \rho \mathcal{R}$ on
nucleotides (`\label{eq:T-tilde}`, `\label{eq:dna-update}`). -/
noncomputable def dnaProofreadKernel {α β γ δ α' β' γ' δ' ρ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hα'0 : 0 ≤ α') (hα'1 : α' ≤ 1) (hβ'0 : 0 ≤ β') (hβ'1 : β' ≤ 1)
    (hγ'0 : 0 ≤ γ') (hγ'1 : γ' ≤ 1) (hδ'0 : 0 ≤ δ') (hδ'1 : δ' ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Kernel Nucleotide Nucleotide :=
  Matrix.rowStochastic.toKernel
    (realRowStochasticToNNReal (dnaProofreadMatrix α β γ δ α' β' γ' δ' ρ)
      (dnaProofreadMatrix_mem_rowStochastic
        hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1 hα'0 hα'1 hβ'0 hβ'1 hγ'0 hγ'1 hδ'0 hδ'1 hρ0 hρ1))

/-- `dnaProofreadKernel` is a Markov kernel. -/
instance instIsMarkovKernelDnaProofreadKernel {α β γ δ α' β' γ' δ' ρ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hα'0 : 0 ≤ α') (hα'1 : α' ≤ 1) (hβ'0 : 0 ≤ β') (hβ'1 : β' ≤ 1)
    (hγ'0 : 0 ≤ γ') (hγ'1 : γ' ≤ 1) (hδ'0 : 0 ≤ δ') (hδ'1 : δ' ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsMarkovKernel (dnaProofreadKernel
      hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1 hα'0 hα'1 hβ'0 hβ'1 hγ'0 hγ'1 hδ'0 hδ'1 hρ0 hρ1) := by
  unfold dnaProofreadKernel; infer_instance

/-- The proofreading-mixed Markov kernel `dnaProofreadKernel` equals `dnaBlockKernel` with
effective substitution rates $r_{\mathrm{eff}} = (1 - \rho) r + \rho r'$. -/
lemma dnaProofreadKernel_eq_dnaBlockKernel_effRate {α β γ δ α' β' γ' δ' ρ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hα'0 : 0 ≤ α') (hα'1 : α' ≤ 1) (hβ'0 : 0 ≤ β') (hβ'1 : β' ≤ 1)
    (hγ'0 : 0 ≤ γ') (hγ'1 : γ' ≤ 1) (hδ'0 : 0 ≤ δ') (hδ'1 : δ' ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    dnaProofreadKernel
      hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1 hα'0 hα'1 hβ'0 hβ'1 hγ'0 hγ'1 hδ'0 hδ'1 hρ0 hρ1 =
    dnaBlockKernel
      (effRate_mem_Icc hρ0 hρ1 hα0 hα1 hα'0 hα'1).1
      (effRate_mem_Icc hρ0 hρ1 hα0 hα1 hα'0 hα'1).2
      (effRate_mem_Icc hρ0 hρ1 hβ0 hβ1 hβ'0 hβ'1).1
      (effRate_mem_Icc hρ0 hρ1 hβ0 hβ1 hβ'0 hβ'1).2
      (effRate_mem_Icc hρ0 hρ1 hγ0 hγ1 hγ'0 hγ'1).1
      (effRate_mem_Icc hρ0 hρ1 hγ0 hγ1 hγ'0 hγ'1).2
      (effRate_mem_Icc hρ0 hρ1 hδ0 hδ1 hδ'0 hδ'1).1
      (effRate_mem_Icc hρ0 hρ1 hδ0 hδ1 hδ'0 hδ'1).2 := by
  dsimp only [dnaProofreadKernel, dnaBlockKernel]
  congr 1
  apply Subtype.ext
  ext x y
  rw [realRowStochasticToNNReal_apply, realRowStochasticToNNReal_apply,
    dnaProofreadMatrix_eq_diag_effRate]

/-- `dnaProofreadKernel` is block-invariant with respect to `nucleotideBlock`. -/
theorem isBlockInvariant_dnaProofreadKernel {α β γ δ α' β' γ' δ' ρ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hα'0 : 0 ≤ α') (hα'1 : α' ≤ 1) (hβ'0 : 0 ≤ β') (hβ'1 : β' ≤ 1)
    (hγ'0 : 0 ≤ γ') (hγ'1 : γ' ≤ 1) (hδ'0 : 0 ≤ δ') (hδ'1 : δ' ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsBlockInvariant nucleotideBlock (dnaProofreadKernel
      hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1 hα'0 hα'1 hβ'0 hβ'1 hγ'0 hγ'1 hδ'0 hδ'1 hρ0 hρ1) := by
  rw [dnaProofreadKernel_eq_dnaBlockKernel_effRate]
  exact isBlockInvariant_dnaBlockKernel _ _ _ _ _ _ _ _

/-- Lyapunov monotonicity $V(p_{n+1}) \le V(p_n)$ along trajectories of `dnaProofreadKernel`. -/
theorem kldPotential_dnaProofreadKernel_trajectory_antitone {α β γ δ α' β' γ' δ' ρ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hα'0 : 0 ≤ α') (hα'1 : α' ≤ 1) (hβ'0 : 0 ≤ β') (hβ'1 : β' ≤ 1)
    (hγ'0 : 0 ≤ γ') (hγ'1 : γ' ≤ 1) (hδ'0 : 0 ≤ δ') (hδ'1 : δ' ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (p₀ : Measure Nucleotide) [IsProbabilityMeasure p₀] :
    let κ := dnaProofreadKernel
      hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1 hα'0 hα'1 hβ'0 hβ'1 hγ'0 hγ'1 hδ'0 hδ'1 hρ0 hρ1
    Antitone (fun n : ℕ ↦ kldPotential nucleotideBlock κ p₀ (trajectory κ p₀ n)) :=
  kldPotential_trajectory_antitone nucleotideBlock
    (isBlockInvariant_dnaProofreadKernel
      hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1 hα'0 hα'1 hβ'0 hβ'1 hγ'0 hγ'1 hδ'0 hδ'1 hρ0 hρ1) p₀

/-- Asymptotic vanishing $V(p_n) \to 0$ for proofreading-mixed DNA replication
(`\label{eq:T-tilde}`, `\label{eq:dna-update}`). -/
theorem tendsto_kldPotential_dnaProofreadKernel_trajectory_zero {α β γ δ α' β' γ' δ' ρ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hα'0 : 0 < α') (hα'1 : α' < 1) (hβ'0 : 0 < β') (hβ'1 : β' < 1)
    (hγ'0 : 0 < γ') (hγ'1 : γ' < 1) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (p₀ : Measure Nucleotide) [IsProbabilityMeasure p₀] :
    let κ := dnaProofreadKernel
      hα0.le hα1.le hβ0.le hβ1.le hγ0.le hγ1.le hδ0.le hδ1.le
      hα'0.le hα'1.le hβ'0.le hβ'1.le hγ'0.le hγ'1.le hδ'0.le hδ'1.le hρ0 hρ1
    Tendsto (fun n : ℕ ↦ kldPotential nucleotideBlock κ p₀ (trajectory κ p₀ n)) atTop (𝓝 0) := by
  intro κ
  have hαe := effRate_pos_and_lt_one hρ0 hρ1 hα0 hα1 hα'0 hα'1
  have hβe := effRate_pos_and_lt_one hρ0 hρ1 hβ0 hβ1 hβ'0 hβ'1
  have hγe := effRate_pos_and_lt_one hρ0 hρ1 hγ0 hγ1 hγ'0 hγ'1
  have hδe := effRate_pos_and_lt_one hρ0 hρ1 hδ0 hδ1 hδ'0 hδ'1
  have hκ : κ = dnaBlockKernel
      hαe.1.le hαe.2.le hβe.1.le hβe.2.le hγe.1.le hγe.2.le hδe.1.le hδe.2.le :=
    dnaProofreadKernel_eq_dnaBlockKernel_effRate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  simp only [hκ]
  exact tendsto_kldPotential_dnaBlockKernel_trajectory_zero
    hαe.1 hαe.2 hβe.1 hβe.2 hγe.1 hγe.2 hδe.1 hδe.2 p₀

end TwoByTwoSubstitution

section EnergeticBiasAndCoarseMutualInfo

/-- Steady-state ratio $\pi^\ast(1) / \pi^\ast(0) = a / b$ for `twoByTwoInvariantPMF a b`. -/
theorem twoByTwoInvariant_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (twoByTwoInvariantPMF a b ha hb 1).toReal / (twoByTwoInvariantPMF a b ha hb 0).toReal =
      a / b := by
  have hab : (a + b) ≠ 0 := by linarith
  rw [twoByTwoInvariantPMF_apply_one, twoByTwoInvariantPMF_apply_zero]
  field_simp [hab, hb.ne']

/-- Energetic proofreading bias identity: when
$\alpha'/\beta' = (\alpha/\beta)\exp(\Delta\mu / k_{\mathrm{B}}T)$, the effective steady-state
bias satisfies
$$\frac{\alpha_{\mathrm{eff}}}{\beta_{\mathrm{eff}}} = \frac{\alpha}{\beta} \cdot
\frac{(1-\rho)\beta + \rho\beta' e^{\Delta\mu/k_{\mathrm{B}}T}}{(1-\rho)\beta + \rho\beta'}.$$ -/
theorem proofreading_affinity_ratio {α β α' β' ρ Δμ kBT : ℝ}
    (hβ : β ≠ 0) (hβ' : β' ≠ 0) (hdenom : (1 - ρ) * β + ρ * β' ≠ 0)
    (haff : α' / β' = (α / β) * Real.exp (Δμ / kBT)) :
    effRate ρ α α' / effRate ρ β β' =
      (α / β) * (((1 - ρ) * β + ρ * β' * Real.exp (Δμ / kBT)) / ((1 - ρ) * β + ρ * β')) := by
  have hα' : α' = (α / β) * Real.exp (Δμ / kBT) * β' := (div_eq_iff hβ').mp haff
  unfold effRate
  rw [hα']
  field_simp [hβ, hdenom]

/-- Coarse AT-to-GC cross-block error rate at distribution $p$:
$$e_{\mathrm{AT}}(p, \kappa) := \sum_{x \in \{\mathrm{A}, \mathrm{T}\}} \frac{p(x)}{w_1(p)}
\sum_{y \in \{\mathrm{C}, \mathrm{G}\}} \kappa(x, \{y\})$$
when $w_1(p) > 0$, and $0$ when $w_1(p) = 0$. -/
noncomputable def blockErrorAT (p : Measure Nucleotide) (κ : Kernel Nucleotide Nucleotide) : ℝ :=
  if blockMass nucleotideBlock p .AT = 0 then 0
  else
    ((p {.A}).toReal / blockMassReal nucleotideBlock p .AT) *
      ((κ .A {.C}).toReal + (κ .A {.G}).toReal) +
    ((p {.T}).toReal / blockMassReal nucleotideBlock p .AT) *
      ((κ .T {.C}).toReal + (κ .T {.G}).toReal)

/-- Coarse GC-to-AT cross-block error rate at distribution $p$:
$$e_{\mathrm{GC}}(p, \kappa) := \sum_{x \in \{\mathrm{C}, \mathrm{G}\}} \frac{p(x)}{w_2(p)}
\sum_{y \in \{\mathrm{A}, \mathrm{T}\}} \kappa(x, \{y\})$$
when $w_2(p) > 0$, and $0$ when $w_2(p) = 0$. -/
noncomputable def blockErrorGC (p : Measure Nucleotide) (κ : Kernel Nucleotide Nucleotide) : ℝ :=
  if blockMass nucleotideBlock p .GC = 0 then 0
  else
    ((p {.C}).toReal / blockMassReal nucleotideBlock p .GC) *
      ((κ .C {.A}).toReal + (κ .C {.T}).toReal) +
    ((p {.G}).toReal / blockMassReal nucleotideBlock p .GC) *
      ((κ .G {.A}).toReal + (κ .G {.T}).toReal)

/-- Step-$n$ AT cross-block error rate $e_{\mathrm{AT}}(n)$ along `trajectory κ p₀`. -/
noncomputable def stepBlockErrorAT (κ : Kernel Nucleotide Nucleotide) (p₀ : Measure Nucleotide)
    (n : ℕ) : ℝ :=
  blockErrorAT (trajectory κ p₀ n) κ

/-- Step-$n$ GC cross-block error rate $e_{\mathrm{GC}}(n)$ along `trajectory κ p₀`. -/
noncomputable def stepBlockErrorGC (κ : Kernel Nucleotide Nucleotide) (p₀ : Measure Nucleotide)
    (n : ℕ) : ℝ :=
  blockErrorGC (trajectory κ p₀ n) κ

private lemma blockSet_AT_eq : blockSet nucleotideBlock .AT = {.A, .T} := by
  ext x; cases x <;> simp [mem_blockSet_iff, nucleotideBlock]

private lemma blockSet_GC_eq : blockSet nucleotideBlock .GC = {.C, .G} := by
  ext x; cases x <;> simp [mem_blockSet_iff, nucleotideBlock]

/-- For any finite measure $p$ and Markov kernel $\kappa$, $e_{\mathrm{AT}}(p,\kappa) \in [0,1]$. -/
theorem blockErrorAT_mem_Icc (p : Measure Nucleotide) [IsFiniteMeasure p]
    (κ : Kernel Nucleotide Nucleotide) [IsMarkovKernel κ] :
    0 ≤ blockErrorAT p κ ∧ blockErrorAT p κ ≤ 1 := by
  unfold blockErrorAT
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hw_eq : blockMassReal nucleotideBlock p .AT = (p {.A}).toReal + (p {.T}).toReal := by
      rw [blockMassReal_apply, blockMass_apply, blockSet_AT_eq, ← Set.singleton_union,
        measure_union (by simp) (measurableSet_singleton _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have hw_pos : 0 < blockMassReal nucleotideBlock p .AT :=
      ENNReal.toReal_pos h0 (blockMass_ne_top nucleotideBlock p .AT)
    have hκ_le : ∀ x : Nucleotide, (κ x {.C}).toReal + (κ x {.G}).toReal ≤ 1 := fun x ↦ by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← measure_union (by simp) (measurableSet_singleton _)]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    refine ⟨by positivity, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hκ_le .A)
      (div_nonneg ENNReal.toReal_nonneg hw_pos.le :
        0 ≤ (p {.A}).toReal / blockMassReal nucleotideBlock p .AT)
    have h2 := mul_le_mul_of_nonneg_left (hκ_le .T)
      (div_nonneg ENNReal.toReal_nonneg hw_pos.le :
        0 ≤ (p {.T}).toReal / blockMassReal nucleotideBlock p .AT)
    calc _ ≤ ((p {.A}).toReal / blockMassReal nucleotideBlock p .AT) * 1 +
            ((p {.T}).toReal / blockMassReal nucleotideBlock p .AT) * 1 := add_le_add h1 h2
      _ = ((p {.A}).toReal + (p {.T}).toReal) / blockMassReal nucleotideBlock p .AT := by ring
      _ = 1 := by rw [← hw_eq, div_self hw_pos.ne']

/-- For any finite measure $p$ and Markov kernel $\kappa$, $e_{\mathrm{GC}}(p,\kappa) \in [0,1]$. -/
theorem blockErrorGC_mem_Icc (p : Measure Nucleotide) [IsFiniteMeasure p]
    (κ : Kernel Nucleotide Nucleotide) [IsMarkovKernel κ] :
    0 ≤ blockErrorGC p κ ∧ blockErrorGC p κ ≤ 1 := by
  unfold blockErrorGC
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hw_eq : blockMassReal nucleotideBlock p .GC = (p {.C}).toReal + (p {.G}).toReal := by
      rw [blockMassReal_apply, blockMass_apply, blockSet_GC_eq, ← Set.singleton_union,
        measure_union (by simp) (measurableSet_singleton _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have hw_pos : 0 < blockMassReal nucleotideBlock p .GC :=
      ENNReal.toReal_pos h0 (blockMass_ne_top nucleotideBlock p .GC)
    have hκ_le : ∀ x : Nucleotide, (κ x {.A}).toReal + (κ x {.T}).toReal ≤ 1 := fun x ↦ by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← measure_union (by simp) (measurableSet_singleton _)]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    refine ⟨by positivity, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hκ_le .C)
      (div_nonneg ENNReal.toReal_nonneg hw_pos.le :
        0 ≤ (p {.C}).toReal / blockMassReal nucleotideBlock p .GC)
    have h2 := mul_le_mul_of_nonneg_left (hκ_le .G)
      (div_nonneg ENNReal.toReal_nonneg hw_pos.le :
        0 ≤ (p {.G}).toReal / blockMassReal nucleotideBlock p .GC)
    calc _ ≤ ((p {.C}).toReal / blockMassReal nucleotideBlock p .GC) * 1 +
            ((p {.G}).toReal / blockMassReal nucleotideBlock p .GC) * 1 := add_le_add h1 h2
      _ = ((p {.C}).toReal + (p {.G}).toReal) / blockMassReal nucleotideBlock p .GC := by ring
      _ = 1 := by rw [← hw_eq, div_self hw_pos.ne']

/-- Under `IsBlockInvariant nucleotideBlock κ`, both cross-block error rates vanish identically:
$e_{\mathrm{AT}}(p, \kappa) = 0$ and $e_{\mathrm{GC}}(p, \kappa) = 0$. -/
theorem blockError_eq_zero_of_isBlockInvariant {κ : Kernel Nucleotide Nucleotide}
    [IsMarkovKernel κ] (hκ : IsBlockInvariant nucleotideBlock κ) (p : Measure Nucleotide) :
    blockErrorAT p κ = 0 ∧ blockErrorGC p κ = 0 := by
  have hoff := ((isBlockInvariant_iff_offBlock_zero nucleotideBlock κ).mp hκ).1
  unfold blockErrorAT blockErrorGC
  simp [hoff .A .C (by decide), hoff .A .G (by decide), hoff .T .C (by decide),
    hoff .T .G (by decide), hoff .C .A (by decide), hoff .C .T (by decide),
    hoff .G .A (by decide), hoff .G .T (by decide)]

/-- Induced $2 \times 2$ coarse channel transition matrix $P(\tilde{y} \mid \tilde{x})$ on
$\{\mathrm{AT}, \mathrm{GC}\}$. -/
def coarseChannelMatrix (eAT eGC : ℝ) : Matrix BasePairBlock BasePairBlock ℝ
  | .AT, .AT => 1 - eAT
  | .AT, .GC => eAT
  | .GC, .AT => eGC
  | .GC, .GC => 1 - eGC

/-- `coarseChannelMatrix eAT eGC` is row-stochastic when
$e_{\mathrm{AT}}, e_{\mathrm{GC}} \in [0, 1]$. -/
theorem coarseChannelMatrix_mem_rowStochastic {eAT eGC : ℝ}
    (heAT0 : 0 ≤ eAT) (heAT1 : eAT ≤ 1) (heGC0 : 0 ≤ eGC) (heGC1 : eGC ≤ 1) :
    coarseChannelMatrix eAT eGC ∈ Matrix.rowStochastic ℝ BasePairBlock := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun x y ↦ ?_, funext fun x ↦ ?_⟩
  · cases x <;> cases y <;> simp [coarseChannelMatrix] <;> linarith
  · have huniv : (Finset.univ : Finset BasePairBlock) = {.AT, .GC} := rfl
    cases x <;> simp [Matrix.mulVec, dotProduct, huniv, coarseChannelMatrix]

/-- Input block weight $w_{\tilde{x}}$ on `BasePairBlock` for weights $(w_1, w_2)$. -/
def coarseInputWeight (w₁ w₂ : ℝ) : BasePairBlock → ℝ
  | .AT => w₁
  | .GC => w₂

/-- Output marginal weight $q_{\tilde{y}} =
\sum_{\tilde{x}} w_{\tilde{x}} P(\tilde{y} \mid \tilde{x})$ of the coarse channel. -/
def coarseOutputWeight (w₁ w₂ eAT eGC : ℝ) (y : BasePairBlock) : ℝ :=
  ∑ x : BasePairBlock, coarseInputWeight w₁ w₂ x * coarseChannelMatrix eAT eGC x y

/-- Joint PMF on $\{\mathrm{AT}, \mathrm{GC}\}^2$ induced by input weights $(w_1, w_2)$
($w_1 + w_2 = 1$) and coarse channel error rates $(e_{\mathrm{AT}}, e_{\mathrm{GC}})$. -/
noncomputable def coarseJointPMF {w₁ w₂ eAT eGC : ℝ}
    (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (heAT0 : 0 ≤ eAT) (heAT1 : eAT ≤ 1) (heGC0 : 0 ≤ eGC) (heGC1 : eGC ≤ 1) :
    PMF (BasePairBlock × BasePairBlock) :=
  PMF.ofFintype
    (fun p : BasePairBlock × BasePairBlock ↦
      ENNReal.ofReal (coarseInputWeight w₁ w₂ p.1 * coarseChannelMatrix eAT eGC p.1 p.2))
    (by
      rw [Fintype.sum_prod_type]
      simp only [show (Finset.univ : Finset BasePairBlock) = {.AT, .GC} by decide,
        Finset.sum_pair (by decide : BasePairBlock.AT ≠ .GC),
        coarseInputWeight, coarseChannelMatrix]
      have h1 : 0 ≤ w₁ * (1 - eAT) := mul_nonneg hw1 (by linarith)
      have h2 : 0 ≤ w₁ * eAT := mul_nonneg hw1 heAT0
      have h3 : 0 ≤ w₂ * eGC := mul_nonneg hw2 heGC0
      have h4 : 0 ≤ w₂ * (1 - eGC) := mul_nonneg hw2 (by linarith)
      rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add h3 h4,
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      have hsum : w₁ * (1 - eAT) + w₁ * eAT + (w₂ * eGC + w₂ * (1 - eGC)) = 1 := by linarith
      rw [hsum, ENNReal.ofReal_one])

/-- Canonical `compProd` coarse-graining bridge: pushing forward the joint step measure
$p \otimes_m \kappa$ on $\mathcal{X} \times \mathcal{X}$ along `(nucleotideBlock, nucleotideBlock)`
yields the $2 \times 2$ coarse joint PMF (`\label{eq:coarse-channel}`, `\label{eq:I-block}`). -/
theorem map_compProd_nucleotideBlock_eq_coarseJointPMF
    (p : Measure Nucleotide) [IsProbabilityMeasure p]
    (κ : Kernel Nucleotide Nucleotide) [IsMarkovKernel κ] :
    let w₁ := blockMassReal nucleotideBlock p .AT
    let w₂ := blockMassReal nucleotideBlock p .GC
    let eAT := blockErrorAT p κ
    let eGC := blockErrorGC p κ
    have hw1 : 0 ≤ w₁ := blockMassReal_nonneg nucleotideBlock p .AT
    have hw2 : 0 ≤ w₂ := blockMassReal_nonneg nucleotideBlock p .GC
    have hw : w₁ + w₂ = 1 := by
      have h := sum_blockMassReal_eq_one nucleotideBlock p
      rw [show (Finset.univ : Finset BasePairBlock) = {.AT, .GC} by decide,
        Finset.sum_pair (by decide : BasePairBlock.AT ≠ .GC)] at h
      exact h
    have heAT : 0 ≤ eAT ∧ eAT ≤ 1 := blockErrorAT_mem_Icc p κ
    have heGC : 0 ≤ eGC ∧ eGC ≤ 1 := blockErrorGC_mem_Icc p κ
    ((p ⊗ₘ κ).map (Prod.map nucleotideBlock nucleotideBlock)) =
      (coarseJointPMF hw1 hw2 hw heAT.1 heAT.2 heGC.1 heGC.2).toMeasure := by
  intro w₁ w₂ eAT eGC hw1 hw2 hw heAT heGC
  have hmeas : Measurable (Prod.map nucleotideBlock nucleotideBlock) :=
    Measurable.prodMap .of_discrete .of_discrete
  have hw1_eq : w₁ = (p {.A}).toReal + (p {.T}).toReal := by
    dsimp only [w₁]
    rw [blockMassReal_apply, blockMass_apply, blockSet_AT_eq, ← Set.singleton_union,
      measure_union (by simp) (measurableSet_singleton _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hw2_eq : w₂ = (p {.C}).toReal + (p {.G}).toReal := by
    dsimp only [w₂]
    rw [blockMassReal_apply, blockMass_apply, blockSet_GC_eq, ← Set.singleton_union,
      measure_union (by simp) (measurableSet_singleton _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hκ_AT : ∀ x : Nucleotide,
      (κ x (blockSet nucleotideBlock .AT)).toReal = (κ x {.A}).toReal + (κ x {.T}).toReal :=
    fun x ↦ by
      rw [blockSet_AT_eq, ← Set.singleton_union,
        measure_union (by simp) (measurableSet_singleton _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hκ_GC : ∀ x : Nucleotide,
      (κ x (blockSet nucleotideBlock .GC)).toReal = (κ x {.C}).toReal + (κ x {.G}).toReal :=
    fun x ↦ by
      rw [blockSet_GC_eq, ← Set.singleton_union,
        measure_union (by simp) (measurableSet_singleton _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hκ_sum1 : ∀ x : Nucleotide,
      (κ x {.A}).toReal + (κ x {.T}).toReal + ((κ x {.C}).toReal + (κ x {.G}).toReal) = 1 :=
    fun x ↦ by
      rw [← hκ_AT x, ← hκ_GC x, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← measure_union (by rw [blockSet_AT_eq, blockSet_GC_eq]; simp) .of_discrete,
        show blockSet nucleotideBlock .AT ∪ blockSet nucleotideBlock .GC = Set.univ by
          ext u; cases u <;> simp [blockSet_AT_eq, blockSet_GC_eq],
        measure_univ, ENNReal.toReal_one]
  have hw1_eAT : w₁ * eAT =
      (p {.A}).toReal * ((κ .A {.C}).toReal + (κ .A {.G}).toReal) +
      (p {.T}).toReal * ((κ .T {.C}).toReal + (κ .T {.G}).toReal) := by
    dsimp only [eAT, blockErrorAT]
    split_ifs with h0
    · have hAT0 : p {.A} + p {.T} = 0 := by
        have hbm : blockMass nucleotideBlock p .AT = p {.A} + p {.T} := by
          rw [blockMass_apply, blockSet_AT_eq, ← Set.singleton_union,
            measure_union (by simp) (measurableSet_singleton _)]
        rwa [hbm] at h0
      have hpA : p {.A} = 0 := (add_eq_zero.mp hAT0).1
      have hpT : p {.T} = 0 := (add_eq_zero.mp hAT0).2
      simp [hw1_eq, hpA, hpT]
    · have hw1_pos : 0 < w₁ := ENNReal.toReal_pos h0 (blockMass_ne_top nucleotideBlock p .AT)
      dsimp only [w₁] at hw1_pos ⊢
      field_simp [hw1_pos.ne']
  have hw2_eGC : w₂ * eGC =
      (p {.C}).toReal * ((κ .C {.A}).toReal + (κ .C {.T}).toReal) +
      (p {.G}).toReal * ((κ .G {.A}).toReal + (κ .G {.T}).toReal) := by
    dsimp only [eGC, blockErrorGC]
    split_ifs with h0
    · have hGC0 : p {.C} + p {.G} = 0 := by
        have hbm : blockMass nucleotideBlock p .GC = p {.C} + p {.G} := by
          rw [blockMass_apply, blockSet_GC_eq, ← Set.singleton_union,
            measure_union (by simp) (measurableSet_singleton _)]
        rwa [hbm] at h0
      have hpC : p {.C} = 0 := (add_eq_zero.mp hGC0).1
      have hpG : p {.G} = 0 := (add_eq_zero.mp hGC0).2
      simp [hw2_eq, hpC, hpG]
    · have hw2_pos : 0 < w₂ := ENNReal.toReal_pos h0 (blockMass_ne_top nucleotideBlock p .GC)
      dsimp only [w₂] at hw2_pos ⊢
      field_simp [hw2_pos.ne']
  refine Measure.ext_of_singleton fun ⟨b₁, b₂⟩ ↦ ?_
  have hLHS_ne_top :
      ((p ⊗ₘ κ).map (Prod.map nucleotideBlock nucleotideBlock)) {(b₁, b₂)} ≠ ⊤ :=
    measure_ne_top _ _
  have hRHS_ne_top :
      (coarseJointPMF hw1 hw2 hw heAT.1 heAT.2 heGC.1 heGC.2).toMeasure {(b₁, b₂)} ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hLHS_ne_top, ← ENNReal.ofReal_toReal hRHS_ne_top]
  congr 1
  have hRHS :
      ((coarseJointPMF hw1 hw2 hw heAT.1 heAT.2 heGC.1 heGC.2).toMeasure {(b₁, b₂)}).toReal =
        coarseInputWeight w₁ w₂ b₁ * coarseChannelMatrix eAT eGC b₁ b₂ := by
    dsimp only [coarseJointPMF]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply,
      ENNReal.toReal_ofReal]
    refine mul_nonneg ?_ ?_
    · cases b₁ <;> simp [coarseInputWeight, hw1, hw2]
    · cases b₁ <;> cases b₂ <;> simp [coarseChannelMatrix] <;> linarith [heAT.2, heGC.2]
  have hLHS :
      (((p ⊗ₘ κ).map (Prod.map nucleotideBlock nucleotideBlock)) {(b₁, b₂)}).toReal =
        ∑ x : Nucleotide,
          (p {x}).toReal *
            (κ x (Prod.mk x ⁻¹'
              ((Prod.map nucleotideBlock nucleotideBlock) ⁻¹' {(b₁, b₂)}))).toReal := by
    rw [Measure.map_apply hmeas (measurableSet_singleton _),
      Measure.compProd_apply ((measurableSet_singleton _).preimage hmeas),
      lintegral_fintype,
      ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul.trans (mul_comm _ _)
  rw [hLHS, hRHS, show (Finset.univ : Finset Nucleotide) = {.A, .T, .C, .G} by rfl]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  have hfib : ∀ x : Nucleotide,
      Prod.mk x ⁻¹' ((Prod.map nucleotideBlock nucleotideBlock) ⁻¹' {(b₁, b₂)}) =
        if nucleotideBlock x = b₁ then blockSet nucleotideBlock b₂ else ∅ := by
    intro x
    ext y
    simp [mem_blockSet_iff]
  simp only [hfib, nucleotideBlock]
  cases b₁ <;> cases b₂ <;>
    simp only [↓reduceIte, reduceCtorEq, measure_empty, ENNReal.toReal_zero, mul_zero,
      add_zero, zero_add, hκ_AT, hκ_GC, coarseInputWeight, coarseChannelMatrix]
  · linear_combination (p {.A}).toReal * hκ_sum1 .A + (p {.T}).toReal * hκ_sum1 .T -
      hw1_eq + hw1_eAT
  · linarith
  · linarith
  · linear_combination (p {.C}).toReal * hκ_sum1 .C + (p {.G}).toReal * hκ_sum1 .G -
      hw2_eq + hw2_eGC

/-- General block-level mutual information formula in bits, valid for all input weights
$w_1, w_2 \ge 0$ with $w_1 + w_2 = 1$ and error rates $e_{\mathrm{AT}}, e_{\mathrm{GC}} \in [0, 1]$
(with Lean's $0 \cdot \log 0 = 0$ matching standard information-theoretic convention on zero-mass
terms):
$$I(\widetilde{X}; \widetilde{Y}) = \frac{1}{\ln 2} \sum_{\tilde{x}, \tilde{y}}
w_{\tilde{x}}\, P(\tilde{y} \mid \tilde{x})
\ln \frac{P(\tilde{y} \mid \tilde{x})}{\sum_{\tilde{x}'}
w_{\tilde{x}'} P(\tilde{y} \mid \tilde{x}')}.$$ -/
theorem mutualInfo_coarseJointPMF_bits {w₁ w₂ eAT eGC : ℝ}
    (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (heAT0 : 0 ≤ eAT) (heAT1 : eAT ≤ 1) (heGC0 : 0 ≤ eGC) (heGC1 : eGC ≤ 1) :
    natsToBits
      (mutualInfo (coarseJointPMF hw1 hw2 hw heAT0 heAT1 heGC0 heGC1).toMeasure).toReal =
      natsToBits (∑ x : BasePairBlock, ∑ y : BasePairBlock,
        coarseInputWeight w₁ w₂ x * coarseChannelMatrix eAT eGC x y *
          Real.log (coarseChannelMatrix eAT eGC x y / coarseOutputWeight w₁ w₂ eAT eGC y)) := by
  let ρ := (coarseJointPMF hw1 hw2 hw heAT0 heAT1 heGC0 heGC1).toMeasure
  have hP_nn : ∀ x y : BasePairBlock, 0 ≤ coarseChannelMatrix eAT eGC x y := fun x y ↦ by
    cases x <;> cases y <;> simp [coarseChannelMatrix] <;> linarith
  have hw_nn : ∀ x : BasePairBlock, 0 ≤ coarseInputWeight w₁ w₂ x := fun x ↦ by
    cases x <;> simp [coarseInputWeight, hw1, hw2]
  have hjoint_nn : ∀ x y : BasePairBlock,
      0 ≤ coarseInputWeight w₁ w₂ x * coarseChannelMatrix eAT eGC x y :=
    fun x y ↦ mul_nonneg (hw_nn x) (hP_nn x y)
  have hout_nn : ∀ y : BasePairBlock, 0 ≤ coarseOutputWeight w₁ w₂ eAT eGC y := fun y ↦
    Finset.sum_nonneg fun x _ ↦ hjoint_nn x y
  have hρ_apply : ∀ a b : BasePairBlock,
      ρ {(a, b)} = ENNReal.ofReal (coarseInputWeight w₁ w₂ a * coarseChannelMatrix eAT eGC a b) :=
    fun a b ↦ by
      dsimp only [ρ, coarseJointPMF]
      simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply]
  have hfst : ∀ a : BasePairBlock, ρ.fst {a} = ENNReal.ofReal (coarseInputWeight w₁ w₂ a) := by
    intro a
    rw [Measure.fst_apply (measurableSet_singleton a)]
    have hpre : Prod.fst ⁻¹' ({a} : Set BasePairBlock) =
        ({(a, BasePairBlock.AT), (a, BasePairBlock.GC)} :
          Set (BasePairBlock × BasePairBlock)) := by
      ext ⟨x, y⟩; cases x <;> cases y <;> cases a <;> simp
    rw [hpre, ← Set.singleton_union, measure_union (by simp) (measurableSet_singleton _),
      hρ_apply, hρ_apply, ← ENNReal.ofReal_add (hjoint_nn a .AT) (hjoint_nn a .GC)]
    congr 1; cases a <;> simp [coarseInputWeight, coarseChannelMatrix] <;> ring
  have hsnd : ∀ b : BasePairBlock,
      ρ.snd {b} = ENNReal.ofReal (coarseOutputWeight w₁ w₂ eAT eGC b) := by
    intro b
    rw [Measure.snd_apply (measurableSet_singleton b)]
    have hpre : Prod.snd ⁻¹' ({b} : Set BasePairBlock) =
        ({(BasePairBlock.AT, b), (BasePairBlock.GC, b)} :
          Set (BasePairBlock × BasePairBlock)) := by
      ext ⟨x, y⟩; cases x <;> cases y <;> cases b <;> simp
    rw [hpre, ← Set.singleton_union, measure_union (by simp) (measurableSet_singleton _),
      hρ_apply, hρ_apply, ← ENNReal.ofReal_add (hjoint_nn .AT b) (hjoint_nn .GC b)]
    congr 1
    simp [coarseOutputWeight, show (Finset.univ : Finset BasePairBlock) = {.AT, .GC} by decide]
  let Pmat : Matrix BasePairBlock BasePairBlock ℝ :=
    fun a b ↦ coarseInputWeight w₁ w₂ a * coarseChannelMatrix eAT eGC a b
  let Kmat : Matrix BasePairBlock BasePairBlock ℝ :=
    fun a b ↦ coarseInputWeight w₁ w₂ a * coarseOutputWeight w₁ w₂ eAT eGC b
  have hπ : ∀ i j, ρ.real {(i, j)} = Pmat i j := fun i j ↦ by
    rw [Measure.real, hρ_apply i j, ENNReal.toReal_ofReal (hjoint_nn i j)]
  have hR : ∀ i j, (ρ.fst.prod ρ.snd).real {(i, j)} = Kmat i j := fun i j ↦ by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, hfst i, hsnd j,
      ← ENNReal.ofReal_mul (hw_nn i), ENNReal.toReal_ofReal (mul_nonneg (hw_nn i) (hout_nn j))]
  have hPK : ∀ i j, Kmat i j = 0 → Pmat i j = 0 := fun i j h0 ↦ by
    rcases mul_eq_zero.mp h0 with hwi | houtj
    · simp [Pmat, hwi]
    · have hsingle : Pmat i j ≤ coarseOutputWeight w₁ w₂ eAT eGC j :=
        Finset.single_le_sum (fun x _ ↦ hjoint_nn x j) (Finset.mem_univ i)
      exact le_antisymm (houtj ▸ hsingle) (hjoint_nn i j)
  have hsum_P : ∑ i, ∑ j, Pmat i j = 1 := by
    have hrow : ∀ x, ∑ y, coarseChannelMatrix eAT eGC x y = 1 := fun x ↦
      Matrix.sum_row_of_mem_rowStochastic
        (coarseChannelMatrix_mem_rowStochastic heAT0 heAT1 heGC0 heGC1) x
    dsimp only [Pmat]
    simp_rw [← Finset.mul_sum, hrow, mul_one]
    simp [show (Finset.univ : Finset BasePairBlock) = {.AT, .GC} by decide, coarseInputWeight, hw]
  have hsum_K : ∑ i, ∑ j, Kmat i j = 1 := by
    have hrow : ∀ x, ∑ y, coarseChannelMatrix eAT eGC x y = 1 := fun x ↦
      Matrix.sum_row_of_mem_rowStochastic
        (coarseChannelMatrix_mem_rowStochastic heAT0 heAT1 heGC0 heGC1) x
    have hout1 : ∑ y, coarseOutputWeight w₁ w₂ eAT eGC y = 1 := by
      simp only [coarseOutputWeight]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hrow, mul_one]
      simp [show (Finset.univ : Finset BasePairBlock) = {.AT, .GC} by decide, coarseInputWeight, hw]
    dsimp only [Kmat]
    simp_rw [← Finset.mul_sum, hout1, mul_one]
    simp [show (Finset.univ : Finset BasePairBlock) = {.AT, .GC} by decide, coarseInputWeight, hw]
  have hrel_nn : 0 ≤ Matrix.relEntropy Pmat Kmat :=
    Matrix.relEntropy_nonneg_of_nonneg (fun i j ↦ hjoint_nn i j)
      (fun i j ↦ mul_nonneg (hw_nn i) (hout_nn j)) hPK (hsum_P.trans hsum_K.symm)
  congr 1
  rw [mutualInfo_def,
    Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
      ρ _ Pmat Kmat hπ hR hPK]
  have huniv1 : ρ.real Set.univ = 1 := by simp [Measure.real]
  have huniv2 : (ρ.fst.prod ρ.snd).real Set.univ = 1 := by simp [Measure.real]
  rw [huniv1, huniv2, add_sub_cancel_right, ENNReal.toReal_ofReal hrel_nn, Matrix.relEntropy_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp only [Pmat, Kmat]
  set wx := coarseInputWeight w₁ w₂ x
  set Pxy := coarseChannelMatrix eAT eGC x y
  set qy := coarseOutputWeight w₁ w₂ eAT eGC y
  rcases eq_or_lt_of_le (show 0 ≤ wx from hw_nn x) with hwx0 | hwx_pos
  · rw [← hwx0]; simp
  · rcases eq_or_lt_of_le (show 0 ≤ Pxy from hP_nn x y) with hP0 | hP_pos
    · rw [← hP0]; simp
    · have hqy_pos : 0 < qy := lt_of_lt_of_le (mul_pos hwx_pos hP_pos)
        (Finset.single_le_sum (fun x' _ ↦ hjoint_nn x' y) (Finset.mem_univ x))
      rw [Real.log_mul hwx_pos.ne' hP_pos.ne', Real.log_mul hwx_pos.ne' hqy_pos.ne',
        Real.log_div hP_pos.ne' hqy_pos.ne']
      ring

/-- Symmetric binary coarse-grained joint PMF on $\{\mathrm{AT}, \mathrm{GC}\}^2$ with uniform
input weights $w_1 = w_2 = \tfrac{1}{2}$ and symmetric cross-block error rate
$e_{\mathrm{AT}} = e_{\mathrm{GC}} = \varepsilon \in [0, 1]$. -/
noncomputable def symmetricCoarseJointPMF (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    PMF (BasePairBlock × BasePairBlock) :=
  coarseJointPMF (w₁ := 1 / 2) (w₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    hε0 hε1 hε0 hε1

/-- Symmetric block-channel mutual information on the full interval $\varepsilon \in [0, 1]$
(including $\varepsilon = 0$ for block-invariant DNA replication):
$$I(\widetilde{X}; \widetilde{Y}) = 1 - h_b(\varepsilon)\ \text{bits}, \qquad
h_b(\varepsilon) = -\varepsilon \log_2 \varepsilon - (1-\varepsilon)\log_2(1-\varepsilon).$$ -/
theorem mutualInfo_symmetricCoarse_bits {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    natsToBits (mutualInfo (symmetricCoarseJointPMF ε hε0 hε1).toMeasure).toReal =
      1 - natsToBits (Real.binEntropy ε) := by
  dsimp only [symmetricCoarseJointPMF]
  rw [mutualInfo_coarseJointPMF_bits]
  have hout : ∀ y : BasePairBlock, coarseOutputWeight (1 / 2) (1 / 2) ε ε y = 1 / 2 := fun y ↦ by
    cases y <;>
      simp [coarseOutputWeight,
        show (Finset.univ : Finset BasePairBlock) = {.AT, .GC} by decide,
        coarseInputWeight, coarseChannelMatrix] <;>
      ring
  have hsum_nats :
      (∑ x : BasePairBlock, ∑ y : BasePairBlock,
        coarseInputWeight (1 / 2) (1 / 2) x * coarseChannelMatrix ε ε x y *
          Real.log (coarseChannelMatrix ε ε x y / coarseOutputWeight (1 / 2) (1 / 2) ε ε y)) =
      Real.log 2 - Real.binEntropy ε := by
    simp only [show (Finset.univ : Finset BasePairBlock) = {.AT, .GC} by decide,
      Finset.sum_pair (by decide : BasePairBlock.AT ≠ .GC),
      hout, coarseInputWeight, coarseChannelMatrix]
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · simp [Real.binEntropy_zero]
      ring
    · rcases eq_or_lt_of_le hε1 with rfl | hε_lt1
      · simp [Real.binEntropy_one]
        ring
      · have h1ε : 0 < 1 - ε := by linarith
        have hdiv1 : (1 - ε) / (1 / 2 : ℝ) = 2 * (1 - ε) := by ring
        have hdiv2 : ε / (1 / 2 : ℝ) = 2 * ε := by ring
        rw [hdiv1, hdiv2, Real.log_mul (by norm_num) h1ε.ne',
          Real.log_mul (by norm_num) hε_pos.ne',
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
        dsimp only
        ring
  rw [hsum_nats]
  simp only [natsToBits_def]
  rw [sub_div, div_self (ne_of_gt (Real.log_pos (by norm_num)))]

end EnergeticBiasAndCoarseMutualInfo

end Papers.arxiv_2508_19894
