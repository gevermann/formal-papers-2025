module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, "Reinforcement Learning
   Enhanced Greedy Decoding for Quantum Stabilizer Codes over $\mathbb{F}_q$", arXiv:2506.03397
   (v1), https://arxiv.org/abs/2506.03397. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Hamming
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reinforcement Learning-Enhanced Greedy Decoder for Stabilizer Codes over $\mathbb{F}_q$

Formalizes the two-stage Reinforcement Learning-on-Greedy (RL-on-Greedy) syndrome decoder for
nonbinary quantum stabilizer codes over $\mathbb{F}_q$ from Sections 5–6 of Vahid Nourozi,
*"Reinforcement Learning Enhanced Greedy Decoding for Quantum Stabilizer Codes over $\mathbb{F}_q$"*
(`arXiv:2506.03397v1`).

For a parity-check matrix $H \in \mathbb{F}_q^{(n-k) \times n}$ and error $\mathbf{e} \in
\mathbb{F}_q^n$, the syndrome is $\mathbf{s} = H \mathbf{e}^T$. Single-qudit flips $(j, \delta)$
update $\mathbf{s}' = \mathbf{s} + H(\delta \mathbf{e}_j)^T$. Stage 1 (`greedyDecode`) applies
weight-reducing flips until $\mathbf{s}_{\mathrm{res}} = 0$ or `IsLocallyTrappedSyndrome`; Stage 2
(`rlOnGreedyDecode`) returns immediately if $\mathbf{s}_{\mathrm{res}} = 0$ and otherwise runs an
RL policy $\pi^*$ (`rlLoop`) for up to `maxSteps` steps.

## Main declarations

* `Papers.«arxiv-2506.03397».syndrome`, `Papers.«arxiv-2506.03397».SingleQuditAction`,
  `Papers.«arxiv-2506.03397».qutritXFlip`, `Papers.«arxiv-2506.03397».qutritXSqFlip`,
  `Papers.«arxiv-2506.03397».syndromeUpdate`, `Papers.«arxiv-2506.03397».actionsToCorrection`,
  `Papers.«arxiv-2506.03397».applyActionList`: syndrome map and multi-step single-qudit updates.
* `Papers.«arxiv-2506.03397».depolarizingErrorProb`,
  `Papers.«arxiv-2506.03397».sum_depolarizingErrorProb_eq_one`: symmetric $q$-ary depolarizing
  channel and normalization.
* `Papers.«arxiv-2506.03397».IsLocallyTrappedSyndrome`, `Papers.«arxiv-2506.03397».greedyDecode`,
  `Papers.«arxiv-2506.03397».canonicalGreedyChoice`, `Papers.«arxiv-2506.03397».rlLoop`,
  `Papers.«arxiv-2506.03397».rlOnGreedyDecode`: greedy decoder, RL loop, and Algorithm 1.
* `Papers.«arxiv-2506.03397».sparseTerminalReward`, `Papers.«arxiv-2506.03397».shapedEpisodeReward`,
  `Papers.«arxiv-2506.03397».rlOnGreedyDecode_eq_neg_of_lt_hammingMinDist`: rewards and exact
  recovery below minimum distance.
* `Papers.«arxiv-2506.03397».greedySyndromeFailureRate`,
  `Papers.«arxiv-2506.03397».rlOnGreedySyndromeFailureRate`,
  `Papers.«arxiv-2506.03397».greedyBlockFailureRate`,
  `Papers.«arxiv-2506.03397».rlOnGreedyBlockFailureRate`,
  `Papers.«arxiv-2506.03397».qutritWitness_rlOnGreedyBlockFailureRate_lt`: syndrome-clearance and
  exact block-error failure rates, dominance, and qutrit trap-recovery witness.

## Source correspondence

* Section 5.1 (lines 325–330): `syndrome`, `syndrome_eq_zero_iff_mem_ker`, `depolarizingErrorProb`,
  `sum_depolarizingErrorProb_eq_one`.
* Section 5.2 & Algorithm 1 `\label{alg:rl-greedy}`, `\label{alg:synd-update}` (lines 331–361):
  `IsImprovingAction`, `IsLocallyTrappedSyndrome`, `greedyDecode`, `canonicalGreedyChoice`,
  `rlLoop`, `rlOnGreedyDecode`, `sparseTerminalReward`, `shapedEpisodeReward`.
* Section 5.3 (lines 362–364): `SingleQuditAction`, `qutritXFlip`, `qutritXSqFlip`,
  `syndromeUpdate`, `syndromeUpdate_syndrome`, `applyActionList_syndrome`.
* Section 5.4, Figure 1 `\label{fig:rl_vs_greedy}` & Section 6 (lines 365–378):
  `rlOnGreedyDecode_eq_neg_of_lt_hammingMinDist`, `greedyRecoversError_imp_rlOnGreedyRecoversError`,
  `rlOnGreedySyndromeFailureRate_le_greedySyndromeFailureRate`,
  `rlOnGreedyBlockFailureRate_le_greedyBlockFailureRate`,
  `rlOnGreedyBlockFailureRate_lt_greedyBlockFailureRate`,
  `qutritWitness_rlOnGreedyBlockFailureRate_lt` (coset logical failure rates in `QutritCode27`).

-/

@[expose] public section

namespace Papers.arxiv_2506_03397

open Finset Matrix

variable {ι σ F : Type*}

/-! ### Nonbinary $q$-ary Syndrome Map and Parity-Check Kernel -/

/-- The linear syndrome $\mathbf{s} = H \mathbf{e}^T \in F^\sigma$ associated to a parity-check
matrix $H \in F^{\sigma \times \iota}$ and an error pattern $\mathbf{e} \in F^\iota$, with
coordinates $s_i = \sum_j H_{ij} e_j$. -/
def syndrome [Fintype ι] [Semiring F] (H : Matrix σ ι F) (e : ι → F) : σ → F :=
  H.mulVec e

/-- Defining equation for `syndrome`. -/
theorem syndrome_def [Fintype ι] [Semiring F] (H : Matrix σ ι F) (e : ι → F) :
    syndrome H e = H.mulVec e := by rfl

/-- Coordinatewise evaluation of `syndrome`: $s_i = \sum_j H_{ij} e_j$. -/
@[simp, grind =]
theorem syndrome_apply [Fintype ι] [Semiring F] (H : Matrix σ ι F) (e : ι → F) (i : σ) :
    syndrome H e i = ∑ j : ι, H i j * e j := by rfl

/-- The zero error vector produces the zero syndrome. -/
@[simp]
theorem syndrome_zero [Fintype ι] [Semiring F] (H : Matrix σ ι F) :
    syndrome H (0 : ι → F) = 0 := by simp [syndrome]

/-- The syndrome map is additive in the error vector. -/
theorem syndrome_add [Fintype ι] [Semiring F] (H : Matrix σ ι F) (e₁ e₂ : ι → F) :
    syndrome H (e₁ + e₂) = syndrome H e₁ + syndrome H e₂ :=
  Matrix.mulVec_add H e₁ e₂

/-- The syndrome map commutes with negation of error vectors. -/
theorem syndrome_neg [Fintype ι] [Ring F] (H : Matrix σ ι F) (e : ι → F) :
    syndrome H (-e) = -syndrome H e := by
  ext i
  simp [syndrome, Matrix.mulVec, dotProduct]

/-- The syndrome map preserves subtraction of error vectors. -/
theorem syndrome_sub [Fintype ι] [Ring F] (H : Matrix σ ι F) (e₁ e₂ : ι → F) :
    syndrome H (e₁ - e₂) = syndrome H e₁ - syndrome H e₂ := by
  rw [sub_eq_add_neg, syndrome_add, syndrome_neg, sub_eq_add_neg]

/-- The syndrome map is $\mathbb{F}_q$-linear with respect to scalar multiplication. -/
theorem syndrome_smul [Fintype ι] [CommSemiring F] (H : Matrix σ ι F) (c : F) (e : ι → F) :
    syndrome H (c • e) = c • syndrome H e :=
  Matrix.mulVec_smul H c e

/-- An error vector has zero syndrome if and only if it belongs to the kernel of the parity-check
linear map $H$. -/
theorem syndrome_eq_zero_iff_mem_ker [Fintype ι] [CommRing F] (H : Matrix σ ι F) (e : ι → F) :
    syndrome H e = 0 ↔ e ∈ LinearMap.ker H.mulVecLin :=
  Iff.rfl

/-- Two error vectors yield the same syndrome if and only if their difference lies in the kernel
of the parity-check matrix $H$. -/
theorem syndrome_eq_iff_sub_mem_ker [Fintype ι] [CommRing F] (H : Matrix σ ι F) (e₁ e₂ : ι → F) :
    syndrome H e₁ = syndrome H e₂ ↔ e₁ - e₂ ∈ LinearMap.ker H.mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← syndrome_def, syndrome_sub, sub_eq_zero]

/-! ### Single-Qudit $q$-ary Pauli Flip Actions and Linear Syndrome Update -/

/-- A single-qudit $q$-ary Pauli flip action specifying the target qudit coordinate `qudit : ι`
and the field shift `delta : F` added to that coordinate's error value. -/
@[ext]
structure SingleQuditAction (ι F : Type*) where
  /-- The physical qudit coordinate targeted by the corrective flip. -/
  qudit : ι
  /-- The $\mathbb{F}_q$ flip amplitude applied at `qudit`. -/
  delta : F
  deriving DecidableEq

/-- Equivalence between `SingleQuditAction ι F` and the product `ι × F`. -/
def SingleQuditAction.equivProd (ι F : Type*) : SingleQuditAction ι F ≃ ι × F where
  toFun a := (a.qudit, a.delta)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeSingleQuditAction [Fintype ι] [Fintype F] : Fintype (SingleQuditAction ι F) :=
  Fintype.ofEquiv (ι × F) (SingleQuditAction.equivProd ι F).symm

/-- Cardinality of the single-qudit action space over finite qudit and field alphabets. -/
@[simp]
theorem SingleQuditAction.card [Fintype ι] [Fintype F] :
    Fintype.card (SingleQuditAction ι F) = Fintype.card ι * Fintype.card F := by
  rw [Fintype.card_congr (SingleQuditAction.equivProd ι F), Fintype.card_prod]

/-- The elementary error vector $\delta \mathbf{e}_{\mathrm{qudit}} \in F^\iota$ supported on a
single qudit coordinate. -/
def SingleQuditAction.toErrorVec [DecidableEq ι] [Zero F] (a : SingleQuditAction ι F) : ι → F :=
  Pi.single a.qudit a.delta

/-- Defining equation for `SingleQuditAction.toErrorVec`. -/
theorem SingleQuditAction.toErrorVec_def [DecidableEq ι] [Zero F] (a : SingleQuditAction ι F) :
    a.toErrorVec = Pi.single a.qudit a.delta := by rfl

/-- Evaluation of `SingleQuditAction.toErrorVec` at a qudit coordinate `j`. -/
@[simp, grind =]
theorem SingleQuditAction.toErrorVec_apply [DecidableEq ι] [Zero F]
    (a : SingleQuditAction ι F) (j : ι) :
    a.toErrorVec j = if j = a.qudit then a.delta else 0 := by
  simp [SingleQuditAction.toErrorVec, Pi.single_apply]

/-- The Hamming weight of a single-qudit action's error vector is `0` when `delta = 0` and `1`
otherwise. -/
theorem SingleQuditAction.hammingNorm_toErrorVec_eq [Fintype ι] [DecidableEq ι]
    [Zero F] [DecidableEq F] (a : SingleQuditAction ι F) :
    hammingNorm a.toErrorVec = if a.delta = 0 then 0 else 1 := by
  split_ifs with h
  · rw [hammingNorm_eq_zero]
    ext j
    simp [h]
  · have hset : ({j : ι | a.toErrorVec j ≠ 0} : Finset ι) = {a.qudit} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        SingleQuditAction.toErrorVec_apply, Finset.mem_singleton]
      by_cases hj : j = a.qudit <;> simp [hj, h]
    rw [hammingNorm, hset, Finset.card_singleton]

/-- Every single-qudit action modifies at most one qudit coordinate. -/
theorem SingleQuditAction.hammingNorm_toErrorVec_le_one [Fintype ι] [DecidableEq ι]
    [Zero F] [DecidableEq F] (a : SingleQuditAction ι F) :
    hammingNorm a.toErrorVec ≤ 1 := by
  rw [a.hammingNorm_toErrorVec_eq]
  split_ifs <;> omega

/-- A nontrivial single-qudit flip (`delta ≠ 0`) has Hamming weight `1`. -/
theorem SingleQuditAction.hammingNorm_toErrorVec_eq_one [Fintype ι] [DecidableEq ι]
    [Zero F] [DecidableEq F] {a : SingleQuditAction ι F} (ha : a.delta ≠ 0) :
    hammingNorm a.toErrorVec = 1 := by
  rw [a.hammingNorm_toErrorVec_eq]
  simp [ha]

/-- For a qutrit stabilizer code over $\mathbb{F}_3 = \mathrm{ZMod}\,3$, the $X$ flip action adds
$+1 \pmod 3$ to the error coordinate of qudit `j`. -/
def qutritXFlip (j : ι) : SingleQuditAction ι (ZMod 3) := ⟨j, 1⟩

/-- Defining equation for `qutritXFlip`. -/
theorem qutritXFlip_def (j : ι) : qutritXFlip j = ⟨j, (1 : ZMod 3)⟩ := by rfl

/-- For a qutrit stabilizer code over $\mathbb{F}_3 = \mathrm{ZMod}\,3$, the $X^2$ flip action adds
$-1 \equiv 2 \pmod 3$ to the error coordinate of qudit `j`. -/
def qutritXSqFlip (j : ι) : SingleQuditAction ι (ZMod 3) := ⟨j, -1⟩

/-- Defining equation for `qutritXSqFlip`. -/
theorem qutritXSqFlip_def (j : ι) : qutritXSqFlip j = ⟨j, (-1 : ZMod 3)⟩ := by rfl

/-- The qutrit $X$ single-qudit flip has Hamming weight `1`. -/
@[simp]
theorem hammingNorm_qutritXFlip [Fintype ι] [DecidableEq ι] (j : ι) :
    hammingNorm (qutritXFlip j).toErrorVec = 1 :=
  SingleQuditAction.hammingNorm_toErrorVec_eq_one (by decide : (1 : ZMod 3) ≠ 0)

/-- The qutrit $X^2$ single-qudit flip has Hamming weight `1`. -/
@[simp]
theorem hammingNorm_qutritXSqFlip [Fintype ι] [DecidableEq ι] (j : ι) :
    hammingNorm (qutritXSqFlip j).toErrorVec = 1 :=
  SingleQuditAction.hammingNorm_toErrorVec_eq_one (by decide : (-1 : ZMod 3) ≠ 0)

/-- The single-step syndrome transition operator updating syndrome `s` by applying a single-qudit
action `a`: $\mathbf{s}' = \mathbf{s} + H (\delta \mathbf{e}_{\mathrm{qudit}})^T$. -/
def syndromeUpdate [Fintype ι] [DecidableEq ι] [Semiring F]
    (H : Matrix σ ι F) (s : σ → F) (a : SingleQuditAction ι F) : σ → F :=
  s + H.mulVec a.toErrorVec

/-- Defining equation for `syndromeUpdate`. -/
theorem syndromeUpdate_def [Fintype ι] [DecidableEq ι] [Semiring F]
    (H : Matrix σ ι F) (s : σ → F) (a : SingleQuditAction ι F) :
    syndromeUpdate H s a = s + H.mulVec a.toErrorVec := by rfl

/-- Coordinatewise formula for `syndromeUpdate`:
$s'_i = s_i + H_{i, \mathrm{qudit}} \cdot \delta$. -/
@[simp, grind =]
theorem syndromeUpdate_apply [Fintype ι] [DecidableEq ι] [Semiring F]
    (H : Matrix σ ι F) (s : σ → F) (a : SingleQuditAction ι F) (i : σ) :
    syndromeUpdate H s a i = s i + H i a.qudit * a.delta := by
  simp [syndromeUpdate, SingleQuditAction.toErrorVec]

/-- Applying `syndromeUpdate` to the syndrome of an error vector `e` produces the syndrome of the
updated error vector `e + a.toErrorVec`. -/
theorem syndromeUpdate_syndrome [Fintype ι] [DecidableEq ι] [Semiring F]
    (H : Matrix σ ι F) (e : ι → F) (a : SingleQuditAction ι F) :
    syndromeUpdate H (syndrome H e) a = syndrome H (e + a.toErrorVec) := by
  simp only [syndromeUpdate_def, syndrome_def, Matrix.mulVec_add]

/-- A single-qudit action with zero amplitude leaves the syndrome unchanged. -/
@[simp]
theorem syndromeUpdate_delta_zero [Fintype ι] [DecidableEq ι] [Semiring F]
    (H : Matrix σ ι F) (s : σ → F) (j : ι) :
    syndromeUpdate H s ⟨j, 0⟩ = s := by
  ext i
  simp

/-- The accumulated recovery vector in $F^\iota$ obtained by summing the single-qudit error vectors
of a list of corrective actions. -/
def actionsToCorrection [DecidableEq ι] [AddCommMonoid F]
    (acts : List (SingleQuditAction ι F)) : ι → F :=
  (acts.map SingleQuditAction.toErrorVec).sum

/-- Defining equation for `actionsToCorrection`. -/
theorem actionsToCorrection_def [DecidableEq ι] [AddCommMonoid F]
    (acts : List (SingleQuditAction ι F)) :
    actionsToCorrection acts = (acts.map SingleQuditAction.toErrorVec).sum := by rfl

@[simp]
theorem actionsToCorrection_nil [DecidableEq ι] [AddCommMonoid F] :
    actionsToCorrection ([] : List (SingleQuditAction ι F)) = 0 := by rfl

@[simp]
theorem actionsToCorrection_cons [DecidableEq ι] [AddCommMonoid F]
    (a : SingleQuditAction ι F) (acts : List (SingleQuditAction ι F)) :
    actionsToCorrection (a :: acts) = a.toErrorVec + actionsToCorrection acts := by
  simp [actionsToCorrection]

@[simp]
theorem actionsToCorrection_append [DecidableEq ι] [AddCommMonoid F]
    (acts₁ acts₂ : List (SingleQuditAction ι F)) :
    actionsToCorrection (acts₁ ++ acts₂) =
      actionsToCorrection acts₁ + actionsToCorrection acts₂ := by
  simp [actionsToCorrection, List.sum_append]

theorem actionsToCorrection_singleton [DecidableEq ι] [AddCommMonoid F]
    (a : SingleQuditAction ι F) :
    actionsToCorrection [a] = a.toErrorVec := by simp [actionsToCorrection]

/-- The Hamming weight of the accumulated correction vector of a sequence of single-qudit actions
is at most the number of actions applied. -/
theorem hammingNorm_actionsToCorrection_le [Fintype ι] [DecidableEq ι]
    [AddCommMonoid F] [DecidableEq F] (acts : List (SingleQuditAction ι F)) :
    hammingNorm (actionsToCorrection acts) ≤ acts.length := by
  induction acts with
  | nil => simp
  | cons a rest ih =>
    rw [actionsToCorrection_cons, List.length_cons]
    refine (TauCeti.hammingNorm_add_le a.toErrorVec (actionsToCorrection rest)).trans ?_
    have ha := a.hammingNorm_toErrorVec_le_one
    omega

/-- Multi-step syndrome evolution obtained by sequentially applying a list of single-qudit actions
starting from syndrome `s`. -/
def applyActionList [Fintype ι] [DecidableEq ι] [Semiring F]
    (H : Matrix σ ι F) (s : σ → F) (acts : List (SingleQuditAction ι F)) : σ → F :=
  acts.foldl (syndromeUpdate H) s

/-- Defining equation for `applyActionList`. -/
theorem applyActionList_def [Fintype ι] [DecidableEq ι] [Semiring F]
    (H : Matrix σ ι F) (s : σ → F) (acts : List (SingleQuditAction ι F)) :
    applyActionList H s acts = acts.foldl (syndromeUpdate H) s := by rfl

@[simp]
theorem applyActionList_nil [Fintype ι] [DecidableEq ι] [Semiring F]
    (H : Matrix σ ι F) (s : σ → F) :
    applyActionList H s [] = s := by rfl

@[simp]
theorem applyActionList_cons [Fintype ι] [DecidableEq ι] [Semiring F]
    (H : Matrix σ ι F) (s : σ → F) (a : SingleQuditAction ι F)
    (acts : List (SingleQuditAction ι F)) :
    applyActionList H s (a :: acts) = applyActionList H (syndromeUpdate H s a) acts := by rfl

@[simp]
theorem applyActionList_append [Fintype ι] [DecidableEq ι] [Semiring F]
    (H : Matrix σ ι F) (s : σ → F) (acts₁ acts₂ : List (SingleQuditAction ι F)) :
    applyActionList H s (acts₁ ++ acts₂) =
      applyActionList H (applyActionList H s acts₁) acts₂ :=
  List.foldl_append

/-- Sequentially applying a list of single-qudit actions adds the syndrome of the accumulated
correction vector to the initial syndrome. -/
theorem applyActionList_eq_add_syndrome [Fintype ι] [DecidableEq ι] [Semiring F]
    (H : Matrix σ ι F) (s : σ → F) (acts : List (SingleQuditAction ι F)) :
    applyActionList H s acts = s + syndrome H (actionsToCorrection acts) := by
  induction acts generalizing s with
  | nil => simp
  | cons a rest ih =>
    simp only [applyActionList_cons, ih, syndromeUpdate_def, actionsToCorrection_cons,
      syndrome_def, Matrix.mulVec_add, add_assoc]

/-- Sequentially applying a list of single-qudit actions to `syndrome H e` produces the syndrome
of `e + actionsToCorrection acts`. -/
theorem applyActionList_syndrome [Fintype ι] [DecidableEq ι] [Semiring F]
    (H : Matrix σ ι F) (e : ι → F) (acts : List (SingleQuditAction ι F)) :
    applyActionList H (syndrome H e) acts = syndrome H (e + actionsToCorrection acts) := by
  rw [applyActionList_eq_add_syndrome, syndrome_add]

/-! ### Symmetric $q$-ary Depolarizing Noise Model on Qudits -/

/-- The probability of a physical error vector `e : ι → F` under an independent symmetric
depolarizing channel on `ι` qudits with total per-qudit error rate `p` distributed uniformly across
`M` non-identity error types:
$P(\mathbf{e}) = (1 - p)^{n - \mathrm{wt}(\mathbf{e})} (p / M)^{\mathrm{wt}(\mathbf{e})}$. -/
noncomputable def depolarizingErrorProb [Fintype ι] [Zero F] [DecidableEq F]
    (M : ℕ) (p : ℝ) (e : ι → F) : ℝ :=
  (1 - p) ^ (Fintype.card ι - hammingNorm e) * (p / M) ^ hammingNorm e

/-- Defining equation for `depolarizingErrorProb`. -/
theorem depolarizingErrorProb_def [Fintype ι] [Zero F] [DecidableEq F]
    (M : ℕ) (p : ℝ) (e : ι → F) :
    depolarizingErrorProb M p e =
      (1 - p) ^ (Fintype.card ι - hammingNorm e) * (p / M) ^ hammingNorm e := by rfl

/-- The all-zero error vector occurs with probability $(1 - p)^n$. -/
@[simp]
theorem depolarizingErrorProb_zero [Fintype ι] [Zero F] [DecidableEq F] (M : ℕ) (p : ℝ) :
    depolarizingErrorProb M p (0 : ι → F) = (1 - p) ^ Fintype.card ι := by
  simp [depolarizingErrorProb]

/-- Product-over-qudits representation of the symmetric depolarizing noise probability. -/
theorem depolarizingErrorProb_eq_prod [Fintype ι] [Zero F] [DecidableEq F]
    (M : ℕ) (p : ℝ) (e : ι → F) :
    depolarizingErrorProb M p e = ∏ j : ι, (if e j = 0 then 1 - p else p / M) :=
  (TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm e (1 - p) (p / M)).symm

/-- For $p \in [0, 1]$, every error vector has nonnegative probability under the symmetric
depolarizing channel. -/
theorem depolarizingErrorProb_nonneg [Fintype ι] [Zero F] [DecidableEq F]
    (M : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e : ι → F) :
    0 ≤ depolarizingErrorProb M p e := by
  rw [depolarizingErrorProb_def]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hp1) _)
    (pow_nonneg (div_nonneg hp0 (Nat.cast_nonneg M)) _)

/-- For $p \in (0, 1)$ and $M > 0$, every error vector has strictly positive probability under the
symmetric depolarizing channel. -/
theorem depolarizingErrorProb_pos [Fintype ι] [Zero F] [DecidableEq F]
    {M : ℕ} (hM : 0 < M) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (e : ι → F) :
    0 < depolarizingErrorProb M p e := by
  rw [depolarizingErrorProb_def]
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  exact mul_pos (pow_pos (sub_pos.mpr hp1) _) (pow_pos (div_pos hp0 hM') _)

/-- When $M = |F| - 1$ (with $|F| > 1$), the depolarizing probabilities over $F^\iota$ sum to
`1`. -/
theorem sum_depolarizingErrorProb_eq_one [Fintype ι] [DecidableEq ι]
    [Zero F] [Fintype F] [DecidableEq F] (hF : 1 < Fintype.card F) (p : ℝ) :
    ∑ e : ι → F, depolarizingErrorProb (Fintype.card F - 1) p e = 1 := by
  simp_rw [depolarizingErrorProb_eq_prod]
  rw [← Fintype.prod_sum (fun (_ : ι) (c : F) =>
    if c = 0 then 1 - p else p / (Fintype.card F - 1 : ℕ))]
  have hcoord :
      (∑ c : F, if c = 0 then 1 - p else p / (Fintype.card F - 1 : ℕ)) = 1 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have h0 : #{c : F | c = 0} = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext c
      simp
    have hne : #{c : F | ¬c = 0} = Fintype.card F - 1 := by
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun c : F => c = 0)
      rw [Finset.card_univ, h0] at htot
      omega
    rw [h0, hne]
    have hpos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt hF
    have hne_zero : ((Fintype.card F - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hpos)
    simp [nsmul_eq_mul, mul_div_cancel₀ _ hne_zero]
  simp [hcoord]

/-! ### Classical Greedy Syndrome Decoder and Locally Trapped Syndromes -/

/-- A single-qudit action `a` strictly improves syndrome `s` when it strictly decreases the
Hamming weight of the syndrome. -/
def IsImprovingAction [Fintype ι] [DecidableEq ι] [Fintype σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (s : σ → F) (a : SingleQuditAction ι F) : Prop :=
  hammingNorm (syndromeUpdate H s a) < hammingNorm s

/-- Unfolding characterization of `IsImprovingAction`. -/
@[simp, grind =]
theorem isImprovingAction_iff [Fintype ι] [DecidableEq ι] [Fintype σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (s : σ → F) (a : SingleQuditAction ι F) :
    IsImprovingAction H s a ↔ hammingNorm (syndromeUpdate H s a) < hammingNorm s :=
  Iff.rfl

instance instDecidableIsImprovingAction [Fintype ι] [DecidableEq ι] [Fintype σ] [Semiring F]
    [DecidableEq F] (H : Matrix σ ι F) (s : σ → F) (a : SingleQuditAction ι F) :
    Decidable (IsImprovingAction H s a) :=
  inferInstanceAs (Decidable (hammingNorm (syndromeUpdate H s a) < hammingNorm s))

/-- A nonzero syndrome `s` is locally trapped for the greedy decoder when no single-qudit flip
strictly decreases its Hamming weight. -/
def IsLocallyTrappedSyndrome [Fintype ι] [DecidableEq ι] [Fintype σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (s : σ → F) : Prop :=
  s ≠ 0 ∧ ∀ a : SingleQuditAction ι F, hammingNorm s ≤ hammingNorm (syndromeUpdate H s a)

/-- Unfolding characterization of `IsLocallyTrappedSyndrome`. -/
theorem isLocallyTrappedSyndrome_iff [Fintype ι] [DecidableEq ι] [Fintype σ]
    [Semiring F] [DecidableEq F] (H : Matrix σ ι F) (s : σ → F) :
    IsLocallyTrappedSyndrome H s ↔
      s ≠ 0 ∧ ∀ a : SingleQuditAction ι F, hammingNorm s ≤ hammingNorm (syndromeUpdate H s a) :=
  Iff.rfl

/-- A syndrome is locally trapped if and only if it is nonzero and admits no improving single-qudit
action. -/
theorem isLocallyTrappedSyndrome_iff_not_exists_isImprovingAction
    [Fintype ι] [DecidableEq ι] [Fintype σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (s : σ → F) :
    IsLocallyTrappedSyndrome H s ↔
      s ≠ 0 ∧ ¬∃ a : SingleQuditAction ι F, IsImprovingAction H s a := by
  simp only [IsLocallyTrappedSyndrome, IsImprovingAction, not_exists, not_lt]

/-- A greedy choice rule `greedyChoice` is weight-reducing for `H` if every action it selects
strictly reduces the syndrome Hamming weight. -/
def IsImprovingGreedyChoice [Fintype ι] [DecidableEq ι] [Fintype σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) : Prop :=
  ∀ (s : σ → F) (a : SingleQuditAction ι F), greedyChoice s = some a → IsImprovingAction H s a

/-- A greedy choice rule `greedyChoice` is complete for `H` if it is weight-reducing and returns
`some a` whenever an improving single-qudit action exists. -/
def IsCompleteGreedyChoice [Fintype ι] [DecidableEq ι] [Fintype σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) : Prop :=
  IsImprovingGreedyChoice H greedyChoice ∧
    ∀ s : σ → F, (∃ a : SingleQuditAction ι F, IsImprovingAction H s a) →
      (greedyChoice s).isSome = true

/-- The canonical greedy single-qudit choice rule over a finite field alphabet, which selects an
improving single-qudit flip whenever one exists and returns `none` otherwise. -/
noncomputable def canonicalGreedyChoice [Fintype ι] [DecidableEq ι] [Fintype σ]
    [Semiring F] [Fintype F] [DecidableEq F]
    (H : Matrix σ ι F) (s : σ → F) : Option (SingleQuditAction ι F) :=
  let improving : Finset (SingleQuditAction ι F) :=
    Finset.univ.filter (fun a => hammingNorm (syndromeUpdate H s a) < hammingNorm s)
  if h : improving.Nonempty then some h.choose else none

/-- The canonical greedy choice rule always returns a strictly weight-reducing action when it
returns `some a`. -/
theorem isImprovingGreedyChoice_canonicalGreedyChoice [Fintype ι] [DecidableEq ι] [Fintype σ]
    [Semiring F] [Fintype F] [DecidableEq F] (H : Matrix σ ι F) :
    IsImprovingGreedyChoice H (canonicalGreedyChoice H) := by
  intro s a ha
  dsimp [canonicalGreedyChoice] at ha
  split_ifs at ha with h
  injection ha with ha'
  subst ha'
  exact (Finset.mem_filter.mp h.choose_spec).2

/-- The canonical greedy choice rule returns `none` if and only if no single-qudit flip strictly
reduces the syndrome Hamming weight. -/
theorem canonicalGreedyChoice_eq_none_iff [Fintype ι] [DecidableEq ι] [Fintype σ]
    [Semiring F] [Fintype F] [DecidableEq F] (H : Matrix σ ι F) (s : σ → F) :
    canonicalGreedyChoice H s = none ↔
      ∀ a : SingleQuditAction ι F, hammingNorm s ≤ hammingNorm (syndromeUpdate H s a) := by
  dsimp [canonicalGreedyChoice]
  split_ifs with h
  · simp only [false_iff, not_forall, not_le]
    exact ⟨h.choose, (Finset.mem_filter.mp h.choose_spec).2⟩
  · simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff, Finset.mem_univ,
      not_lt, true_imp_iff] at h
    exact ⟨fun _ => h, fun _ => rfl⟩

/-- The canonical greedy choice rule is complete. -/
theorem isCompleteGreedyChoice_canonicalGreedyChoice [Fintype ι] [DecidableEq ι] [Fintype σ]
    [Semiring F] [Fintype F] [DecidableEq F] (H : Matrix σ ι F) :
    IsCompleteGreedyChoice H (canonicalGreedyChoice H) := by
  refine ⟨isImprovingGreedyChoice_canonicalGreedyChoice H, fun s ⟨a, ha⟩ => ?_⟩
  rw [Option.isSome_iff_ne_none]
  intro hnone
  have hle := (canonicalGreedyChoice_eq_none_iff H s).mp hnone a
  exact not_lt_of_ge hle ha

/-- Output of the greedy syndrome decoding stage, recording the list of applied single-qudit flips
and the resulting residual syndrome $\mathbf{s}_{\mathrm{res}}$. -/
structure GreedyDecodeOutput (ι σ F : Type*) where
  /-- The sequence of single-qudit corrective flips applied by the greedy decoder. -/
  actions : List (SingleQuditAction ι F)
  /-- The residual syndrome remaining when the greedy stage halts. -/
  residualSyndrome : σ → F

/-- Fuel-bounded greedy syndrome decoding loop: at each step, if the syndrome is nonzero and
`greedyChoice` returns a strictly weight-reducing single-qudit action, the action is applied and
accumulated; otherwise the loop halts. -/
def greedyDecodeLoop [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) :
    ℕ → (σ → F) → GreedyDecodeOutput ι σ F
  | 0, s => ⟨[], s⟩
  | fuel + 1, s =>
    if s = 0 then ⟨[], s⟩
    else
      match greedyChoice s with
      | none => ⟨[], s⟩
      | some a =>
        let s' := syndromeUpdate H s a
        if hammingNorm s' < hammingNorm s then
          let rest := greedyDecodeLoop H greedyChoice fuel s'
          ⟨a :: rest.actions, rest.residualSyndrome⟩
        else ⟨[], s⟩

/-- Iterative classical greedy syndrome decoder $\mathcal{G}(\mathbf{s})$. Since each greedy flip
strictly decreases `hammingNorm s` by at least `1`, fuel `hammingNorm s` is always sufficient to
run until termination. -/
def greedyDecode [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (s : σ → F) : GreedyDecodeOutput ι σ F :=
  greedyDecodeLoop H greedyChoice (hammingNorm s) s

/-- Defining equation for `greedyDecode`. -/
theorem greedyDecode_def [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (s : σ → F) :
    greedyDecode H greedyChoice s = greedyDecodeLoop H greedyChoice (hammingNorm s) s := by rfl

/-- On the zero syndrome, the greedy decoder halts immediately with no actions and residual
syndrome `0`. -/
@[simp]
theorem greedyDecode_zero [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) :
    greedyDecode H greedyChoice 0 = ⟨[], 0⟩ := by simp [greedyDecode, greedyDecodeLoop]

private theorem greedyDecodeLoop_residualSyndrome_eq_applyActionList
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (fuel : ℕ) (s : σ → F) :
    (greedyDecodeLoop H greedyChoice fuel s).residualSyndrome =
      applyActionList H s (greedyDecodeLoop H greedyChoice fuel s).actions := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    unfold greedyDecodeLoop
    split_ifs with hs
    · rfl
    · cases hchoice : greedyChoice s with
      | none => rfl
      | some a =>
        dsimp only
        split_ifs with hlt
        · rw [applyActionList_cons, ← ih (syndromeUpdate H s a)]
        · rfl

/-- The residual syndrome of `greedyDecode` equals the result of applying its accumulated action
list to the input syndrome `s`. -/
theorem greedyDecode_residualSyndrome_eq_applyActionList
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (s : σ → F) :
    (greedyDecode H greedyChoice s).residualSyndrome =
      applyActionList H s (greedyDecode H greedyChoice s).actions :=
  greedyDecodeLoop_residualSyndrome_eq_applyActionList H greedyChoice (hammingNorm s) s

/-- The residual syndrome of `greedyDecode` satisfies
$\mathbf{s}_{\mathrm{res}} = \mathbf{s} + H \mathbf{c}_{\mathcal{G}}^T$. -/
theorem greedyDecode_residualSyndrome_eq
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (s : σ → F) :
    (greedyDecode H greedyChoice s).residualSyndrome =
      s + syndrome H (actionsToCorrection (greedyDecode H greedyChoice s).actions) := by
  rw [greedyDecode_residualSyndrome_eq_applyActionList, applyActionList_eq_add_syndrome]

/-- On a physical error syndrome `syndrome H e`, the residual syndrome after `greedyDecode` is the
syndrome of `e + actionsToCorrection (greedyDecode H greedyChoice (syndrome H e)).actions`. -/
theorem greedyDecode_syndrome
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (e : ι → F) :
    (greedyDecode H greedyChoice (syndrome H e)).residualSyndrome =
      syndrome H
        (e + actionsToCorrection (greedyDecode H greedyChoice (syndrome H e)).actions) := by
  rw [greedyDecode_residualSyndrome_eq, syndrome_add]

private theorem greedyDecodeLoop_hammingNorm_add_length_le
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (fuel : ℕ) (s : σ → F) :
    hammingNorm (greedyDecodeLoop H greedyChoice fuel s).residualSyndrome +
      (greedyDecodeLoop H greedyChoice fuel s).actions.length ≤ hammingNorm s := by
  induction fuel generalizing s with
  | zero => simp [greedyDecodeLoop]
  | succ fuel ih =>
    unfold greedyDecodeLoop
    split_ifs with hs
    · simp
    · cases hchoice : greedyChoice s with
      | none => simp
      | some a =>
        dsimp only
        split_ifs with hlt
        · have ih' := ih (syndromeUpdate H s a)
          simp only [List.length_cons]
          omega
        · simp

/-- The sum of the residual syndrome Hamming weight and the number of greedy flips never exceeds
the initial syndrome Hamming weight. -/
theorem hammingNorm_greedyDecode_add_length_le
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (s : σ → F) :
    hammingNorm (greedyDecode H greedyChoice s).residualSyndrome +
      (greedyDecode H greedyChoice s).actions.length ≤ hammingNorm s :=
  greedyDecodeLoop_hammingNorm_add_length_le H greedyChoice (hammingNorm s) s

/-- The greedy decoder never increases the syndrome Hamming weight. -/
theorem hammingNorm_greedyDecode_le
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (s : σ → F) :
    hammingNorm (greedyDecode H greedyChoice s).residualSyndrome ≤ hammingNorm s :=
  le_trans (Nat.le_add_right _ _) (hammingNorm_greedyDecode_add_length_le H greedyChoice s)

/-- The greedy decoder performs at most `hammingNorm s` single-qudit flips. -/
theorem greedyDecode_length_le_hammingNorm
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (s : σ → F) :
    (greedyDecode H greedyChoice s).actions.length ≤ hammingNorm s :=
  le_trans (Nat.le_add_left _ _) (hammingNorm_greedyDecode_add_length_le H greedyChoice s)

private theorem greedyDecodeLoop_halts
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (fuel : ℕ) (s : σ → F) (hfuel : hammingNorm s ≤ fuel) :
    let sRes := (greedyDecodeLoop H greedyChoice fuel s).residualSyndrome
    sRes = 0 ∨ greedyChoice sRes = none ∨
      ∃ a, greedyChoice sRes = some a ∧ ¬IsImprovingAction H sRes a := by
  induction fuel generalizing s with
  | zero =>
    have hs0 : s = 0 := hammingNorm_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    exact Or.inl hs0
  | succ fuel ih =>
    unfold greedyDecodeLoop
    split_ifs with hs
    · exact Or.inl hs
    · cases hchoice : greedyChoice s with
      | none => exact Or.inr (Or.inl hchoice)
      | some a =>
        dsimp only
        split_ifs with hlt
        · exact ih (syndromeUpdate H s a) (by omega)
        · exact Or.inr (Or.inr ⟨a, hchoice, hlt⟩)

/-- At termination of `greedyDecode`, the residual syndrome is either zero or `greedyChoice` does
not yield an improving action. -/
theorem greedyDecode_halts_zero_or_no_improvement
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (s : σ → F) :
    let sRes := (greedyDecode H greedyChoice s).residualSyndrome
    sRes = 0 ∨ greedyChoice sRes = none ∨
      ∃ a, greedyChoice sRes = some a ∧ ¬IsImprovingAction H sRes a :=
  greedyDecodeLoop_halts H greedyChoice (hammingNorm s) s le_rfl

/-- For any complete greedy choice rule, `greedyDecode` terminates at either the zero syndrome or a
locally trapped syndrome. -/
theorem greedyDecode_halts_zero_or_trapped_of_isComplete
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) {greedyChoice : (σ → F) → Option (SingleQuditAction ι F)}
    (hcomplete : IsCompleteGreedyChoice H greedyChoice) (s : σ → F) :
    (greedyDecode H greedyChoice s).residualSyndrome = 0 ∨
      IsLocallyTrappedSyndrome H (greedyDecode H greedyChoice s).residualSyndrome := by
  set sRes := (greedyDecode H greedyChoice s).residualSyndrome
  by_cases hs : sRes = 0
  · exact Or.inl hs
  · right
    rw [isLocallyTrappedSyndrome_iff_not_exists_isImprovingAction]
    refine ⟨hs, fun hex => ?_⟩
    rcases greedyDecode_halts_zero_or_no_improvement H greedyChoice s with
      h0 | hnone | ⟨a, ha, hnot⟩
    · exact hs h0
    · have hsome := hcomplete.2 sRes hex
      rw [hnone] at hsome
      contradiction
    · exact hnot (hcomplete.1 sRes a ha)

/-- With `canonicalGreedyChoice`, the greedy decoder always terminates at either the zero syndrome
or a locally trapped syndrome where no single-qudit flip can reduce the syndrome weight. -/
theorem greedyDecode_canonical_halts_zero_or_trapped
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [Semiring F] [Fintype F] [DecidableEq F] (H : Matrix σ ι F) (s : σ → F) :
    (greedyDecode H (canonicalGreedyChoice H) s).residualSyndrome = 0 ∨
      IsLocallyTrappedSyndrome H
        (greedyDecode H (canonicalGreedyChoice H) s).residualSyndrome :=
  greedyDecode_halts_zero_or_trapped_of_isComplete H
    (isCompleteGreedyChoice_canonicalGreedyChoice H) s

/-- If the input syndrome `s` is already locally trapped, `greedyDecode` halts immediately in zero
steps with `actions = []` and `residualSyndrome = s`. -/
theorem greedyDecode_of_isLocallyTrappedSyndrome
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Semiring F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    {s : σ → F} (htrap : IsLocallyTrappedSyndrome H s) :
    greedyDecode H greedyChoice s = ⟨[], s⟩ := by
  rcases htrap with ⟨hs0, hmin⟩
  have hpos : 0 < hammingNorm s := hammingNorm_pos_iff.mpr hs0
  obtain ⟨fuel, hfuel⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [greedyDecode_def, hfuel]
  unfold greedyDecodeLoop
  simp only [hs0, ↓reduceIte]
  cases hchoice : greedyChoice s with
  | none => rfl
  | some a =>
    have hnot : ¬hammingNorm (syndromeUpdate H s a) < hammingNorm s := not_lt_of_ge (hmin a)
    simp [hnot]

/-! ### Reinforcement Learning Stage and Algorithm 1 (RL-on-Greedy Decoder) -/

/-- Output of the reinforcement learning decoding loop, recording the actions chosen by the RL
policy $\pi^*$, the resulting final syndrome, and the number of RL steps taken. -/
structure RLLoopOutput (ι σ F : Type*) where
  /-- Sequence of single-qudit flips executed by the RL agent. -/
  actions : List (SingleQuditAction ι F)
  /-- Final syndrome after the RL loop terminates. -/
  finalSyndrome : σ → F
  /-- Number of single-qudit flips applied by the RL agent. -/
  stepsUsed : ℕ

section RLLoop
variable [Fintype ι] [DecidableEq ι] [Fintype σ] [Semiring F] [DecidableEq F]

/-- The RL decoding loop: starting from `state`, while `state ≠ 0` and remaining budget
`maxSteps > 0`, the policy $\pi^*$ selects a single-qudit flip `a := policy state` and updates the
syndrome via `syndromeUpdate H state a`. -/
def rlLoop (H : Matrix σ ι F) (policy : (σ → F) → SingleQuditAction ι F) :
    ℕ → (σ → F) → RLLoopOutput ι σ F
  | 0, state => ⟨[], state, 0⟩
  | maxSteps + 1, state =>
    if state = 0 then ⟨[], state, 0⟩
    else
      let a := policy state
      let nextState := syndromeUpdate H state a
      let rest := rlLoop H policy maxSteps nextState
      ⟨a :: rest.actions, rest.finalSyndrome, rest.stepsUsed + 1⟩

@[simp]
theorem rlLoop_zero_steps (H : Matrix σ ι F) (policy : (σ → F) → SingleQuditAction ι F)
    (state : σ → F) :
    rlLoop H policy 0 state = ⟨[], state, 0⟩ := by rfl

@[simp]
theorem rlLoop_state_zero (H : Matrix σ ι F) (policy : (σ → F) → SingleQuditAction ι F)
    (maxSteps : ℕ) :
    rlLoop H policy maxSteps 0 = ⟨[], 0, 0⟩ := by cases maxSteps <;> simp [rlLoop]

/-- The step count `stepsUsed` of `rlLoop` equals the length of the RL action list. -/
@[simp]
theorem rlLoop_stepsUsed_eq_length (H : Matrix σ ι F) (policy : (σ → F) → SingleQuditAction ι F)
    (maxSteps : ℕ) (state : σ → F) :
    (rlLoop H policy maxSteps state).stepsUsed =
      (rlLoop H policy maxSteps state).actions.length := by
  induction maxSteps generalizing state with
  | zero => rfl
  | succ maxSteps ih =>
    unfold rlLoop
    split_ifs with h0
    · rfl
    · simp [ih]

/-- The number of steps executed by `rlLoop` never exceeds `maxSteps`. -/
theorem rlLoop_stepsUsed_le (H : Matrix σ ι F) (policy : (σ → F) → SingleQuditAction ι F)
    (maxSteps : ℕ) (state : σ → F) :
    (rlLoop H policy maxSteps state).stepsUsed ≤ maxSteps := by
  induction maxSteps generalizing state with
  | zero => simp
  | succ maxSteps ih =>
    unfold rlLoop
    split_ifs with h0
    · simp
    · dsimp only
      have h := ih (syndromeUpdate H state (policy state))
      omega

/-- The final syndrome of `rlLoop` equals the result of applying its action list to the initial
state. -/
theorem rlLoop_finalSyndrome_eq_applyActionList (H : Matrix σ ι F)
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (state : σ → F) :
    (rlLoop H policy maxSteps state).finalSyndrome =
      applyActionList H state (rlLoop H policy maxSteps state).actions := by
  induction maxSteps generalizing state with
  | zero => rfl
  | succ maxSteps ih =>
    unfold rlLoop
    split_ifs with h0
    · rfl
    · dsimp only
      rw [applyActionList_cons, ← ih]

/-- The final syndrome of `rlLoop` equals the initial state plus the syndrome of the accumulated
RL correction vector. -/
theorem rlLoop_finalSyndrome_eq (H : Matrix σ ι F) (policy : (σ → F) → SingleQuditAction ι F)
    (maxSteps : ℕ) (state : σ → F) :
    (rlLoop H policy maxSteps state).finalSyndrome =
      state + syndrome H (actionsToCorrection (rlLoop H policy maxSteps state).actions) := by
  rw [rlLoop_finalSyndrome_eq_applyActionList, applyActionList_eq_add_syndrome]

end RLLoop

/-- Output of the two-stage RL-on-Greedy decoder, recording the greedy-stage actions, the residual
syndrome after the greedy stage, the RL-stage actions, the combined action list, the final
syndrome, and the number of RL steps used. -/
structure RLOnGreedyOutput (ι σ F : Type*) where
  /-- Single-qudit flips applied during the initial greedy decoding stage. -/
  greedyActions : List (SingleQuditAction ι F)
  /-- Residual syndrome $\mathbf{s}_{\mathrm{res}}$ produced by the greedy decoding stage. -/
  residualSyndrome : σ → F
  /-- Single-qudit flips applied by the RL policy $\pi^*$ on the residual syndrome. -/
  rlActions : List (SingleQuditAction ι F)
  /-- Total combined recovery sequence $C = C_{\mathcal{G}} \mathbin{++} C_{\mathrm{RL}}$. -/
  actions : List (SingleQuditAction ι F)
  /-- Final syndrome after both greedy and RL decoding stages. -/
  finalSyndrome : σ → F
  /-- Number of RL policy steps executed (`0` whenever the greedy stage resolves the syndrome). -/
  rlStepsUsed : ℕ

section RLOnGreedy
variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Semiring F] [DecidableEq F]

/-- The two-stage RL-on-Greedy syndrome decoder:
1. Run `greedyDecode H greedyChoice s` to obtain greedy corrections $C_{\mathcal{G}}$ and residual
   syndrome $\mathbf{s}_{\mathrm{res}}$.
2. If $\mathbf{s}_{\mathrm{res}} = 0$, return $C_{\mathcal{G}}$ immediately with `0` RL steps.
3. Otherwise, run `rlLoop H policy maxSteps` from $\mathbf{s}_{\mathrm{res}}$ and return the
   concatenated correction sequence $C_{\mathcal{G}} \mathbin{++} C_{\mathrm{RL}}$. -/
def rlOnGreedyDecode (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (s : σ → F) :
    RLOnGreedyOutput ι σ F :=
  let gOut := greedyDecode H greedyChoice s
  if gOut.residualSyndrome = 0 then
    ⟨gOut.actions, gOut.residualSyndrome, [], gOut.actions, gOut.residualSyndrome, 0⟩
  else
    let rlOut := rlLoop H policy maxSteps gOut.residualSyndrome
    ⟨gOut.actions, gOut.residualSyndrome, rlOut.actions,
      gOut.actions ++ rlOut.actions, rlOut.finalSyndrome, rlOut.stepsUsed⟩

/-- Defining equation for `rlOnGreedyDecode`. -/
theorem rlOnGreedyDecode_def (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (s : σ → F) :
    rlOnGreedyDecode H greedyChoice policy maxSteps s =
      let gOut := greedyDecode H greedyChoice s
      if gOut.residualSyndrome = 0 then
        ⟨gOut.actions, gOut.residualSyndrome, [], gOut.actions, gOut.residualSyndrome, 0⟩
      else
        let rlOut := rlLoop H policy maxSteps gOut.residualSyndrome
        ⟨gOut.actions, gOut.residualSyndrome, rlOut.actions,
          gOut.actions ++ rlOut.actions, rlOut.finalSyndrome, rlOut.stepsUsed⟩ := by rfl

/-- The combined action list of `rlOnGreedyDecode` is the concatenation of `greedyActions` and
`rlActions`. -/
@[simp]
theorem rlOnGreedyDecode_actions_eq (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (s : σ → F) :
    (rlOnGreedyDecode H greedyChoice policy maxSteps s).actions =
      (rlOnGreedyDecode H greedyChoice policy maxSteps s).greedyActions ++
        (rlOnGreedyDecode H greedyChoice policy maxSteps s).rlActions := by
  dsimp [rlOnGreedyDecode]; split_ifs <;> simp

/-- The residual syndrome recorded by `rlOnGreedyDecode` agrees with that of `greedyDecode`. -/
@[simp]
theorem rlOnGreedyDecode_residualSyndrome_eq (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (s : σ → F) :
    (rlOnGreedyDecode H greedyChoice policy maxSteps s).residualSyndrome =
      (greedyDecode H greedyChoice s).residualSyndrome := by
  dsimp [rlOnGreedyDecode]; split_ifs <;> rfl

/-- The number of RL steps used by `rlOnGreedyDecode` equals the length of `rlActions` and is at
most `maxSteps`. -/
theorem rlOnGreedyDecode_rlStepsUsed_le (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (s : σ → F) :
    (rlOnGreedyDecode H greedyChoice policy maxSteps s).rlStepsUsed ≤ maxSteps := by
  dsimp [rlOnGreedyDecode]; split_ifs
  · exact Nat.zero_le _
  · exact rlLoop_stepsUsed_le H policy maxSteps _

/-- Zero-latency greedy fast-path: whenever the greedy stage resolves the syndrome
($\mathbf{s}_{\mathrm{res}} = 0$), `rlOnGreedyDecode` returns the greedy correction list with `0`
RL steps and final syndrome `0`. -/
theorem rlOnGreedyDecode_of_greedy_residualSyndrome_eq_zero (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) {s : σ → F}
    (hres : (greedyDecode H greedyChoice s).residualSyndrome = 0) :
    (rlOnGreedyDecode H greedyChoice policy maxSteps s).actions =
        (greedyDecode H greedyChoice s).actions ∧
      (rlOnGreedyDecode H greedyChoice policy maxSteps s).rlActions = [] ∧
      (rlOnGreedyDecode H greedyChoice policy maxSteps s).rlStepsUsed = 0 ∧
      (rlOnGreedyDecode H greedyChoice policy maxSteps s).finalSyndrome = 0 := by
  simp [rlOnGreedyDecode, hres]

/-- The final syndrome of `rlOnGreedyDecode` equals the result of applying the combined action
sequence to the initial syndrome `s`. -/
theorem rlOnGreedyDecode_finalSyndrome_eq_applyActionList (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (s : σ → F) :
    (rlOnGreedyDecode H greedyChoice policy maxSteps s).finalSyndrome =
      applyActionList H s (rlOnGreedyDecode H greedyChoice policy maxSteps s).actions := by
  dsimp [rlOnGreedyDecode]; split_ifs with hres
  · exact greedyDecode_residualSyndrome_eq_applyActionList H greedyChoice s
  · rw [applyActionList_append, ← greedyDecode_residualSyndrome_eq_applyActionList,
      ← rlLoop_finalSyndrome_eq_applyActionList]

/-- The final syndrome of `rlOnGreedyDecode` equals the input syndrome `s` plus the syndrome of
the total accumulated correction vector. -/
theorem rlOnGreedyDecode_finalSyndrome_eq (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (s : σ → F) :
    (rlOnGreedyDecode H greedyChoice policy maxSteps s).finalSyndrome =
      s + syndrome H
        (actionsToCorrection (rlOnGreedyDecode H greedyChoice policy maxSteps s).actions) := by
  rw [rlOnGreedyDecode_finalSyndrome_eq_applyActionList, applyActionList_eq_add_syndrome]

/-- On input `s = syndrome H e` arising from a physical error `e`, the final syndrome of
`rlOnGreedyDecode` is the syndrome of `e + actionsToCorrection out.actions`. -/
theorem rlOnGreedyDecode_syndrome (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (e : ι → F) :
    (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).finalSyndrome =
      syndrome H (e + actionsToCorrection
        (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions) := by
  rw [rlOnGreedyDecode_finalSyndrome_eq, syndrome_add]

/-- If the initial syndrome `s` is locally trapped for the greedy decoder, `rlOnGreedyDecode`
passes `s` directly to `rlLoop` without applying any greedy actions. -/
theorem rlOnGreedyDecode_of_isLocallyTrappedSyndrome (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) {s : σ → F}
    (htrap : IsLocallyTrappedSyndrome H s) :
    (rlOnGreedyDecode H greedyChoice policy maxSteps s).actions =
        (rlLoop H policy maxSteps s).actions ∧
      (rlOnGreedyDecode H greedyChoice policy maxSteps s).finalSyndrome =
        (rlLoop H policy maxSteps s).finalSyndrome ∧
      (rlOnGreedyDecode H greedyChoice policy maxSteps s).rlStepsUsed =
        (rlLoop H policy maxSteps s).stepsUsed := by
  have hg := greedyDecode_of_isLocallyTrappedSyndrome H greedyChoice htrap
  have hs0 : s ≠ 0 := htrap.1
  simp [rlOnGreedyDecode, hg, hs0]

end RLOnGreedy

/-! ### Exact Error Recovery Below Minimum Distance -/

/-- Exact error cancellation theorem: if `rlOnGreedyDecode` on `syndrome H e` reaches the zero
syndrome and the residual error `e + actionsToCorrection out.actions` has Hamming weight strictly
smaller than the minimum Hamming distance of $\ker H$, then the residual error vanishes identically
and the accumulated correction equals `-e`. -/
theorem rlOnGreedyDecode_eq_neg_of_lt_hammingMinDist
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [CommRing F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (e : ι → F)
    (hfinal : (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).finalSyndrome = 0)
    (hwt : hammingNorm (e + actionsToCorrection
        (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions) <
      Set.hammingMinDist (LinearMap.ker H.mulVecLin : Set (ι → F))) :
    e + actionsToCorrection
        (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions = 0 ∧
      actionsToCorrection
        (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions = -e := by
  set c := actionsToCorrection
    (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions
  have hsynd : syndrome H (e + c) = 0 := by
    rw [← rlOnGreedyDecode_syndrome H greedyChoice policy maxSteps e, hfinal]
  have hmem : e + c ∈ (LinearMap.ker H.mulVecLin : Set (ι → F)) :=
    (syndrome_eq_zero_iff_mem_ker H (e + c)).mp hsynd
  have hzero : e + c = 0 := by
    by_contra hne
    have hle := Set.hammingMinDist_le_hammingNorm (LinearMap.ker H.mulVecLin).zero_mem hmem hne
    exact not_lt_of_ge hle hwt
  refine ⟨hzero, ?_⟩
  exact eq_neg_of_add_eq_zero_right hzero

/-- Sufficient condition for exact error recovery in terms of the initial error weight and the
number of decoder actions: if `hammingNorm e + out.actions.length` is strictly below the minimum
distance of $\ker H$ and `out.finalSyndrome = 0`, then `actionsToCorrection out.actions = -e`. -/
theorem rlOnGreedyDecode_eq_neg_of_hammingNorm_add_length_lt
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [CommRing F] [DecidableEq F]
    (H : Matrix σ ι F) (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (e : ι → F)
    (hfinal : (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).finalSyndrome = 0)
    (hlen : hammingNorm e +
        (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions.length <
      Set.hammingMinDist (LinearMap.ker H.mulVecLin : Set (ι → F))) :
    actionsToCorrection
      (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions = -e := by
  refine (rlOnGreedyDecode_eq_neg_of_lt_hammingMinDist H greedyChoice policy maxSteps e
    hfinal ?_).2
  have h1 := TauCeti.hammingNorm_add_le e
    (actionsToCorrection (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions)
  have h2 := hammingNorm_actionsToCorrection_le
    (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions
  omega

/-! ### Sparse Terminal Reward and Shaped Episode Reward -/

/-- The sparse terminal reward indicator for reinforcement learning syndrome decoding: the agent
receives reward `1` upon reaching the terminal zero-syndrome state and `0` otherwise. -/
def sparseTerminalReward [Fintype σ] [Zero F] [DecidableEq F]
    (state : σ → F) : ℝ :=
  if state = 0 then 1 else 0

/-- Defining equation for `sparseTerminalReward`. -/
theorem sparseTerminalReward_def [Fintype σ] [Zero F] [DecidableEq F]
    (state : σ → F) :
    sparseTerminalReward state = if state = 0 then 1 else 0 := by rfl

@[simp]
theorem sparseTerminalReward_zero [Fintype σ] [Zero F] [DecidableEq F] :
    sparseTerminalReward (0 : σ → F) = 1 := by simp [sparseTerminalReward]

theorem sparseTerminalReward_of_ne_zero [Fintype σ] [Zero F] [DecidableEq F]
    {state : σ → F} (h : state ≠ 0) :
    sparseTerminalReward state = 0 := by simp [sparseTerminalReward, h]

/-- The sparse terminal reward equals `1` if and only if the syndrome is zero. -/
@[simp]
theorem sparseTerminalReward_eq_one_iff [Fintype σ] [Zero F] [DecidableEq F]
    (state : σ → F) :
    sparseTerminalReward state = 1 ↔ state = 0 := by
  unfold sparseTerminalReward
  split_ifs with h <;> simp [h]

/-- The sparse terminal reward is always nonnegative. -/
theorem sparseTerminalReward_nonneg [Fintype σ] [Zero F] [DecidableEq F]
    (state : σ → F) :
    0 ≤ sparseTerminalReward state := by
  unfold sparseTerminalReward
  split_ifs <;> norm_num

/-- Shaped episode reward combining the sparse terminal reward with a per-step penalty
`stepPenalty` discouraging overly long correction sequences and a terminal `failurePenalty` when
the step limit is exceeded with a nonzero residual syndrome. -/
def shapedEpisodeReward [Fintype σ] [Zero F] [DecidableEq F]
    (stepPenalty failurePenalty : ℝ) (stepsUsed : ℕ) (finalState : σ → F) : ℝ :=
  sparseTerminalReward finalState - stepPenalty * (stepsUsed : ℝ) -
    if finalState = 0 then 0 else failurePenalty

/-- Defining equation for `shapedEpisodeReward`. -/
theorem shapedEpisodeReward_def [Fintype σ] [Zero F] [DecidableEq F]
    (stepPenalty failurePenalty : ℝ) (stepsUsed : ℕ) (finalState : σ → F) :
    shapedEpisodeReward stepPenalty failurePenalty stepsUsed finalState =
      sparseTerminalReward finalState - stepPenalty * (stepsUsed : ℝ) -
        if finalState = 0 then 0 else failurePenalty := by rfl

/-- With zero step and failure penalties, `shapedEpisodeReward` reduces to
`sparseTerminalReward`. -/
@[simp]
theorem shapedEpisodeReward_zero_penalties [Fintype σ] [Zero F] [DecidableEq F]
    (stepsUsed : ℕ) (finalState : σ → F) :
    shapedEpisodeReward 0 0 stepsUsed finalState = sparseTerminalReward finalState := by
  simp [shapedEpisodeReward]

/-- On successful syndrome resolution (`finalState = 0`), `shapedEpisodeReward` equals
`1 - stepPenalty * stepsUsed`. -/
theorem shapedEpisodeReward_of_eq_zero [Fintype σ] [Zero F] [DecidableEq F]
    (stepPenalty failurePenalty : ℝ) (stepsUsed : ℕ) {finalState : σ → F} (h : finalState = 0) :
    shapedEpisodeReward stepPenalty failurePenalty stepsUsed finalState =
      1 - stepPenalty * (stepsUsed : ℝ) := by simp [shapedEpisodeReward, h]

/-- On an unresolved final syndrome (`finalState ≠ 0`), `shapedEpisodeReward` equals
`- stepPenalty * stepsUsed - failurePenalty`. -/
theorem shapedEpisodeReward_of_ne_zero [Fintype σ] [Zero F] [DecidableEq F]
    (stepPenalty failurePenalty : ℝ) (stepsUsed : ℕ) {finalState : σ → F} (h : finalState ≠ 0) :
    shapedEpisodeReward stepPenalty failurePenalty stepsUsed finalState =
      -stepPenalty * (stepsUsed : ℝ) - failurePenalty := by
  simp [shapedEpisodeReward, sparseTerminalReward, h]

/-! ### Syndrome-Clearance and Exact Block-Recovery Dominance -/

section FailureRates
variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Semiring F] [DecidableEq F]

/-- Predicate indicating that the classical greedy decoder clears syndrome `s` to zero. -/
def greedyClearsSyndrome (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (s : σ → F) : Prop :=
  (greedyDecode H greedyChoice s).residualSyndrome = 0

/-- Unfolding characterization of `greedyClearsSyndrome`. -/
theorem greedyClearsSyndrome_iff (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (s : σ → F) :
    greedyClearsSyndrome H greedyChoice s ↔ (greedyDecode H greedyChoice s).residualSyndrome = 0 :=
  Iff.rfl

/-- Predicate indicating that the two-stage RL-on-Greedy decoder clears syndrome `s` to zero. -/
def rlOnGreedyClearsSyndrome (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (s : σ → F) : Prop :=
  (rlOnGreedyDecode H greedyChoice policy maxSteps s).finalSyndrome = 0

instance instDecidableGreedyClearsSyndrome (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (s : σ → F) :
    Decidable (greedyClearsSyndrome H greedyChoice s) :=
  inferInstanceAs (Decidable ((greedyDecode H greedyChoice s).residualSyndrome = 0))

instance instDecidableRlOnGreedyClearsSyndrome (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (s : σ → F) :
    Decidable (rlOnGreedyClearsSyndrome H greedyChoice policy maxSteps s) :=
  inferInstanceAs
    (Decidable ((rlOnGreedyDecode H greedyChoice policy maxSteps s).finalSyndrome = 0))

/-- Every syndrome cleared to zero by `greedyDecode` is also cleared to zero by
`rlOnGreedyDecode`. -/
theorem greedyClearsSyndrome_imp_rlOnGreedyClearsSyndrome (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) {s : σ → F}
    (h : greedyClearsSyndrome H greedyChoice s) :
    rlOnGreedyClearsSyndrome H greedyChoice policy maxSteps s :=
  (rlOnGreedyDecode_of_greedy_residualSyndrome_eq_zero H greedyChoice policy maxSteps h).2.2.2

/-- Exact block error recovery predicate for `greedyDecode`: the residual error
`e + actionsToCorrection (greedyDecode H greedyChoice (syndrome H e)).actions` vanishes. -/
def greedyRecoversError (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (e : ι → F) : Prop :=
  e + actionsToCorrection (greedyDecode H greedyChoice (syndrome H e)).actions = 0

/-- Exact block error recovery predicate for `rlOnGreedyDecode`: the residual error
`e + actionsToCorrection (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions`
vanishes. -/
def rlOnGreedyRecoversError (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (e : ι → F) : Prop :=
  e + actionsToCorrection
    (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions = 0

/-- Unfolding characterization of `rlOnGreedyRecoversError`. -/
theorem rlOnGreedyRecoversError_iff (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (e : ι → F) :
    rlOnGreedyRecoversError H greedyChoice policy maxSteps e ↔
      e + actionsToCorrection
        (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions = 0 :=
  Iff.rfl

instance instDecidableGreedyRecoversError (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (e : ι → F) :
    Decidable (greedyRecoversError H greedyChoice e) :=
  inferInstanceAs
    (Decidable (e + actionsToCorrection (greedyDecode H greedyChoice (syndrome H e)).actions = 0))

instance instDecidableRlOnGreedyRecoversError (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (e : ι → F) :
    Decidable (rlOnGreedyRecoversError H greedyChoice policy maxSteps e) :=
  inferInstanceAs (Decidable (e + actionsToCorrection
    (rlOnGreedyDecode H greedyChoice policy maxSteps (syndrome H e)).actions = 0))

/-- Exact block recovery by `greedyDecode` implies syndrome clearance (`residualSyndrome = 0`). -/
theorem greedyRecoversError_imp_greedyClearsSyndrome (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) {e : ι → F}
    (h : greedyRecoversError H greedyChoice e) :
    greedyClearsSyndrome H greedyChoice (syndrome H e) := by
  rw [greedyClearsSyndrome, greedyDecode_syndrome, h, syndrome_zero]

/-- Every physical error pattern `e` recovered exactly by `greedyDecode` is also recovered exactly
by `rlOnGreedyDecode` for any RL policy and any step budget. -/
theorem greedyRecoversError_imp_rlOnGreedyRecoversError (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) {e : ι → F}
    (h : greedyRecoversError H greedyChoice e) :
    rlOnGreedyRecoversError H greedyChoice policy maxSteps e := by
  have hclear := greedyRecoversError_imp_greedyClearsSyndrome H greedyChoice h
  have hact :=
    (rlOnGreedyDecode_of_greedy_residualSyndrome_eq_zero H greedyChoice policy maxSteps hclear).1
  rw [rlOnGreedyRecoversError, hact]
  exact h

/-- The sparse terminal reward achieved by `rlOnGreedyDecode` is always at least that achieved by
`greedyDecode` alone. -/
theorem sparseTerminalReward_greedy_le_rlOnGreedy (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (s : σ → F) :
    sparseTerminalReward (greedyDecode H greedyChoice s).residualSyndrome ≤
      sparseTerminalReward (rlOnGreedyDecode H greedyChoice policy maxSteps s).finalSyndrome := by
  by_cases h : (greedyDecode H greedyChoice s).residualSyndrome = 0
  · have hrl := greedyClearsSyndrome_imp_rlOnGreedyClearsSyndrome H greedyChoice policy maxSteps h
    rw [rlOnGreedyClearsSyndrome] at hrl
    simp [sparseTerminalReward, h, hrl]
  · rw [sparseTerminalReward_of_ne_zero h]
    exact sparseTerminalReward_nonneg _

section FiniteFieldRates
variable [Fintype F]

/-- Unresolved-syndrome failure rate of `greedyDecode` under error weights `w : (ι → F) → ℝ`. -/
@[irreducible] noncomputable def greedySyndromeFailureRate (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (w : (ι → F) → ℝ) : ℝ :=
  ∑ e : ι → F, if greedyClearsSyndrome H greedyChoice (syndrome H e) then 0 else w e

/-- Defining equation for `greedySyndromeFailureRate`. -/
theorem greedySyndromeFailureRate_def (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (w : (ι → F) → ℝ) :
    greedySyndromeFailureRate H greedyChoice w =
      ∑ e : ι → F, if greedyClearsSyndrome H greedyChoice (syndrome H e) then 0 else w e := by
  unfold greedySyndromeFailureRate; rfl

/-- Unresolved-syndrome failure rate of `rlOnGreedyDecode` under error weights `w : (ι → F) → ℝ`. -/
@[irreducible] noncomputable def rlOnGreedySyndromeFailureRate (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (w : (ι → F) → ℝ) : ℝ :=
  ∑ e : ι → F,
    if rlOnGreedyClearsSyndrome H greedyChoice policy maxSteps (syndrome H e) then 0 else w e

/-- Defining equation for `rlOnGreedySyndromeFailureRate`. -/
theorem rlOnGreedySyndromeFailureRate_def (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (w : (ι → F) → ℝ) :
    rlOnGreedySyndromeFailureRate H greedyChoice policy maxSteps w =
      ∑ e : ι → F,
        if rlOnGreedyClearsSyndrome H greedyChoice policy maxSteps (syndrome H e) then 0
        else w e := by
  unfold rlOnGreedySyndromeFailureRate; rfl

/-- Under any nonnegative weight `w`, the syndrome failure rate of `rlOnGreedyDecode` never exceeds
that of `greedyDecode`. -/
theorem rlOnGreedySyndromeFailureRate_le_greedySyndromeFailureRate (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ)
    {w : (ι → F) → ℝ} (hw : ∀ e, 0 ≤ w e) :
    rlOnGreedySyndromeFailureRate H greedyChoice policy maxSteps w ≤
      greedySyndromeFailureRate H greedyChoice w := by
  rw [rlOnGreedySyndromeFailureRate_def, greedySyndromeFailureRate_def]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases hg : greedyClearsSyndrome H greedyChoice (syndrome H e)
  · have hrl := greedyClearsSyndrome_imp_rlOnGreedyClearsSyndrome H greedyChoice policy maxSteps hg
    simp [hg, hrl]
  · split_ifs
    · exact hw e
    · exact le_rfl

/-- Exact block-error failure rate of `greedyDecode` (`e + c_G ≠ 0`, counting both unresolved
syndromes and undetected nonzero codeword errors) under error weights `w : (ι → F) → ℝ`. -/
@[irreducible] noncomputable def greedyBlockFailureRate (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (w : (ι → F) → ℝ) : ℝ :=
  ∑ e : ι → F, if greedyRecoversError H greedyChoice e then 0 else w e

/-- Defining equation for `greedyBlockFailureRate`. -/
theorem greedyBlockFailureRate_def (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F)) (w : (ι → F) → ℝ) :
    greedyBlockFailureRate H greedyChoice w =
      ∑ e : ι → F, if greedyRecoversError H greedyChoice e then 0 else w e := by
  unfold greedyBlockFailureRate; rfl

/-- Exact block-error failure rate of `rlOnGreedyDecode` (`e + c_RL ≠ 0`, counting both unresolved
syndromes and undetected nonzero codeword errors) under error weights `w : (ι → F) → ℝ`. -/
@[irreducible] noncomputable def rlOnGreedyBlockFailureRate (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (w : (ι → F) → ℝ) : ℝ :=
  ∑ e : ι → F, if rlOnGreedyRecoversError H greedyChoice policy maxSteps e then 0 else w e

/-- Defining equation for `rlOnGreedyBlockFailureRate`. -/
theorem rlOnGreedyBlockFailureRate_def (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ) (w : (ι → F) → ℝ) :
    rlOnGreedyBlockFailureRate H greedyChoice policy maxSteps w =
      ∑ e : ι → F, if rlOnGreedyRecoversError H greedyChoice policy maxSteps e then 0 else w e := by
  unfold rlOnGreedyBlockFailureRate; rfl

/-- Under any nonnegative error distribution `w`, the exact block-error failure rate of
`rlOnGreedyDecode` never exceeds that of `greedyDecode`. -/
theorem rlOnGreedyBlockFailureRate_le_greedyBlockFailureRate (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ)
    {w : (ι → F) → ℝ} (hw : ∀ e, 0 ≤ w e) :
    rlOnGreedyBlockFailureRate H greedyChoice policy maxSteps w ≤
      greedyBlockFailureRate H greedyChoice w := by
  rw [rlOnGreedyBlockFailureRate_def, greedyBlockFailureRate_def]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases hg : greedyRecoversError H greedyChoice e
  · have hrl := greedyRecoversError_imp_rlOnGreedyRecoversError H greedyChoice policy maxSteps hg
    simp [hg, hrl]
  · split_ifs
    · exact hw e
    · exact le_rfl

/-- Strict block-error failure rate improvement: `rlOnGreedyBlockFailureRate` is strictly smaller
than `greedyBlockFailureRate` whenever at least one error pattern `e₀` with `0 < w e₀` fails exact
recovery under `greedyDecode` and is recovered exactly by `rlOnGreedyDecode`. -/
theorem rlOnGreedyBlockFailureRate_lt_greedyBlockFailureRate (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ)
    {w : (ι → F) → ℝ} (hw : ∀ e, 0 ≤ w e) {e₀ : ι → F} (he₀_pos : 0 < w e₀)
    (he₀_greedy : ¬greedyRecoversError H greedyChoice e₀)
    (he₀_rl : rlOnGreedyRecoversError H greedyChoice policy maxSteps e₀) :
    rlOnGreedyBlockFailureRate H greedyChoice policy maxSteps w <
      greedyBlockFailureRate H greedyChoice w := by
  rw [rlOnGreedyBlockFailureRate_def, greedyBlockFailureRate_def]
  refine Finset.sum_lt_sum (fun e _ => ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · by_cases hg : greedyRecoversError H greedyChoice e
    · have hrl := greedyRecoversError_imp_rlOnGreedyRecoversError H greedyChoice policy maxSteps hg
      simp [hg, hrl]
    · split_ifs
      · exact hw e
      · exact le_rfl
  · simp [he₀_greedy, he₀_rl, he₀_pos]

/-- Under the $q$-ary symmetric depolarizing noise model with $p \in [0, 1]$, the exact block-error
failure rate of `rlOnGreedyDecode` is at most that of `greedyDecode`. -/
theorem rlOnGreedyBlockFailureRate_depolarizing_le_greedyBlockFailureRate (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps M : ℕ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rlOnGreedyBlockFailureRate H greedyChoice policy maxSteps (depolarizingErrorProb M p) ≤
      greedyBlockFailureRate H greedyChoice (depolarizingErrorProb M p) :=
  rlOnGreedyBlockFailureRate_le_greedyBlockFailureRate H greedyChoice policy maxSteps
    (depolarizingErrorProb_nonneg M hp0 hp1)

/-- Under the $q$-ary symmetric depolarizing noise model with $p \in (0, 1)$ and $M > 0$, the exact
block-error failure rate of `rlOnGreedyDecode` is strictly smaller than that of `greedyDecode`
whenever the RL policy recovers at least one error pattern `e₀` that `greedyDecode` fails to
recover. -/
theorem rlOnGreedyBlockFailureRate_depolarizing_lt_greedyBlockFailureRate (H : Matrix σ ι F)
    (greedyChoice : (σ → F) → Option (SingleQuditAction ι F))
    (policy : (σ → F) → SingleQuditAction ι F) (maxSteps : ℕ)
    {M : ℕ} (hM : 0 < M) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {e₀ : ι → F}
    (he₀_greedy : ¬greedyRecoversError H greedyChoice e₀)
    (he₀_rl : rlOnGreedyRecoversError H greedyChoice policy maxSteps e₀) :
    rlOnGreedyBlockFailureRate H greedyChoice policy maxSteps (depolarizingErrorProb M p) <
      greedyBlockFailureRate H greedyChoice (depolarizingErrorProb M p) :=
  rlOnGreedyBlockFailureRate_lt_greedyBlockFailureRate H greedyChoice policy maxSteps
    (depolarizingErrorProb_nonneg M (le_of_lt hp0) (le_of_lt hp1))
    (depolarizingErrorProb_pos hM hp0 hp1 e₀) he₀_greedy he₀_rl

end FiniteFieldRates
end FailureRates

/-! ### Concrete Qutrit ($\mathbb{F}_3$) Non-Vacuity Witness -/

/-- Explicit $2 \times 2$ qutrit parity-check matrix
$H = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$ over $\mathbb{F}_3 = \mathrm{ZMod}\,3$ whose
columns have Hamming weight `2`. -/
def qutritWitnessH : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![1, 1], ![1, 2]]

/-- Explicit weight-2 qutrit error pattern
$\mathbf{e}_{\mathrm{trap}} = (2, 2)^T \in (\mathrm{ZMod}\,3)^2$ whose syndrome
$\mathbf{s} = (1, 0)^T$ is a nonzero local minimum of the greedy syndrome decoder. -/
def qutritTrapError : Fin 2 → ZMod 3 := ![2, 2]

/-- The qutrit trap error is a two-qutrit error pattern (`hammingNorm qutritTrapError = 2`). -/
@[simp]
theorem hammingNorm_qutritTrapError : hammingNorm qutritTrapError = 2 := by decide

/-- The syndrome of `qutritTrapError` under `qutritWitnessH` is `![1, 0]` of Hamming weight `1`. -/
@[simp]
theorem syndrome_qutritTrapError :
    syndrome qutritWitnessH qutritTrapError = ![1, 0] := by
  ext i
  fin_cases i <;> decide

/-- The syndrome of `qutritTrapError` is locally trapped: it is nonzero and no single-qutrit flip
over $\mathbb{F}_3$ strictly decreases its Hamming weight below `1`. -/
theorem isLocallyTrappedSyndrome_qutritTrapError :
    IsLocallyTrappedSyndrome qutritWitnessH (syndrome qutritWitnessH qutritTrapError) := by
  rw [IsLocallyTrappedSyndrome]
  refine ⟨?_, ?_⟩
  · intro h
    have h0 : syndrome qutritWitnessH qutritTrapError 0 = 0 := congrFun h 0
    revert h0
    decide
  · rintro ⟨j, d⟩
    fin_cases j <;> fin_cases d <;> decide

/-- Because `syndrome qutritWitnessH qutritTrapError` is locally trapped, `greedyDecode` with any
choice rule fails both syndrome clearance and exact block recovery on `qutritTrapError`. -/
theorem not_greedyClearsSyndrome_qutritTrapError
    (greedyChoice : (Fin 2 → ZMod 3) → Option (SingleQuditAction (Fin 2) (ZMod 3))) :
    ¬greedyClearsSyndrome qutritWitnessH greedyChoice
      (syndrome qutritWitnessH qutritTrapError) := by
  rw [greedyClearsSyndrome,
    greedyDecode_of_isLocallyTrappedSyndrome qutritWitnessH greedyChoice
      isLocallyTrappedSyndrome_qutritTrapError]
  exact isLocallyTrappedSyndrome_qutritTrapError.1

/-- `greedyDecode` fails exact block error recovery on `qutritTrapError`. -/
theorem not_greedyRecoversError_qutritTrapError
    (greedyChoice : (Fin 2 → ZMod 3) → Option (SingleQuditAction (Fin 2) (ZMod 3))) :
    ¬greedyRecoversError qutritWitnessH greedyChoice qutritTrapError :=
  fun hrec ↦ not_greedyClearsSyndrome_qutritTrapError greedyChoice
    (greedyRecoversError_imp_greedyClearsSyndrome qutritWitnessH greedyChoice hrec)

/-- Explicit qutrit RL policy $\pi^*$ that resolves the locally trapped syndrome `![1, 0]` in two
single-qutrit $X$ flips: first `qutritXFlip 0` (transitioning `![1, 0]` to `![2, 1]`), followed by
`qutritXFlip 1` (transitioning `![2, 1]` to `![0, 0] = 0`). -/
def qutritWitnessPolicy (s : Fin 2 → ZMod 3) : SingleQuditAction (Fin 2) (ZMod 3) :=
  if s = ![1, 0] then qutritXFlip 0 else qutritXFlip 1

/-- On `qutritTrapError`, `rlOnGreedyDecode` uses `2` RL steps, clears the syndrome to `0`, and
recovers the exact error (`qutritTrapError + actionsToCorrection out.actions = 0`). -/
theorem rlOnGreedyDecode_qutritTrapError_exact_recovery
    (greedyChoice : (Fin 2 → ZMod 3) → Option (SingleQuditAction (Fin 2) (ZMod 3))) :
    let out := rlOnGreedyDecode qutritWitnessH greedyChoice qutritWitnessPolicy 2
      (syndrome qutritWitnessH qutritTrapError)
    out.rlStepsUsed = 2 ∧ out.finalSyndrome = 0 ∧
      rlOnGreedyRecoversError qutritWitnessH greedyChoice qutritWitnessPolicy 2
        qutritTrapError := by
  dsimp only [rlOnGreedyRecoversError]
  have htrap := rlOnGreedyDecode_of_isLocallyTrappedSyndrome qutritWitnessH greedyChoice
    qutritWitnessPolicy 2 isLocallyTrappedSyndrome_qutritTrapError
  rw [htrap.2.2, htrap.2.1, htrap.1]
  decide

/-- Under the normalized ternary error channel on $(\mathrm{ZMod}\,3)^2$ (`M = 2 = |ZMod 3| - 1`,
whose probabilities sum to `1`) for any physical error rate $p \in (0, 1)$, `rlOnGreedyDecode`
achieves a strictly lower exact block-error failure rate than `greedyDecode` on `qutritWitnessH`. -/
theorem qutritWitness_rlOnGreedyBlockFailureRate_lt
    (greedyChoice : (Fin 2 → ZMod 3) → Option (SingleQuditAction (Fin 2) (ZMod 3)))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑ e : Fin 2 → ZMod 3, depolarizingErrorProb 2 p e) = 1 ∧
      rlOnGreedyBlockFailureRate qutritWitnessH greedyChoice qutritWitnessPolicy 2
          (depolarizingErrorProb 2 p) <
        greedyBlockFailureRate qutritWitnessH greedyChoice (depolarizingErrorProb 2 p) :=
  ⟨by simpa using sum_depolarizingErrorProb_eq_one (ι := Fin 2) (F := ZMod 3) (by decide) p,
   rlOnGreedyBlockFailureRate_depolarizing_lt_greedyBlockFailureRate qutritWitnessH greedyChoice
    qutritWitnessPolicy 2 (by decide) hp0 hp1
    (not_greedyRecoversError_qutritTrapError greedyChoice)
    (rlOnGreedyDecode_qutritTrapError_exact_recovery greedyChoice).2.2⟩

end Papers.arxiv_2506_03397
