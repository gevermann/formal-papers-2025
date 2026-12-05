module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Srivastava, Victor Jimenez-Fernandez,
   Louis Cattafesta, Scott Dawson, "Operator theoretic causality analysis of fluid flows using
   linearized dynamics", arXiv:2506.08118 (v3), https://arxiv.org/abs/2506.08118. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Optimization.Control.Controllability.Gramian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2506_08118.GlobalAndGranger

/-!
# Controllability, Observability, Gramians, and Couette Flow Linearized Dynamics

Formalization of Section 3.4 (`sec:bt`: connection between vanishing global causality
$M(\alpha)_{ij} = 0$, row/column rank deficiency of Kalman controllability/observability matrices,
unreachability, unobservability, and singularity of discrete/continuous/infinite controllability
and observability Gramians), Section 4 (`sec:causal-inference`: DMD operator recovery on exact
trajectory snapshots and three-mode examples), and Section 5 (`sec:resultsCouette`: linearized
planar Couette flow velocity-vorticity operator structure, lower block-triangular decoupling of
$\eta \to v$, and lift-up coupling $v \to \eta$) from `arXiv:2506.08118v3`.

## Main declarations

- `Papers.arxiv_2506_08118.controllabilityMatrix_row_eq_zero_of_globalCausalityMatrix_eq_zero`:
  if $M(\alpha)_{ij} = 0$ and the input matrix $\mathsfbi{B}$ acts solely on mode $j$, then the
  $i$-th row of the Kalman controllability matrix vanishes identically.
- `Papers.arxiv_2506_08118.not_isControllable_of_globalCausalityMatrix_eq_zero`:
  consequent loss of controllability (`¬ IsControllable A B`) and singularity of both discrete and
  continuous controllability Gramians.
- `Papers.arxiv_2506_08118.observabilityMatrix_col_eq_zero_of_globalCausalityMatrix_eq_zero`:
  if $M(\alpha)_{ij} = 0$ and measurements $\mathsfbi{C}$ observe solely mode $i$, then the
  $j$-th column of the Kalman observability matrix vanishes identically.
- `Papers.arxiv_2506_08118.not_isObservable_of_globalCausalityMatrix_eq_zero`:
  consequent loss of observability (`¬ IsObservable A C`) and singularity of discrete and
  continuous observability Gramians.
- `Papers.arxiv_2506_08118.dmdOperator_eq_of_exact_snapshots`: exact recovery
  $\mathsfbi{A}_{\mathrm{DMD}} = \exp(\Delta t\,\mathsfbi{A})$ when $\mathsfbi{X}_2 =
  \exp(\Delta t\,\mathsfbi{A})\mathsfbi{X}_1$ and $\mathsfbi{X}_1$ has full row rank.
- `Papers.arxiv_2506_08118.dmdExampleOne_globalCausalityMatrix_upperTriangular`: upper
  triangularity of $\mathsfbi{M}(\alpha)$ for the Section 4 first $3\times 3$ system
  $\mathsfbi{A}^{(1)}$.
- `Papers.arxiv_2506_08118.dmdExampleTwo_indirect_globalCausality`: emergence of nonzero
  indirect entries $M_{21} > 0$ and $M_{32} > 0$ despite $A^{(2)}_{21} = A^{(2)}_{32} = 0$
  for the Section 4 second $3\times 3$ system $\mathsfbi{A}^{(2)}$.
- `Papers.arxiv_2506_08118.couetteDiscreteOperator_offBlock_eq_zero`: exact vanishing of the
  $\eta \to v$ global and delayed causal block in the linearized Orr–Sommerfeld/Squire Couette
  system (`sec:resultsCouette`, `eq:chan`, `eq:Adchan`).

## Source correspondence

- `sec:bt` (`main.tex`): Kalman controllability and observability matrices, Gramian singularity,
  and balanced-coordinates diagonalizability.
- `sec:causal-inference` (`eq:DMD`–`eq:exampleA`, `main.tex`): DMD least-squares operator and
  Section 4 upper-triangular vs feedback $3\times 3$ systems.
- `sec:resultsCouette` (`eq:chan`–`eq:Adchan`, `main.tex`): linearized planar Couette flow
  $(v,\eta)$ block-triangular structure, absence of $\eta \to v$ causality, and lift-up coupling
  $v \to \eta$.
-/

namespace Papers.arxiv_2506_08118

open Matrix NormedSpace
open scoped ENNReal

public section

/-- Section 3.4 (`sec:bt`): if $M(\alpha)_{ij} = 0$ for $\alpha > \rho(|\mathsfbi{A}|)$ and the
control input matrix $\mathsfbi{B}$ acts solely on mode $j$ (all rows $l \neq j$ vanish), then for
every $k \in \mathbb{N}$ the $i$-th row of $\mathsfbi{A}^k \mathsfbi{B}$ is identically zero. -/
theorem pow_mul_row_eq_zero_of_globalCausalityMatrix_eq_zero {n m : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {r : ℝ}
    (hr : spectralRadius ℂ ((entrywiseAbs A).map Complex.ofReal) < ENNReal.ofReal r)
    {i j : n} (hM : globalCausalityMatrix A r i j = 0)
    (hB : ∀ l : n, l ≠ j → ∀ s : m, B l s = 0) (k : ℕ) (s : m) :
    (A ^ k * B) i s = 0 := by
  have hpow : (A ^ k) i j = 0 := pow_eq_zero_of_globalCausalityMatrix_eq_zero A hr hM k
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hlj : l = j
  · subst hlj
    rw [hpow, zero_mul]
  · rw [hB l hlj s, mul_zero]

/-- Section 3.4 (`sec:bt`): if $M(\alpha)_{ij} = 0$ and the control input acts solely on mode $j$,
then the entire $i$-th row of the Kalman controllability matrix
$\mathcal{C} = [\mathsfbi{B}, \mathsfbi{A}\mathsfbi{B}, \dots, \mathsfbi{A}^{n-1}\mathsfbi{B}]$
vanishes. -/
theorem controllabilityMatrix_row_eq_zero_of_globalCausalityMatrix_eq_zero {n m : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {r : ℝ}
    (hr : spectralRadius ℂ ((entrywiseAbs A).map Complex.ofReal) < ENNReal.ofReal r)
    {i j : n} (hM : globalCausalityMatrix A r i j = 0)
    (hB : ∀ l : n, l ≠ j → ∀ s : m, B l s = 0)
    (p : Fin (Fintype.card n) × m) :
    A.controllabilityMatrix B i p = 0 := by
  rw [Matrix.controllabilityMatrix_apply]
  exact pow_mul_row_eq_zero_of_globalCausalityMatrix_eq_zero A B hr hM hB p.1 p.2

/-- Section 3.4 (`sec:bt`): under the hypotheses above, every vector in the reachable subspace
has zero $i$-th coordinate, so the system $(\mathsfbi{A}, \mathsfbi{B})$ is not controllable
($\neg \mathrm{IsControllable}(\mathsfbi{A}, \mathsfbi{B})$), its controllability rank is
strictly less than $|n|$ (for $|n| \ge 1$), and its discrete, continuous-time, and infinite
controllability Gramians are all singular (not positive definite). -/
theorem not_isControllable_of_globalCausalityMatrix_eq_zero {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {r : ℝ}
    (hr : spectralRadius ℂ ((entrywiseAbs A).map Complex.ofReal) < ENNReal.ofReal r)
    {i j : n} (hM : globalCausalityMatrix A r i j = 0)
    (hB : ∀ l : n, l ≠ j → ∀ s : m, B l s = 0) :
    ¬ A.IsControllable B ∧
      A.controllabilityRank B < Fintype.card n ∧
      (∀ N : ℕ, ¬ (Matrix.controllabilityGramian A B N).PosDef) ∧
      (∀ t : ℝ, 0 < t → ¬ (Matrix.continuousControllabilityGramian A B t).PosDef) ∧
      (A.IsHurwitzStable → ¬ (Matrix.infiniteControllabilityGramian A B).PosDef) := by
  have hi_ne_zero : (Pi.single i (1 : ℝ) : n → ℝ) ≠ 0 := by
    intro h0
    have hval := congrFun h0 i
    simp at hval
  have hrow0 : ∀ p, A.controllabilityMatrix B i p = 0 :=
    controllabilityMatrix_row_eq_zero_of_globalCausalityMatrix_eq_zero A B hr hM hB
  have hnot_mem : (Pi.single i (1 : ℝ) : n → ℝ) ∉ A.controllabilitySubspace B := by
    rw [Matrix.mem_controllabilitySubspace_iff]
    rintro ⟨u, hu⟩
    have hval := congrFun hu i
    have hmul0 : (A.controllabilityMatrix B *ᵥ u) i = 0 := by
      simp [Matrix.mulVec, dotProduct, -Matrix.controllabilityMatrix_apply, hrow0]
    rw [hmul0] at hval
    simp at hval
  have hsub_ne_top : A.controllabilitySubspace B ≠ ⊤ := by
    intro htop
    have : (Pi.single i (1 : ℝ) : n → ℝ) ∈ A.controllabilitySubspace B := by
      rw [htop]
      trivial
    exact hnot_mem this
  have hnot_ctrl : ¬ A.IsControllable B := by
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_card_iff_subspace_eq_top A B]
    exact hsub_ne_top
  have hrank_lt : A.controllabilityRank B < Fintype.card n := by
    have hle := Matrix.controllabilityRank_le A B
    have hne : A.controllabilityRank B ≠ Fintype.card n := by
      intro hcard
      exact hnot_ctrl ((Matrix.controllabilityRank_eq_card_iff_isControllable A B).mp hcard)
    omega
  refine ⟨hnot_ctrl, hrank_lt, ?_, ?_, ?_⟩
  · intro N hpd
    have hreach : Matrix.reachableSubmoduleUpTo A B N = ⊤ :=
      (Matrix.posDef_controllabilityGramian_iff A B N).mp hpd
    have hctrl : A.IsControllable B := by
      rw [Matrix.isControllable_iff, ← Matrix.iSup_reachableSubmoduleUpTo]
      exact eq_top_iff.mpr (hreach ▸ le_iSup (fun k ↦ Matrix.reachableSubmoduleUpTo A B k) N)
    exact hnot_ctrl hctrl
  · intro t ht hpd
    exact hnot_ctrl ((Matrix.posDef_continuousControllabilityGramian_iff A B ht).mp hpd)
  · intro hA hpd
    exact hnot_ctrl ((hA.posDef_infiniteControllabilityGramian_iff B).mp hpd)

/-- Section 3.4 (`sec:bt`): if $M(\alpha)_{ij} = 0$ for $\alpha > \rho(|\mathsfbi{A}|)$ and
measurements $\mathsfbi{C}$ observe solely mode $i$ (all columns $l \neq i$ vanish), then for
every $k \in \mathbb{N}$ the $j$-th column of $\mathsfbi{C}\mathsfbi{A}^k$ vanishes. -/
theorem mul_pow_col_eq_zero_of_globalCausalityMatrix_eq_zero {n p : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℝ) (C : Matrix p n ℝ) {r : ℝ}
    (hr : spectralRadius ℂ ((entrywiseAbs A).map Complex.ofReal) < ENNReal.ofReal r)
    {i j : n} (hM : globalCausalityMatrix A r i j = 0)
    (hC : ∀ s : p, ∀ l : n, l ≠ i → C s l = 0) (k : ℕ) (s : p) :
    (C * A ^ k) s j = 0 := by
  have hpow : (A ^ k) i j = 0 := pow_eq_zero_of_globalCausalityMatrix_eq_zero A hr hM k
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hli : l = i
  · subst hli
    rw [hpow, mul_zero]
  · rw [hC s l hli, zero_mul]

/-- Section 3.4 (`sec:bt`): if $M(\alpha)_{ij} = 0$ and measurements observe solely mode $i$,
then the entire $j$-th column of the Kalman observability matrix $\mathcal{O}$ vanishes. -/
theorem observabilityMatrix_col_eq_zero_of_globalCausalityMatrix_eq_zero {n p : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℝ) (C : Matrix p n ℝ) {r : ℝ}
    (hr : spectralRadius ℂ ((entrywiseAbs A).map Complex.ofReal) < ENNReal.ofReal r)
    {i j : n} (hM : globalCausalityMatrix A r i j = 0)
    (hC : ∀ s : p, ∀ l : n, l ≠ i → C s l = 0)
    (q : Fin (Fintype.card n) × p) :
    A.observabilityMatrix C q j = 0 := by
  rw [Matrix.observabilityMatrix_apply]
  exact mul_pow_col_eq_zero_of_globalCausalityMatrix_eq_zero A C hr hM hC q.1 q.2

/-- Section 3.4 (`sec:bt`): under the hypotheses above, the basis vector $e_j$ lies in the
unobservable subspace, so mode $j$ is unobservable ($\neg \mathrm{IsObservable}(\mathsfbi{A},
\mathsfbi{C})$), observability rank is strictly less than $|n|$, and every discrete,
continuous-time, and infinite observability Gramian is singular (not positive definite). -/
theorem not_isObservable_of_globalCausalityMatrix_eq_zero {n p : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) {r : ℝ}
    (hr : spectralRadius ℂ ((entrywiseAbs A).map Complex.ofReal) < ENNReal.ofReal r)
    {i j : n} (hM : globalCausalityMatrix A r i j = 0)
    (hC : ∀ s : p, ∀ l : n, l ≠ i → C s l = 0) :
    (Pi.single j (1 : ℝ) : n → ℝ) ∈ A.unobservableSubmodule C ∧
      ¬ A.IsObservable C ∧
      A.observabilityRank C < Fintype.card n ∧
      (∀ N : ℕ, ¬ (Matrix.observabilityGramian A C N).PosDef) ∧
      (∀ t : ℝ, 0 < t → ¬ (Matrix.continuousControllabilityGramian Aᵀ Cᵀ t).PosDef) ∧
      (A.IsHurwitzStable → ¬ (Matrix.infiniteControllabilityGramian Aᵀ Cᵀ).PosDef) := by
  have hj_ne_zero : (Pi.single j (1 : ℝ) : n → ℝ) ≠ 0 := by
    intro h0
    have hval := congrFun h0 j
    simp at hval
  have hcol0 : ∀ k : ℕ, ∀ s : p, (C * A ^ k) s j = 0 :=
    mul_pow_col_eq_zero_of_globalCausalityMatrix_eq_zero A C hr hM hC
  have hmem : (Pi.single j (1 : ℝ) : n → ℝ) ∈ A.unobservableSubmodule C := by
    rw [Matrix.mem_unobservableSubmodule_iff]
    intro k
    ext s
    have hmul : ((C * A ^ k) *ᵥ (Pi.single j (1 : ℝ) : n → ℝ)) s = (C * A ^ k) s j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmul, hcol0 k s, Pi.zero_apply]
  have hnot_obs : ¬ A.IsObservable C := by
    rw [Matrix.isObservable_iff]
    intro hbot
    rw [hbot] at hmem
    exact hj_ne_zero hmem
  have hnot_ctrlT : ¬ Aᵀ.IsControllable Cᵀ := by
    rwa [← Matrix.isObservable_iff_isControllable_transpose]
  have hrank_lt : A.observabilityRank C < Fintype.card n := by
    have hle := Matrix.observabilityRank_le A C
    have hne : A.observabilityRank C ≠ Fintype.card n := by
      intro hcard
      exact hnot_obs ((Matrix.observabilityRank_eq_card_iff_isObservable A C).mp hcard)
    omega
  refine ⟨hmem, hnot_obs, hrank_lt, ?_, ?_, ?_⟩
  · intro N hpd
    have hbotN : Matrix.unobservableSubmoduleUpTo A C N = ⊥ :=
      (Matrix.posDef_observabilityGramian_iff A C N).mp hpd
    have hmemN : (Pi.single j (1 : ℝ) : n → ℝ) ∈ Matrix.unobservableSubmoduleUpTo A C N :=
      Matrix.unobservableSubmodule_le_unobservableSubmoduleUpTo A C N hmem
    rw [hbotN] at hmemN
    exact hj_ne_zero hmemN
  · intro t ht hpd
    exact hnot_ctrlT ((Matrix.posDef_continuousControllabilityGramian_iff Aᵀ Cᵀ ht).mp hpd)
  · intro hA hpd
    have hAT : Aᵀ.IsHurwitzStable := (Matrix.isHurwitzStable_transpose_iff A).mpr hA
    exact hnot_ctrlT ((hAT.posDef_infiniteControllabilityGramian_iff Cᵀ).mp hpd)

/-- Section 3.4 (`sec:bt`): existence of balancing/diagonalizable coordinates for any symmetric
matrix (such as a Gramian): a symmetric real matrix is diagonalized by an orthogonal matrix
$U \in \mathrm{O}(n)$. -/
theorem gramian_diagonalization {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) (hW : W.IsSymm) :
    ∃ (U : Matrix.unitaryGroup n ℝ) (d : n → ℝ),
      (U : Matrix n n ℝ)ᴴ * W * (U : Matrix n n ℝ) = Matrix.diagonal d := by
  have hWh : W.IsHermitian := hW
  refine ⟨hWh.eigenvectorUnitary, hWh.eigenvalues, ?_⟩
  have h := hWh.conjStarAlgAut_star_eigenvectorUnitary
  simpa [Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using h

/-- Section 4 (`eq:DMD`): when data snapshots satisfy exact linear propagation
$\mathsfbi{X}_2 = \mathsfbi{A}_d \mathsfbi{X}_1$ and $\mathsfbi{X}_1$ has full row rank
(surjective `toEuclideanLin`), the Moore–Penrose DMD operator recovers $\mathsfbi{A}_d$
exactly: $\mathsfbi{A}_{\mathrm{DMD}} = \mathsfbi{X}_2 \mathsfbi{X}_1^\dagger = \mathsfbi{A}_d$.
-/
theorem dmdOperator_eq_of_exact_snapshots {m N 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype N] [DecidableEq N] (Ad : Matrix m m 𝕜) (X₁ X₂ : Matrix m N 𝕜)
    (hexact : X₂ = Ad * X₁) (hsurj : Function.Surjective X₁.toEuclideanLin) :
    dmdOperator X₁ X₂ = Ad := by
  ext i j
  rw [dmdOperator_apply, hexact]
  have hlin : (Ad * X₁).toEuclideanLin = Ad.toEuclideanLin ∘ₗ X₁.toEuclideanLin := by
    ext v k
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hlin, LinearMap.comp_apply]
  have hcomp :
      X₁.toEuclideanLin (X₁.toEuclideanLin.moorePenroseInverse (EuclideanSpace.single j 1)) =
        EuclideanSpace.single j 1 := by
    have h := LinearMap.comp_moorePenroseInverse_of_surjective X₁.toEuclideanLin hsurj
    exact LinearMap.congr_fun h (EuclideanSpace.single j 1)
  rw [hcomp]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]

/-- First $3\times 3$ example matrix $\mathsfbi{A}^{(1)}$ from Section 4 (`eq:exampleA`). -/
def dmdExampleOne : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -1
    | 0, 1 => 1
    | 1, 1 => -2
    | 1, 2 => 1
    | 2, 2 => -3
    | _, _ => 0

@[simp]
theorem dmdExampleOne_apply (i j : Fin 3) :
    dmdExampleOne i j =
      match i.1, j.1 with
      | 0, 0 => -1
      | 0, 1 => 1
      | 1, 1 => -2
      | 1, 2 => 1
      | 2, 2 => -3
      | _, _ => 0 := by
  unfold dmdExampleOne
  rfl

/-- Second $3\times 3$ example matrix $\mathsfbi{A}^{(2)}$ from Section 4 (`eq:exampleA`), adding
feedback $A^{(2)}_{31} = 0.5$ to `dmdExampleOne`. -/
noncomputable def dmdExampleTwo : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -1
    | 0, 1 => 1
    | 1, 1 => -2
    | 1, 2 => 1
    | 2, 0 => 1 / 2
    | 2, 2 => -3
    | _, _ => 0

@[simp]
theorem dmdExampleTwo_apply (i j : Fin 3) :
    dmdExampleTwo i j =
      match i.1, j.1 with
      | 0, 0 => -1
      | 0, 1 => 1
      | 1, 1 => -2
      | 1, 2 => 1
      | 2, 0 => 1 / 2
      | 2, 2 => -3
      | _, _ => 0 := by
  unfold dmdExampleTwo
  rfl

private lemma upperTriangular_pow {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j : Fin n, j < i → B i j = 0) (k : ℕ) :
    ∀ i j : Fin n, j < i → (B ^ k) i j = 0 := by
  induction k with
  | zero =>
    intro i j hij
    simp [ne_of_gt hij]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hli : l < i
    · rw [ih i l hli, zero_mul]
    · have hil : i ≤ l := le_of_not_gt hli
      have hjl : j < l := lt_of_lt_of_le hij hil
      rw [hB l j hjl, mul_zero]

/-- Section 4 (`eq:exampleA`, `fig:causality_matrices`(a)): for `dmdExampleOne`, all lower
off-diagonal powers vanish, so for every $\alpha > \rho(|\mathsfbi{A}^{(1)}|)$ the global
causality matrix $\mathsfbi{M}^{(1)}(\alpha)$ is upper triangular ($M^{(1)}_{ij} = 0$ for
$j < i$, i.e., no causality along $1\to 2$, $1\to 3$, or $2\to 3$). -/
theorem dmdExampleOne_globalCausalityMatrix_upperTriangular {r : ℝ}
    (hr : spectralRadius ℂ ((entrywiseAbs dmdExampleOne).map Complex.ofReal) < ENNReal.ofReal r)
    {i j : Fin 3} (hij : j < i) :
    globalCausalityMatrix dmdExampleOne r i j = 0 := by
  rw [globalCausalityMatrix_eq_zero_iff dmdExampleOne hr]
  intro k
  refine upperTriangular_pow ?_ k i j hij
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    simp_all [entrywiseAbs_apply, dmdExampleOne]

/-- Section 4 (`eq:exampleA`, `fig:causality_matrices`(b)): for `dmdExampleTwo`, even though
$A^{(2)}_{21} = A^{(2)}_{32} = 0$ (zero immediate causality along $1\to 2$ and $2\to 3$), the
global causality matrix satisfies $M^{(2)}_{21} > 0$ and $M^{(2)}_{32} > 0$ whenever
$\alpha > \rho(|\mathsfbi{A}^{(2)}|)$, via the indirect cycles $1\to 3\to 2$ and $2\to 1\to 3$. -/
theorem dmdExampleTwo_indirect_globalCausality {r : ℝ}
    (hr : spectralRadius ℂ ((entrywiseAbs dmdExampleTwo).map Complex.ofReal) < ENNReal.ofReal r) :
    immediateCausality dmdExampleTwo 0 1 = 0 ∧
      immediateCausality dmdExampleTwo 1 2 = 0 ∧
      0 < globalCausalityMatrix dmdExampleTwo r 1 0 ∧
      0 < globalCausalityMatrix dmdExampleTwo r 2 1 := by
  have h10 : immediateCausality dmdExampleTwo 0 1 = 0 := by
    simp [immediateCausality_def, dmdExampleTwo]
  have h21 : immediateCausality dmdExampleTwo 1 2 = 0 := by
    simp [immediateCausality_def, dmdExampleTwo]
  have hrpos : 0 < r := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal r :=
      lt_of_le_of_lt
        (zero_le (a := spectralRadius ℂ ((entrywiseAbs dmdExampleTwo).map Complex.ofReal))) hr
    exact ENNReal.ofReal_pos.mp hpos
  have hpow10 : 0 < (entrywiseAbs dmdExampleTwo ^ 2) 1 0 := by
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, entrywiseAbs_apply, dmdExampleTwo,
      Matrix.of_apply]
    norm_num
  have hpow21 : 0 < (entrywiseAbs dmdExampleTwo ^ 2) 2 1 := by
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, entrywiseAbs_apply, dmdExampleTwo,
      Matrix.of_apply]
    norm_num
  have hle10 : (r ^ 3)⁻¹ * (entrywiseAbs dmdExampleTwo ^ 2) 1 0 ≤
      globalCausalityMatrix dmdExampleTwo r 1 0 := by
    have hdom := absPowerSeriesPartial_le_globalCausalityMatrix dmdExampleTwo hr 3 1 0
    have heq :
        absPowerSeriesPartial dmdExampleTwo r 3 1 0 =
          (r ^ 1)⁻¹ * entrywiseAbs (dmdExampleTwo ^ 0) 1 0 +
          (r ^ 2)⁻¹ * entrywiseAbs (dmdExampleTwo ^ 1) 1 0 +
          (r ^ 3)⁻¹ * entrywiseAbs (dmdExampleTwo ^ 2) 1 0 := by
      simp [absPowerSeriesPartial_def, Matrix.sum_apply, Finset.sum_range_succ]
    have hnonneg0 : 0 ≤ (r ^ 1)⁻¹ * entrywiseAbs (dmdExampleTwo ^ 0) 1 0 :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hrpos) _))
        (Matrix.entrywiseAbs_isEntrywiseNonneg _ _ _)
    have hnonneg1 : 0 ≤ (r ^ 2)⁻¹ * entrywiseAbs (dmdExampleTwo ^ 1) 1 0 :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hrpos) _))
        (Matrix.entrywiseAbs_isEntrywiseNonneg _ _ _)
    have habs2 : entrywiseAbs (dmdExampleTwo ^ 2) 1 0 = (entrywiseAbs dmdExampleTwo ^ 2) 1 0 := by
      simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, entrywiseAbs_apply, dmdExampleTwo,
        Matrix.of_apply]
      norm_num
    rw [habs2] at heq
    linarith
  have hle21 : (r ^ 3)⁻¹ * (entrywiseAbs dmdExampleTwo ^ 2) 2 1 ≤
      globalCausalityMatrix dmdExampleTwo r 2 1 := by
    have hdom := absPowerSeriesPartial_le_globalCausalityMatrix dmdExampleTwo hr 3 2 1
    have heq :
        absPowerSeriesPartial dmdExampleTwo r 3 2 1 =
          (r ^ 1)⁻¹ * entrywiseAbs (dmdExampleTwo ^ 0) 2 1 +
          (r ^ 2)⁻¹ * entrywiseAbs (dmdExampleTwo ^ 1) 2 1 +
          (r ^ 3)⁻¹ * entrywiseAbs (dmdExampleTwo ^ 2) 2 1 := by
      simp [absPowerSeriesPartial_def, Matrix.sum_apply, Finset.sum_range_succ]
    have hnonneg0 : 0 ≤ (r ^ 1)⁻¹ * entrywiseAbs (dmdExampleTwo ^ 0) 2 1 :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hrpos) _))
        (Matrix.entrywiseAbs_isEntrywiseNonneg _ _ _)
    have hnonneg1 : 0 ≤ (r ^ 2)⁻¹ * entrywiseAbs (dmdExampleTwo ^ 1) 2 1 :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hrpos) _))
        (Matrix.entrywiseAbs_isEntrywiseNonneg _ _ _)
    have habs2 : entrywiseAbs (dmdExampleTwo ^ 2) 2 1 = (entrywiseAbs dmdExampleTwo ^ 2) 2 1 := by
      simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, entrywiseAbs_apply, dmdExampleTwo,
        Matrix.of_apply]
      norm_num
    rw [habs2] at heq
    linarith
  refine ⟨h10, h21, ?_, ?_⟩
  · have hpos : 0 < (r ^ 3)⁻¹ * (entrywiseAbs dmdExampleTwo ^ 2) 1 0 :=
      mul_pos (inv_pos.mpr (pow_pos hrpos 3)) hpow10
    linarith
  · have hpos : 0 < (r ^ 3)⁻¹ * (entrywiseAbs dmdExampleTwo ^ 2) 2 1 :=
      mul_pos (inv_pos.mpr (pow_pos hrpos 3)) hpow21
    linarith

/-- Discretized block operator $\mathsfbi{E}^{-1}\mathsfbi{L}$ for the linearized planar
channel/Couette flow velocity-vorticity equations (`sec:resultsCouette`, `eq:chan`, `main.tex`).
Because $\mathsfbi{E} = \mathrm{blockDiagonal}(\Delta, \mathsfbi{I})$ and $\mathsfbi{L}$ is
lower block-triangular (zero $(1,2)$ block and $(2,1)$ lift-up coupling $\mathsfbi{L}_{\eta v}$),
the continuous-time generator $\mathsfbi{E}^{-1}\mathsfbi{L}$ has the lower block-triangular form
`fromBlocks (Δ⁻¹ * L_vv) 0 (L_ηv) (L_ηη)`. -/
def couetteGenerator {nv nη : Type*} [Fintype nv]
    (E_vvInv L_vv : Matrix nv nv ℂ) (L_ηv : Matrix nη nv ℂ) (L_ηη : Matrix nη nη ℂ) :
    Matrix (nv ⊕ nη) (nv ⊕ nη) ℂ :=
  Matrix.fromBlocks (E_vvInv * L_vv) 0 L_ηv L_ηη

theorem couetteGenerator_def {nv nη : Type*} [Fintype nv]
    (E_vvInv L_vv : Matrix nv nv ℂ) (L_ηv : Matrix nη nv ℂ) (L_ηη : Matrix nη nη ℂ) :
    couetteGenerator E_vvInv L_vv L_ηv L_ηη = Matrix.fromBlocks (E_vvInv * L_vv) 0 L_ηv L_ηη := by
  unfold couetteGenerator
  rfl

/-- Discrete-time Couette flow propagator $\mathsfbi{A}_d(\Delta t) =
\exp(\Delta t\,\mathsfbi{E}^{-1}\mathsfbi{L})$ (`eq:Adchan`). -/
noncomputable def couetteDiscreteOperator {nv nη : Type*} [Fintype nv] [DecidableEq nv]
    [Fintype nη] [DecidableEq nη]
    (E_vvInv L_vv : Matrix nv nv ℂ) (L_ηv : Matrix nη nv ℂ) (L_ηη : Matrix nη nη ℂ)
    (dt : ℂ) : Matrix (nv ⊕ nη) (nv ⊕ nη) ℂ :=
  exp (dt • couetteGenerator E_vvInv L_vv L_ηv L_ηη)

theorem couetteDiscreteOperator_def {nv nη : Type*} [Fintype nv] [DecidableEq nv]
    [Fintype nη] [DecidableEq nη]
    (E_vvInv L_vv : Matrix nv nv ℂ) (L_ηv : Matrix nη nv ℂ) (L_ηη : Matrix nη nη ℂ)
    (dt : ℂ) :
    couetteDiscreteOperator E_vvInv L_vv L_ηv L_ηη dt =
      exp (dt • couetteGenerator E_vvInv L_vv L_ηv L_ηη) := by
  unfold couetteDiscreteOperator
  rfl

/-- Section 5 (`sec:resultsCouette`, `eq:chan`, `eq:Adchan`, `main.tex`): the lower
block-triangular structure of the linearized Couette operator $\mathsfbi{E}^{-1}\mathsfbi{L}$ is
preserved by the discrete-time matrix exponential $\mathsfbi{A}_d(\Delta t)$ for all time horizons
$\Delta t$, and by the global causality matrix $\mathsfbi{M}(r)$ for all
$r > \rho(|\mathsfbi{E}^{-1}\mathsfbi{L}|)$, yielding exact zero causality from vorticity $\eta$
to wall-normal velocity $v$. -/
theorem couetteDiscreteOperator_offBlock_eq_zero {nv nη : Type*} [Fintype nv] [DecidableEq nv]
    [Fintype nη] [DecidableEq nη]
    (E_vvInv L_vv : Matrix nv nv ℂ) (L_ηv : Matrix nη nv ℂ) (L_ηη : Matrix nη nη ℂ)
    (dt : ℂ) (i : nv) (j : nη) :
    couetteDiscreteOperator E_vvInv L_vv L_ηv L_ηη dt (Sum.inl i) (Sum.inr j) = 0 := by
  let b : nv ⊕ nη → Fin 2 := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have htri : (dt • couetteGenerator E_vvInv L_vv L_ηv L_ηη).BlockTriangular b := by
    intro p q hpq
    rcases p with i' | i' <;> rcases q with j' | j'
    · exact absurd hpq (by simp [b])
    · simp [couetteGenerator_def]
    · exact absurd hpq (by simp [b])
    · exact absurd hpq (by simp [b])
  have hexp := Matrix.BlockTriangular.exp htri
  rw [couetteDiscreteOperator_def]
  exact hexp (by simp [b])

/-- Section 5 (`sec:resultsCouette`, `eq:chan`, `fig:chanM`, `main.tex`): the global causality
matrix $\mathsfbi{M}(r) = (r\mathsfbi{I} - |\mathsfbi{E}^{-1}\mathsfbi{L}|)^{-1}$ vanishes
identically on the $\eta \to v$ upper-right block whenever
$r > \rho(|\mathsfbi{E}^{-1}\mathsfbi{L}|)$. -/
theorem couetteGlobalCausality_offBlock_eq_zero {nv nη : Type*} [Fintype nv] [DecidableEq nv]
    [Fintype nη] [DecidableEq nη]
    (E_vvInv L_vv : Matrix nv nv ℂ) (L_ηv : Matrix nη nv ℂ) (L_ηη : Matrix nη nη ℂ)
    {r : ℝ}
    (hr : spectralRadius ℂ
      ((entrywiseAbs (couetteGenerator E_vvInv L_vv L_ηv L_ηη)).map Complex.ofReal) <
      ENNReal.ofReal r)
    (i : nv) (j : nη) :
    globalCausalityMatrix (couetteGenerator E_vvInv L_vv L_ηv L_ηη) r
      (Sum.inl i) (Sum.inr j) = 0 := by
  let A := couetteGenerator E_vvInv L_vv L_ηv L_ηη
  let b : nv ⊕ nη → Fin 2 := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have htri : (entrywiseAbs A).BlockTriangular b := by
    intro p q hpq
    rcases p with i' | i' <;> rcases q with j' | j'
    · exact absurd hpq (by simp [b])
    · simp [A, couetteGenerator_def, entrywiseAbs_apply]
    · exact absurd hpq (by simp [b])
    · exact absurd hpq (by simp [b])
  rw [globalCausalityMatrix_eq_zero_iff A hr]
  intro k
  exact (Matrix.BlockTriangular.pow htri k) (by simp [b])

/-- Section 5 lift-up mechanism (`sec:resultsCouette`, `eq:os`–`eq:Adchan`, `main.tex`): in planar
Couette flow
$U(y) = y$ with spanwise wavenumber $k_z \neq 0$, the lift-up coupling entry from wall-normal
velocity mode $v_l$ to wall-normal vorticity mode $\eta_l$ is $\mathrm{i} k_z \neq 0$, so
$v \to \eta$ exhibits immediate causality while $\eta \to v$ remains zero. -/
theorem couette_liftUp_immediate_causality {nv : Type*} [Fintype nv] [DecidableEq nv]
    (E_vvInv L_vv L_ηη : Matrix nv nv ℂ) {kz : ℂ} (hkz : kz ≠ 0) (i : nv) :
    HasImmediateCausality
        (couetteGenerator E_vvInv L_vv (kz • (1 : Matrix nv nv ℂ)) L_ηη)
        (Sum.inl i) (Sum.inr i) ∧
      ¬ HasImmediateCausality
        (couetteGenerator E_vvInv L_vv (kz • (1 : Matrix nv nv ℂ)) L_ηη)
        (Sum.inr i) (Sum.inl i) := by
  constructor
  · simp [hasImmediateCausality_iff, couetteGenerator_def, hkz]
  · simp [hasImmediateCausality_iff, couetteGenerator_def]

end

end Papers.arxiv_2506_08118
