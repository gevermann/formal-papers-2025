module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Sun, Zhenghe Zhang, "Equivalent
   Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences", arXiv:2501.15940,
   https://arxiv.org/abs/2501.15940, DOI: https://doi.org/10.3934/dcds.2025128. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15940.SingularDirections

/-!
# Core Definitions for $\mathrm{M}(2, \mathbb{C})$-Sequences, Domination, (SVG), (FI), and Cocycles

This module defines the principal mathematical notions of `main.tex`
(`arXiv:2501.15940`):

1. **Sequence products (`seqProd`) and boundedness (`IsBoundedSeq`)**: $B_n(j) = B(j+n-1) \cdots
   B(j)$ for $n \ge 1$ and $B_0(j) = I_2$, with cocycle recursion, determinant, conjugation, and
   shift identities.
2. **Dominated splitting for sequences (`HasDominatedSplittingWith`, `HasDominatedSplitting`,
   `\label{d:domination}`)**: $B$-invariant line sections $E^u, E^s : \mathbb{Z} \to \mathbb{CP}^1$
   satisfying uniform exponential domination at step $N \ge 1$, uniform projective separation
   $\inf_j d(E^u(j), E^s(j)) > 0$, and $\inf_j \|B_N(j)\| > 0$.
3. **Singular value gap and fast invertibility (`HasSVGWith`, `HasSVG`, `HasFIWith`, `HasFI`,
   `HasSVGAndFI`, `HasStrongFI`)**: the (SVG) and (FI) conditions (and strong (FI)
   `\eqref{eq:sFI}`) guarded against zero denominators.
4. **Dynamical $\mathrm{M}(2, \mathbb{C})$-cocycles and hulls (`homeoIter`, `cocycleProd`,
   `CocycleHasDominatedSplitting`, `CocycleHasSVGWith`, `CocycleHasFIWith`, `CocycleHasSVGAndFI`,
   `leftShift`, `seqHull`)**: matching Section 4.2 and `\label{d:domination_dynamical}`.

## Main declarations

* `Papers.«arxiv-2501.15940».seqProd`, `Papers.«arxiv-2501.15940».IsBoundedSeq`,
  `Papers.«arxiv-2501.15940».IsBInvariant`.
* `Papers.«arxiv-2501.15940».HasDominatedSplittingWith`,
  `Papers.«arxiv-2501.15940».HasDominatedSplitting` (`\label{d:domination}`).
* `Papers.«arxiv-2501.15940».HasSVGWith`, `Papers.«arxiv-2501.15940».HasSVG`,
  `Papers.«arxiv-2501.15940».HasFIWith`, `Papers.«arxiv-2501.15940».HasFI`,
  `Papers.«arxiv-2501.15940».HasSVGAndFI`, `Papers.«arxiv-2501.15940».HasStrongFI`.
* `Papers.«arxiv-2501.15940».sSeq`, `Papers.«arxiv-2501.15940».uSeq`.
* `Papers.«arxiv-2501.15940».homeoIter`, `Papers.«arxiv-2501.15940».cocycleOrbit`,
  `Papers.«arxiv-2501.15940».cocycleProd`, `Papers.«arxiv-2501.15940».CocycleHasSVGWith`,
  `Papers.«arxiv-2501.15940».CocycleHasFIWith`, `Papers.«arxiv-2501.15940».CocycleHasSVGAndFI`,
  `Papers.«arxiv-2501.15940».CocycleHasDominatedSplittingWith`,
  `Papers.«arxiv-2501.15940».CocycleHasDominatedSplitting` (`\label{d:domination_dynamical}`).
* `Papers.«arxiv-2501.15940».leftShift`, `Papers.«arxiv-2501.15940».seqHull`,
  `Papers.«arxiv-2501.15940».hullEval`.

## Source correspondence

Citing `main.tex` (`arXiv:2501.15940`):
* Section 1 (`\label{d:domination}`): `HasDominatedSplittingWith`, `HasDominatedSplitting`.
* Section 1 ((SVG), (FI), `\eqref{eq:sFI}`): `HasSVGWith`, `HasSVG`, `HasFIWith`, `HasFI`,
  `HasSVGAndFI`, `HasStrongFI`.
* Section 4.1 ($s_n(j)$, $u_n(j)$): `sSeq`, `uSeq`.
* Section 4.2 (Hull definition, L827): `leftShift`, `seqHull`, `hullEval`.
* Section 4.3 (`\label{d:domination_dynamical}`): `CocycleHasDominatedSplittingWith`,
  `CocycleHasDominatedSplitting`.

-/

public section

noncomputable section

open Matrix Metric Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2501_15940

open TauCeti.ComplexProjectiveSpace

/-! ### 1. Matrix-sequence products and boundedness -/

section SeqProd

/-- Iterated product $B_n(j) = B(j + n - 1) \cdots B(j)$ for $n \ge 1$ and $B_0(j) = I_2$. -/
def seqProd (B : ℤ → Mat2ℂ) : ℕ → ℤ → Mat2ℂ
  | 0, _ => 1
  | n + 1, j => B (j + n) * seqProd B n j

/-- Base case `seqProd B 0 j = 1`. -/
@[simp, grind =]
theorem seqProd_zero (B : ℤ → Mat2ℂ) (j : ℤ) : seqProd B 0 j = 1 := by rfl

/-- Left-multiplication recursion `seqProd B (n + 1) j = B (j + n) * seqProd B n j`. -/
theorem seqProd_succ (B : ℤ → Mat2ℂ) (n : ℕ) (j : ℤ) :
    seqProd B (n + 1) j = B (j + n) * seqProd B n j := by rfl

/-- Step-1 product `seqProd B 1 j = B j`. -/
@[simp, grind =]
theorem seqProd_one (B : ℤ → Mat2ℂ) (j : ℤ) : seqProd B 1 j = B j := by
  simp [seqProd_succ]

/-- Step-2 product `seqProd B 2 j = B (j + 1) * B j`. -/
theorem seqProd_two (B : ℤ → Mat2ℂ) (j : ℤ) : seqProd B 2 j = B (j + 1) * B j := by
  simp [seqProd_succ]

/-- Cocycle addition law: $B_{m+n}(j) = B_m(j + n) B_n(j)$. -/
theorem seqProd_add (B : ℤ → Mat2ℂ) (m n : ℕ) (j : ℤ) :
    seqProd B (m + n) j = seqProd B m (j + n) * seqProd B n j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, seqProd_succ, seqProd_succ, ih, Matrix.mul_assoc]
    congr 2
    push_cast
    ring

/-- Right-multiplication recursion: $B_{n+1}(j) = B_n(j + 1) B(j)$. -/
theorem seqProd_succ_right (B : ℤ → Mat2ℂ) (n : ℕ) (j : ℤ) :
    seqProd B (n + 1) j = seqProd B n (j + 1) * B j := by
  simpa using seqProd_add B n 1 j

/-- Index-shift invariance of `seqProd`. -/
theorem seqProd_shift (B : ℤ → Mat2ℂ) (m : ℤ) (n : ℕ) (j : ℤ) :
    seqProd (fun k ↦ B (k + m)) n j = seqProd B n (j + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seqProd_succ, seqProd_succ, ih]
    congr 2
    ring

/-- Constant sequence product equals matrix power. -/
@[simp]
theorem seqProd_const (A : Mat2ℂ) (n : ℕ) (j : ℤ) :
    seqProd (fun _ ↦ A) n j = A ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [seqProd_succ, ih, pow_succ']

/-- Determinant of `seqProd B n j`. -/
theorem det_seqProd (B : ℤ → Mat2ℂ) (n : ℕ) (j : ℤ) :
    (seqProd B n j).det = ∏ k ∈ Finset.range n, (B (j + k)).det := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seqProd_succ, Matrix.det_mul, ih, Finset.prod_range_succ, mul_comm]

/-- Conjugation formula for `seqProd`: if $B(j) D(j) = D(j + 1) \Lambda(j)$, then
$B_n(j) D(j) = D(j + n) \Lambda_n(j)$. -/
theorem seqProd_mul_conj {B Λ D : ℤ → Mat2ℂ}
    (hconj : ∀ j : ℤ, B j * D j = D (j + 1) * Λ j) (n : ℕ) (j : ℤ) :
    seqProd B n j * D j = D (j + n) * seqProd Λ n j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seqProd_succ, seqProd_succ, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hconj (j + n),
      Matrix.mul_assoc]
    congr 2
    push_cast
    ring

/-- Scalar multiplication law for `seqProd`. -/
theorem seqProd_smul (c : ℤ → ℂ) (B : ℤ → Mat2ℂ) (n : ℕ) (j : ℤ) :
    seqProd (fun k ↦ c k • B k) n j =
      (∏ k ∈ Finset.range n, c (j + k)) • seqProd B n j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seqProd_succ, seqProd_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Finset.prod_range_succ, mul_comm]

/-- Diagonal sequence product. -/
theorem seqProd_diagonal (a b : ℤ → ℂ) (n : ℕ) (j : ℤ) :
    seqProd (fun k ↦ Matrix.diagonal ![a k, b k]) n j =
      Matrix.diagonal ![∏ k ∈ Finset.range n, a (j + k), ∏ k ∈ Finset.range n, b (j + k)] := by
  induction n with
  | zero =>
    rw [seqProd_zero, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> simp
  | succ n ih =>
    rw [seqProd_succ, ih, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i
    · simp [Finset.prod_range_succ, mul_comm]
    · simp [Finset.prod_range_succ, mul_comm]

/-- Operator-norm bound for `seqProd` under a uniform norm bound. -/
theorem norm_seqProd_le {B : ℤ → Mat2ℂ} {M : ℝ} (hM : 0 ≤ M) (hB : ∀ j : ℤ, ‖B j‖ ≤ M)
    (n : ℕ) (j : ℤ) : ‖seqProd B n j‖ ≤ M ^ n := by
  induction n with
  | zero =>
    rw [seqProd_zero, pow_zero]
    exact Matrix.l2_opNorm_one_le
  | succ n ih =>
    rw [seqProd_succ, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (hB _) ih (norm_nonneg _) hM)

/-- Uniform boundedness $B \in \ell^\infty(\mathbb{Z}, \mathrm{M}(2, \mathbb{C}))$:
there exists $M > 0$ such that $\|B(j)\| < M$ for all $j \in \mathbb{Z}$. -/
def IsBoundedSeq (B : ℤ → Mat2ℂ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ j : ℤ, ‖B j‖ < M

/-- Unfolding identity for `IsBoundedSeq`. -/
theorem isBoundedSeq_def (B : ℤ → Mat2ℂ) :
    IsBoundedSeq B ↔ ∃ M : ℝ, 0 < M ∧ ∀ j : ℤ, ‖B j‖ < M := by exact Iff.rfl

/-- `IsBoundedSeq B` is equivalent to `BddAbove (Set.range fun j ↦ ‖B j‖)`. -/
theorem isBoundedSeq_iff_bddAbove (B : ℤ → Mat2ℂ) :
    IsBoundedSeq B ↔ BddAbove (Set.range fun j : ℤ ↦ ‖B j‖) := by
  constructor
  · rintro ⟨M, _, hM⟩
    exact ⟨M, by rintro _ ⟨j, rfl⟩; exact (hM j).le⟩
  · rintro ⟨M, hM⟩
    refine ⟨max M 0 + 1, by linarith [le_max_right M 0], fun j ↦ ?_⟩
    have hj : ‖B j‖ ≤ M := hM ⟨j, rfl⟩
    linarith [le_max_left M 0]

/-- `IsBoundedSeq` is invariant under index shifts. -/
theorem isBoundedSeq_shift {B : ℤ → Mat2ℂ} (hB : IsBoundedSeq B) (m : ℤ) :
    IsBoundedSeq (fun k ↦ B (k + m)) := by
  rcases hB with ⟨M, hM, h⟩
  exact ⟨M, hM, fun j ↦ h (j + m)⟩

end SeqProd

/-! ### 2. Dominated splitting, (SVG), and (FI) for sequences -/

section SequenceConditions

/-- $B$-invariance of a line section $E : \mathbb{Z} \to \mathbb{CP}^1$:
$B(j)[E(j)] \subseteq E(j + 1)$ for all $j \in \mathbb{Z}$. -/
def IsBInvariant (B : ℤ → Mat2ℂ) (E : ℤ → CP1) : Prop :=
  ∀ j : ℤ, LineInvariant (B j) (E j) (E (j + 1))

/-- Unfolding identity for `IsBInvariant`. -/
theorem isBInvariant_def (B : ℤ → Mat2ℂ) (E : ℤ → CP1) :
    IsBInvariant B E ↔ ∀ j : ℤ, LineInvariant (B j) (E j) (E (j + 1)) := by exact Iff.rfl

/-- $B$-invariance iterates to $B_n(j)[E(j)] \subseteq E(j + n)$. -/
theorem IsBInvariant.seqProd {B : ℤ → Mat2ℂ} {E : ℤ → CP1} (hE : IsBInvariant B E)
    (n : ℕ) (j : ℤ) : LineInvariant (seqProd B n j) (E j) (E (j + n)) := by
  induction n with
  | zero => simp [lineInvariant_one]
  | succ n ih =>
    rw [seqProd_succ]
    have hstep := hE (j + n)
    have heq : j + (n : ℤ) + 1 = j + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq] at hstep
    exact ih.comp hstep

/-- Dominated splitting (`\label{d:domination}`) with explicit invariant line sections $E^u, E^s$:
(a) $B$-invariance of $E^u, E^s$,
(b) uniform domination $\|B_N(j) u\| > \lambda \|B_N(j) s\|$ for some $N \ge 1, \lambda > 1$,
(c) uniform separation $\inf_j d(E^u(j), E^s(j)) > 0$,
(d) uniform norm lower bound $\inf_j \|B_N(j)\| > 0$ for the same $N$. -/
def HasDominatedSplittingWith (B : ℤ → Mat2ℂ) (Eu Es : ℤ → CP1) : Prop :=
  IsBInvariant B Eu ∧ IsBInvariant B Es ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ j : ℤ, δ ≤ cp1Dist (Eu j) (Es j)) ∧
    ∃ N : ℕ, 0 < N ∧
      (∃ lam : ℝ, 1 < lam ∧ ∀ (j : ℤ) (u s : EuclideanSpace ℂ (Fin 2)),
        ‖u‖ = 1 → u ∈ lineSubmodule (Eu j) → ‖s‖ = 1 → s ∈ lineSubmodule (Es j) →
          lam * ‖(seqProd B N j).toEuclideanLin s‖ < ‖(seqProd B N j).toEuclideanLin u‖) ∧
      (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ j : ℤ, c₀ ≤ ‖seqProd B N j‖)

/-- Unfolding identity for `HasDominatedSplittingWith`. -/
theorem hasDominatedSplittingWith_def (B : ℤ → Mat2ℂ) (Eu Es : ℤ → CP1) :
    HasDominatedSplittingWith B Eu Es ↔
      IsBInvariant B Eu ∧ IsBInvariant B Es ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ j : ℤ, δ ≤ cp1Dist (Eu j) (Es j)) ∧
        ∃ N : ℕ, 0 < N ∧
          (∃ lam : ℝ, 1 < lam ∧ ∀ (j : ℤ) (u s : EuclideanSpace ℂ (Fin 2)),
            ‖u‖ = 1 → u ∈ lineSubmodule (Eu j) → ‖s‖ = 1 → s ∈ lineSubmodule (Es j) →
              lam * ‖(seqProd B N j).toEuclideanLin s‖ < ‖(seqProd B N j).toEuclideanLin u‖) ∧
          (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ j : ℤ, c₀ ≤ ‖seqProd B N j‖) := by exact Iff.rfl

/-- Condition $B \in \mathcal{DS}$ (`\label{d:domination}`): $B$ admits a dominated splitting. -/
def HasDominatedSplitting (B : ℤ → Mat2ℂ) : Prop :=
  ∃ Eu Es : ℤ → CP1, HasDominatedSplittingWith B Eu Es

/-- Unfolding identity for `HasDominatedSplitting`. -/
theorem hasDominatedSplitting_def (B : ℤ → Mat2ℂ) :
    HasDominatedSplitting B ↔ ∃ Eu Es : ℤ → CP1, HasDominatedSplittingWith B Eu Es := by
  exact Iff.rfl

/-- Uniform positive separation `∃ δ > 0, ∀ j, δ ≤ f j` is equivalent to `0 < ⨅ j, f j` for
nonnegative functions on $\mathbb{Z}$. -/
theorem exists_pos_le_iff_pos_iInf {f : ℤ → ℝ} (hf : ∀ j : ℤ, 0 ≤ f j) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ j : ℤ, δ ≤ f j) ↔ 0 < ⨅ j : ℤ, f j := by
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨j, rfl⟩; exact hf j⟩
  constructor
  · rintro ⟨δ, hδ, hle⟩
    exact lt_of_lt_of_le hδ (le_ciInf hle)
  · intro hpos
    exact ⟨⨅ j : ℤ, f j, hpos, fun j ↦ ciInf_le hbdd j⟩

/-- Singular value gap condition (SVG) with explicit parameters $(C, \mu)$:
for all $n \ge 0$, every $B_{n+1}(j)$ is nonzero and
$\sup_{j \in \mathbb{Z}} \max\{\sigma_2(B_n(j)) / \sigma_1(B_{n+1}(j)),\,
\sigma_2(B_n(j+1)) / \sigma_1(B_{n+1}(j))\} < C \mu^{-n}$. -/
def HasSVGWith (B : ℤ → Mat2ℂ) (C μ : ℝ) : Prop :=
  0 < C ∧ 1 < μ ∧ (∀ (n : ℕ) (j : ℤ), seqProd B (n + 1) j ≠ 0) ∧
    ∀ n : ℕ, ∃ M_n : ℝ, M_n < C * μ ^ (-(n : ℤ)) ∧
      ∀ j : ℤ, max (sigma2 (seqProd B n j) / sigma1 (seqProd B (n + 1) j))
        (sigma2 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j)) ≤ M_n

/-- Unfolding identity for `HasSVGWith`. -/
theorem hasSVGWith_def (B : ℤ → Mat2ℂ) (C μ : ℝ) :
    HasSVGWith B C μ ↔
      0 < C ∧ 1 < μ ∧ (∀ (n : ℕ) (j : ℤ), seqProd B (n + 1) j ≠ 0) ∧
        ∀ n : ℕ, ∃ M_n : ℝ, M_n < C * μ ^ (-(n : ℤ)) ∧
          ∀ j : ℤ, max (sigma2 (seqProd B n j) / sigma1 (seqProd B (n + 1) j))
            (sigma2 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j)) ≤ M_n := by exact Iff.rfl

/-- Sequence $B$ satisfies (SVG). -/
def HasSVG (B : ℤ → Mat2ℂ) : Prop :=
  ∃ C μ : ℝ, HasSVGWith B C μ

/-- Unfolding identity for `HasSVG`. -/
theorem hasSVG_def (B : ℤ → Mat2ℂ) : HasSVG B ↔ ∃ C μ : ℝ, HasSVGWith B C μ := by exact Iff.rfl

/-- Pointwise inequality characterization of `HasSVG`. -/
theorem hasSVG_iff_exists_le (B : ℤ → Mat2ℂ) :
    HasSVG B ↔ ∃ C : ℝ, 0 < C ∧ ∃ μ : ℝ, 1 < μ ∧
      (∀ (n : ℕ) (j : ℤ), seqProd B (n + 1) j ≠ 0) ∧
      ∀ (n : ℕ) (j : ℤ),
        sigma2 (seqProd B n j) / sigma1 (seqProd B (n + 1) j) ≤ C * μ ^ (-(n : ℤ)) ∧
        sigma2 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j) ≤ C * μ ^ (-(n : ℤ)) := by
  constructor
  · rintro ⟨C, μ, hC, hμ, hne, hbound⟩
    refine ⟨C, hC, μ, hμ, hne, fun n j ↦ ?_⟩
    rcases hbound n with ⟨M_n, hMn_lt, hMn⟩
    have hj := (hMn j).trans hMn_lt.le
    exact ⟨(le_max_left _ _).trans hj, (le_max_right _ _).trans hj⟩
  · rintro ⟨C, hC, μ, hμ, hne, hbound⟩
    refine ⟨2 * C, μ, by linarith, hμ, hne, fun n ↦ ⟨C * μ ^ (-(n : ℤ)), ?_, fun j ↦ ?_⟩⟩
    · have hpos : 0 < μ ^ (-(n : ℤ)) := zpow_pos (by linarith) _
      nlinarith
    · exact max_le (hbound n j).1 (hbound n j).2

/-- Fast invertibility condition (FI) with explicit parameters $(C, \mu, \varepsilon)$:
$0 < \varepsilon < \mu$, every $B_{n+1}(j) \neq 0$, and for all $n \ge 1$,
$\sup_{j \in \mathbb{Z}} \max\{\sigma_1(B_n(j)) / \sigma_1(B_{n+1}(j)),\,
\sigma_1(B_n(j+1)) / \sigma_1(B_{n+1}(j))\} < C \mu^{(1 - \varepsilon) n}$. -/
def HasFIWith (B : ℤ → Mat2ℂ) (C μ ε : ℝ) : Prop :=
  0 < C ∧ 1 < μ ∧ 0 < ε ∧ ε < μ ∧ (∀ (n : ℕ) (j : ℤ), seqProd B (n + 1) j ≠ 0) ∧
    ∀ n : ℕ, 1 ≤ n → ∃ M_n : ℝ, M_n < C * μ ^ ((1 - ε) * (n : ℝ)) ∧
      ∀ j : ℤ, max (sigma1 (seqProd B n j) / sigma1 (seqProd B (n + 1) j))
        (sigma1 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j)) ≤ M_n

/-- Unfolding identity for `HasFIWith`. -/
theorem hasFIWith_def (B : ℤ → Mat2ℂ) (C μ ε : ℝ) :
    HasFIWith B C μ ε ↔
      0 < C ∧ 1 < μ ∧ 0 < ε ∧ ε < μ ∧ (∀ (n : ℕ) (j : ℤ), seqProd B (n + 1) j ≠ 0) ∧
        ∀ n : ℕ, 1 ≤ n → ∃ M_n : ℝ, M_n < C * μ ^ ((1 - ε) * (n : ℝ)) ∧
          ∀ j : ℤ, max (sigma1 (seqProd B n j) / sigma1 (seqProd B (n + 1) j))
            (sigma1 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j)) ≤ M_n := by exact Iff.rfl

/-- Sequence $B$ satisfies (FI). -/
def HasFI (B : ℤ → Mat2ℂ) : Prop :=
  ∃ C μ ε : ℝ, HasFIWith B C μ ε

/-- Unfolding identity for `HasFI`. -/
theorem hasFI_def (B : ℤ → Mat2ℂ) : HasFI B ↔ ∃ C μ ε : ℝ, HasFIWith B C μ ε := by exact Iff.rfl

/-- Sequence $B$ satisfies both (SVG) and (FI) with a common rate parameter $\mu > 1$. -/
def HasSVGAndFI (B : ℤ → Mat2ℂ) : Prop :=
  ∃ C μ ε : ℝ, HasSVGWith B C μ ∧ HasFIWith B C μ ε

/-- Unfolding identity for `HasSVGAndFI`. -/
theorem hasSVGAndFI_def (B : ℤ → Mat2ℂ) :
    HasSVGAndFI B ↔ ∃ C μ ε : ℝ, HasSVGWith B C μ ∧ HasFIWith B C μ ε := by exact Iff.rfl

/-- Strong fast invertibility (`\eqref{eq:sFI}`): uniform constant bound on
$\sigma_1(B_n(j)) / \sigma_1(B_{n+1}(j))$ and $\sigma_1(B_n(j+1)) / \sigma_1(B_{n+1}(j))$. -/
def HasStrongFI (B : ℤ → Mat2ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ (∀ (n : ℕ) (j : ℤ), seqProd B (n + 1) j ≠ 0) ∧
    ∀ (n : ℕ) (j : ℤ), 1 ≤ n →
      sigma1 (seqProd B n j) / sigma1 (seqProd B (n + 1) j) ≤ C ∧
      sigma1 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j) ≤ C

/-- Unfolding identity for `HasStrongFI`. -/
theorem hasStrongFI_def (B : ℤ → Mat2ℂ) :
    HasStrongFI B ↔
      ∃ C : ℝ, 0 < C ∧ (∀ (n : ℕ) (j : ℤ), seqProd B (n + 1) j ≠ 0) ∧
        ∀ (n : ℕ) (j : ℤ), 1 ≤ n →
          sigma1 (seqProd B n j) / sigma1 (seqProd B (n + 1) j) ≤ C ∧
          sigma1 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j) ≤ C := by exact Iff.rfl

/-- Strong (FI) implies `HasFIWith B (2 * C) μ (1 / 2)` for any $\mu > 1$. -/
theorem HasStrongFI.hasFIWith {B : ℤ → Mat2ℂ} (h : HasStrongFI B) {μ : ℝ} (hμ : 1 < μ) :
    ∃ C : ℝ, HasFIWith B C μ (1 / 2) := by
  rcases h with ⟨C, hC, hne, hbound⟩
  refine ⟨2 * C, by linarith, hμ, by norm_num, by linarith, hne, fun n hn ↦ ⟨C, ?_, fun j ↦ ?_⟩⟩
  · have hexp : 0 ≤ (1 - (1 / 2 : ℝ)) * (n : ℝ) := by positivity
    have hpow : 1 ≤ μ ^ ((1 - (1 / 2 : ℝ)) * (n : ℝ)) :=
      Real.one_le_rpow hμ.le hexp
    nlinarith
  · exact max_le (hbound n j hn).1 (hbound n j hn).2

/-- Monotonicity of `HasSVGWith` in $C$. -/
theorem HasSVGWith.mono_C {B : ℤ → Mat2ℂ} {C C' μ : ℝ} (h : HasSVGWith B C μ) (hCC' : C ≤ C') :
    HasSVGWith B C' μ := by
  rcases h with ⟨hC, hμ, hne, hbound⟩
  refine ⟨lt_of_lt_of_le hC hCC', hμ, hne, fun n ↦ ?_⟩
  rcases hbound n with ⟨M_n, hlt, hle⟩
  exact ⟨M_n, lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hCC'
    (zpow_nonneg (by linarith) _)), hle⟩

/-- Monotonicity of `HasFIWith` in $C$. -/
theorem HasFIWith.mono_C {B : ℤ → Mat2ℂ} {C C' μ ε : ℝ} (h : HasFIWith B C μ ε) (hCC' : C ≤ C') :
    HasFIWith B C' μ ε := by
  rcases h with ⟨hC, hμ, hε, hεμ, hne, hbound⟩
  refine ⟨lt_of_lt_of_le hC hCC', hμ, hε, hεμ, hne, fun n hn ↦ ?_⟩
  rcases hbound n hn with ⟨M_n, hlt, hle⟩
  exact ⟨M_n, lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hCC'
    (Real.rpow_nonneg (by linarith) _)), hle⟩

/-- Monotonicity of `HasFIWith` when decreasing $\varepsilon$. -/
theorem HasFIWith.mono_eps {B : ℤ → Mat2ℂ} {C μ ε ε' : ℝ} (h : HasFIWith B C μ ε)
    (hε' : 0 < ε') (hle : ε' ≤ ε) : HasFIWith B C μ ε' := by
  rcases h with ⟨hC, hμ, _, hεμ, hne, hbound⟩
  refine ⟨hC, hμ, hε', lt_of_le_of_lt hle hεμ, hne, fun n hn ↦ ?_⟩
  rcases hbound n hn with ⟨M_n, hlt, hle_j⟩
  refine ⟨M_n, lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left ?_ hC.le), hle_j⟩
  exact Real.rpow_le_rpow_of_exponent_le hμ.le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

/-- Approximate stable singular direction $s_n(j) = s(B_n(j))$. -/
def sSeq (B : ℤ → Mat2ℂ) (n : ℕ) (j : ℤ) : CP1 :=
  sDir (seqProd B n j)

/-- Unfolding identity for `sSeq`. -/
theorem sSeq_def (B : ℤ → Mat2ℂ) (n : ℕ) (j : ℤ) :
    sSeq B n j = sDir (seqProd B n j) := by rfl

/-- Approximate unstable singular direction $u_n(j) = u(B_n(j - n))$. -/
def uSeq (B : ℤ → Mat2ℂ) (n : ℕ) (j : ℤ) : CP1 :=
  uDir (seqProd B n (j - n))

/-- Unfolding identity for `uSeq`. -/
theorem uSeq_def (B : ℤ → Mat2ℂ) (n : ℕ) (j : ℤ) :
    uSeq B n j = uDir (seqProd B n (j - n)) := by rfl

end SequenceConditions

/-! ### 3. Dynamical $\mathrm{M}(2, \mathbb{C})$-cocycles and sequence hulls -/

section CocyclesAndHull

/-- Integer iteration $T^j$ of a homeomorphism $T : \Omega \simeq_t \Omega$. -/
def homeoIter {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) : ℤ → Ω → Ω
  | Int.ofNat k => T^[k]
  | Int.negSucc k => (T.symm)^[k + 1]

/-- `homeoIter T 0 ω = ω`. -/
@[simp, grind =]
theorem homeoIter_zero {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (ω : Ω) :
    homeoIter T 0 ω = ω := by rfl

/-- `homeoIter T 1 ω = T ω`. -/
@[simp, grind =]
theorem homeoIter_one {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (ω : Ω) :
    homeoIter T 1 ω = T ω := by rfl

/-- `homeoIter T (-1) ω = T.symm ω`. -/
@[simp, grind =]
theorem homeoIter_neg_one {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (ω : Ω) :
    homeoIter T (-1) ω = T.symm ω := by rfl

/-- `homeoIter T (n : ℕ) ω = T^[n] ω`. -/
@[simp]
theorem homeoIter_natCast {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (n : ℕ) (ω : Ω) :
    homeoIter T (n : ℤ) ω = T^[n] ω := by rfl

/-- Continuity of `homeoIter T j` for every $j \in \mathbb{Z}$. -/
@[continuity, fun_prop]
theorem continuous_homeoIter {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (j : ℤ) :
    Continuous (homeoIter T j) := by
  cases j with
  | ofNat k => exact T.continuous.iterate k
  | negSucc k => exact T.symm.continuous.iterate (k + 1)

/-- Step identity `homeoIter T (j + 1) ω = T (homeoIter T j ω)`. -/
theorem homeoIter_add_one {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (j : ℤ) (ω : Ω) :
    homeoIter T (j + 1) ω = T (homeoIter T j ω) := by
  cases j with
  | ofNat k =>
    change T^[k + 1] ω = T (T^[k] ω)
    exact Function.iterate_succ_apply' T k ω
  | negSucc k =>
    cases k with
    | zero =>
      change homeoIter T 0 ω = T (T.symm ω)
      simp
    | succ k =>
      have h1 : (Int.negSucc (k + 1) : ℤ) + 1 = Int.negSucc k := by omega
      rw [h1]
      change (T.symm)^[k + 1] ω = T ((T.symm)^[k + 2] ω)
      rw [Function.iterate_succ_apply' T.symm (k + 1) ω, Homeomorph.apply_symm_apply]

/-- Step-back identity `homeoIter T (j - 1) ω = T.symm (homeoIter T j ω)`. -/
theorem homeoIter_sub_one {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (j : ℤ) (ω : Ω) :
    homeoIter T (j - 1) ω = T.symm (homeoIter T j ω) := by
  have h := homeoIter_add_one T (j - 1) ω
  rw [sub_add_cancel] at h
  rw [h, Homeomorph.symm_apply_apply]

/-- Group action law `homeoIter T (j + k) ω = homeoIter T j (homeoIter T k ω)`. -/
theorem homeoIter_add {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (j k : ℤ) (ω : Ω) :
    homeoIter T (j + k) ω = homeoIter T j (homeoIter T k ω) := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show (i : ℤ) + 1 + k = (i + k) + 1 by ring, homeoIter_add_one, ih, homeoIter_add_one]
  | pred i ih =>
    rw [show (-(i : ℤ) - 1) + k = (-(i : ℤ) + k) - 1 by ring, homeoIter_sub_one, ih,
      homeoIter_sub_one]

/-- Sequence along the orbit of $\omega$ under cocycle $(T, A)$: $B^\omega(j) = A(T^j \omega)$. -/
def cocycleOrbit {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ) (ω : Ω)
    (j : ℤ) : Mat2ℂ :=
  A (homeoIter T j ω)

/-- Unfolding identity for `cocycleOrbit`. -/
theorem cocycleOrbit_def {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ)
    (ω : Ω) (j : ℤ) : cocycleOrbit T A ω j = A (homeoIter T j ω) := by rfl

/-- Cocycle product $A_n(\omega) = A(T^{n-1} \omega) \cdots A(\omega)$ for $n \ge 1$ and
$A_0(\omega) = I_2$. -/
def cocycleProd {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ)
    (n : ℕ) (ω : Ω) : Mat2ℂ :=
  seqProd (cocycleOrbit T A ω) n 0

/-- Unfolding identity for `cocycleProd`. -/
theorem cocycleProd_def {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ)
    (n : ℕ) (ω : Ω) : cocycleProd T A n ω = seqProd (cocycleOrbit T A ω) n 0 := by rfl

/-- `cocycleProd T A 0 ω = 1`. -/
@[simp, grind =]
theorem cocycleProd_zero {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ)
    (ω : Ω) : cocycleProd T A 0 ω = 1 := by rfl

/-- `cocycleProd T A 1 ω = A ω`. -/
@[simp, grind =]
theorem cocycleProd_one {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ)
    (ω : Ω) : cocycleProd T A 1 ω = A ω := by
  simp [cocycleProd_def, cocycleOrbit_def]

/-- Relation between `seqProd` along an orbit and `cocycleProd`:
$(B^\omega)_n(j) = A_n(T^j \omega)$. -/
theorem seqProd_cocycleOrbit {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ)
    (ω : Ω) (n : ℕ) (j : ℤ) :
    seqProd (cocycleOrbit T A ω) n j = cocycleProd T A n (homeoIter T j ω) := by
  rw [cocycleProd_def]
  have heq : cocycleOrbit T A (homeoIter T j ω) = fun k ↦ cocycleOrbit T A ω (k + j) := by
    ext k; simp [cocycleOrbit_def, homeoIter_add]
  rw [heq, seqProd_shift, zero_add]

/-- Continuity of `cocycleProd T A n` when `A` is continuous. -/
@[continuity, fun_prop]
theorem continuous_cocycleProd {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) {A : Ω → Mat2ℂ}
    (hA : Continuous A) (n : ℕ) : Continuous (cocycleProd T A n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have heq : cocycleProd T A (n + 1) =
        fun ω ↦ A (homeoIter T n ω) * cocycleProd T A n ω := by
      ext ω; simp [cocycleProd_def, seqProd_succ, cocycleOrbit_def]
    rw [heq]
    exact (hA.comp (continuous_homeoIter T n)).mul ih

/-- Cocycle (SVG) condition with explicit parameters $(C, \mu)$. -/
def CocycleHasSVGWith {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ)
    (C μ : ℝ) : Prop :=
  0 < C ∧ 1 < μ ∧ (∀ (n : ℕ) (ω : Ω), cocycleProd T A (n + 1) ω ≠ 0) ∧
    ∀ n : ℕ, ∃ M_n : ℝ, M_n < C * μ ^ (-(n : ℤ)) ∧
      ∀ ω : Ω, max (sigma2 (cocycleProd T A n ω) / sigma1 (cocycleProd T A (n + 1) ω))
        (sigma2 (cocycleProd T A n (T ω)) / sigma1 (cocycleProd T A (n + 1) ω)) ≤ M_n

/-- Unfolding identity for `CocycleHasSVGWith`. -/
theorem cocycleHasSVGWith_def {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ)
    (C μ : ℝ) :
    CocycleHasSVGWith T A C μ ↔
      0 < C ∧ 1 < μ ∧ (∀ (n : ℕ) (ω : Ω), cocycleProd T A (n + 1) ω ≠ 0) ∧
        ∀ n : ℕ, ∃ M_n : ℝ, M_n < C * μ ^ (-(n : ℤ)) ∧
          ∀ ω : Ω, max (sigma2 (cocycleProd T A n ω) / sigma1 (cocycleProd T A (n + 1) ω))
            (sigma2 (cocycleProd T A n (T ω)) / sigma1 (cocycleProd T A (n + 1) ω)) ≤ M_n :=
  Iff.rfl

/-- Cocycle (FI) condition with explicit parameters $(C, \mu, \varepsilon)$. -/
def CocycleHasFIWith {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ)
    (C μ ε : ℝ) : Prop :=
  0 < C ∧ 1 < μ ∧ 0 < ε ∧ ε < μ ∧ (∀ (n : ℕ) (ω : Ω), cocycleProd T A (n + 1) ω ≠ 0) ∧
    ∀ n : ℕ, 1 ≤ n → ∃ M_n : ℝ, M_n < C * μ ^ ((1 - ε) * (n : ℝ)) ∧
      ∀ ω : Ω, max (sigma1 (cocycleProd T A n ω) / sigma1 (cocycleProd T A (n + 1) ω))
        (sigma1 (cocycleProd T A n (T ω)) / sigma1 (cocycleProd T A (n + 1) ω)) ≤ M_n

/-- Unfolding identity for `CocycleHasFIWith`. -/
theorem cocycleHasFIWith_def {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ)
    (C μ ε : ℝ) :
    CocycleHasFIWith T A C μ ε ↔
      0 < C ∧ 1 < μ ∧ 0 < ε ∧ ε < μ ∧ (∀ (n : ℕ) (ω : Ω), cocycleProd T A (n + 1) ω ≠ 0) ∧
        ∀ n : ℕ, 1 ≤ n → ∃ M_n : ℝ, M_n < C * μ ^ ((1 - ε) * (n : ℝ)) ∧
          ∀ ω : Ω, max (sigma1 (cocycleProd T A n ω) / sigma1 (cocycleProd T A (n + 1) ω))
            (sigma1 (cocycleProd T A n (T ω)) / sigma1 (cocycleProd T A (n + 1) ω)) ≤ M_n :=
  Iff.rfl

/-- Cocycle $(T, A)$ satisfies both (SVG) and (FI) with a common rate parameter $\mu > 1$. -/
def CocycleHasSVGAndFI {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ) : Prop :=
  ∃ C μ ε : ℝ, CocycleHasSVGWith T A C μ ∧ CocycleHasFIWith T A C μ ε

/-- Unfolding identity for `CocycleHasSVGAndFI`. -/
theorem cocycleHasSVGAndFI_def {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ) :
    CocycleHasSVGAndFI T A ↔
      ∃ C μ ε : ℝ, CocycleHasSVGWith T A C μ ∧ CocycleHasFIWith T A C μ ε := by exact Iff.rfl

/-- Passing cocycle (SVG) to any orbit sequence $B^\omega$. -/
theorem CocycleHasSVGWith.orbit {Ω : Type*} [TopologicalSpace Ω] {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ}
    {C μ : ℝ} (h : CocycleHasSVGWith T A C μ) (ω : Ω) :
    HasSVGWith (cocycleOrbit T A ω) C μ := by
  rcases h with ⟨hC, hμ, hne, hbound⟩
  refine ⟨hC, hμ, fun n j ↦ ?_, fun n ↦ ?_⟩
  · rw [seqProd_cocycleOrbit]; exact hne n (homeoIter T j ω)
  · rcases hbound n with ⟨M_n, hlt, hle⟩
    refine ⟨M_n, hlt, fun j ↦ ?_⟩
    rw [seqProd_cocycleOrbit, seqProd_cocycleOrbit, seqProd_cocycleOrbit, homeoIter_add_one]
    exact hle (homeoIter T j ω)

/-- Passing cocycle (FI) to any orbit sequence $B^\omega$. -/
theorem CocycleHasFIWith.orbit {Ω : Type*} [TopologicalSpace Ω] {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ}
    {C μ ε : ℝ} (h : CocycleHasFIWith T A C μ ε) (ω : Ω) :
    HasFIWith (cocycleOrbit T A ω) C μ ε := by
  rcases h with ⟨hC, hμ, hε, hεμ, hne, hbound⟩
  refine ⟨hC, hμ, hε, hεμ, fun n j ↦ ?_, fun n hn ↦ ?_⟩
  · rw [seqProd_cocycleOrbit]; exact hne n (homeoIter T j ω)
  · rcases hbound n hn with ⟨M_n, hlt, hle⟩
    refine ⟨M_n, hlt, fun j ↦ ?_⟩
    rw [seqProd_cocycleOrbit, seqProd_cocycleOrbit, seqProd_cocycleOrbit, homeoIter_add_one]
    exact hle (homeoIter T j ω)

/-- Dynamical dominated splitting (`\label{d:domination_dynamical}`) with explicit sections
$E^u, E^s : \Omega \to \mathbb{CP}^1$:
(a) continuity of $E^s$ and $E^u$,
(b) invariance $A(\omega)[E^s(\omega)] \subseteq E^s(T\omega)$ and
    $A(\omega)[E^u(\omega)] \subseteq E^u(T\omega)$,
(c) uniform domination $\|A_N(\omega) u\| > \lambda \|A_N(\omega) s\|$ for some $N \ge 1$ and
    $\lambda > 1$. -/
def CocycleHasDominatedSplittingWith {Ω : Type*} [TopologicalSpace Ω]
    (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ) (Eu Es : Ω → CP1) : Prop :=
  (Continuous Es ∧ Continuous Eu) ∧
    (∀ ω : Ω, LineInvariant (A ω) (Es ω) (Es (T ω)) ∧ LineInvariant (A ω) (Eu ω) (Eu (T ω))) ∧
    ∃ N : ℕ, 0 < N ∧ ∃ lam : ℝ, 1 < lam ∧
      ∀ (ω : Ω) (u s : EuclideanSpace ℂ (Fin 2)),
        ‖u‖ = 1 → u ∈ lineSubmodule (Eu ω) → ‖s‖ = 1 → s ∈ lineSubmodule (Es ω) →
          lam * ‖(cocycleProd T A N ω).toEuclideanLin s‖ <
            ‖(cocycleProd T A N ω).toEuclideanLin u‖

/-- Unfolding identity for `CocycleHasDominatedSplittingWith`. -/
theorem cocycleHasDominatedSplittingWith_def {Ω : Type*} [TopologicalSpace Ω]
    (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ) (Eu Es : Ω → CP1) :
    CocycleHasDominatedSplittingWith T A Eu Es ↔
      (Continuous Es ∧ Continuous Eu) ∧
        (∀ ω : Ω, LineInvariant (A ω) (Es ω) (Es (T ω)) ∧
          LineInvariant (A ω) (Eu ω) (Eu (T ω))) ∧
        ∃ N : ℕ, 0 < N ∧ ∃ lam : ℝ, 1 < lam ∧
          ∀ (ω : Ω) (u s : EuclideanSpace ℂ (Fin 2)),
            ‖u‖ = 1 → u ∈ lineSubmodule (Eu ω) → ‖s‖ = 1 → s ∈ lineSubmodule (Es ω) →
              lam * ‖(cocycleProd T A N ω).toEuclideanLin s‖ <
                ‖(cocycleProd T A N ω).toEuclideanLin u‖ := by exact Iff.rfl

/-- Cocycle $(T, A)$ admits a dominated splitting (`\label{d:domination_dynamical}`). -/
def CocycleHasDominatedSplitting {Ω : Type*} [TopologicalSpace Ω]
    (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ) : Prop :=
  ∃ Eu Es : Ω → CP1, CocycleHasDominatedSplittingWith T A Eu Es

/-- Unfolding identity for `CocycleHasDominatedSplitting`. -/
theorem cocycleHasDominatedSplitting_def {Ω : Type*} [TopologicalSpace Ω]
    (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ) :
    CocycleHasDominatedSplitting T A ↔
      ∃ Eu Es : Ω → CP1, CocycleHasDominatedSplittingWith T A Eu Es := by exact Iff.rfl

/-- Left-shift homeomorphism $(T \omega)_n = \omega_{n + 1}$ on
$\mathrm{M}(2, \mathbb{C})^\mathbb{Z}$. -/
def leftShift : (ℤ → Mat2ℂ) ≃ₜ (ℤ → Mat2ℂ) where
  toFun ω n := ω (n + 1)
  invFun ω n := ω (n - 1)
  left_inv ω := by ext n; simp
  right_inv ω := by ext n; simp
  continuous_toFun := continuous_pi fun n ↦ continuous_apply (n + 1)
  continuous_invFun := continuous_pi fun n ↦ continuous_apply (n - 1)

/-- Evaluation of `leftShift`. -/
@[simp, grind =]
theorem leftShift_apply (ω : ℤ → Mat2ℂ) (n : ℤ) : leftShift ω n = ω (n + 1) := by rfl

/-- Evaluation of `leftShift.symm`. -/
@[simp, grind =]
theorem leftShift_symm_apply (ω : ℤ → Mat2ℂ) (n : ℤ) : leftShift.symm ω n = ω (n - 1) := by rfl

/-- Integer iterates of `leftShift`: `(homeoIter leftShift m ω) n = ω (n + m)`. -/
@[simp, grind =]
theorem homeoIter_leftShift_apply (m : ℤ) (ω : ℤ → Mat2ℂ) (n : ℤ) :
    homeoIter leftShift m ω n = ω (n + m) := by
  induction m using Int.induction_on generalizing n with
  | zero => simp
  | succ k ih =>
    rw [homeoIter_add_one, leftShift_apply, ih]
    congr 1; ring
  | pred k ih =>
    rw [homeoIter_sub_one, leftShift_symm_apply, ih]
    congr 1; ring

/-- Hull of a sequence $B \in \mathrm{M}(2, \mathbb{C})^\mathbb{Z}$ (Section 4.2, L827):
$\mathrm{Hull}(B) = \overline{\{T^n(B) : n \in \mathbb{Z}\}}$ in the product topology. -/
def seqHull (B : ℤ → Mat2ℂ) : Set (ℤ → Mat2ℂ) :=
  closure (Set.range fun n : ℤ ↦ homeoIter leftShift n B)

/-- Unfolding identity for `seqHull`. -/
theorem seqHull_def (B : ℤ → Mat2ℂ) :
    seqHull B = closure (Set.range fun n : ℤ ↦ homeoIter leftShift n B) := by rfl

/-- Every shift $T^n(B)$ belongs to `seqHull B`. -/
theorem homeoIter_leftShift_mem_seqHull (B : ℤ → Mat2ℂ) (n : ℤ) :
    homeoIter leftShift n B ∈ seqHull B :=
  subset_closure ⟨n, rfl⟩

/-- `B` itself belongs to `seqHull B`. -/
theorem self_mem_seqHull (B : ℤ → Mat2ℂ) : B ∈ seqHull B :=
  homeoIter_leftShift_mem_seqHull B 0

/-- Evaluation map $F(\omega) = \omega_0$ on $\mathrm{M}(2, \mathbb{C})^\mathbb{Z}$. -/
def hullEval (ω : ℤ → Mat2ℂ) : Mat2ℂ := ω 0

/-- Unfolding identity for `hullEval`. -/
theorem hullEval_def (ω : ℤ → Mat2ℂ) : hullEval ω = ω 0 := by rfl

/-- Continuity of `hullEval`. -/
@[continuity, fun_prop]
theorem continuous_hullEval : Continuous hullEval := continuous_apply 0

end CocyclesAndHull

end Papers.arxiv_2501_15940
