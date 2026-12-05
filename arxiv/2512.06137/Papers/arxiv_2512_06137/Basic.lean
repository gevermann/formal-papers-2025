module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chen, Tejas Kotwal, Govind Menon,
   "Entropic Regularization in the Deep Linear Network", arXiv:2512.06137 (v1),
   https://arxiv.org/abs/2512.06137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.FractionalPower
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup

import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Singular-Value Chambers, Boltzmann Entropy, and DLN Metric Operator

Core geometric and algebraic carriers for entropic regularization in the deep linear network (DLN)
on real `d × d` invertible matrices `GL (Fin d) ℝ` and the ordered singular-value chamber
`svChamber d = {σ : Fin d → ℝ | Antitone σ ∧ ∀ i, 0 < σ i}` (`arXiv:2512.06137v1`).

## Main declarations

* `Papers.arxiv_2512_06137.singularValues`, `Papers.arxiv_2512_06137.svChamber`,
  `Papers.arxiv_2512_06137.svChamberOpen`, `Papers.arxiv_2512_06137.diagonalChamber`,
  `Papers.arxiv_2512_06137.regularMatrices`: ordered singular values, closed and open Weyl
  chambers, isotropic diagonal locus, and regular matrix locus.
* `Papers.arxiv_2512_06137.phiN`, `Papers.arxiv_2512_06137.dlnEntropyChamber`,
  `Papers.arxiv_2512_06137.dlnEntropyMatrix`, `Papers.arxiv_2512_06137.dlnEntropyInfChamber`:
  Vandermonde ratio polynomial `Φ_N(a, b)`, finite-depth DLN Boltzmann entropy `S_N`, and
  renormalized infinite-depth entropy `S_∞`.
* `Papers.arxiv_2512_06137.SpectralEnergy`, `Papers.arxiv_2512_06137.freeEnergyChamber`,
  `Papers.arxiv_2512_06137.freeEnergyMatrix`, `Papers.arxiv_2512_06137.schattenEnergy`:
  spectral energies `E(σ) = g(∑ f(σ_i))`, free energy `F_β = E - β⁻¹ S_N`, and Schatten-`p`
  energies.
* `Papers.arxiv_2512_06137.dlnMetricOp`, `Papers.arxiv_2512_06137.dlnMetricInvOp`,
  `Papers.arxiv_2512_06137.dlnMetric`, `Papers.arxiv_2512_06137.chamberMetric`:
  the DLN operator `𝒜_{N,X}(P) = ∑_{p=1}^N (X Xᵀ)^{(N-p)/N} P (Xᵀ X)^{(p-1)/N}`, its inverse,
  the Riemannian metric bilinear form `g^N` on `GL (Fin d) ℝ`, and the chamber metric `g^N_σ`.
* `Papers.arxiv_2512_06137.dlnMetricOp_svd_basis`,
  `Papers.arxiv_2512_06137.dlnMetricOp_svd_basis_ne`,
  `Papers.arxiv_2512_06137.dlnMetricOp_svd_basis_eq`: SVD spectral decomposition and Frobenius
  symmetry/positivity of `𝒜_{N,X}`.

## Source correspondence

* Section 1 (`\label{subsec:results}`, `chen_kotwal_menon-v2.tex`):
  - Eq. `\label{eq:S_N_entropy}`: `dlnEntropyChamber`, `dlnEntropyMatrix`,
    `dlnEntropyChamber_eq_log_ratio`.
  - Eqs. `\label{eq:free_energy_matrix}`, `\label{eq:free_energy_sigma}`: `freeEnergyMatrix`,
    `freeEnergyChamber`.
  - Definition 1.1 (`\label{eq:spectral-energy}`): `SpectralEnergy`.
  - Eqs. `\label{eq:sv-chamber1}`, `\label{eq:sv-chamber-open}`, `\label{eq:schatten-energy}`:
    `svChamber`, `svChamberOpen`, `schattenEnergy`, `diagonalChamber`.
  - Remark 1.4 (`\label{eq:renormalized_entropy}`): `dlnEntropyInfChamber`.
* Section 2 (`\label{sec:geometry}`):
  - Eqs. `\label{eq:def-gN}`, `\label{eq:chamber-metric}`: `dlnMetricOp`, `dlnMetric`,
    `chamberMetric`.
  - Lemma 2.1 (`\label{lem:spectral}`): `dlnMetricOp_trace_symm`, `dlnMetricOp_trace_pos`,
    `dlnMetricOp_svd_basis`, `dlnMetricOp_svd_basis_ne`, `dlnMetricOp_svd_basis_eq`.
* Section 3 (`\label{sec:analyticity}`):
  - Eqs. `\label{eq:PhiN-def}`, `\label{eq:PhiN-poly}`, `\label{eq:PhiN-diag}`: `phiN`,
    `phiN_eq_div`, `phiN_diag`, `phiN_pos`.

## Formalization notes

See `EquilibriaAndRates.lean` and `README.md#formalization-notes` for convex-response and
equilibrium-uniqueness refinements on `SpectralEnergy`.
-/

public section

namespace Papers.arxiv_2512_06137

open Matrix
open scoped BigOperators

/-! ### 1. Singular-Value Chambers and Ordered Singular Values -/

/-- Ordered singular values `σ_1 ≥ ⋯ ≥ σ_d ≥ 0` of a real `d × d` matrix, extracted from its
canonical full singular value decomposition. -/
noncomputable def singularValues {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) : Fin d → ℝ :=
  (Matrix.canonicalFullSVD X).s ∘ Fin.cast (min_self d).symm

/-- Definitional expansion of `singularValues`. -/
theorem singularValues_def {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    singularValues X = (Matrix.canonicalFullSVD X).s ∘ Fin.cast (min_self d).symm := by rfl

/-- Ordered singular values are nonincreasing (`Antitone`). -/
theorem singularValues_antitone {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) :
    Antitone (singularValues X) := by
  intro i j hij
  exact (Matrix.isFullSVD_canonicalFullSVD X).2.2.2.1 hij

/-- Ordered singular values are nonnegative. -/
theorem singularValues_nonneg {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    0 ≤ singularValues X i :=
  (Matrix.isFullSVD_canonicalFullSVD X).2.2.1 _

/-- Any full singular value decomposition of `X` has singular values equal to `singularValues X`. -/
theorem singularValues_eq_of_isFullSVD {d : ℕ} {D : Matrix.FullSVD d d}
    {X : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsFullSVD X) (i : Fin d) :
    D.s (Fin.cast (min_self d).symm i) = singularValues X i := by
  rw [singularValues_def, Function.comp_apply,
    hD.singularValues_eq, (Matrix.isFullSVD_canonicalFullSVD X).singularValues_eq]

/-- Left and right multiplication by orthogonal matrices preserves `singularValues`. -/
theorem singularValues_orthogonal_mul {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    singularValues (U * X * V) = singularValues X := by
  let D₀ := Matrix.canonicalFullSVD X
  have hD₀ : D₀.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
  have hVt : Vᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa only [Matrix.transpose_transpose] using
      (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hV
  let D : Matrix.FullSVD d d := ⟨U * D₀.U, D₀.s, Vᵀ * D₀.V⟩
  have hD : D.IsFullSVD (U * X * V) := by
    refine ⟨Submonoid.mul_mem _ hU hD₀.1, Submonoid.mul_mem _ hVt hD₀.2.1,
      hD₀.2.2.1, hD₀.2.2.2.1, ?_⟩
    have hX : X = D₀.eval := hD₀.2.2.2.2
    rw [hX, Matrix.FullSVD.eval_def, Matrix.FullSVD.eval_def]
    simp only [D, Matrix.FullSVD.sigmaMatrix_def, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  funext i
  exact (singularValues_eq_of_isFullSVD hD i).symm

/-- For an invertible matrix `X : GL (Fin d) ℝ`, every singular value is strictly positive. -/
theorem singularValues_pos_of_gl {d : ℕ} (X : GL (Fin d) ℝ) (i : Fin d) :
    0 < singularValues (X : Matrix (Fin d) (Fin d) ℝ) i := by
  have hD := (Matrix.isFullSVD_canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).toOrderedThinSVD
  rw [singularValues_def, Function.comp_apply, ← Matrix.FullSVD.toThin_s,
    hD.singularValues_pos_iff_lt_rank]
  have hfull : (X : Matrix (Fin d) (Fin d) ℝ).rank = d := by
    rw [Matrix.rank_of_isUnit _ X.isUnit, Fintype.card_fin]
  rw [hfull]
  exact i.2

/-- For a diagonal matrix with nonnegative nonincreasing entries `σ`, `singularValues`
recovers `σ`. -/
theorem singularValues_diagonal {d : ℕ} {σ : Fin d → ℝ}
    (hanti : Antitone σ) (hnonneg : ∀ i, 0 ≤ σ i) :
    singularValues (Matrix.diagonal σ) = σ := by
  let D : Matrix.FullSVD d d := ⟨1, σ ∘ Fin.cast (min_self d), 1⟩
  have hD : D.IsFullSVD (Matrix.diagonal σ) := by
    refine ⟨Submonoid.one_mem _, Submonoid.one_mem _, fun i ↦ hnonneg _, ?_, ?_⟩
    · intro i j hij
      exact hanti hij
    · ext i j
      simp only [D, Matrix.FullSVD.eval_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
        Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply, Function.comp_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp [hij, hval]
  funext i
  have heq := singularValues_eq_of_isFullSVD hD i
  simpa [D] using heq.symm

/-- The closed singular-value chamber `𝒮_d = {σ ∈ ℝ^d : σ_1 ≥ ⋯ ≥ σ_d > 0}`. -/
def svChamber (d : ℕ) : Set (Fin d → ℝ) :=
  {σ | Antitone σ ∧ ∀ i, 0 < σ i}

@[simp]
theorem mem_svChamber_iff {d : ℕ} {σ : Fin d → ℝ} :
    σ ∈ svChamber d ↔ Antitone σ ∧ ∀ i, 0 < σ i := by rfl

/-- The open singular-value chamber `𝒮_d^∘ = {σ ∈ ℝ^d : σ_1 > ⋯ > σ_d > 0}`. -/
def svChamberOpen (d : ℕ) : Set (Fin d → ℝ) :=
  {σ | StrictAnti σ ∧ ∀ i, 0 < σ i}

@[simp]
theorem mem_svChamberOpen_iff {d : ℕ} {σ : Fin d → ℝ} :
    σ ∈ svChamberOpen d ↔ StrictAnti σ ∧ ∀ i, 0 < σ i := by rfl

/-- Every point of `svChamberOpen d` lies in `svChamber d`. -/
theorem svChamberOpen_subset_svChamber (d : ℕ) : svChamberOpen d ⊆ svChamber d := by
  intro _ h
  rw [mem_svChamberOpen_iff] at h
  exact mem_svChamber_iff.mpr ⟨h.1.antitone, h.2⟩

/-- `svChamber d` is a convex subset of `Fin d → ℝ`. -/
theorem convex_svChamber (d : ℕ) : Convex ℝ (svChamber d) := by
  intro σ₁ h₁ σ₂ h₂ a b ha hb hab
  rw [mem_svChamber_iff] at h₁ h₂ ⊢
  refine ⟨fun i j hij ↦ add_le_add (mul_le_mul_of_nonneg_left (h₁.1 hij) ha)
    (mul_le_mul_of_nonneg_left (h₂.1 hij) hb), fun i ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simpa using h₂.2 i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (h₁.2 i)) (mul_nonneg hb (h₂.2 i).le)

/-- `svChamberOpen d` is an open subset of `Fin d → ℝ`. -/
theorem isOpen_svChamberOpen (d : ℕ) : IsOpen (svChamberOpen d) := by
  have heq : svChamberOpen d =
      (⋂ (p : {p : Fin d × Fin d // p.1 < p.2}), {σ : Fin d → ℝ | σ p.1.2 < σ p.1.1}) ∩
      (⋂ i : Fin d, {σ : Fin d → ℝ | 0 < σ i}) := by
    ext σ
    simp only [mem_svChamberOpen_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall, Prod.forall]
    exact ⟨fun ⟨hanti, hpos⟩ ↦ ⟨fun i j hij ↦ hanti hij, hpos⟩,
      fun ⟨hanti, hpos⟩ ↦ ⟨fun i j hij ↦ hanti i j hij, hpos⟩⟩
  rw [heq]
  refine IsOpen.inter (isOpen_iInter_of_finite fun p ↦ ?_) (isOpen_iInter_of_finite fun i ↦ ?_)
  · exact isOpen_lt (continuous_apply p.1.2) (continuous_apply p.1.1)
  · exact isOpen_lt continuous_const (continuous_apply i)

/-- The isotropic diagonal locus `𝒟 = {σ ∈ 𝒮_d : σ_1 = ⋯ = σ_d}`. -/
def diagonalChamber (d : ℕ) : Set (Fin d → ℝ) :=
  {σ ∈ svChamber d | ∀ i j, σ i = σ j}

@[simp]
theorem mem_diagonalChamber_iff {d : ℕ} {σ : Fin d → ℝ} :
    σ ∈ diagonalChamber d ↔ σ ∈ svChamber d ∧ ∀ i j, σ i = σ j := by rfl

/-- Constant vector `vecDiag d s = (s, …, s)`. -/
def vecDiag (d : ℕ) (s : ℝ) : Fin d → ℝ := fun _ ↦ s

@[simp]
theorem vecDiag_apply (d : ℕ) (s : ℝ) (i : Fin d) : vecDiag d s i = s := by rfl

/-- Definitional expansion of `vecDiag`. -/
theorem vecDiag_def (d : ℕ) (s : ℝ) : vecDiag d s = fun _ ↦ s := by rfl

/-- For `s > 0`, `vecDiag d s` lies in `diagonalChamber d`. -/
theorem vecDiag_mem_diagonalChamber {d : ℕ} {s : ℝ} (hs : 0 < s) :
    vecDiag d s ∈ diagonalChamber d := by
  rw [mem_diagonalChamber_iff, mem_svChamber_iff, vecDiag_def]
  exact ⟨⟨antitone_const, fun _ ↦ hs⟩, fun _ _ ↦ rfl⟩

/-- For `s > 0`, `vecDiag d s` lies in `svChamber d`. -/
theorem vecDiag_mem_svChamber {d : ℕ} {s : ℝ} (hs : 0 < s) :
    vecDiag d s ∈ svChamber d :=
  (mem_diagonalChamber_iff.mp (vecDiag_mem_diagonalChamber hs)).1

/-- The singular values of any invertible matrix lie in `svChamber d`. -/
theorem singularValues_mem_svChamber {d : ℕ} (X : GL (Fin d) ℝ) :
    singularValues (X : Matrix (Fin d) (Fin d) ℝ) ∈ svChamber d :=
  mem_svChamber_iff.mpr ⟨singularValues_antitone _, singularValues_pos_of_gl X⟩

/-- The regular matrix locus `𝔐_reg = {X ∈ GL_d(ℝ) : σ_1(X) > ⋯ > σ_d(X) > 0}`. -/
def regularMatrices (d : ℕ) : Set (GL (Fin d) ℝ) :=
  {X | singularValues (X : Matrix (Fin d) (Fin d) ℝ) ∈ svChamberOpen d}

@[simp]
theorem mem_regularMatrices_iff {d : ℕ} {X : GL (Fin d) ℝ} :
    X ∈ regularMatrices d ↔ singularValues (X : Matrix (Fin d) (Fin d) ℝ) ∈ svChamberOpen d := by
  rfl

/-! ### 2. Polynomial Kernel `Φ_N` and DLN Boltzmann Entropy `S_N` -/

/-- Homogeneous Vandermonde ratio polynomial
`Φ_N(a, b) = ∑_{m = 0}^{N - 1} a^{2(N - 1 - m)} b^{2m}`. -/
def phiN (N : ℕ) (a b : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, a ^ (2 * (N - 1 - m)) * b ^ (2 * m)

/-- Definitional expansion of `phiN`. -/
theorem phiN_def (N : ℕ) (a b : ℝ) :
    phiN N a b = ∑ m ∈ Finset.range N, a ^ (2 * (N - 1 - m)) * b ^ (2 * m) := by rfl

/-- Telescoping polynomial identity `(a^2 - b^2) Φ_N(a, b) = a^{2N} - b^{2N}`. -/
theorem phiN_mul_sub_sq (N : ℕ) (a b : ℝ) :
    (a ^ 2 - b ^ 2) * phiN N a b = a ^ (2 * N) - b ^ (2 * N) := by
  induction N with
  | zero => simp [phiN_def]
  | succ n ih =>
    rw [phiN_def, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, mul_zero, pow_zero,
      one_mul]
    have hsplit : ∑ m ∈ Finset.range n, a ^ (2 * (n - m)) * b ^ (2 * m) =
        a ^ 2 * phiN n a b := by
      rw [phiN_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hlt : m < n := Finset.mem_range.mp hm
      have hexp : 2 * (n - m) = 2 + 2 * (n - 1 - m) := by omega
      rw [hexp, pow_add, mul_assoc]
    rw [hsplit, mul_add, ← mul_assoc, mul_comm (a ^ 2 - b ^ 2) (a ^ 2), mul_assoc, ih]
    have hpow : 2 * (n + 1) = 2 + 2 * n := by omega
    rw [hpow, pow_add, pow_add]
    ring

/-- Quotient formula `Φ_N(a, b) = (a^{2N} - b^{2N}) / (a^2 - b^2)` when `a^2 ≠ b^2`. -/
theorem phiN_eq_div (N : ℕ) {a b : ℝ} (hab : a ^ 2 ≠ b ^ 2) :
    phiN N a b = (a ^ (2 * N) - b ^ (2 * N)) / (a ^ 2 - b ^ 2) := by
  rw [eq_div_iff (sub_ne_zero.mpr hab), mul_comm]
  exact phiN_mul_sub_sq N a b

/-- Diagonal value `Φ_N(a, a) = N a^{2N - 2}` for `1 ≤ N`. -/
theorem phiN_diag {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    phiN N a a = (N : ℝ) * a ^ (2 * N - 2) := by
  rw [phiN_def]
  have hterm : ∀ m ∈ Finset.range N, a ^ (2 * (N - 1 - m)) * a ^ (2 * m) = a ^ (2 * N - 2) := by
    intro m hm
    have hlt : m < N := Finset.mem_range.mp hm
    rw [← pow_add]
    congr 1
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Symmetry `Φ_N(a, b) = Φ_N(b, a)`. -/
theorem phiN_symm (N : ℕ) (a b : ℝ) : phiN N a b = phiN N b a := by
  rw [phiN_def, phiN_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hlt : m < N := Finset.mem_range.mp hm
  have heq : N - 1 - (N - 1 - m) = m := by omega
  rw [heq, mul_comm]

/-- Positivity `Φ_N(a, b) > 0` for `1 ≤ N` and `a, b > 0`. -/
theorem phiN_pos {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < phiN N a b := by
  rw [phiN_def]
  exact Finset.sum_pos (fun m _ ↦ mul_pos (pow_pos ha _) (pow_pos hb _))
    ⟨0, Finset.mem_range.mpr hN⟩

/-- Scaling homogeneity `Φ_N(c a, c b) = c^{2N - 2} Φ_N(a, b)` for `1 ≤ N`. -/
theorem phiN_smul {N : ℕ} (hN : 1 ≤ N) (c a b : ℝ) :
    phiN N (c * a) (c * b) = c ^ (2 * N - 2) * phiN N a b := by
  rw [phiN_def, phiN_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hlt : m < N := Finset.mem_range.mp hm
  rw [mul_pow, mul_pow]
  have hexp : 2 * (N - 1 - m) + 2 * m = 2 * N - 2 := by omega
  calc
    c ^ (2 * (N - 1 - m)) * a ^ (2 * (N - 1 - m)) * (c ^ (2 * m) * b ^ (2 * m))
        = (c ^ (2 * (N - 1 - m)) * c ^ (2 * m)) * (a ^ (2 * (N - 1 - m)) * b ^ (2 * m)) := by
          ring
    _ = c ^ (2 * N - 2) * (a ^ (2 * (N - 1 - m)) * b ^ (2 * m)) := by
          rw [← pow_add, hexp]

/-- DLN Boltzmann entropy `S_N(σ)` on singular-value coordinates `σ : Fin d → ℝ`, written via
the smooth polynomial kernel `Φ_N(σ_i^{1/N}, σ_j^{1/N})` so it agrees globally across repeated
singular values. -/
noncomputable def dlnEntropyChamber (N d : ℕ) (σ : Fin d → ℝ) : ℝ :=
  ((N : ℝ) - 1) * TauCeti.orthogonalGroupVolume d +
    (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
      Real.log (phiN N (σ i ^ ((1 : ℝ) / N)) (σ j ^ ((1 : ℝ) / N)))

/-- Definitional expansion of `dlnEntropyChamber`. -/
theorem dlnEntropyChamber_def (N d : ℕ) (σ : Fin d → ℝ) :
    dlnEntropyChamber N d σ =
      ((N : ℝ) - 1) * TauCeti.orthogonalGroupVolume d +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
          Real.log (phiN N (σ i ^ ((1 : ℝ) / N)) (σ j ^ ((1 : ℝ) / N))) := by rfl

/-- On distinct positive singular values, `dlnEntropyChamber` equals the logarithmic Vandermonde
ratio `(N - 1) c_d + (1/2) ∑_{i < j} log ((σ_i^2 - σ_j^2) / (σ_i^{2/N} - σ_j^{2/N}))`. -/
theorem dlnEntropyChamber_eq_log_ratio {N d : ℕ} (hN : 1 ≤ N) {σ : Fin d → ℝ}
    (hpos : ∀ i, 0 < σ i) (hdist : ∀ i j, i ≠ j → σ i ≠ σ j) :
    dlnEntropyChamber N d σ =
      ((N : ℝ) - 1) * TauCeti.orthogonalGroupVolume d +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
          Real.log ((σ i ^ 2 - σ j ^ 2) /
            (σ i ^ ((2 : ℝ) / N) - σ j ^ ((2 : ℝ) / N))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dlnEntropyChamber_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  have hne : σ i ≠ σ j := hdist i j hij
  set a := σ i ^ ((1 : ℝ) / N)
  set b := σ j ^ ((1 : ℝ) / N)
  have ha2 : a ^ 2 = σ i ^ ((2 : ℝ) / N) := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos i).le]
    congr 1; ring
  have hb2 : b ^ 2 = σ j ^ ((2 : ℝ) / N) := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos j).le]
    congr 1; ring
  have ha2N : a ^ (2 * N) = σ i ^ 2 := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos i).le]
    have hexp : (1 : ℝ) / (N : ℝ) * ((2 * N : ℕ) : ℝ) = (2 : ℕ) := by
      push_cast; field_simp [hN0]
    rw [hexp, Real.rpow_natCast]
  have hb2N : b ^ (2 * N) = σ j ^ 2 := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos j).le]
    have hexp : (1 : ℝ) / (N : ℝ) * ((2 * N : ℕ) : ℝ) = (2 : ℕ) := by
      push_cast; field_simp [hN0]
    rw [hexp, Real.rpow_natCast]
  have hab2 : a ^ 2 ≠ b ^ 2 := by
    rw [ha2, hb2]
    intro heq
    exact hne ((Real.rpow_left_inj (hpos i).le (hpos j).le (div_ne_zero two_ne_zero hN0)).mp heq)
  rw [phiN_eq_div N hab2, ha2, hb2, ha2N, hb2N]

/-- DLN Boltzmann entropy `S_N(X)` on matrices `X : Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def dlnEntropyMatrix (N d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  dlnEntropyChamber N d (singularValues X)

/-- Definitional expansion of `dlnEntropyMatrix`. -/
theorem dlnEntropyMatrix_def (N d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) :
    dlnEntropyMatrix N d X = dlnEntropyChamber N d (singularValues X) := by rfl

/-- Left and right orthogonal invariance of `dlnEntropyMatrix`. -/
theorem dlnEntropyMatrix_orthogonal_mul (N d : ℕ) {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    dlnEntropyMatrix N d (U * X * V) = dlnEntropyMatrix N d X := by
  simp only [dlnEntropyMatrix_def, singularValues_orthogonal_mul hU hV]

/-- Renormalized infinite-depth entropy `S_∞(σ)` on singular-value coordinates, extended
continuously by `σ_i^2` inside the logarithm along `σ_i = σ_j`. -/
noncomputable def dlnEntropyInfChamber (d : ℕ) (σ : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
    Real.log (if σ i = σ j then σ i ^ 2
      else (σ i ^ 2 - σ j ^ 2) / (Real.log (σ i ^ 2) - Real.log (σ j ^ 2)))

/-- Definitional expansion of `dlnEntropyInfChamber`. -/
theorem dlnEntropyInfChamber_def (d : ℕ) (σ : Fin d → ℝ) :
    dlnEntropyInfChamber d σ =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        Real.log (if σ i = σ j then σ i ^ 2
          else (σ i ^ 2 - σ j ^ 2) / (Real.log (σ i ^ 2) - Real.log (σ j ^ 2))) := by rfl

/-! ### 3. Spectral Energies, Free Energy, and Schatten-`p` Energies -/

/-- A spectral energy `E(σ) = g(∑_{i = 1}^d f(σ_i))` with `g : ℝ → ℝ` nondecreasing and
`f : (0, ∞) → ℝ` convex. -/
@[ext]
structure SpectralEnergy where
  /-- Outer nondecreasing scalar response `g : ℝ → ℝ`. -/
  g : ℝ → ℝ
  /-- Inner convex scalar potential `f : ℝ → ℝ` (convex on `(0, ∞)`). -/
  f : ℝ → ℝ
  /-- Monotonicity of `g`. -/
  g_mono : Monotone g
  /-- Convexity of `f` on `(0, ∞)`. -/
  f_convex : ConvexOn ℝ (Set.Ioi 0) f

/-- Evaluation of a spectral energy on singular-value coordinates `σ : Fin d → ℝ`. -/
def SpectralEnergy.evalChamber (E : SpectralEnergy) {d : ℕ} (σ : Fin d → ℝ) : ℝ :=
  E.g (∑ i : Fin d, E.f (σ i))

@[simp]
theorem SpectralEnergy.evalChamber_apply (E : SpectralEnergy) {d : ℕ} (σ : Fin d → ℝ) :
    E.evalChamber σ = E.g (∑ i : Fin d, E.f (σ i)) := by rfl

/-- Evaluation of a spectral energy on a `d × d` matrix `X` via `singularValues X`. -/
noncomputable def SpectralEnergy.evalMatrix (E : SpectralEnergy) {d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  E.evalChamber (singularValues X)

/-- Definitional expansion of `SpectralEnergy.evalMatrix`. -/
theorem SpectralEnergy.evalMatrix_def (E : SpectralEnergy) {d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℝ) :
    E.evalMatrix X = E.evalChamber (singularValues X) := by rfl

/-- Left and right orthogonal invariance of `SpectralEnergy.evalMatrix`. -/
theorem SpectralEnergy.evalMatrix_orthogonal_mul (E : SpectralEnergy) {d : ℕ}
    {U V : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    E.evalMatrix (U * X * V) = E.evalMatrix X := by
  simp only [SpectralEnergy.evalMatrix_def, singularValues_orthogonal_mul hU hV]

/-- Free energy `F_β(σ) = E(σ) - β⁻¹ S_N(σ)` on singular-value coordinates. -/
noncomputable def freeEnergyChamber (E : SpectralEnergy) (N d : ℕ) (β : ℝ)
    (σ : Fin d → ℝ) : ℝ :=
  E.evalChamber σ - β⁻¹ * dlnEntropyChamber N d σ

/-- Definitional expansion of `freeEnergyChamber`. -/
theorem freeEnergyChamber_def (E : SpectralEnergy) (N d : ℕ) (β : ℝ) (σ : Fin d → ℝ) :
    freeEnergyChamber E N d β σ = E.evalChamber σ - β⁻¹ * dlnEntropyChamber N d σ := by rfl

/-- Free energy `F_β(X) = E(X) - β⁻¹ S_N(X)` on `d × d` matrices. -/
noncomputable def freeEnergyMatrix (E : SpectralEnergy) (N d : ℕ) (β : ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  E.evalMatrix X - β⁻¹ * dlnEntropyMatrix N d X

/-- Definitional expansion of `freeEnergyMatrix`. -/
theorem freeEnergyMatrix_def (E : SpectralEnergy) (N d : ℕ) (β : ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) :
    freeEnergyMatrix E N d β X = E.evalMatrix X - β⁻¹ * dlnEntropyMatrix N d X := by rfl

/-- Compatibility `freeEnergyMatrix E N d β X = freeEnergyChamber E N d β (singularValues X)`. -/
theorem freeEnergyMatrix_eq_freeEnergyChamber (E : SpectralEnergy) (N d : ℕ) (β : ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) :
    freeEnergyMatrix E N d β X = freeEnergyChamber E N d β (singularValues X) := by
  rw [freeEnergyMatrix_def, freeEnergyChamber_def, E.evalMatrix_def, dlnEntropyMatrix_def]

/-- Left and right orthogonal invariance of `freeEnergyMatrix`. -/
theorem freeEnergyMatrix_orthogonal_mul (E : SpectralEnergy) (N d : ℕ) (β : ℝ)
    {U V : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    freeEnergyMatrix E N d β (U * X * V) = freeEnergyMatrix E N d β X := by
  simp only [freeEnergyMatrix_eq_freeEnergyChamber, singularValues_orthogonal_mul hU hV]

/-- Schatten-`p` spectral energy `E_p(σ) = (1 / p) ∑_{i = 1}^d σ_i^p` for `1 ≤ p`. -/
noncomputable def schattenEnergy (p : ℝ) (hp : 1 ≤ p) : SpectralEnergy where
  g := id
  f := fun s ↦ (1 / p) * s ^ p
  g_mono := monotone_id
  f_convex := ((convexOn_rpow (by linarith)).subset
    (fun _ hx ↦ le_of_lt hx) (convex_Ioi 0)).smul (by positivity)

@[simp]
theorem schattenEnergy_g (p : ℝ) (hp : 1 ≤ p) : (schattenEnergy p hp).g = id := by rfl

@[simp]
theorem schattenEnergy_f (p : ℝ) (hp : 1 ≤ p) (s : ℝ) :
    (schattenEnergy p hp).f s = (1 / p) * s ^ p := by rfl

theorem schattenEnergy_evalChamber (p : ℝ) (hp : 1 ≤ p) {d : ℕ} (σ : Fin d → ℝ) :
    (schattenEnergy p hp).evalChamber σ = (1 / p) * ∑ i : Fin d, σ i ^ p := by
  simp [SpectralEnergy.evalChamber_apply, Finset.mul_sum]

/-! ### 4. DLN Metric Operator `𝒜_{N,X}`, Matrix Metric `g^N`, and Chamber Metric `g^N_σ` -/

/-- The DLN linear operator
`𝒜_{N,X}(P) = ∑_{p = 0}^{N - 1} (X Xᵀ)^{(N - 1 - p)/N} P (Xᵀ X)^{p / N}`
on `Matrix (Fin d) (Fin d) ℝ`, defined directly via spectral fractional powers
`Matrix.posSemidefRpow` (corresponding to `p' = p + 1 ∈ {1, …, N}`). -/
noncomputable def dlnMetricOp (N d : ℕ) (X : GL (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun P :=
    ∑ p ∈ Finset.range N,
      Matrix.posSemidefRpow (((N - 1 - p : ℕ) : ℝ) / (N : ℝ))
        ((X : Matrix (Fin d) (Fin d) ℝ) * (X : Matrix (Fin d) (Fin d) ℝ)ᵀ) * P *
      Matrix.posSemidefRpow ((p : ℝ) / (N : ℝ))
        ((X : Matrix (Fin d) (Fin d) ℝ)ᵀ * (X : Matrix (Fin d) (Fin d) ℝ))
  map_add' P Q := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Definitional expansion of `dlnMetricOp`. -/
theorem dlnMetricOp_apply (N d : ℕ) (X : GL (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricOp N d X P =
      ∑ p ∈ Finset.range N,
        Matrix.posSemidefRpow (((N - 1 - p : ℕ) : ℝ) / (N : ℝ))
          ((X : Matrix (Fin d) (Fin d) ℝ) * (X : Matrix (Fin d) (Fin d) ℝ)ᵀ) * P *
        Matrix.posSemidefRpow ((p : ℝ) / (N : ℝ))
          ((X : Matrix (Fin d) (Fin d) ℝ)ᵀ * (X : Matrix (Fin d) (Fin d) ℝ)) := by rfl

/-- Spectral evaluation of `Matrix.posSemidefRpow r (U * diagonal (s^2) * Uᵀ)` for orthogonal `U`
and strictly positive diagonal `s`. -/
theorem posSemidefRpow_orthogonal_conj_diagonal_sq {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {s : Fin d → ℝ} (hs : ∀ k, 0 < s k) (r : ℝ) :
    Matrix.posSemidefRpow r (U * Matrix.diagonal (fun k ↦ s k ^ 2) * Uᵀ) =
      U * Matrix.diagonal (fun k ↦ s k ^ (2 * r)) * Uᵀ := by
  let f : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x ^ r
  have hUgram : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hUorth : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
  set D := Matrix.diagonal (fun k ↦ s k ^ 2)
  have hDherm : D.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose]
  have hAherm : (U * D * Uᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [D, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hinter : (U * D * Uᵀ) * U = U * D := by
    simp only [Matrix.mul_assoc, hUgram, Matrix.mul_one]
  have hcfc_conj : cfc f (U * D * Uᵀ) = U * cfc f D * Uᵀ := by
    have hmul := Matrix.IsHermitian.cfc_mul_eq_mul_cfc hAherm hDherm hinter f
    calc
      cfc f (U * D * Uᵀ) = cfc f (U * D * Uᵀ) * (U * Uᵀ) := by rw [hUorth, Matrix.mul_one]
      _ = (cfc f (U * D * Uᵀ) * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * cfc f D * Uᵀ := by rw [hmul]
  have hcfc_diag : cfc f D = Matrix.diagonal (fun k ↦ s k ^ (2 * r)) := by
    ext i k
    have heig : Matrix.toEuclideanLin D (EuclideanSpace.single k 1) =
        ((s k ^ 2 : ℝ) : ℝ) • EuclideanSpace.single k 1 := by
      ext j
      simp only [D, Matrix.toEuclideanLin, WithLp.ofLp_smul, EuclideanSpace.single,
        Pi.smul_apply, smul_eq_mul]
      by_cases hjk : j = k <;> simp [hjk]
    have hfk : f (s k ^ 2) = s k ^ (2 * r) := by
      have hsq_pos : 0 < s k ^ 2 := sq_pos_of_pos (hs k)
      simp only [f, hsq_pos.ne', ↓reduceIte]
      rw [← Real.rpow_natCast (s k) 2, ← Real.rpow_mul (hs k).le]
      congr 1
    have h1 := Matrix.IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul hDherm f heig
    have hcol := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) h1
    change (cfc f D *ᵥ Pi.single k (1 : ℝ)) i = f (s k ^ 2) * (Pi.single k (1 : ℝ) : Fin d → ℝ) i
      at hcol
    rw [hfk, Matrix.mulVec_single_one, Matrix.col_apply] at hcol
    by_cases hik : i = k
    · subst hik
      simpa [Matrix.diagonal_apply, Pi.single_apply] using hcol
    · simpa [Matrix.diagonal_apply, Pi.single_apply, hik, Ne.symm hik] using hcol
  rw [Matrix.posSemidefRpow_def, hcfc_conj, hcfc_diag]

/-- Rank-one SVD basis matrix `E_{kl} = u_k v_lᵀ` associated with a full SVD `D`. -/
def svdBasisElem {d : ℕ} (D : Matrix.FullSVD d d) (k l : Fin d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j l)

/-- Definitional expansion of `svdBasisElem`. -/
theorem svdBasisElem_def {d : ℕ} (D : Matrix.FullSVD d d) (k l : Fin d) :
    svdBasisElem D k l = Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j l) := by rfl

private lemma mul_single_mul_transpose_apply {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℝ)
    (k l i j : Fin d) :
    (U * Matrix.single k l (1 : ℝ) * Vᵀ) i j = U i k * V j l := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single l]
  · rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_eq_single k]
    · simp
    · intro a _ ha
      simp [ha.symm]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  · intro b _ hb
    rw [Matrix.mul_apply]
    have h0 : ∑ a : Fin d, U i a * Matrix.single k l (1 : ℝ) a b = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp [hb.symm]
    rw [h0, zero_mul]
  · intro hl
    exact False.elim (hl (Finset.mem_univ l))

private lemma trace_transpose_mul_single {d : ℕ} (M U V : Matrix (Fin d) (Fin d) ℝ)
    (k l : Fin d) :
    (Mᵀ * (U * Matrix.single k l (1 : ℝ) * Vᵀ)).trace = (Uᵀ * M * V) k l := by
  calc
    (Mᵀ * (U * Matrix.single k l (1 : ℝ) * Vᵀ)).trace
        = (Vᵀ * (Mᵀ * U * Matrix.single k l (1 : ℝ))).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
    _ = ((Uᵀ * M * V)ᵀ * Matrix.single k l (1 : ℝ)).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (Uᵀ * M * V) k l := by
          set W := Uᵀ * M * V
          rw [Matrix.trace]
          rw [Finset.sum_eq_single l]
          · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single k]
            · simp [Matrix.transpose_apply]
            · intro a _ ha
              simp [ha.symm]
            · intro hk
              exact False.elim (hk (Finset.mem_univ k))
          · intro b _ hb
            rw [Matrix.diag_apply, Matrix.mul_apply]
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            simp [hb.symm]
          · intro hl
            exact False.elim (hl (Finset.mem_univ l))

/-- Representation of `svdBasisElem D k l` as `D.U * single k l 1 * D.Vᵀ`. -/
theorem svdBasisElem_eq_mul_single {d : ℕ} (D : Matrix.FullSVD d d) (k l : Fin d) :
    svdBasisElem D k l = D.U * Matrix.single k l (1 : ℝ) * D.Vᵀ := by
  ext i j
  rw [svdBasisElem_def, Matrix.vecMulVec_apply, mul_single_mul_transpose_apply]

private lemma trace_transpose_mul_sum_svdBasisElem {d : ℕ} (D : Matrix.FullSVD d d)
    (M : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → Fin d → ℝ) :
    (Mᵀ * ∑ k : Fin d, ∑ l : Fin d, c k l • svdBasisElem D k l).trace =
      ∑ k : Fin d, ∑ l : Fin d, c k l * (D.Uᵀ * M * D.V) k l := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, svdBasisElem_eq_mul_single,
    trace_transpose_mul_single]

/-- In any full SVD `X = U Σ Vᵀ` of `X : GL (Fin d) ℝ`, the rank-one basis matrix
`E_{kl} = u_k v_lᵀ` is an eigenvector of `𝒜_{N,X}` with eigenvalue `Φ_N(σ_k^{1/N}, σ_l^{1/N})`. -/
theorem dlnMetricOp_svd_basis {N d : ℕ} {X : GL (Fin d) ℝ}
    {D : Matrix.FullSVD d d} (hD : D.IsFullSVD (X : Matrix (Fin d) (Fin d) ℝ)) (k l : Fin d) :
    dlnMetricOp N d X (svdBasisElem D k l) =
      phiN N (singularValues (X : Matrix (Fin d) (Fin d) ℝ) k ^ ((1 : ℝ) / N))
        (singularValues (X : Matrix (Fin d) (Fin d) ℝ) l ^ ((1 : ℝ) / N)) •
        svdBasisElem D k l := by
  set σ := singularValues (X : Matrix (Fin d) (Fin d) ℝ)
  have hσ_pos : ∀ i, 0 < σ i := singularValues_pos_of_gl X
  have hUgram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.1
  have hVgram : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.2.1
  have hSigma : D.sigmaMatrix = Matrix.diagonal σ := by
    ext i j
    rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceDIte, ↓reduceIte]
      exact singularValues_eq_of_isFullSVD hD i
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp [hij, hval]
  have hXeval : (X : Matrix (Fin d) (Fin d) ℝ) = D.U * Matrix.diagonal σ * D.Vᵀ := by
    rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, hSigma]
  have hXXt : (X : Matrix (Fin d) (Fin d) ℝ) * (X : Matrix (Fin d) (Fin d) ℝ)ᵀ =
      D.U * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Uᵀ := by
    calc
      (X : Matrix (Fin d) (Fin d) ℝ) * (X : Matrix (Fin d) (Fin d) ℝ)ᵀ
          = D.U * (Matrix.diagonal σ * (D.Vᵀ * D.V) * Matrix.diagonal σ) * D.Uᵀ := by
            rw [hXeval]
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
              Matrix.mul_assoc]
      _ = D.U * (Matrix.diagonal σ * Matrix.diagonal σ) * D.Uᵀ := by
            rw [hVgram, Matrix.mul_one]
      _ = D.U * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp only [sq]
  have hXtX : (X : Matrix (Fin d) (Fin d) ℝ)ᵀ * (X : Matrix (Fin d) (Fin d) ℝ) =
      D.V * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Vᵀ := by
    calc
      (X : Matrix (Fin d) (Fin d) ℝ)ᵀ * (X : Matrix (Fin d) (Fin d) ℝ)
          = D.V * (Matrix.diagonal σ * (D.Uᵀ * D.U) * Matrix.diagonal σ) * D.Vᵀ := by
            rw [hXeval]
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
              Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal σ * Matrix.diagonal σ) * D.Vᵀ := by
            rw [hUgram, Matrix.mul_one]
      _ = D.V * Matrix.diagonal (fun i ↦ σ i ^ 2) * D.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp only [sq]
  rw [dlnMetricOp_apply]
  have hterm : ∀ p ∈ Finset.range N,
      Matrix.posSemidefRpow (((N - 1 - p : ℕ) : ℝ) / (N : ℝ))
          ((X : Matrix (Fin d) (Fin d) ℝ) * (X : Matrix (Fin d) (Fin d) ℝ)ᵀ) *
        svdBasisElem D k l *
        Matrix.posSemidefRpow ((p : ℝ) / (N : ℝ))
          ((X : Matrix (Fin d) (Fin d) ℝ)ᵀ * (X : Matrix (Fin d) (Fin d) ℝ)) =
      ((σ k ^ ((1 : ℝ) / N)) ^ (2 * (N - 1 - p)) * (σ l ^ ((1 : ℝ) / N)) ^ (2 * p)) •
        svdBasisElem D k l := by
    intro p _
    rw [hXXt, hXtX,
      posSemidefRpow_orthogonal_conj_diagonal_sq hD.1 hσ_pos,
      posSemidefRpow_orthogonal_conj_diagonal_sq hD.2.1 hσ_pos,
      svdBasisElem_eq_mul_single]
    set d₁ : Fin d → ℝ := fun i ↦ σ i ^ (2 * (((N - 1 - p : ℕ) : ℝ) / (N : ℝ)))
    set d₂ : Fin d → ℝ := fun j ↦ σ j ^ (2 * ((p : ℝ) / (N : ℝ)))
    have hmid : Matrix.diagonal d₁ * Matrix.single k l (1 : ℝ) * Matrix.diagonal d₂ =
        (d₁ k * d₂ l) • Matrix.single k l (1 : ℝ) := by
      ext a b
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply,
        Matrix.smul_apply, smul_eq_mul]
      by_cases hab : k = a ∧ l = b
      · rcases hab with ⟨rfl, rfl⟩
        simp
      · simp [hab]
    have hexp₁ : d₁ k = (σ k ^ ((1 : ℝ) / N)) ^ (2 * (N - 1 - p)) := by
      dsimp only [d₁]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hσ_pos k).le]
      congr 1; push_cast; ring
    have hexp₂ : d₂ l = (σ l ^ ((1 : ℝ) / N)) ^ (2 * p) := by
      dsimp only [d₂]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hσ_pos l).le]
      congr 1; push_cast; ring
    calc
      (D.U * Matrix.diagonal d₁ * D.Uᵀ) * (D.U * Matrix.single k l (1 : ℝ) * D.Vᵀ) *
          (D.V * Matrix.diagonal d₂ * D.Vᵀ)
          = D.U * (Matrix.diagonal d₁ * (D.Uᵀ * D.U) * Matrix.single k l (1 : ℝ) *
              (D.Vᵀ * D.V) * Matrix.diagonal d₂) * D.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.U * (Matrix.diagonal d₁ * Matrix.single k l (1 : ℝ) * Matrix.diagonal d₂) * D.Vᵀ := by
            rw [hUgram, hVgram, Matrix.mul_one, Matrix.mul_one]
      _ = (d₁ k * d₂ l) • (D.U * Matrix.single k l (1 : ℝ) * D.Vᵀ) := by
            rw [hmid, Matrix.mul_smul, Matrix.smul_mul]
      _ = ((σ k ^ ((1 : ℝ) / N)) ^ (2 * (N - 1 - p)) * (σ l ^ ((1 : ℝ) / N)) ^ (2 * p)) •
            (D.U * Matrix.single k l (1 : ℝ) * D.Vᵀ) := by
            rw [hexp₁, hexp₂]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, phiN_def]

/-- Off-diagonal SVD eigenvalue of `𝒜_{N,X}` when `σ_k ≠ σ_l`:
`𝒜_{N,X}(u_k v_lᵀ) = ((σ_k^2 - σ_l^2) / (σ_k^{2/N} - σ_l^{2/N})) u_k v_lᵀ`. -/
theorem dlnMetricOp_svd_basis_ne {N d : ℕ} (hN : 1 ≤ N) {X : GL (Fin d) ℝ}
    {D : Matrix.FullSVD d d} (hD : D.IsFullSVD (X : Matrix (Fin d) (Fin d) ℝ))
    {k l : Fin d}
    (hne : singularValues (X : Matrix (Fin d) (Fin d) ℝ) k ≠
      singularValues (X : Matrix (Fin d) (Fin d) ℝ) l) :
    dlnMetricOp N d X (svdBasisElem D k l) =
      ((singularValues (X : Matrix (Fin d) (Fin d) ℝ) k ^ 2 -
          singularValues (X : Matrix (Fin d) (Fin d) ℝ) l ^ 2) /
        (singularValues (X : Matrix (Fin d) (Fin d) ℝ) k ^ ((2 : ℝ) / N) -
          singularValues (X : Matrix (Fin d) (Fin d) ℝ) l ^ ((2 : ℝ) / N))) •
        svdBasisElem D k l := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set σ := singularValues (X : Matrix (Fin d) (Fin d) ℝ)
  have hσ_pos : ∀ i, 0 < σ i := singularValues_pos_of_gl X
  rw [dlnMetricOp_svd_basis hD k l]
  congr 1
  set a := σ k ^ ((1 : ℝ) / N)
  set b := σ l ^ ((1 : ℝ) / N)
  have ha2 : a ^ 2 = σ k ^ ((2 : ℝ) / N) := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hσ_pos k).le]; congr 1; ring
  have hb2 : b ^ 2 = σ l ^ ((2 : ℝ) / N) := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hσ_pos l).le]; congr 1; ring
  have ha2N : a ^ (2 * N) = σ k ^ 2 := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hσ_pos k).le]
    have hexp : (1 : ℝ) / (N : ℝ) * ((2 * N : ℕ) : ℝ) = (2 : ℕ) := by
      push_cast; field_simp [hN0]
    rw [hexp, Real.rpow_natCast]
  have hb2N : b ^ (2 * N) = σ l ^ 2 := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hσ_pos l).le]
    have hexp : (1 : ℝ) / (N : ℝ) * ((2 * N : ℕ) : ℝ) = (2 : ℕ) := by
      push_cast; field_simp [hN0]
    rw [hexp, Real.rpow_natCast]
  have hab2 : a ^ 2 ≠ b ^ 2 := by
    rw [ha2, hb2]
    intro heq
    exact hne ((Real.rpow_left_inj (hσ_pos k).le (hσ_pos l).le
      (div_ne_zero two_ne_zero hN0)).mp heq)
  rw [phiN_eq_div N hab2, ha2, hb2, ha2N, hb2N]

/-- Diagonal SVD eigenvalue of `𝒜_{N,X}`:
`𝒜_{N,X}(u_k v_kᵀ) = N σ_k^{2 - 2/N} u_k v_kᵀ`. -/
theorem dlnMetricOp_svd_basis_eq {N d : ℕ} (hN : 1 ≤ N) {X : GL (Fin d) ℝ}
    {D : Matrix.FullSVD d d} (hD : D.IsFullSVD (X : Matrix (Fin d) (Fin d) ℝ)) (k : Fin d) :
    dlnMetricOp N d X (svdBasisElem D k k) =
      ((N : ℝ) * singularValues (X : Matrix (Fin d) (Fin d) ℝ) k ^
        (2 - (2 : ℝ) / N)) • svdBasisElem D k k := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set σ := singularValues (X : Matrix (Fin d) (Fin d) ℝ)
  have hσ_pos : ∀ i, 0 < σ i := singularValues_pos_of_gl X
  rw [dlnMetricOp_svd_basis hD k k, phiN_diag hN]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hσ_pos k).le]
  congr 1
  have hsub : ((2 * N - 2 : ℕ) : ℝ) = 2 * (N : ℝ) - 2 := by
    have h2N : 2 ≤ 2 * N := by omega
    rw [Nat.cast_sub h2N]
    push_cast
    ring
  rw [hsub]
  field_simp [hN0]

/-- Expansion of any matrix `Z` in the SVD rank-one basis `svdBasisElem D k l`. -/
theorem eq_sum_svdBasisElem {d : ℕ} {D : Matrix.FullSVD d d}
    (hU : D.U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin d) ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) :
    Z = ∑ k : Fin d, ∑ l : Fin d, (D.Uᵀ * Z * D.V) k l • svdBasisElem D k l := by
  have hUorth : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
  have hVorth : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hV
  set W := D.Uᵀ * Z * D.V
  have hW : W = ∑ k : Fin d, ∑ l : Fin d, W k l • Matrix.single k l (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single W]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ext a b
    by_cases h : k = a ∧ l = b
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp [h]
  calc
    Z = (D.U * D.Uᵀ) * Z * (D.V * D.Vᵀ) := by
          rw [hUorth, hVorth, Matrix.one_mul, Matrix.mul_one]
    _ = D.U * W * D.Vᵀ := by simp only [W, Matrix.mul_assoc]
    _ = D.U * (∑ k : Fin d, ∑ l : Fin d, W k l • Matrix.single k l (1 : ℝ)) * D.Vᵀ := by
          rw [← hW]
    _ = ∑ k : Fin d, ∑ l : Fin d, W k l • svdBasisElem D k l := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
            svdBasisElem_eq_mul_single]

/-- Action of `dlnMetricOp N d X` in any full SVD `D` of `X`. -/
theorem dlnMetricOp_eq_svd {N d : ℕ} {X : GL (Fin d) ℝ}
    {D : Matrix.FullSVD d d} (hD : D.IsFullSVD (X : Matrix (Fin d) (Fin d) ℝ))
    (P : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricOp N d X P =
      ∑ k : Fin d, ∑ l : Fin d,
        (phiN N (singularValues (X : Matrix (Fin d) (Fin d) ℝ) k ^ ((1 : ℝ) / N))
          (singularValues (X : Matrix (Fin d) (Fin d) ℝ) l ^ ((1 : ℝ) / N)) *
          (D.Uᵀ * P * D.V) k l) • svdBasisElem D k l := by
  conv_lhs => rw [eq_sum_svdBasisElem hD.1 hD.2.1 P]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, dlnMetricOp_svd_basis hD, smul_smul, mul_comm]

/-- Symmetry of `𝒜_{N,X}` with respect to the Frobenius inner product `Tr(Pᵀ Q)`. -/
theorem dlnMetricOp_trace_symm (N d : ℕ) (X : GL (Fin d) ℝ)
    (P Q : Matrix (Fin d) (Fin d) ℝ) :
    (Pᵀ * dlnMetricOp N d X Q).trace = ((dlnMetricOp N d X P)ᵀ * Q).trace := by
  simp only [dlnMetricOp_apply, Matrix.mul_sum, Matrix.transpose_sum, Matrix.sum_mul,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  set A := Matrix.posSemidefRpow (((N - 1 - p : ℕ) : ℝ) / (N : ℝ))
    ((X : Matrix (Fin d) (Fin d) ℝ) * (X : Matrix (Fin d) (Fin d) ℝ)ᵀ)
  set B := Matrix.posSemidefRpow ((p : ℝ) / (N : ℝ))
    ((X : Matrix (Fin d) (Fin d) ℝ)ᵀ * (X : Matrix (Fin d) (Fin d) ℝ))
  have hAsymm : Aᵀ = A := Matrix.isSymm_posSemidefRpow _ _
  have hBsymm : Bᵀ = B := Matrix.isSymm_posSemidefRpow _ _
  have htr : ((A * P * B)ᵀ * Q).trace = (Pᵀ * (A * Q * B)).trace := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hAsymm, hBsymm]
    calc
      (B * (Pᵀ * A) * Q).trace = (Q * (B * (Pᵀ * A))).trace := Matrix.trace_mul_comm _ _
      _ = ((Q * B) * Pᵀ * A).trace := by simp only [Matrix.mul_assoc]
      _ = (A * ((Q * B) * Pᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = ((A * Q * B) * Pᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Pᵀ * (A * Q * B)).trace := Matrix.trace_mul_comm _ _
  exact htr.symm

/-- Positive definiteness of `𝒜_{N,X}` with respect to the Frobenius inner product for `1 ≤ N`. -/
theorem dlnMetricOp_trace_pos {N d : ℕ} (hN : 1 ≤ N) (X : GL (Fin d) ℝ)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P ≠ 0) :
    0 < (Pᵀ * dlnMetricOp N d X P).trace := by
  set D := Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)
  have hD : D.IsFullSVD (X : Matrix (Fin d) (Fin d) ℝ) := Matrix.isFullSVD_canonicalFullSVD _
  set σ := singularValues (X : Matrix (Fin d) (Fin d) ℝ)
  have hσ_pos : ∀ k, 0 < σ k := singularValues_pos_of_gl X
  set W := D.Uᵀ * P * D.V
  have hWne : W ≠ 0 := by
    intro h0
    apply hP
    rw [eq_sum_svdBasisElem hD.1 hD.2.1 P]
    change ∑ k : Fin d, ∑ l : Fin d, W k l • svdBasisElem D k l = 0
    simp [h0]
  obtain ⟨k₀, l₀, hkl₀⟩ : ∃ k l, W k l ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hWne (Matrix.ext hall)
  have htr_eq : (Pᵀ * dlnMetricOp N d X P).trace =
      ∑ k : Fin d, ∑ l : Fin d,
        phiN N (σ k ^ ((1 : ℝ) / N)) (σ l ^ ((1 : ℝ) / N)) * (W k l) ^ 2 := by
    rw [dlnMetricOp_eq_svd hD P, trace_transpose_mul_sum_svdBasisElem]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [htr_eq]
  have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ ∑ l : Fin d,
      phiN N (σ k ^ ((1 : ℝ) / N)) (σ l ^ ((1 : ℝ) / N)) * (W k l) ^ 2 := by
    intro k _
    refine Finset.sum_nonneg fun l _ ↦ mul_nonneg
      (phiN_pos hN (Real.rpow_pos_of_pos (hσ_pos k) _)
        (Real.rpow_pos_of_pos (hσ_pos l) _)).le (sq_nonneg _)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnonneg (Finset.mem_univ k₀))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun l _ ↦ mul_nonneg
    (phiN_pos hN (Real.rpow_pos_of_pos (hσ_pos k₀) _)
      (Real.rpow_pos_of_pos (hσ_pos l) _)).le (sq_nonneg _)) (Finset.mem_univ l₀))
  exact mul_pos (phiN_pos hN (Real.rpow_pos_of_pos (hσ_pos k₀) _)
    (Real.rpow_pos_of_pos (hσ_pos l₀) _)) (sq_pos_of_ne_zero hkl₀)

/-- Inverse DLN metric operator `𝒜_{N,X}⁻¹ : 𝕄_d →ₗ[ℝ] 𝕄_d` acting by
`(Φ_N(σ_k^{1/N}, σ_l^{1/N}))⁻¹` on `E_{kl} = u_k v_lᵀ`. -/
noncomputable def dlnMetricInvOp (N d : ℕ) (X : GL (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun Z :=
    let D := Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)
    let σ := singularValues (X : Matrix (Fin d) (Fin d) ℝ)
    ∑ k : Fin d, ∑ l : Fin d,
      ((phiN N (σ k ^ ((1 : ℝ) / N)) (σ l ^ ((1 : ℝ) / N)))⁻¹ *
        (D.Uᵀ * Z * D.V) k l) • svdBasisElem D k l
  map_add' Z₁ Z₂ := by
    dsimp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← add_smul]
    congr 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    ring
  map_smul' c Z := by
    dsimp only [RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul]
    congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Expansion of `dlnMetricInvOp N d X Z` in the canonical SVD basis. -/
theorem dlnMetricInvOp_apply (N d : ℕ) (X : GL (Fin d) ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricInvOp N d X Z =
      ∑ k : Fin d, ∑ l : Fin d,
        ((phiN N (singularValues (X : Matrix (Fin d) (Fin d) ℝ) k ^ ((1 : ℝ) / N))
          (singularValues (X : Matrix (Fin d) (Fin d) ℝ) l ^ ((1 : ℝ) / N)))⁻¹ *
          ((Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).Uᵀ * Z *
            (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).V) k l) •
          svdBasisElem (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)) k l := by rfl

/-- Right inverse identity `𝒜_{N,X} (𝒜_{N,X}⁻¹ Z) = Z` for `1 ≤ N`. -/
theorem dlnMetricOp_dlnMetricInvOp {N d : ℕ} (hN : 1 ≤ N) (X : GL (Fin d) ℝ)
    (Z : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricOp N d X (dlnMetricInvOp N d X Z) = Z := by
  have hD : (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).IsFullSVD
      (X : Matrix (Fin d) (Fin d) ℝ) := Matrix.isFullSVD_canonicalFullSVD _
  have hσ_pos : ∀ k, 0 < singularValues (X : Matrix (Fin d) (Fin d) ℝ) k :=
    singularValues_pos_of_gl X
  rw [dlnMetricInvOp_apply, map_sum]
  conv_rhs => rw [eq_sum_svdBasisElem hD.1 hD.2.1 Z]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, dlnMetricOp_svd_basis hD, smul_smul]
  congr 1
  have hpos : 0 < phiN N (singularValues (X : Matrix (Fin d) (Fin d) ℝ) k ^ ((1 : ℝ) / N))
      (singularValues (X : Matrix (Fin d) (Fin d) ℝ) l ^ ((1 : ℝ) / N)) :=
    phiN_pos hN (Real.rpow_pos_of_pos (hσ_pos k) _) (Real.rpow_pos_of_pos (hσ_pos l) _)
  field_simp [hpos.ne']

/-- Injectivity of `dlnMetricOp N d X` for `1 ≤ N` (from Frobenius positive definiteness). -/
theorem dlnMetricOp_injective {N d : ℕ} (hN : 1 ≤ N) (X : GL (Fin d) ℝ) :
    Function.Injective (dlnMetricOp N d X) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro P hP
  rw [LinearMap.mem_ker] at hP
  by_contra hne
  have hpos := dlnMetricOp_trace_pos hN X hne
  rw [hP, Matrix.mul_zero, Matrix.trace_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Left inverse identity `𝒜_{N,X}⁻¹ (𝒜_{N,X} P) = P` for `1 ≤ N`. -/
theorem dlnMetricInvOp_dlnMetricOp {N d : ℕ} (hN : 1 ≤ N) (X : GL (Fin d) ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricInvOp N d X (dlnMetricOp N d X P) = P := by
  apply dlnMetricOp_injective hN X
  exact dlnMetricOp_dlnMetricInvOp hN X (dlnMetricOp N d X P)

/-- SVD expansion of `dlnMetricInvOp N d X Z` in any full SVD `D` of `X` (`1 ≤ N`). -/
theorem dlnMetricInvOp_eq_svd {N d : ℕ} (hN : 1 ≤ N) {X : GL (Fin d) ℝ}
    {D : Matrix.FullSVD d d} (hD : D.IsFullSVD (X : Matrix (Fin d) (Fin d) ℝ))
    (Z : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetricInvOp N d X Z =
      ∑ k : Fin d, ∑ l : Fin d,
        ((phiN N (singularValues (X : Matrix (Fin d) (Fin d) ℝ) k ^ ((1 : ℝ) / N))
          (singularValues (X : Matrix (Fin d) (Fin d) ℝ) l ^ ((1 : ℝ) / N)))⁻¹ *
          (D.Uᵀ * Z * D.V) k l) • svdBasisElem D k l := by
  have hσ_pos : ∀ k, 0 < singularValues (X : Matrix (Fin d) (Fin d) ℝ) k :=
    singularValues_pos_of_gl X
  apply dlnMetricOp_injective hN X
  rw [dlnMetricOp_dlnMetricInvOp hN, map_sum]
  conv_lhs => rw [eq_sum_svdBasisElem hD.1 hD.2.1 Z]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, dlnMetricOp_svd_basis hD, smul_smul]
  congr 1
  have hpos : 0 < phiN N (singularValues (X : Matrix (Fin d) (Fin d) ℝ) k ^ ((1 : ℝ) / N))
      (singularValues (X : Matrix (Fin d) (Fin d) ℝ) l ^ ((1 : ℝ) / N)) :=
    phiN_pos hN (Real.rpow_pos_of_pos (hσ_pos k) _) (Real.rpow_pos_of_pos (hσ_pos l) _)
  field_simp [hpos.ne']

/-- The DLN Riemannian metric bilinear form `g^N_X(Z₁, Z₂) = Tr(Z₁ᵀ 𝒜_{N,X}⁻¹ Z₂)` on
`T_X GL_d(ℝ) ≅ 𝕄_d`. -/
noncomputable def dlnMetric (N d : ℕ) (X : GL (Fin d) ℝ)
    (Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (Z₁ᵀ * dlnMetricInvOp N d X Z₂).trace

/-- Definitional expansion of `dlnMetric`. -/
theorem dlnMetric_def (N d : ℕ) (X : GL (Fin d) ℝ) (Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetric N d X Z₁ Z₂ = (Z₁ᵀ * dlnMetricInvOp N d X Z₂).trace := by rfl

/-- Explicit SVD-coordinate formula for `dlnMetric N d X Z₁ Z₂` in any full SVD `D` (`1 ≤ N`). -/
theorem dlnMetric_svd_eq_of_isFullSVD {N d : ℕ} (hN : 1 ≤ N) {X : GL (Fin d) ℝ}
    {D : Matrix.FullSVD d d} (hD : D.IsFullSVD (X : Matrix (Fin d) (Fin d) ℝ))
    (Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetric N d X Z₁ Z₂ =
      ∑ k : Fin d, ∑ l : Fin d,
        (phiN N (singularValues (X : Matrix (Fin d) (Fin d) ℝ) k ^ ((1 : ℝ) / N))
          (singularValues (X : Matrix (Fin d) (Fin d) ℝ) l ^ ((1 : ℝ) / N)))⁻¹ *
          (D.Uᵀ * Z₁ * D.V) k l * (D.Uᵀ * Z₂ * D.V) k l := by
  rw [dlnMetric_def, dlnMetricInvOp_eq_svd hN hD Z₂, trace_transpose_mul_sum_svdBasisElem]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Explicit SVD-coordinate formula for `dlnMetric N d X Z₁ Z₂` in the canonical full SVD. -/
theorem dlnMetric_svd_eq {N d : ℕ} (X : GL (Fin d) ℝ) (Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetric N d X Z₁ Z₂ =
      ∑ k : Fin d, ∑ l : Fin d,
        (phiN N (singularValues (X : Matrix (Fin d) (Fin d) ℝ) k ^ ((1 : ℝ) / N))
          (singularValues (X : Matrix (Fin d) (Fin d) ℝ) l ^ ((1 : ℝ) / N)))⁻¹ *
          ((Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).Uᵀ * Z₁ *
            (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).V) k l *
          ((Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).Uᵀ * Z₂ *
            (Matrix.canonicalFullSVD (X : Matrix (Fin d) (Fin d) ℝ)).V) k l := by
  rw [dlnMetric_def, dlnMetricInvOp_apply, trace_transpose_mul_sum_svdBasisElem]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Symmetry of the DLN Riemannian metric `g^N_X`. -/
theorem dlnMetric_symm (N d : ℕ) (X : GL (Fin d) ℝ) (Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ) :
    dlnMetric N d X Z₁ Z₂ = dlnMetric N d X Z₂ Z₁ := by
  rw [dlnMetric_svd_eq, dlnMetric_svd_eq]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Positive definiteness of `g^N_X` on `𝕄_d` for `1 ≤ N` and `X : GL (Fin d) ℝ`. -/
theorem dlnMetric_pos {N d : ℕ} (hN : 1 ≤ N) (X : GL (Fin d) ℝ)
    {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z ≠ 0) :
    0 < dlnMetric N d X Z Z := by
  set P := dlnMetricInvOp N d X Z
  have hPZ : dlnMetricOp N d X P = Z := dlnMetricOp_dlnMetricInvOp hN X Z
  have hne : P ≠ 0 := by
    intro h0
    apply hZ
    rw [← hPZ, h0, map_zero]
  rw [dlnMetric_def]
  change 0 < (Zᵀ * P).trace
  rw [← hPZ, ← dlnMetricOp_trace_symm]
  exact dlnMetricOp_trace_pos hN X hne

/-- Pushforward Riemannian metric `g^N_σ(v, w) = ∑_{i = 1}^d N⁻¹ σ_i^{2/N - 2} v_i w_i`
on `svChamber d`. -/
noncomputable def chamberMetric (N d : ℕ) (σ v w : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ((N : ℝ)⁻¹ * σ i ^ ((2 : ℝ) / N - 2)) * v i * w i

/-- Definitional expansion of `chamberMetric`. -/
theorem chamberMetric_def (N d : ℕ) (σ v w : Fin d → ℝ) :
    chamberMetric N d σ v w =
      ∑ i : Fin d, ((N : ℝ)⁻¹ * σ i ^ ((2 : ℝ) / N - 2)) * v i * w i := by rfl

/-- Symmetry of `chamberMetric`. -/
theorem chamberMetric_symm (N d : ℕ) (σ v w : Fin d → ℝ) :
    chamberMetric N d σ v w = chamberMetric N d σ w v := by
  simp only [chamberMetric_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Positive definiteness of `chamberMetric` when `1 ≤ N` and `∀ i, 0 < σ i`. -/
theorem chamberMetric_pos {N d : ℕ} (hN : 1 ≤ N) {σ : Fin d → ℝ} (hpos : ∀ i, 0 < σ i)
    {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < chamberMetric N d σ v v := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  rw [chamberMetric_def]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ ↦ ?_) (Finset.mem_univ i₀))
  · rw [mul_assoc]
    exact mul_pos (mul_pos (inv_pos.mpr hNpos) (Real.rpow_pos_of_pos (hpos i₀) _))
      (mul_self_pos.mpr hi₀)
  · rw [mul_assoc]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hNpos.le) (Real.rpow_nonneg (hpos i).le _))
      (mul_self_nonneg _)

end Papers.arxiv_2512_06137
