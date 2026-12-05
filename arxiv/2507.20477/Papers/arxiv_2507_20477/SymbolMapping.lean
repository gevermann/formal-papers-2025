module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojun Zhang, Guangxu Zhu, Xiaoming Chen,
   Kaibin Huang, Zhaoyang Zhang, "Rethinking Multi-User Communication in Semantic Domain:
   Enhanced OMDMA by Shuffle-Based Orthogonalization and Diffusion Denoising", arXiv:2507.20477
   (v1), https://arxiv.org/abs/2507.20477. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.Analysis.Complex.Euclidean.Space

/-!
# Shuffle-Based Real-to-Complex Symbol Mapping and Phase Rotation Operators

This module formalizes the shuffle-based real-to-complex channel symbol mapping $\mathcal{C}_k$
and inverse mapping $\mathcal{C}_k^{-1}$, their cross-user composition, Euclidean energy
conservation, and the $90^\circ$-phase-rotation block matrices arising in phase-compensated
multi-user semantic signal recovery in `arXiv:2507.20477v1`.

## Main declarations

- `Papers.«arxiv-2507.20477».finIndexToSum` and `Papers.«arxiv-2507.20477».permToSum`:
  canonical equivalence between flat feature indices `Fin (2 * N)` (and index permutations
  `Equiv.Perm (Fin (2 * N))`) and block-split indices `Fin N ⊕ Fin N` separating in-phase and
  quadrature coordinates.
- `Papers.«arxiv-2507.20477».shuffleFeature`: the real Euclidean linear isometry equivalence
  permuting feature coordinates according to $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,N \oplus
  \mathrm{Fin}\,N)$.
- `Papers.«arxiv-2507.20477».symbolMap`, `Papers.«arxiv-2507.20477».symbolUnmap`, and
  `Papers.«arxiv-2507.20477».symbolEquiv`: the user-specific real-to-complex symbol mapping
  $\mathcal{C}_k : \mathbb{R}^{2N} \to \mathbb{C}^N$ and its inverse $\mathcal{C}_k^{-1}$, built
  on `TauCeti.complexToRealEuclidean`.
- `Papers.«arxiv-2507.20477».symbolUnmap_symbolMap_cross`: cross-user symbol recovery
  $\mathcal{C}_k^{-1}(\mathcal{C}_m(\mathbf{f}))$ equals the composite coordinate shuffle
  `shuffleFeature (σₘ * σₖ⁻¹) f`.
- `Papers.«arxiv-2507.20477».rot90Matrix`, `Papers.«arxiv-2507.20477».permMatrix`,
  `Papers.«arxiv-2507.20477».userRot90Matrix`, and `Papers.«arxiv-2507.20477».userPhaseMatrix`:
  the skew-symmetric orthogonal $90^\circ$-rotation block matrix $\mathbf{P} =
  \begin{bmatrix} 0 & -I_N \\ I_N & 0 \end{bmatrix}$, its permutation conjugation
  $\mathbf{P}_k = \mathbf{\Pi}_k^\top \mathbf{P} \mathbf{\Pi}_k$, and the phase-rotation matrix
  $\cos\theta\, I + \sin\theta\, \mathbf{P}_k$ governing multiplication by $j$ and $e^{j\theta}$
  under $\mathcal{C}_k^{-1}$.

## Source correspondence

- Section II-A (`\label{eq: real to complex mapping}` and inverse recovery, `SGDJSCC_arxiv.tex`
  lines 181–209): `symbolMap`, `symbolUnmap`, `symbolUnmap_symbolMap`, `symbolMap_symbolUnmap`,
  `norm_sq_symbolMap`, `norm_sq_symbolUnmap`.
- Section III-A, shuffle-and-combination mapping and Remark 1 (`SGDJSCC_arxiv.tex`, lines
  266–279): `permToSum`, `abs_sub_perm_eq_zero_iff`, `shuffleFeature`, `symbolMap_apply`,
  `symbolUnmap_apply`, `symbolUnmap_symbolMap_cross`, `cross_shuffle_perm_ne_one`.
- Section III-B, algebraic steps in the proof of Lemma 1 (`\label{lemma: received latent feature}`,
  `SGDJSCC_arxiv.tex`, lines 292–315): `symbolUnmap_add`, `symbolUnmap_smul`, `rot90Matrix`,
  `userRot90Matrix`, `symbolUnmap_I_smul`, `symbolUnmap_cexp_mul`.

## Mathematical notes

- In the proof of Lemma 1 (`SGDJSCC_arxiv.tex`, lines 312–314), the identity for multiplying a
  complex symbol vector by $j$ before applying user $k$'s inverse mapping $\mathcal{C}_k^{-1}$ is
  written with the unpermuted block matrix $\mathbf{P} =
  \begin{bmatrix} \mathbf{0} & -\mathbf{I}_N \\ \mathbf{I}_N & \mathbf{0} \end{bmatrix}$. When
  user $k$'s shuffle $\sigma_k$ is non-trivial, $\mathcal{C}_k^{-1}(j \mathbf{y})$ equals
  $\mathbf{P}_k \mathcal{C}_k^{-1}(\mathbf{y})$ with the conjugated matrix
  $\mathbf{P}_k = \mathbf{\Pi}_k^\top \mathbf{P} \mathbf{\Pi}_k$ (`userRot90Matrix`), as proved
  in `symbolUnmap_I_smul` (and shown distinct from $\mathbf{P}$ for a transposition on $N = 1$ in
  `symbolUnmap_I_smul_ne_rot90Matrix_swap`). Because $\mathbf{P}_k$ remains orthogonal and
  skew-symmetric (`userRot90Matrix_mul_transpose_self`, `userRot90Matrix_add_transpose`), the
  resulting Gaussian covariance in Lemma 1 is unchanged.
-/

public section

namespace Papers.arxiv_2507_20477

open TauCeti
open scoped Matrix

/-! ### Index Splitting and Permutations on `Fin (2 * N)` and `Fin N ⊕ Fin N` -/

/-- Canonical equivalence splitting flat real feature indices `Fin (2 * N)` into the first $N$
in-phase indices (`Sum.inl`) and the last $N$ quadrature indices (`Sum.inr`). -/
def finIndexToSum (N : ℕ) : Fin (2 * N) ≃ Fin N ⊕ Fin N :=
  (finCongr (two_mul N)).trans finSumFinEquiv.symm

theorem finIndexToSum_def (N : ℕ) :
    finIndexToSum N = (finCongr (two_mul N)).trans finSumFinEquiv.symm := by rfl

@[simp] theorem val_finIndexToSum_symm_inl {N : ℕ} (i : Fin N) :
    (((finIndexToSum N).symm (Sum.inl i) : Fin (2 * N)) : ℕ) = i := by
  simp [finIndexToSum_def]

@[simp] theorem val_finIndexToSum_symm_inr {N : ℕ} (i : Fin N) :
    (((finIndexToSum N).symm (Sum.inr i) : Fin (2 * N)) : ℕ) = N + i := by
  simp [finIndexToSum_def, add_comm]

/-- Equivalence transporting a shuffle permutation on `Fin (2 * N)` to a permutation on the
block-split index type `Fin N ⊕ Fin N`. -/
def permToSum (N : ℕ) : Equiv.Perm (Fin (2 * N)) ≃ Equiv.Perm (Fin N ⊕ Fin N) :=
  (finIndexToSum N).permCongr

theorem permToSum_def (N : ℕ) : permToSum N = (finIndexToSum N).permCongr := by rfl

@[simp] theorem permToSum_apply {N : ℕ} (p : Equiv.Perm (Fin (2 * N))) (idx : Fin N ⊕ Fin N) :
    permToSum N p idx = finIndexToSum N (p ((finIndexToSum N).symm idx)) := by rfl

@[simp] theorem permToSum_symm_apply {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (j : Fin (2 * N)) :
    (permToSum N).symm σ j = (finIndexToSum N).symm (σ (finIndexToSum N j)) := by rfl

@[simp] theorem permToSum_one (N : ℕ) : permToSum N 1 = 1 := by ext idx; simp

@[simp] theorem permToSum_mul {N : ℕ} (p q : Equiv.Perm (Fin (2 * N))) :
    permToSum N (p * q) = permToSum N p * permToSum N q :=
  Equiv.permCongr_mul (finIndexToSum N) p q

@[simp] theorem permToSum_inv {N : ℕ} (p : Equiv.Perm (Fin (2 * N))) :
    permToSum N p⁻¹ = (permToSum N p)⁻¹ := by
  apply mul_left_cancel (a := permToSum N p)
  rw [← permToSum_mul, mul_inv_cancel, permToSum_one, mul_inv_cancel]

/-- For a permutation $p$ on `Fin M`, the inverse index $p^{-1}(i)$ is the unique index $j$
minimizing $|p(j) - i|$ (attaining distance $0$). -/
theorem abs_sub_perm_eq_zero_iff {M : ℕ} (p : Equiv.Perm (Fin M)) (i j : Fin M) :
    |((p j : ℕ) : ℤ) - ((i : ℕ) : ℤ)| = 0 ↔ j = p.symm i := by
  rw [abs_eq_zero, sub_eq_zero]
  norm_cast
  rw [Fin.val_inj, p.eq_symm_apply]

/-! ### Coordinate Shuffling on Real Euclidean Feature Space -/

/-- Real Euclidean linear isometry equivalence that shuffles the coordinates of a latent feature
vector $f \in \mathbb{R}^{2N}$ according to a permutation $\sigma$, sending coordinate `idx` to
`f (σ idx)`. -/
noncomputable def shuffleFeature {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    EuclideanSpace ℝ (Fin N ⊕ Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm

/-- Explicit `WithLp.toLp` representation of `shuffleFeature σ f`. -/
theorem shuffleFeature_eq_toLp {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    shuffleFeature σ f = WithLp.toLp 2 (fun idx ↦ f (σ idx)) := by
  ext idx; simp [shuffleFeature, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

@[simp] theorem shuffleFeature_apply {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (idx : Fin N ⊕ Fin N) :
    shuffleFeature σ f idx = f (σ idx) := by rw [shuffleFeature_eq_toLp]

/-- The inverse of `shuffleFeature σ` equals `shuffleFeature σ.symm`. -/
theorem shuffleFeature_symm {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    (shuffleFeature σ).symm = shuffleFeature σ.symm := by
  ext f idx
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).symm f idx = shuffleFeature σ.symm f idx
  rw [LinearIsometryEquiv.piLpCongrLeft_symm]
  simp [shuffleFeature, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

@[simp] theorem shuffleFeature_symm_apply {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (idx : Fin N ⊕ Fin N) :
    (shuffleFeature σ).symm f idx = f (σ.symm idx) := by
  rw [shuffleFeature_symm, shuffleFeature_apply]

@[simp] theorem shuffleFeature_one {N : ℕ} :
    shuffleFeature (1 : Equiv.Perm (Fin N ⊕ Fin N)) = LinearIsometryEquiv.refl ℝ _ := by
  ext f idx; simp

/-- Applying coordinate shuffle $\tau$ followed by $\sigma$ equals the single shuffle
$\tau \cdot \sigma$, since $(\tau \cdot \sigma)(\mathrm{idx}) = \tau(\sigma(\mathrm{idx}))$. -/
theorem shuffleFeature_comp_apply {N : ℕ} (σ τ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    shuffleFeature σ (shuffleFeature τ f) = shuffleFeature (τ * σ) f := by ext idx; simp

/-- Euclidean norm preservation under `shuffleFeature σ`. -/
theorem norm_shuffleFeature {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : ‖shuffleFeature σ f‖ = ‖f‖ :=
  (shuffleFeature σ).norm_map f

/-! ### Shuffle-Based Real-to-Complex Symbol Mapping and Inverse Mapping -/

/-- Shuffle-based real-to-complex channel symbol mapping $\mathcal{C}_\sigma : \mathbb{R}^{2N} \to
\mathbb{C}^N$, which permutes the real latent feature vector by $\sigma$ and pairs the two blocks
of $N$ coordinates into real and imaginary parts via `TauCeti.complexToRealEuclidean`. -/
noncomputable def symbolMap {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : Fin N → ℂ :=
  (complexToRealEuclidean (Fin N)).symm (shuffleFeature σ f)

theorem symbolMap_def {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    symbolMap σ = fun f ↦ (complexToRealEuclidean (Fin N)).symm (shuffleFeature σ f) := by rfl

/-- Inverse symbol mapping $\mathcal{C}_\sigma^{-1} : \mathbb{C}^N \to \mathbb{R}^{2N}$, which
splits a complex symbol vector into real and imaginary coordinate blocks via
`TauCeti.complexToRealEuclidean` and reverses the user's coordinate permutation $\sigma$. -/
noncomputable def symbolUnmap {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (y : Fin N → ℂ) : EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
  (shuffleFeature σ).symm (complexToRealEuclidean (Fin N) y)

theorem symbolUnmap_def {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    symbolUnmap σ = fun y ↦ (shuffleFeature σ).symm (complexToRealEuclidean (Fin N) y) := by rfl

/-- Bundled real continuous linear equivalence for the user-specific symbol mapping
$\mathcal{C}_\sigma : \mathbb{R}^{2N} \simeq_L \mathbb{C}^N$. -/
noncomputable def symbolEquiv {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    EuclideanSpace ℝ (Fin N ⊕ Fin N) ≃L[ℝ] (Fin N → ℂ) :=
  (shuffleFeature σ).toContinuousLinearEquiv.trans (complexToRealEuclidean (Fin N)).symm

theorem symbolEquiv_def {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    symbolEquiv σ =
      (shuffleFeature σ).toContinuousLinearEquiv.trans (complexToRealEuclidean (Fin N)).symm := by
  rfl

@[simp] theorem symbolEquiv_apply {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : symbolEquiv σ f = symbolMap σ f := by rfl

@[simp] theorem symbolEquiv_symm_apply {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (y : Fin N → ℂ) : (symbolEquiv σ).symm y = symbolUnmap σ y := by rfl

/-- Explicit coordinate formula for `symbolMap`: the $i$-th complex symbol has real part
`f (σ (Sum.inl i))` and imaginary part `f (σ (Sum.inr i))`. -/
@[simp] theorem symbolMap_apply {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (i : Fin N) :
    symbolMap σ f i = (f (σ (Sum.inl i)) : ℂ) + (f (σ (Sum.inr i)) : ℂ) * Complex.I := by
  simp [symbolMap_def, complexToRealEuclidean_symm_apply]

/-- Real part of the `i`-th complex symbol in `symbolMap σ f`. -/
theorem symbolMap_apply_re {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (i : Fin N) :
    (symbolMap σ f i).re = f (σ (Sum.inl i)) := by simp

/-- Imaginary part of the `i`-th complex symbol in `symbolMap σ f`. -/
theorem symbolMap_apply_im {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (i : Fin N) :
    (symbolMap σ f i).im = f (σ (Sum.inr i)) := by simp

/-- Under a flat permutation $p \in \mathrm{Perm}(\mathrm{Fin}\,(2N))$ transported via
`permToSum`, the $i$-th mapped complex symbol pairs flat coordinates $p(i)$ and $p(N + i)$. -/
theorem symbolMap_permToSum_apply {N : ℕ} (p : Equiv.Perm (Fin (2 * N)))
    (fFlat : Fin (2 * N) → ℝ) (i : Fin N) :
    symbolMap (permToSum N p) (WithLp.toLp 2 (fun idx ↦ fFlat ((finIndexToSum N).symm idx))) i =
      (fFlat (p ((finIndexToSum N).symm (Sum.inl i))) : ℂ) +
        (fFlat (p ((finIndexToSum N).symm (Sum.inr i))) : ℂ) * Complex.I := by simp

/-- Explicit coordinate formula for `symbolUnmap`: recovers the real or imaginary component of
`y` at the inverse-shuffled index `σ.symm idx`. -/
@[simp] theorem symbolUnmap_apply {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (y : Fin N → ℂ) (idx : Fin N ⊕ Fin N) :
    symbolUnmap σ y idx = Sum.elim (fun i ↦ (y i).re) (fun i ↦ (y i).im) (σ.symm idx) := by
  simp [symbolUnmap_def]

/-- Exact left inverse property $\mathcal{C}_\sigma^{-1}(\mathcal{C}_\sigma(\mathbf{f})) =
\mathbf{f}$. -/
@[simp] theorem symbolUnmap_symbolMap {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : symbolUnmap σ (symbolMap σ f) = f :=
  (symbolEquiv σ).symm_apply_apply f

/-- Exact right inverse property $\mathcal{C}_\sigma(\mathcal{C}_\sigma^{-1}(\mathbf{y})) =
\mathbf{y}$. -/
@[simp] theorem symbolMap_symbolUnmap {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (y : Fin N → ℂ) :
    symbolMap σ (symbolUnmap σ y) = y :=
  (symbolEquiv σ).apply_symm_apply y

@[simp] theorem symbolMap_zero {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) : symbolMap σ 0 = 0 :=
  (symbolEquiv σ).map_zero

/-- Additivity of the symbol mapping $\mathcal{C}_\sigma$ over real feature vectors. -/
theorem symbolMap_add {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (f g : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    symbolMap σ (f + g) = symbolMap σ f + symbolMap σ g :=
  (symbolEquiv σ).map_add f g

/-- Real-scalar homogeneity $\mathcal{C}_\sigma(c \mathbf{f}) = c \mathcal{C}_\sigma(\mathbf{f})$
of `symbolMap`. -/
theorem symbolMap_smul {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : symbolMap σ (c • f) = c • symbolMap σ f :=
  (symbolEquiv σ).map_smul c f

@[simp] theorem symbolUnmap_zero {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    symbolUnmap σ 0 = 0 := (symbolEquiv σ).symm.map_zero

/-- Additivity of the inverse symbol mapping $\mathcal{C}_\sigma^{-1}$ over complex symbol
vectors. -/
theorem symbolUnmap_add {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (a b : Fin N → ℂ) :
    symbolUnmap σ (a + b) = symbolUnmap σ a + symbolUnmap σ b :=
  (symbolEquiv σ).symm.map_add a b

/-- Negation compatibility of `symbolUnmap`. -/
theorem symbolUnmap_neg {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (y : Fin N → ℂ) :
    symbolUnmap σ (-y) = -symbolUnmap σ y := (symbolEquiv σ).symm.map_neg y

/-- Subtraction compatibility of `symbolUnmap`. -/
theorem symbolUnmap_sub {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (a b : Fin N → ℂ) :
    symbolUnmap σ (a - b) = symbolUnmap σ a - symbolUnmap σ b :=
  (symbolEquiv σ).symm.map_sub a b

/-- Real-scalar homogeneity of the inverse symbol mapping $\mathcal{C}_\sigma^{-1}$. -/
theorem symbolUnmap_smul {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (c : ℝ) (y : Fin N → ℂ) :
    symbolUnmap σ (c • y) = c • symbolUnmap σ y :=
  (symbolEquiv σ).symm.map_smul c y

/-- Scaling a complex symbol vector by a coerced real scalar `(c : ℂ)` commutes with
`symbolUnmap`. -/
theorem symbolUnmap_ofReal_smul {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (c : ℝ)
    (y : Fin N → ℂ) : symbolUnmap σ ((c : ℂ) • y) = c • symbolUnmap σ y := by
  have hc : ((c : ℂ) • y) = c • y := by ext i; simp [Complex.real_smul]
  rw [hc, symbolUnmap_smul]

/-- Finite-sum linearity of `symbolUnmap`. -/
theorem symbolUnmap_sum {N : ℕ} {ι : Type*} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (s : Finset ι) (g : ι → Fin N → ℂ) :
    symbolUnmap σ (∑ m ∈ s, g m) = ∑ m ∈ s, symbolUnmap σ (g m) :=
  map_sum (symbolEquiv σ).symm g s

/-- Total symbol energy $\sum_{i=1}^N |[\mathcal{C}_\sigma(\mathbf{f})]_i|^2$ equals the squared
Euclidean norm $\|\mathbf{f}\|_2^2$ for every shuffle permutation $\sigma$. -/
theorem norm_sq_symbolMap {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    (∑ i : Fin N, ‖symbolMap σ f i‖ ^ 2) = ‖f‖ ^ 2 := by
  calc
    (∑ i : Fin N, ‖symbolMap σ f i‖ ^ 2)
        = ∑ i : Fin N, ((symbolMap σ f i).re ^ 2 + (symbolMap σ f i).im ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    _ = (∑ i : Fin N, shuffleFeature σ f (Sum.inl i) ^ 2) +
          (∑ i : Fin N, shuffleFeature σ f (Sum.inr i) ^ 2) := by simp [Finset.sum_add_distrib]
    _ = ∑ idx : Fin N ⊕ Fin N, shuffleFeature σ f idx ^ 2 :=
          (Fintype.sum_sum_type fun idx ↦ shuffleFeature σ f idx ^ 2).symm
    _ = ‖shuffleFeature σ f‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    _ = ‖f‖ ^ 2 := by rw [norm_shuffleFeature]

/-- Squared Euclidean norm of the inverse-mapped real feature vector equals the total energy of
the complex symbol sequence. -/
theorem norm_sq_symbolUnmap {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (y : Fin N → ℂ) :
    ‖symbolUnmap σ y‖ ^ 2 = ∑ i : Fin N, ‖y i‖ ^ 2 := by
  rw [← norm_sq_symbolMap σ (symbolUnmap σ y), symbolMap_symbolUnmap]

/-- Cross-user symbol mapping followed by inverse mapping $\mathcal{C}_{\sigma_k}^{-1}
(\mathcal{C}_{\sigma_m}(\mathbf{f}))$ produces the composite coordinate shuffle
$\sigma_m \cdot \sigma_k^{-1}$ of $\mathbf{f}$, sending `idx` to `f (σₘ (σₖ.symm idx))`. -/
theorem symbolUnmap_symbolMap_cross {N : ℕ} (σₖ σₘ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    symbolUnmap σₖ (symbolMap σₘ f) = shuffleFeature (σₘ * σₖ⁻¹) f := by
  ext idx; simp [symbolUnmap_def, symbolMap_def, Equiv.Perm.inv_def]

theorem symbolUnmap_symbolMap_cross_apply {N : ℕ} (σₖ σₘ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (idx : Fin N ⊕ Fin N) :
    symbolUnmap σₖ (symbolMap σₘ f) idx = f (σₘ (σₖ.symm idx)) := by
  rw [symbolUnmap_symbolMap_cross]; simp [Equiv.Perm.inv_def]

/-- Distinct user permutations induce a non-identity composite cross-user shuffle
$\sigma_m \cdot \sigma_k^{-1} \neq 1$. -/
theorem cross_shuffle_perm_ne_one {N : ℕ} {σₖ σₘ : Equiv.Perm (Fin N ⊕ Fin N)}
    (hne : σₖ ≠ σₘ) : σₘ * σₖ⁻¹ ≠ 1 :=
  fun h ↦ hne (mul_inv_eq_one.mp h).symm

/-! ### Phase-Rotation Matrices and Multiplication by Complex Phases -/

/-- Canonical $2N \times 2N$ skew-symmetric orthogonal block matrix
$\mathbf{P} = \begin{bmatrix} 0 & -I_N \\ I_N & 0 \end{bmatrix}$ representing multiplication by
the imaginary unit $j$ in unshuffled real-imaginary coordinates. -/
def rot90Matrix (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 (-1) 1 0

theorem rot90Matrix_def (N : ℕ) : rot90Matrix N = Matrix.fromBlocks 0 (-1) 1 0 := by rfl

@[simp] theorem rot90Matrix_inl_inl {N : ℕ} (i j : Fin N) :
    rot90Matrix N (Sum.inl i) (Sum.inl j) = 0 := by rfl

@[simp] theorem rot90Matrix_inl_inr {N : ℕ} (i j : Fin N) :
    rot90Matrix N (Sum.inl i) (Sum.inr j) = -(1 : Matrix (Fin N) (Fin N) ℝ) i j := by rfl

@[simp] theorem rot90Matrix_inr_inl {N : ℕ} (i j : Fin N) :
    rot90Matrix N (Sum.inr i) (Sum.inl j) = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by rfl

@[simp] theorem rot90Matrix_inr_inr {N : ℕ} (i j : Fin N) :
    rot90Matrix N (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- Skew-symmetry $\mathbf{P}^\top = -\mathbf{P}$ of `rot90Matrix N`. -/
theorem rot90Matrix_transpose (N : ℕ) : (rot90Matrix N)ᵀ = -rot90Matrix N := by
  rw [rot90Matrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]; simp

@[simp] theorem rot90Matrix_transpose_mul_self (N : ℕ) : (rot90Matrix N)ᵀ * rot90Matrix N = 1 := by
  rw [rot90Matrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one]

@[simp] theorem rot90Matrix_mul_transpose_self (N : ℕ) : rot90Matrix N * (rot90Matrix N)ᵀ = 1 := by
  rw [rot90Matrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one]

/-- Skew-symmetry sum identity $\mathbf{P} + \mathbf{P}^\top = 0$ of `rot90Matrix N`. -/
theorem rot90Matrix_add_transpose (N : ℕ) : rot90Matrix N + (rot90Matrix N)ᵀ = 0 := by
  rw [rot90Matrix_transpose, add_neg_cancel]

@[simp] theorem rot90Matrix_mul_self (N : ℕ) : rot90Matrix N * rot90Matrix N = -1 := by
  rw [rot90Matrix_def, Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]

/-- Multiplying a complex symbol vector by `Complex.I` corresponds in split real-imaginary
Euclidean coordinates to applying the $90^\circ$-rotation matrix `rot90Matrix N`. -/
theorem complexToRealEuclidean_I_smul {N : ℕ} (y : Fin N → ℂ) :
    complexToRealEuclidean (Fin N) (Complex.I • y) =
      (rot90Matrix N).toEuclideanLin (complexToRealEuclidean (Fin N) y) := by
  ext idx
  change (complexToRealEuclidean (Fin N) (Complex.I • y)) idx =
    ((rot90Matrix N) *ᵥ (complexToRealEuclidean (Fin N) y).ofLp) idx
  cases idx <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- Real $2N \times 2N$ permutation matrix associated with a shuffle permutation $\sigma$, whose
$(i, j)$ entry is $1$ when $\sigma(i) = j$ and $0$ otherwise. -/
def permMatrix {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  σ.permMatrix ℝ

theorem permMatrix_def {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    permMatrix σ = σ.permMatrix ℝ := by rfl

@[simp] theorem permMatrix_apply {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (i j : Fin N ⊕ Fin N) :
    permMatrix σ i j = if σ i = j then 1 else 0 := by
  simp [permMatrix_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

@[simp] theorem permMatrix_one (N : ℕ) : permMatrix (1 : Equiv.Perm (Fin N ⊕ Fin N)) = 1 :=
  Matrix.permMatrix_one

/-- Transpose of `permMatrix σ` equals `permMatrix σ⁻¹`. -/
theorem permMatrix_transpose {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    (permMatrix σ)ᵀ = permMatrix σ⁻¹ :=
  Matrix.transpose_permMatrix σ

@[simp] theorem permMatrix_transpose_mul_self {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    (permMatrix σ)ᵀ * permMatrix σ = 1 := by
  rw [permMatrix_def, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

@[simp] theorem permMatrix_mul_transpose_self {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    permMatrix σ * (permMatrix σ)ᵀ = 1 := by
  rw [permMatrix_def, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

/-- Euclidean linear action of `permMatrix σ` equals `shuffleFeature σ`. -/
theorem permMatrix_toEuclideanLin_apply {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    (permMatrix σ).toEuclideanLin f = shuffleFeature σ f := by
  ext idx
  change ((σ.permMatrix ℝ) *ᵥ f.ofLp) idx = shuffleFeature σ f idx
  rw [Matrix.permMatrix_mulVec]; rfl

/-- Euclidean linear action of `(permMatrix σ)ᵀ` equals `(shuffleFeature σ).symm`. -/
theorem permMatrix_transpose_toEuclideanLin_apply {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (f : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    (permMatrix σ)ᵀ.toEuclideanLin f = (shuffleFeature σ).symm f := by
  rw [permMatrix_transpose, permMatrix_toEuclideanLin_apply]; ext idx; simp [Equiv.Perm.inv_def]

/-- User-conjugated $90^\circ$-rotation matrix $\mathbf{P}_\sigma = \mathbf{\Pi}_\sigma^\top
\mathbf{P} \mathbf{\Pi}_\sigma$, representing multiplication by $j$ in user $\sigma$'s
unshuffled latent feature coordinates. -/
def userRot90Matrix {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  (permMatrix σ)ᵀ * rot90Matrix N * permMatrix σ

theorem userRot90Matrix_def {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    userRot90Matrix σ = (permMatrix σ)ᵀ * rot90Matrix N * permMatrix σ := by rfl

@[simp] theorem userRot90Matrix_one (N : ℕ) :
    userRot90Matrix (1 : Equiv.Perm (Fin N ⊕ Fin N)) = rot90Matrix N := by
  simp [userRot90Matrix_def]

/-- Skew-symmetry $\mathbf{P}_\sigma^\top = -\mathbf{P}_\sigma$ of `userRot90Matrix σ`. -/
theorem userRot90Matrix_transpose {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    (userRot90Matrix σ)ᵀ = -userRot90Matrix σ := by
  simp [userRot90Matrix_def, Matrix.mul_assoc, rot90Matrix_transpose]

private lemma permMatrix_mul_transpose_mul {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    permMatrix σ * ((permMatrix σ)ᵀ * M) = M := by
  rw [← Matrix.mul_assoc, permMatrix_mul_transpose_self, Matrix.one_mul]

/-- Orthogonality $\mathbf{P}_\sigma^\top \mathbf{P}_\sigma = I$ of `userRot90Matrix`. -/
@[simp] theorem userRot90Matrix_transpose_mul_self {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    (userRot90Matrix σ)ᵀ * userRot90Matrix σ = 1 := by
  simp only [userRot90Matrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, permMatrix_mul_transpose_mul]
  rw [← Matrix.mul_assoc (rot90Matrix N)ᵀ, rot90Matrix_transpose_mul_self, Matrix.one_mul,
    permMatrix_transpose_mul_self]

/-- Orthogonality $\mathbf{P}_\sigma \mathbf{P}_\sigma^\top = I$ of `userRot90Matrix`, ensuring
standard Gaussian covariance invariance $\mathbf{P}_\sigma I \mathbf{P}_\sigma^\top = I$. -/
@[simp] theorem userRot90Matrix_mul_transpose_self {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    userRot90Matrix σ * (userRot90Matrix σ)ᵀ = 1 := by
  simp only [userRot90Matrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, permMatrix_mul_transpose_mul]
  rw [← Matrix.mul_assoc (rot90Matrix N), rot90Matrix_mul_transpose_self, Matrix.one_mul,
    permMatrix_transpose_mul_self]

/-- Skew-symmetry $\mathbf{P}_\sigma + \mathbf{P}_\sigma^\top = 0$ of `userRot90Matrix`. -/
theorem userRot90Matrix_add_transpose {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    userRot90Matrix σ + (userRot90Matrix σ)ᵀ = 0 := by
  rw [userRot90Matrix_transpose, add_neg_cancel]

/-- Complex-structure identity $\mathbf{P}_\sigma^2 = -I$ of `userRot90Matrix`. -/
@[simp] theorem userRot90Matrix_mul_self {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) :
    userRot90Matrix σ * userRot90Matrix σ = -1 := by
  simp only [userRot90Matrix_def, Matrix.mul_assoc, permMatrix_mul_transpose_mul]
  rw [← Matrix.mul_assoc (rot90Matrix N), rot90Matrix_mul_self]; simp

/-- Multiplying a complex symbol sequence by $j$ before applying user $\sigma$'s inverse mapping
$\mathcal{C}_\sigma^{-1}$ equals applying `userRot90Matrix σ` to $\mathcal{C}_\sigma^{-1}(y)$. -/
theorem symbolUnmap_I_smul {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (y : Fin N → ℂ) :
    symbolUnmap σ (Complex.I • y) =
      (userRot90Matrix σ).toEuclideanLin (symbolUnmap σ y) := by
  have hxy : complexToRealEuclidean (Fin N) y =
      (permMatrix σ).toEuclideanLin (symbolUnmap σ y) := by
    rw [permMatrix_toEuclideanLin_apply, symbolUnmap_def, LinearIsometryEquiv.apply_symm_apply]
  calc
    symbolUnmap σ (Complex.I • y)
        = (shuffleFeature σ).symm (complexToRealEuclidean (Fin N) (Complex.I • y)) := by
          rw [symbolUnmap_def]
    _ = (permMatrix σ)ᵀ.toEuclideanLin
          ((rot90Matrix N).toEuclideanLin ((permMatrix σ).toEuclideanLin (symbolUnmap σ y))) := by
          rw [complexToRealEuclidean_I_smul, ← permMatrix_transpose_toEuclideanLin_apply, hxy]
    _ = (userRot90Matrix σ).toEuclideanLin (symbolUnmap σ y) := by
          rw [userRot90Matrix_def]; ext idx
          change ((permMatrix σ)ᵀ *ᵥ ((rot90Matrix N) *ᵥ
            ((permMatrix σ) *ᵥ (symbolUnmap σ y).ofLp))) idx =
            (((permMatrix σ)ᵀ * rot90Matrix N * permMatrix σ) *ᵥ (symbolUnmap σ y).ofLp) idx
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Concrete witness on $N = 1$ showing that when $\sigma$ swaps the real and imaginary
coordinates, $\mathcal{C}_\sigma^{-1}(j \mathbf{y})$ differs from the unpermuted action
$\mathbf{P} \mathcal{C}_\sigma^{-1}(\mathbf{y})$. -/
theorem symbolUnmap_I_smul_ne_rot90Matrix_swap :
    symbolUnmap (Equiv.swap (Sum.inl (0 : Fin 1)) (Sum.inr 0))
        (Complex.I • fun _ : Fin 1 ↦ (1 : ℂ)) ≠
      (rot90Matrix 1).toEuclideanLin
        (symbolUnmap (Equiv.swap (Sum.inl (0 : Fin 1)) (Sum.inr 0)) (fun _ : Fin 1 ↦ (1 : ℂ))) := by
  intro h
  have hinl := congr_arg (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v (Sum.inl 0)) h
  have hlhs : symbolUnmap (Equiv.swap (Sum.inl (0 : Fin 1)) (Sum.inr 0))
      (Complex.I • fun _ : Fin 1 ↦ (1 : ℂ)) (Sum.inl 0) = 1 := by simp
  have hrhs : ((rot90Matrix 1).toEuclideanLin
      (symbolUnmap (Equiv.swap (Sum.inl (0 : Fin 1)) (Sum.inr 0))
        (fun _ : Fin 1 ↦ (1 : ℂ)))) (Sum.inl 0) = -1 := by
    change ((rot90Matrix 1) *ᵥ
      (symbolUnmap (Equiv.swap (Sum.inl (0 : Fin 1)) (Sum.inr 0))
        (fun _ : Fin 1 ↦ (1 : ℂ))).ofLp) (Sum.inl 0) = -1
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  linarith

/-- Phase-rotation decomposition of $\mathcal{C}_\sigma^{-1}(e^{j\theta} \mathbf{y})$ into
in-phase and $90^\circ$-rotated quadrature real feature vectors. -/
theorem symbolUnmap_cexp_mul {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (θ : ℝ) (y : Fin N → ℂ) :
    symbolUnmap σ (Complex.exp ((θ : ℂ) * Complex.I) • y) =
      Real.cos θ • symbolUnmap σ y +
        Real.sin θ • (userRot90Matrix σ).toEuclideanLin (symbolUnmap σ y) := by
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) • y =
      Real.cos θ • y + Real.sin θ • (Complex.I • y) := by
    ext i
    rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Complex.real_smul, add_mul, mul_assoc]
  rw [hexp, symbolUnmap_add, symbolUnmap_smul, symbolUnmap_smul, symbolUnmap_I_smul]

/-- Orthogonal matrix $\mathbf{Q}_\sigma(\theta) = \cos\theta\, I + \sin\theta\, \mathbf{P}_\sigma$
representing complex phase rotation $e^{j\theta}$ in user $\sigma$'s real feature space. -/
noncomputable def userPhaseMatrix {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (θ : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Real.cos θ • 1 + Real.sin θ • userRot90Matrix σ

theorem userPhaseMatrix_def {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (θ : ℝ) :
    userPhaseMatrix σ θ = Real.cos θ • 1 + Real.sin θ • userRot90Matrix σ := by rfl

/-- Orthogonality $\mathbf{Q}_\sigma(\theta) \mathbf{Q}_\sigma(\theta)^\top = I$ of
`userPhaseMatrix`. -/
@[simp] theorem userPhaseMatrix_mul_transpose_self {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (θ : ℝ) : userPhaseMatrix σ θ * (userPhaseMatrix σ θ)ᵀ = 1 := by
  have hskew : (userRot90Matrix σ)ᵀ = -userRot90Matrix σ := userRot90Matrix_transpose σ
  have horth : userRot90Matrix σ * userRot90Matrix σ = -1 := userRot90Matrix_mul_self σ
  rw [userPhaseMatrix_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_smul, hskew, smul_neg, ← sub_eq_add_neg, mul_sub, add_mul, add_mul,
    smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, horth]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul, mul_neg]
  linear_combination (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) i j * Real.cos_sq_add_sin_sq θ

@[simp] theorem userPhaseMatrix_transpose_mul_self {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (θ : ℝ) : (userPhaseMatrix σ θ)ᵀ * userPhaseMatrix σ θ = 1 := by
  have hskew : (userRot90Matrix σ)ᵀ = -userRot90Matrix σ := userRot90Matrix_transpose σ
  have horth : userRot90Matrix σ * userRot90Matrix σ = -1 := userRot90Matrix_mul_self σ
  rw [userPhaseMatrix_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_smul, hskew, smul_neg, ← sub_eq_add_neg, mul_add, sub_mul, sub_mul,
    smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, horth]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul, mul_neg]
  linear_combination (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) i j * Real.cos_sq_add_sin_sq θ

/-- Single-matrix Euclidean operator form of `symbolUnmap_cexp_mul`: applying
$\mathcal{C}_\sigma^{-1}$ after phase rotation $e^{j\theta}$ equals applying `userPhaseMatrix σ θ`
to $\mathcal{C}_\sigma^{-1}(\mathbf{y})$. -/
theorem symbolUnmap_cexp_mul_eq_userPhaseMatrix {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (θ : ℝ) (y : Fin N → ℂ) :
    symbolUnmap σ (Complex.exp ((θ : ℂ) * Complex.I) • y) =
      (userPhaseMatrix σ θ).toEuclideanLin (symbolUnmap σ y) := by
  have hone : (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ).toEuclideanLin (symbolUnmap σ y) =
      symbolUnmap σ y := by
    ext idx
    change ((1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) *ᵥ (symbolUnmap σ y).ofLp) idx =
      (symbolUnmap σ y).ofLp idx
    rw [Matrix.one_mulVec]
  rw [symbolUnmap_cexp_mul, userPhaseMatrix_def, map_add, map_smul, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hone]

end Papers.arxiv_2507_20477
