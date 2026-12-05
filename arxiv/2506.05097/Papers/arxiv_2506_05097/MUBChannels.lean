module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Patra, Bihalan Bhattacharya, "A
   study on Heisenberg-Weyl linear maps", arXiv:2506.05097 (v1),
   https://arxiv.org/abs/2506.05097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.MutuallyUnbiasedBases
public import Papers.arxiv_2506_05097.Observables

/-!
# Mutually Unbiased Bases and Generalized Pauli Channels

Formalizes Section 2 of `arXiv:2506.05097v1`: complete systems of mutually unbiased bases
(`MUBSystem`), projective pinching channels, direction maps, generalized Pauli channels,
commutativity of direction maps, and the bijective bridge to the canonical
`QuantumInformation.IsCompleteMUBSet` carrier.

## Main declarations

* `Papers.arxiv_2506_05097.MUBSystem`, `Papers.arxiv_2506_05097.MUBSystem.proj`,
  `Papers.arxiv_2506_05097.MUBSystem.pinchingMap`,
  `Papers.arxiv_2506_05097.MUBSystem.directionMap`,
  `Papers.arxiv_2506_05097.mubGeneralizedPauliChannel`: Section 2 MUB channel definitions.
* `Papers.arxiv_2506_05097.mub_pinchingMap_comp_of_ne`,
  `Papers.arxiv_2506_05097.mub_directionMap_comm`,
  `Papers.arxiv_2506_05097.isQuantumChannel_smul_id_add_sum`,
  `Papers.arxiv_2506_05097.MUBSystem.isQuantumChannel_normalized_directionMap`,
  `Papers.arxiv_2506_05097.MUBSystem.isCompletelyPositiveMap_directionMap`,
  `Papers.arxiv_2506_05097.isQuantumChannel_mubGeneralizedPauliChannel`: Section 2 properties.
* `Papers.arxiv_2506_05097.MUBSystem.basisSet`, `Papers.arxiv_2506_05097.MUBSystem.toMUBSet`,
  `Papers.arxiv_2506_05097.MUBSystem.isOrthonormalBasisSet`,
  `Papers.arxiv_2506_05097.MUBSystem.areMutuallyUnbiased`,
  `Papers.arxiv_2506_05097.MUBSystem.isCompleteMUBSet`,
  `Papers.arxiv_2506_05097.exists_mubSystem_of_isCompleteMUBSet`: equivalence with
  `QuantumInformation.IsCompleteMUBSet`.

## Source correspondence

* `HW_observables.tex` (`arXiv:2506.05097v1`), Section 2
  (lines 138–157, 179–181).
-/

public section

namespace Papers.arxiv_2506_05097

open scoped Matrix ComplexOrder InnerProductSpace

/-! ### Section 2: Mutually unbiased bases and generalized Pauli channels -/

/-- A complete system of $d + 1$ mutually unbiased orthonormal bases on $\mathbb{C}^d$
(Section 2, lines 138–146 of `arXiv:2506.05097v1`). -/
@[ext]
structure MUBSystem (d : ℕ) where
  /-- Basis vector $|\eta^\alpha_r\rangle \in \mathbb{C}^d$ for basis index $\alpha \in
  \{0, \dots, d\}$ and vector index $r \in \{0, \dots, d-1\}$. -/
  vec : Fin (d + 1) → Fin d → (Fin d → ℂ)
  /-- Orthonormality within each basis:
  $\langle \eta^\alpha_r \mid \eta^\alpha_s \rangle = \delta_{r,s}$. -/
  orthonormal : ∀ α r s, star (vec α r) ⬝ᵥ vec α s = if r = s then 1 else 0
  /-- Mutual unbiasedness between distinct bases:
  $|\langle \eta^\alpha_r \mid \eta^\beta_s \rangle|^2 = 1 / d$ for $\alpha \neq \beta$. -/
  unbiased : ∀ α β, α ≠ β → ∀ r s, ‖star (vec α r) ⬝ᵥ vec β s‖ ^ 2 = 1 / (d : ℝ)

/-- Rank-1 ket-bra projection $P^\alpha_r = |\eta^\alpha_r\rangle\langle \eta^\alpha_r|$
associated with `M : MUBSystem d` (Section 2, line 146). -/
def MUBSystem.proj {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1)) (r : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec (M.vec α r) (star (M.vec α r))

theorem MUBSystem.proj_def {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1)) (r : Fin d) :
    M.proj α r = Matrix.vecMulVec (M.vec α r) (star (M.vec α r)) := by rfl

@[simp]
theorem MUBSystem.proj_apply {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1)) (r i j : Fin d) :
    M.proj α r i j = M.vec α r i * star (M.vec α r j) := by rfl

theorem MUBSystem.isHermitian_proj {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1)) (r : Fin d) :
    (M.proj α r).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, mul_comm]

@[simp]
theorem MUBSystem.conjTranspose_proj {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1)) (r : Fin d) :
    (M.proj α r)ᴴ = M.proj α r :=
  M.isHermitian_proj α r

theorem MUBSystem.proj_mul_proj_same {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1))
    (r s : Fin d) :
    M.proj α r * M.proj α s = if r = s then M.proj α r else 0 := by
  ext i j
  have hcalc : (M.proj α r * M.proj α s) i j =
      (star (M.vec α r) ⬝ᵥ M.vec α s) * (M.vec α r i * star (M.vec α s j)) := by
    simp only [Matrix.mul_apply, MUBSystem.proj_apply, dotProduct, Pi.star_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcalc, M.orthonormal α r s]
  split_ifs with hrs <;> [subst hrs; skip] <;> simp

theorem MUBSystem.sum_proj {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1)) :
    ∑ r : Fin d, M.proj α r = 1 := by
  let W : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i r ↦ M.vec α r i
  have hWhW : Wᴴ * W = 1 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    exact M.orthonormal α r s
  have hWW : W * Wᴴ = 1 := mul_eq_one_comm.mp hWhW
  ext i j
  have hlhs : (∑ r : Fin d, M.proj α r) i j = (W * Wᴴ) i j := by
    simp [Matrix.sum_apply, Matrix.mul_apply, W]
  rw [hlhs, hWW]

private lemma vecMulVec_sandwich {d : ℕ} (v : Fin d → ℂ) (σ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.vecMulVec v (star v) * σ * Matrix.vecMulVec v (star v) =
      (Matrix.vecMulVec v (star v) * σ).trace • Matrix.vecMulVec v (star v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
    Matrix.trace, Matrix.diag_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_vecMulVec_mul {d : ℕ} (u w : Fin d → ℂ) :
    (Matrix.vecMulVec u (star u) * Matrix.vecMulVec w (star w)).trace =
      (‖star u ⬝ᵥ w‖ ^ 2 : ℂ) := by
  have hmul : (Matrix.vecMulVec u (star u) * Matrix.vecMulVec w (star w)).trace =
      (star u ⬝ᵥ w) * star (star u ⬝ᵥ w) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

/-- Projective pinching channel $\Phi_\alpha(\sigma) =
\sum_{r=0}^{d-1} P^\alpha_r \sigma P^\alpha_r$ associated with the $\alpha$-th basis of
`M : MUBSystem d` (Eq. `\label{proj}`, line 144). -/
def MUBSystem.pinchingMap {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1)) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun σ := ∑ r : Fin d, M.proj α r * σ * M.proj α r
  map_add' _ _ := by simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]

theorem MUBSystem.pinchingMap_def {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1))
    (σ : Matrix (Fin d) (Fin d) ℂ) :
    M.pinchingMap α σ = ∑ r : Fin d, M.proj α r * σ * M.proj α r := by rfl

@[simp]
theorem MUBSystem.pinchingMap_apply {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1))
    (σ : Matrix (Fin d) (Fin d) ℂ) :
    M.pinchingMap α σ = ∑ r : Fin d, M.proj α r * σ * M.proj α r := by rfl

/-- Every MUB pinching map $\Phi_\alpha$ is a quantum channel. -/
theorem MUBSystem.isQuantumChannel_pinchingMap {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1)) :
    Matrix.IsQuantumChannel (M.pinchingMap α) := by
  have heq : M.pinchingMap α = Matrix.krausChannel (M.proj α) := by
    ext1 σ; simp [M.conjTranspose_proj]
  rw [heq]; apply Matrix.isQuantumChannel_krausChannel
  have hsq : ∀ r : Fin d, (M.proj α r)ᴴ * M.proj α r = M.proj α r := fun r ↦ by
    rw [M.conjTranspose_proj, M.proj_mul_proj_same]; simp
  simp_rw [hsq, M.sum_proj]

/-- Direction map $\mathbf{V}_\alpha = d \Phi_\alpha - \mathcal{I}$ associated with the
$\alpha$-th basis of `M : MUBSystem d` (Section 2, line 140). -/
def MUBSystem.directionMap {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1)) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  (d : ℂ) • M.pinchingMap α - LinearMap.id

theorem MUBSystem.directionMap_def {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1)) :
    M.directionMap α = (d : ℂ) • M.pinchingMap α - LinearMap.id := by rfl

@[simp]
theorem MUBSystem.directionMap_apply {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1))
    (σ : Matrix (Fin d) (Fin d) ℂ) :
    M.directionMap α σ = (d : ℂ) • M.pinchingMap α σ - σ := by rfl

/-- Generalized Pauli channel $\Lambda = p_0 \mathcal{I} + \frac{1}{d-1} \sum_{\alpha=1}^{d+1}
p_\alpha \mathbf{V}_\alpha$ constructed from `M : MUBSystem d` (Eq. `\label{GPauli}`, line 148). -/
noncomputable def mubGeneralizedPauliChannel {d : ℕ} (M : MUBSystem d)
    (p₀ : ℝ) (p : Fin (d + 1) → ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  (p₀ : ℂ) • LinearMap.id +
    (1 / ((d : ℂ) - 1)) • ∑ α : Fin (d + 1), (p α : ℂ) • M.directionMap α

theorem mubGeneralizedPauliChannel_def {d : ℕ} (M : MUBSystem d)
    (p₀ : ℝ) (p : Fin (d + 1) → ℝ) :
    mubGeneralizedPauliChannel M p₀ p =
      (p₀ : ℂ) • LinearMap.id +
        (1 / ((d : ℂ) - 1)) • ∑ α : Fin (d + 1), (p α : ℂ) • M.directionMap α := by rfl

@[simp]
theorem mubGeneralizedPauliChannel_apply {d : ℕ} (M : MUBSystem d)
    (p₀ : ℝ) (p : Fin (d + 1) → ℝ) (σ : Matrix (Fin d) (Fin d) ℂ) :
    mubGeneralizedPauliChannel M p₀ p σ =
      (p₀ : ℂ) • σ +
        (1 / ((d : ℂ) - 1)) • ∑ α : Fin (d + 1), (p α : ℂ) • M.directionMap α σ := by
  simp [mubGeneralizedPauliChannel_def, LinearMap.sum_apply]

/-- Composition of distinct MUB pinching maps depolarizes completely (Section 2, line 156):
for $\alpha \neq \beta$, $\Phi_\alpha(\Phi_\beta(\sigma)) = \frac{1}{d} \mathrm{Tr}(\sigma) I$. -/
theorem mub_pinchingMap_comp_of_ne {d : ℕ} (M : MUBSystem d) {α β : Fin (d + 1)}
    (hαβ : α ≠ β) (σ : Matrix (Fin d) (Fin d) ℂ) :
    M.pinchingMap α (M.pinchingMap β σ) = ((1 / (d : ℂ)) * σ.trace) • 1 := by
  have hβ : M.pinchingMap β σ = ∑ s : Fin d, (M.proj β s * σ).trace • M.proj β s := by
    rw [MUBSystem.pinchingMap_apply]
    exact Finset.sum_congr rfl fun s _ ↦ vecMulVec_sandwich (M.vec β s) σ
  have hα_on_proj : ∀ s : Fin d,
      M.pinchingMap α (M.proj β s) = (1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    intro s; rw [MUBSystem.pinchingMap_apply]
    have hterm : ∀ r : Fin d,
        M.proj α r * M.proj β s * M.proj α r = (1 / (d : ℂ)) • M.proj α r := fun r ↦ by
      rw [MUBSystem.proj_def, MUBSystem.proj_def, vecMulVec_sandwich, trace_vecMulVec_mul,
        ← Complex.ofReal_pow, M.unbiased α β hαβ r s]
      push_cast; rfl
    simp_rw [hterm, ← Finset.smul_sum, M.sum_proj]
  rw [hβ, map_sum]
  simp_rw [LinearMap.map_smul, hα_on_proj, smul_smul]
  rw [← Finset.sum_smul, ← Finset.sum_mul, ← Matrix.trace_sum, ← Finset.sum_mul, M.sum_proj,
    one_mul, mul_comm]

/-- Pairwise commutativity of MUB direction maps:
$\mathbf{V}_\alpha \circ \mathbf{V}_\beta = \mathbf{V}_\beta \circ \mathbf{V}_\alpha$
(Section 2, line 179). -/
theorem mub_directionMap_comm {d : ℕ} (M : MUBSystem d) (α β : Fin (d + 1)) :
    (M.directionMap α).comp (M.directionMap β) = (M.directionMap β).comp (M.directionMap α) := by
  by_cases hαβ : α = β
  · subst hαβ; rfl
  · ext1 σ
    simp only [LinearMap.comp_apply, MUBSystem.directionMap_apply, map_sub, LinearMap.map_smul,
      smul_sub, smul_smul]
    rw [mub_pinchingMap_comp_of_ne M hαβ σ, mub_pinchingMap_comp_of_ne M (Ne.symm hαβ) σ]; abel

/-- Convex combination of the identity map and a finite family of quantum channels is a quantum
channel. -/
theorem isQuantumChannel_smul_id_add_sum {d : ℕ} {ι : Type*} [Fintype ι]
    {Φ : ι → Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hΦ : ∀ i, Matrix.IsQuantumChannel (Φ i))
    {p₀ : ℝ} {p : ι → ℝ} (hp₀ : 0 ≤ p₀) (hp : ∀ i, 0 ≤ p i)
    (hsum : p₀ + ∑ i : ι, p i = 1) :
    Matrix.IsQuantumChannel ((p₀ : ℂ) • LinearMap.id + ∑ i : ι, (p i : ℂ) • Φ i) := by
  refine ⟨fun k X hX ↦ ?_, fun A ↦ ?_⟩
  · have hidT :
        Matrix.idTensorMap (Fin k) ((p₀ : ℂ) • LinearMap.id + ∑ i : ι, (p i : ℂ) • Φ i) X =
          p₀ • X + ∑ i : ι, p i • Matrix.idTensorMap (Fin k) (Φ i) X := by
      ext a b
      simp [Matrix.idTensorMap_apply, LinearMap.sum_apply, Matrix.sum_apply, Complex.real_smul]
    rw [hidT]
    exact (hX.smul hp₀).add
      (Matrix.posSemidef_sum _ fun i _ ↦ ((hΦ i).1 k hX).smul (hp i))
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.sum_apply,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum]
    have htr : ∀ i : ι, (Φ i A).trace = A.trace := fun i ↦ (hΦ i).2 A
    simp_rw [htr]
    simp only [smul_eq_mul, ← Finset.sum_mul, ← add_mul, ← Complex.ofReal_sum,
      ← Complex.ofReal_add, hsum, Complex.ofReal_one, one_mul]

private lemma sum_sub_proj_sandwich {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1))
    (σ : Matrix (Fin d) (Fin d) ℂ) :
    ∑ r : Fin d, ∑ s : Fin d, (M.proj α r - M.proj α s) * σ * (M.proj α r - M.proj α s) =
      (2 : ℂ) • M.directionMap α σ := by
  have hterm : ∀ r s : Fin d,
      (M.proj α r - M.proj α s) * σ * (M.proj α r - M.proj α s) =
        M.proj α r * σ * M.proj α r - M.proj α r * σ * M.proj α s -
          M.proj α s * σ * M.proj α r + M.proj α s * σ * M.proj α s := fun r s ↦ by
    simp only [sub_mul, mul_sub]
    abel
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : ∑ r : Fin d, ∑ _s : Fin d, M.proj α r * σ * M.proj α r =
      (d : ℂ) • M.pinchingMap α σ := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      ← Finset.smul_sum, MUBSystem.pinchingMap_apply]
  have hs4 : ∑ _r : Fin d, ∑ s : Fin d, M.proj α s * σ * M.proj α s =
      (d : ℂ) • M.pinchingMap α σ := by
    rw [Finset.sum_comm]; exact hs1
  have hs2 : ∑ r : Fin d, ∑ s : Fin d, M.proj α r * σ * M.proj α s = σ := by
    simp_rw [← Finset.mul_sum, M.sum_proj, mul_one, ← Finset.sum_mul, M.sum_proj, one_mul]
  have hs3 : ∑ r : Fin d, ∑ s : Fin d, M.proj α s * σ * M.proj α r = σ := by
    rw [Finset.sum_comm]; exact hs2
  rw [hs1, hs2, hs3, hs4, MUBSystem.directionMap_apply]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- For $d \ge 2$, each normalized MUB direction map $\frac{1}{d - 1} \mathbf{V}_\alpha$ is a
quantum channel (Section 2, lines 148–150). -/
theorem MUBSystem.isQuantumChannel_normalized_directionMap {d : ℕ} (hd : 2 ≤ d)
    (M : MUBSystem d) (α : Fin (d + 1)) :
    Matrix.IsQuantumChannel ((1 / ((d : ℂ) - 1)) • M.directionMap α) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hcast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let c : ℝ := 1 / Real.sqrt (2 * ((d : ℝ) - 1))
  have hc_sq : (c : ℂ) * (c : ℂ) = 1 / ((2 : ℂ) * ((d : ℂ) - 1)) := by
    have hr : c * c = 1 / (2 * ((d : ℝ) - 1)) := by
      dsimp only [c]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
    simpa using congrArg Complex.ofReal hr
  let K : Fin d × Fin d → Matrix (Fin d) (Fin d) ℂ := fun rs ↦
    (c : ℂ) • (M.proj α rs.1 - M.proj α rs.2)
  have heq : (1 / ((d : ℂ) - 1)) • M.directionMap α = Matrix.krausChannel K := by
    ext1 σ
    rw [LinearMap.smul_apply, Matrix.krausChannel_apply, Fintype.sum_prod_type]
    have hK : ∀ r s : Fin d,
        K (r, s) * σ * (K (r, s))ᴴ =
          (1 / ((2 : ℂ) * ((d : ℂ) - 1))) •
            ((M.proj α r - M.proj α s) * σ * (M.proj α r - M.proj α s)) := fun r s ↦ by
      simp only [K, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_sub, M.conjTranspose_proj, smul_mul_assoc, mul_smul_comm, smul_smul,
        hc_sq]
    simp_rw [hK, ← Finset.smul_sum]
    rw [sum_sub_proj_sandwich M α σ, smul_smul]
    congr 1
    have hne : (d : ℂ) - 1 ≠ 0 := by exact_mod_cast hd1_pos.ne'
    field_simp [hne]
  rw [heq]
  apply Matrix.isQuantumChannel_krausChannel
  have h1 : ∑ rs : Fin d × Fin d, (K rs)ᴴ * K rs = Matrix.krausChannel K 1 := by
    rw [Matrix.krausChannel_apply]
    refine Finset.sum_congr rfl fun rs _ ↦ ?_
    have hK_herm : (K rs)ᴴ = K rs := by
      simp [K, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub]
    rw [hK_herm, mul_one]
  have hpinch1 : M.pinchingMap α 1 = 1 := by
    rw [MUBSystem.pinchingMap_apply]
    have hsq : ∀ r : Fin d, M.proj α r * 1 * M.proj α r = M.proj α r := fun r ↦ by
      rw [mul_one, M.proj_mul_proj_same]; simp
    simp_rw [hsq, M.sum_proj]
  rw [h1, ← heq, LinearMap.smul_apply, MUBSystem.directionMap_apply, hpinch1]
  have hne : (d : ℂ) - 1 ≠ 0 := by exact_mod_cast hd1_pos.ne'
  have hsub : (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - 1 = ((d : ℂ) - 1) • 1 := by
    rw [sub_smul, one_smul]
  rw [hsub, smul_smul, one_div_mul_cancel hne, one_smul]

/-- Every MUB direction map $\mathbf{V}_\alpha = d \Phi_\alpha - \mathcal{I}$ is completely
positive (Section 2, line 139). -/
theorem MUBSystem.isCompletelyPositiveMap_directionMap {d : ℕ} (M : MUBSystem d)
    (α : Fin (d + 1)) :
    Matrix.IsCompletelyPositiveMap (M.directionMap α) := by
  by_cases hd : 2 ≤ d
  · intro k X hX
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have hcast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hne : (d : ℂ) - 1 ≠ 0 := by exact_mod_cast hd1_pos.ne'
    have hcp := (M.isQuantumChannel_normalized_directionMap hd α).1 k hX
    have hidT :
        Matrix.idTensorMap (Fin k) (M.directionMap α) X =
          ((d : ℝ) - 1) •
            Matrix.idTensorMap (Fin k) ((1 / ((d : ℂ) - 1)) • M.directionMap α) X := by
      ext a b
      simp only [Matrix.idTensorMap_apply, LinearMap.smul_apply, Matrix.smul_apply,
        Complex.real_smul, smul_eq_mul]
      push_cast
      rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
    rw [hidT]
    exact hcp.smul hd1_pos.le
  · have hzero : M.directionMap α = 0 := by
      ext1 σ
      have hsub := sum_sub_proj_sandwich M α σ
      have hlhs :
          ∑ r : Fin d, ∑ s : Fin d, (M.proj α r - M.proj α s) * σ * (M.proj α r - M.proj α s) =
            0 := by
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
        have hrs : r = s := Fin.ext (by have := r.isLt; have := s.isLt; omega)
        rw [hrs, sub_self, zero_mul, zero_mul]
      rw [hlhs] at hsub
      simpa [LinearMap.zero_apply, smul_smul] using congrArg ((2 : ℂ)⁻¹ • ·) hsub.symm
    intro k X _
    have hid0 : Matrix.idTensorMap (Fin k) (M.directionMap α) X = 0 := by
      rw [hzero]
      ext a b
      simp [Matrix.idTensorMap_apply]
    rw [hid0]
    exact Matrix.PosSemidef.zero

/-- When $(p_0, p_1, \dots, p_{d+1})$ is a probability distribution and $d \ge 2$, the MUB
generalized Pauli map `mubGeneralizedPauliChannel M p₀ p` is a quantum channel
(Eq. `\label{GPauli}`, lines 147–150). -/
theorem isQuantumChannel_mubGeneralizedPauliChannel {d : ℕ} (hd : 2 ≤ d) (M : MUBSystem d)
    {p₀ : ℝ} {p : Fin (d + 1) → ℝ} (hp₀ : 0 ≤ p₀) (hp : ∀ α, 0 ≤ p α)
    (hsum : p₀ + ∑ α : Fin (d + 1), p α = 1) :
    Matrix.IsQuantumChannel (mubGeneralizedPauliChannel M p₀ p) := by
  have hrew : mubGeneralizedPauliChannel M p₀ p =
      (p₀ : ℂ) • LinearMap.id +
        ∑ α : Fin (d + 1), (p α : ℂ) • ((1 / ((d : ℂ) - 1)) • M.directionMap α) := by
    rw [mubGeneralizedPauliChannel_def, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  rw [hrew]
  exact isQuantumChannel_smul_id_add_sum
    (fun α ↦ M.isQuantumChannel_normalized_directionMap hd α) hp₀ hp hsum

/-! ### Bridge to the canonical `QuantumInformation.IsCompleteMUBSet` carrier -/

private lemma euclideanSpace_inner_toLp {d : ℕ} (u v : Fin d → ℂ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℂ = star u ⬝ᵥ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- The $\alpha$-th orthonormal basis of `M : MUBSystem d` viewed as a subset of
`EuclideanSpace ℂ (Fin d)`. -/
def MUBSystem.basisSet {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1)) :
    Set (EuclideanSpace ℂ (Fin d)) :=
  Set.range fun r : Fin d ↦ WithLp.toLp 2 (M.vec α r)

theorem MUBSystem.basisSet_def {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1)) :
    M.basisSet α = Set.range fun r : Fin d ↦ WithLp.toLp 2 (M.vec α r) := by rfl

/-- The family of all $d + 1$ bases of `M : MUBSystem d` viewed as a set of subsets of
`EuclideanSpace ℂ (Fin d)`. -/
def MUBSystem.toMUBSet {d : ℕ} (M : MUBSystem d) :
    Set (Set (EuclideanSpace ℂ (Fin d))) :=
  Set.range M.basisSet

theorem MUBSystem.toMUBSet_def {d : ℕ} (M : MUBSystem d) :
    M.toMUBSet = Set.range M.basisSet := by rfl

/-- Each basis of `M : MUBSystem d` is an orthonormal basis set in `EuclideanSpace ℂ (Fin d)`. -/
theorem MUBSystem.isOrthonormalBasisSet {d : ℕ} (M : MUBSystem d) (α : Fin (d + 1)) :
    QuantumInformation.IsOrthonormalBasisSet (EuclideanSpace ℂ (Fin d)) (M.basisSet α) := by
  rw [MUBSystem.basisSet_def]
  apply QuantumInformation.isOrthonormalBasisSet_of_orthonormal_of_card_eq_finrank
  · rw [orthonormal_iff_ite]
    intro r s
    rw [euclideanSpace_inner_toLp, M.orthonormal α r s]
  · simp

/-- Distinct bases of `M : MUBSystem d` are mutually unbiased in `EuclideanSpace ℂ (Fin d)`. -/
theorem MUBSystem.areMutuallyUnbiased {d : ℕ} [NeZero d] (M : MUBSystem d)
    {α β : Fin (d + 1)} (hαβ : α ≠ β) :
    QuantumInformation.AreMutuallyUnbiased (EuclideanSpace ℂ (Fin d))
      (M.basisSet α) (M.basisSet β) := by
  rw [QuantumInformation.areMutuallyUnbiased_iff_norm_sq]
  refine ⟨?_, M.isOrthonormalBasisSet α, M.isOrthonormalBasisSet β, ?_⟩
  · rw [finrank_euclideanSpace_fin]
    exact NeZero.pos d
  · rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩
    rw [finrank_euclideanSpace_fin, euclideanSpace_inner_toLp, M.unbiased α β hαβ r s, one_div]

/-- For $d \ge 2$, the basis family `M.toMUBSet` of `M : MUBSystem d` is a complete MUB set in
`EuclideanSpace ℂ (Fin d)`. -/
theorem MUBSystem.isCompleteMUBSet {d : ℕ} (hd : 2 ≤ d) (M : MUBSystem d) :
    QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ (Fin d)) M.toMUBSet := by
  have : NeZero d := ⟨by omega⟩
  rw [MUBSystem.toMUBSet_def]
  exact QuantumInformation.isCompleteMUBSet_range_of_pairwise
    (by simp)
    (by simpa [finrank_euclideanSpace_fin] using hd)
    M.basisSet M.isOrthonormalBasisSet (fun _ _ hαβ ↦ M.areMutuallyUnbiased hαβ)

/-- Every complete MUB set $\mathcal{B}$ in `EuclideanSpace ℂ (Fin d)` arises from a
`MUBSystem d`. -/
theorem exists_mubSystem_of_isCompleteMUBSet {d : ℕ}
    {ℬ : Set (Set (EuclideanSpace ℂ (Fin d)))}
    (hℬ : QuantumInformation.IsCompleteMUBSet (EuclideanSpace ℂ (Fin d)) ℬ) :
    ∃ M : MUBSystem d, M.toMUBSet = ℬ := by
  classical
  have hfin : ℬ.Finite := hℬ.finite
  have hcard : ℬ.ncard = d + 1 := by
    simpa [finrank_euclideanSpace_fin] using hℬ.ncard_eq
  let _ : Fintype ℬ := hfin.fintype
  have hcard_fin : Fintype.card ℬ = d + 1 := by
    rw [← hcard, Set.ncard_eq_toFinset_card ℬ hfin]
    exact (Set.toFinset_card ℬ).symm
  let e : Fin (d + 1) ≃ ℬ := (Fintype.equivFinOfCardEq hcard_fin).symm
  have hex : ∀ α : Fin (d + 1),
      ∃ b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
        Set.range b = (e α : Set (EuclideanSpace ℂ (Fin d))) := by
    intro α
    have hbasis := hℬ.isOrthonormalBasisSet (e α).2
    rcases (QuantumInformation.isOrthonormalBasisSet_iff_exists_orthonormalBasis
      (e α : Set (EuclideanSpace ℂ (Fin d)))).mp hbasis with ⟨b, hb⟩
    refine ⟨b.reindex (finCongr finrank_euclideanSpace_fin), ?_⟩
    rw [← hb]
    ext x
    simp only [Set.mem_range, OrthonormalBasis.reindex_apply]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨(finCongr finrank_euclideanSpace_fin) r, by simp⟩
  choose b hb using hex
  let M : MUBSystem d :=
    { vec := fun α r ↦ (b α r).ofLp
      orthonormal := by
        intro α r s
        have hinner : star (b α r).ofLp ⬝ᵥ (b α s).ofLp = ⟪b α r, b α s⟫_ℂ := by
          simpa using (euclideanSpace_inner_toLp (b α r).ofLp (b α s).ofLp).symm
        rw [hinner]
        exact (orthonormal_iff_ite.mp (b α).orthonormal) r s
      unbiased := by
        intro α β hαβ r s
        have hne : (e α : Set (EuclideanSpace ℂ (Fin d))) ≠
          (e β : Set (EuclideanSpace ℂ (Fin d))) :=
          fun h ↦ hαβ (e.injective (Subtype.ext h))
        have hmub := hℬ.pairwise (e α).2 (e β).2 hne
        have hsq := ((QuantumInformation.areMutuallyUnbiased_iff_norm_sq _ _).mp hmub).2.2.2
          (b α r) (by rw [← hb α]; exact Set.mem_range_self r)
          (b β s) (by rw [← hb β]; exact Set.mem_range_self s)
        have hinner : star (b α r).ofLp ⬝ᵥ (b β s).ofLp = ⟪b α r, b β s⟫_ℂ := by
          simpa using (euclideanSpace_inner_toLp (b α r).ofLp (b β s).ofLp).symm
        rw [hinner, hsq, finrank_euclideanSpace_fin, one_div] }
  refine ⟨M, ?_⟩
  ext S
  simp only [MUBSystem.toMUBSet_def, Set.mem_range]
  constructor
  · rintro ⟨α, rfl⟩
    have hbasis_eq : M.basisSet α = (e α : Set (EuclideanSpace ℂ (Fin d))) := by
      rw [MUBSystem.basisSet_def, ← hb α]
    rw [hbasis_eq]
    exact (e α).2
  · intro hS
    refine ⟨e.symm ⟨S, hS⟩, ?_⟩
    have hbasis_eq :
        M.basisSet (e.symm ⟨S, hS⟩) = (e (e.symm ⟨S, hS⟩) : Set (EuclideanSpace ℂ (Fin d))) := by
      rw [MUBSystem.basisSet_def, ← hb (e.symm ⟨S, hS⟩)]
    rw [hbasis_eq, Equiv.apply_symm_apply]

end Papers.arxiv_2506_05097
