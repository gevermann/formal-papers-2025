module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Mirzaei, Behnam Hashemi, and Vahid
   Azimi-Mousolou, "LREI: A fast numerical solver for quantum Landau–Lifshitz equations",
   arXiv:2508.21200 (v1), https://arxiv.org/abs/2508.21200v1 (DOI: 10.1137/25m1792852). Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2508_21200.EigenmodeSylvester
public import Papers.arxiv_2508_21200.KrylovRollout

/-!
# Block-Structured Sylvester Reduction and Matrix-Free LREI Velocity Assembly

Four-block `(r, N - r)` matrix partitioning, low-rank commutator and Sylvester block reductions,
matrix-free Householder complement evaluation, universal complement-independence of low-rank
velocity factors, and Runge–Kutta / Adams–Bashforth integration bridges for both the quantum
Landau–Lifshitz–Gilbert (q-LLG) and quantum Landau–Lifshitz (q-LL) equations from Mirzaei, Hashemi,
and Azimi-Mousolou, *LREI: A fast numerical solver for quantum Landau–Lifshitz equations*
(`arXiv:2508.21200`). For Subsection 3.4, both the QR-plus-single-sweep count $6 N r^2$ and full
two-sweep count $10 N r^2$ (`lreiComplementTotalFlops`) are established, and universal
complement-independence (`lreiQLLGW_eq_complement_mul`, `lreiQLLW_eq_complement_mul`)
shows that $W$ and $Z$ are invariant over $\mathbb{C}$ without diagonal phase normalization of
$\widetilde{R}$.

## Main declarations (in `namespace Papers.arxiv_2508_21200`)

- `topLeftBlock`, `topRightBlock`, `botLeftBlock`, `botRightBlock`,
  `matrix_eq_iff_blocks_eq`, `concatOrthonormalCols_mul_mul_conjTranspose`,
  `concatOrthonormalCols_mul_mul_conjTranspose_of_botRight_eq_zero`: four-block `(r, N - r)`
  slicing, block extensionality, conjugate-transpose sandwiching, and outer low-rank assembly.
- `qLLGBlockL12`, `qLLGDenom11`, `qLLGDenom12`, `qLLGBlockD11`,
  `qLLGBlockD12`, `qLLGBlockX11`, `qLLGBlockX12`,
  `qLLGBlockX12_eq_diagonal_mul`, `qLLGSylvesterD_blocks_of_isLowRankEigenDecomp`,
  `qLLGSylvesterSol_blocks_of_isLowRankEigenDecomp`: exact four-block decompositions of $L$,
  $E + L + L^{\mathrm{H}}$, $D$, and $X$ with vanishing bottom-right blocks and diagonal
  left-multiplication factorization of $X_{12}$.
- `lreiQLLGX12MatrixFree`, `lreiQLLGW`, `lreiQLLGZ`,
  `lreiQLLGX12MatrixFree_eq_qLLGBlockX12`, `lreiQLLGW_eq_complement_mul`,
  `lreiQLLGW_eq_one_sub_proj_mul`, `eiQLLGRHS_concatOrthonormalCols_eq_lreiQLLG`,
  `isQLLGVelocity_iff_eq_lreiQLLG`, `IsQLLGVelocity.isLowRankVelocityPair_lreiQLLG`,
  `lreiComplementTotalFlops`: matrix-free Householder q-LLG velocity factors, universal
  complement-independence, `IsQLLGVelocity` / `IsLowRankVelocityPair` bridges, and complexity.
- `qLLBlockX11`, `qLLBlockX12`, `lreiQLLX12MatrixFree`, `lreiQLLW`,
  `lreiQLLZ`, `qLLRHS_blocks_of_isLowRankEigenDecomp`,
  `lreiQLLW_eq_complement_mul`, `lreiQLLW_eq_one_sub_proj_mul`,
  `qLLRHS_eq_lreiQLL`, `isLowRankVelocityPair_qLLRHS`: Sylvester-free explicit block
  formulas and matrix-free Householder low-rank assembly for the q-LL equation.
- `lreiRKStep_lreiQLLG_eq`, `lreiABStep_lreiQLLG_eq`,
  `lreiRKStep_lreiQLL_eq`, `lreiABStep_lreiQLL_eq`,
  `exists_lreiQLLG_and_lreiQLL_ne_zero_fin_two`,
  `exists_lreiRK_and_lreiAB_steps_fin_two`: instantiation bridges to LREI-RK and
  LREI-AB schemes (`lreiSymSum` and `lreiMatVec`) and concrete `Fin 2` (`r = 1, N = 2`) witnesses.

## Source correspondence

- `main_doc.tex`:
  - Subsections 3.1–3.3 (`\label{sect:lrei}`, lines 238–333): four-block decompositions of $L$,
    $E + L - L^{\mathsf{T}} = E + L + L^{\mathrm{H}}$, $D$, and $X$.
  - Subsections 3.4–3.5 (`\label{sect:AV}`, lines 334–414): matrix-free Householder complement
    products
    $A \widehat{V}$ and $\widehat{V} B$, flop/storage counts, and low-rank ODE right-hand side
    $V X V^{\mathrm{H}} = Z \widetilde{V}^{\mathrm{H}} + \widetilde{V} W^{\mathrm{H}}$.
  - Subsections 3.7–3.8 (`\label{sect:rk}`, lines 451–574) and Section 4
    (`\label{sect:q-LL}`, lines 575–587): explicit Sylvester-free
    q-LL blocks $X_{11}, X_{12}$, shared LREI-RK / LREI-AB instantiation bridges, and concrete
    `Fin 2` witnesses.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_21200

open scoped Matrix
open Matrix

/-! ### 1. Four-Block `(r, N - r)` Matrix Partitioning and Sandwich Identities -/

section FourBlockSlicing

private lemma sum_fin_split_block {r N : ℕ} {M : Type*} [AddCommMonoid M]
    (hr : r ≤ N) (f : Fin N → M) :
    (∑ k : Fin N, f k) =
      (∑ i : Fin r, f ⟨i.1, by omega⟩) + (∑ j : Fin (N - r), f ⟨r + j.1, by omega⟩) := by
  let e : Fin r ⊕ Fin (N - r) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]; congr 1

section BasicBlocks
variable {r N : ℕ} {R : Type*}

/-- Top-left `r × r` block ($M_{11}$) of an `N × N` matrix `M` for `r ≤ N`. -/
def topLeftBlock (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R) : Matrix (Fin r) (Fin r) R :=
  of fun i j ↦ M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
lemma topLeftBlock_def (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R) :
    topLeftBlock hr M = of fun i j ↦ M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by rfl
@[simp, grind =] lemma topLeftBlock_apply (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R)
    (i j : Fin r) : topLeftBlock hr M i j = M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by rfl
/-- Top-right `r × (N - r)` block ($M_{12}$) of an `N × N` matrix `M` for `r ≤ N`. -/
def topRightBlock (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R) : Matrix (Fin r) (Fin (N - r)) R :=
  of fun i j ↦ M ⟨i.1, by omega⟩ ⟨r + j.1, by omega⟩
lemma topRightBlock_def (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R) :
    topRightBlock hr M = of fun i j ↦ M ⟨i.1, by omega⟩ ⟨r + j.1, by omega⟩ := by rfl
@[simp, grind =] lemma topRightBlock_apply (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R)
    (i : Fin r) (j : Fin (N - r)) :
    topRightBlock hr M i j = M ⟨i.1, by omega⟩ ⟨r + j.1, by omega⟩ := by rfl
/-- Bottom-left `(N - r) × r` block ($M_{21}$) of an `N × N` matrix `M` for `r ≤ N`. -/
def botLeftBlock (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R) : Matrix (Fin (N - r)) (Fin r) R :=
  of fun i j ↦ M ⟨r + i.1, by omega⟩ ⟨j.1, by omega⟩
lemma botLeftBlock_def (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R) :
    botLeftBlock hr M = of fun i j ↦ M ⟨r + i.1, by omega⟩ ⟨j.1, by omega⟩ := by rfl
@[simp, grind =] lemma botLeftBlock_apply (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R)
    (i : Fin (N - r)) (j : Fin r) :
    botLeftBlock hr M i j = M ⟨r + i.1, by omega⟩ ⟨j.1, by omega⟩ := by rfl
/-- Bottom-right `(N - r) × (N - r)` block ($M_{22}$) of an `N × N` matrix `M` for `r ≤ N`. -/
def botRightBlock (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R) :
    Matrix (Fin (N - r)) (Fin (N - r)) R :=
  of fun i j ↦ M ⟨r + i.1, by omega⟩ ⟨r + j.1, by omega⟩
lemma botRightBlock_def (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R) :
    botRightBlock hr M = of fun i j ↦ M ⟨r + i.1, by omega⟩ ⟨r + j.1, by omega⟩ := by rfl
@[simp, grind =] lemma botRightBlock_apply (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R)
    (i j : Fin (N - r)) : botRightBlock hr M i j = M ⟨r + i.1, by omega⟩ ⟨r + j.1, by omega⟩ := by
  rfl
/-- Four-block extensionality: two `N × N` matrices (`r ≤ N`) coincide iff all four `(r, N - r)`
blocks (`topLeftBlock`, `topRightBlock`, `botLeftBlock`, `botRightBlock`) coincide. -/
theorem matrix_eq_iff_blocks_eq (hr : r ≤ N) (A B : Matrix (Fin N) (Fin N) R) :
    A = B ↔
      topLeftBlock hr A = topLeftBlock hr B ∧ topRightBlock hr A = topRightBlock hr B ∧
      botLeftBlock hr A = botLeftBlock hr B ∧ botRightBlock hr A = botRightBlock hr B := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩, fun ⟨h11, h12, h21, h22⟩ ↦ ?_⟩
  ext i j; by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
  · simpa [Fin.eta] using congr_fun (congr_fun h11 ⟨i.1, hi⟩) ⟨j.1, hj⟩
  · have hj' : (⟨r + (j.1 - r), by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
    simpa [Fin.eta, hj'] using congr_fun (congr_fun h12 ⟨i.1, hi⟩) ⟨j.1 - r, by omega⟩
  · have hi' : (⟨r + (i.1 - r), by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
    simpa [hi', Fin.eta] using congr_fun (congr_fun h21 ⟨i.1 - r, by omega⟩) ⟨j.1, hj⟩
  · have hi' : (⟨r + (i.1 - r), by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
    have hj' : (⟨r + (j.1 - r), by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
    simpa [hi', hj'] using congr_fun (congr_fun h22 ⟨i.1 - r, by omega⟩) ⟨j.1 - r, by omega⟩
@[simp] lemma topLeftBlock_zero [Zero R] (hr : r ≤ N) :
    topLeftBlock hr (0 : Matrix (Fin N) (Fin N) R) = 0 := by ext; simp
@[simp] lemma topRightBlock_zero [Zero R] (hr : r ≤ N) :
    topRightBlock hr (0 : Matrix (Fin N) (Fin N) R) = 0 := by ext; simp
@[simp] lemma botLeftBlock_zero [Zero R] (hr : r ≤ N) :
    botLeftBlock hr (0 : Matrix (Fin N) (Fin N) R) = 0 := by ext; simp
@[simp] lemma botRightBlock_zero [Zero R] (hr : r ≤ N) :
    botRightBlock hr (0 : Matrix (Fin N) (Fin N) R) = 0 := by ext; simp
/-- Top-left block of `Mᴴ` equals `(topLeftBlock hr M)ᴴ`. -/
theorem topLeftBlock_conjTranspose [Star R] (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R) :
    topLeftBlock hr Mᴴ = (topLeftBlock hr M)ᴴ := by ext; simp
/-- Bottom-left block of `Mᴴ` equals `(topRightBlock hr M)ᴴ`. -/
theorem botLeftBlock_conjTranspose [Star R] (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R) :
    botLeftBlock hr Mᴴ = (topRightBlock hr M)ᴴ := by ext; simp
/-- Top-right block of `Mᴴ` equals `(botLeftBlock hr M)ᴴ`. -/
theorem topRightBlock_conjTranspose [Star R] (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R) :
    topRightBlock hr Mᴴ = (botLeftBlock hr M)ᴴ := by ext; simp
/-- Bottom-right block of `Mᴴ` equals `(botRightBlock hr M)ᴴ`. -/
theorem botRightBlock_conjTranspose [Star R] (hr : r ≤ N) (M : Matrix (Fin N) (Fin N) R) :
    botRightBlock hr Mᴴ = (botRightBlock hr M)ᴴ := by ext; simp
/-- For any Hermitian `N × N` matrix `M`, `botLeftBlock hr M = (topRightBlock hr M)ᴴ`. -/
theorem botLeftBlock_eq_conjTranspose_topRightBlock_of_isHermitian [Star R] (hr : r ≤ N)
    {M : Matrix (Fin N) (Fin N) R} (hM : M.IsHermitian) :
    botLeftBlock hr M = (topRightBlock hr M)ᴴ := by rw [← botLeftBlock_conjTranspose, hM.eq]
/-- `topLeftBlock` commutes with `cwd`. -/
theorem topLeftBlock_cwd [Div R] (hr : r ≤ N) (A B : Matrix (Fin N) (Fin N) R) :
    topLeftBlock hr (cwd A B) = cwd (topLeftBlock hr A) (topLeftBlock hr B) := by ext; simp
/-- `topRightBlock` commutes with `cwd`. -/
theorem topRightBlock_cwd [Div R] (hr : r ≤ N) (A B : Matrix (Fin N) (Fin N) R) :
    topRightBlock hr (cwd A B) = cwd (topRightBlock hr A) (topRightBlock hr B) := by ext; simp
/-- `botLeftBlock` commutes with `cwd`. -/
theorem botLeftBlock_cwd [Div R] (hr : r ≤ N) (A B : Matrix (Fin N) (Fin N) R) :
    botLeftBlock hr (cwd A B) = cwd (botLeftBlock hr A) (botLeftBlock hr B) := by ext; simp
/-- `botRightBlock` commutes with `cwd`. -/
theorem botRightBlock_cwd [Div R] (hr : r ≤ N) (A B : Matrix (Fin N) (Fin N) R) :
    botRightBlock hr (cwd A B) = cwd (botRightBlock hr A) (botRightBlock hr B) := by ext; simp
private lemma concatOrthonormalCols_apply_left (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) R) (V₂ : Matrix (Fin N) (Fin (N - r)) R)
    (i : Fin N) (j : Fin r) :
    concatOrthonormalCols hr V₁ V₂ i ⟨j.1, by omega⟩ = V₁ i j := by simp [j.isLt]
private lemma concatOrthonormalCols_apply_natAdd (hr : r ≤ N)
    (V₁ : Matrix (Fin N) (Fin r) R) (V₂ : Matrix (Fin N) (Fin (N - r)) R)
    (i : Fin N) (j : Fin (N - r)) :
    concatOrthonormalCols hr V₁ V₂ i ⟨r + j.1, by omega⟩ = V₂ i j := by
  have hlt : ¬ r + j.1 < r := by omega
  simp [hlt]
end BasicBlocks

section SandwichBlocks
variable {r N : ℕ} {R : Type*} [Semiring R] [StarRing R] (hr : r ≤ N)
  (V₁ : Matrix (Fin N) (Fin r) R) (V₂ : Matrix (Fin N) (Fin (N - r)) R)

/-- Top-left block of `Vᴴ * M * V` for `V = concatOrthonormalCols hr V₁ V₂` equals `V₁ᴴ * M * V₁`.
-/
theorem topLeftBlock_conjTranspose_concatOrthonormalCols_mul_mul (M : Matrix (Fin N) (Fin N) R) :
    topLeftBlock hr ((concatOrthonormalCols hr V₁ V₂)ᴴ * M * concatOrthonormalCols hr V₁ V₂) =
      V₁ᴴ * M * V₁ := by
  ext; simp only [topLeftBlock_apply, Matrix.mul_apply, conjTranspose_apply,
    concatOrthonormalCols_apply_left]

/-- Top-right block of `Vᴴ * M * V` for `V = concatOrthonormalCols hr V₁ V₂` equals `V₁ᴴ * M * V₂`.
-/
theorem topRightBlock_conjTranspose_concatOrthonormalCols_mul_mul (M : Matrix (Fin N) (Fin N) R) :
    topRightBlock hr ((concatOrthonormalCols hr V₁ V₂)ᴴ * M * concatOrthonormalCols hr V₁ V₂) =
      V₁ᴴ * M * V₂ := by
  ext; simp only [topRightBlock_apply, Matrix.mul_apply, conjTranspose_apply,
    concatOrthonormalCols_apply_left, concatOrthonormalCols_apply_natAdd]

/-- Bottom-left block of `Vᴴ * M * V` for `V = concatOrthonormalCols hr V₁ V₂` equals
`V₂ᴴ * M * V₁`. -/
theorem botLeftBlock_conjTranspose_concatOrthonormalCols_mul_mul (M : Matrix (Fin N) (Fin N) R) :
    botLeftBlock hr ((concatOrthonormalCols hr V₁ V₂)ᴴ * M * concatOrthonormalCols hr V₁ V₂) =
      V₂ᴴ * M * V₁ := by
  ext; simp only [botLeftBlock_apply, Matrix.mul_apply, conjTranspose_apply,
    concatOrthonormalCols_apply_left, concatOrthonormalCols_apply_natAdd]

/-- Bottom-right block of `Vᴴ * M * V` for `V = concatOrthonormalCols hr V₁ V₂` equals
`V₂ᴴ * M * V₂`. -/
theorem botRightBlock_conjTranspose_concatOrthonormalCols_mul_mul (M : Matrix (Fin N) (Fin N) R) :
    botRightBlock hr ((concatOrthonormalCols hr V₁ V₂)ᴴ * M * concatOrthonormalCols hr V₁ V₂) =
      V₂ᴴ * M * V₂ := by
  ext; simp only [botRightBlock_apply, Matrix.mul_apply, conjTranspose_apply,
    concatOrthonormalCols_apply_natAdd]

/-- General four-block outer expansion `[V₁ ; V₂] * X * [V₁ ; V₂]ᴴ =
V₁ X₁₁ V₁ᴴ + V₁ X₁₂ V₂ᴴ + V₂ X₂₁ V₁ᴴ + V₂ X₂₂ V₂ᴴ`. -/
theorem concatOrthonormalCols_mul_mul_conjTranspose (X : Matrix (Fin N) (Fin N) R) :
    concatOrthonormalCols hr V₁ V₂ * X * (concatOrthonormalCols hr V₁ V₂)ᴴ =
      V₁ * topLeftBlock hr X * V₁ᴴ + V₁ * topRightBlock hr X * V₂ᴴ +
      V₂ * botLeftBlock hr X * V₁ᴴ + V₂ * botRightBlock hr X * V₂ᴴ := by
  ext a b
  simp only [Matrix.mul_apply, sum_fin_split_block hr, concatOrthonormalCols_apply_left,
    concatOrthonormalCols_apply_natAdd, conjTranspose_apply, add_mul, Finset.sum_add_distrib,
    Matrix.add_apply, topLeftBlock_apply, topRightBlock_apply, botLeftBlock_apply,
    botRightBlock_apply]
  abel

/-- Low-rank symmetric velocity assembly: when `X₂₁ = X₁₂ᴴ` and `X₂₂ = 0`,
`[V₁ ; V₂] * X * [V₁ ; V₂]ᴴ = (V₁ * X₁₁ + V₂ * X₁₂ᴴ) * V₁ᴴ + V₁ * (V₂ * X₁₂ᴴ)ᴴ`. -/
theorem concatOrthonormalCols_mul_mul_conjTranspose_of_botRight_eq_zero
    {X : Matrix (Fin N) (Fin N) R}
    (h21 : botLeftBlock hr X = (topRightBlock hr X)ᴴ) (h22 : botRightBlock hr X = 0) :
    concatOrthonormalCols hr V₁ V₂ * X * (concatOrthonormalCols hr V₁ V₂)ᴴ =
      (V₁ * topLeftBlock hr X + V₂ * (topRightBlock hr X)ᴴ) * V₁ᴴ +
        V₁ * (V₂ * (topRightBlock hr X)ᴴ)ᴴ := by
  rw [concatOrthonormalCols_mul_mul_conjTranspose hr V₁ V₂ X, h21, h22, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, Matrix.add_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc V₁]; abel

end SandwichBlocks
end FourBlockSlicing

/-! ### 2. Block Splitting of $L$, $E + L + L^{\mathrm{H}}$, $D$, and $X$ for q-LLG -/

section QLLGBlocks

private lemma star_I_div_ofReal_block (hbar : ℝ) :
    star (Complex.I / (hbar : ℂ)) = -(Complex.I / (hbar : ℂ)) := by
  rw [star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_div]
private lemma complement_mul_conjTranspose_diagonal_mul {r N : ℕ} (hr : r ≤ N)
    (H : Matrix (Fin N) (Fin N) ℂ) {V₁ : Matrix (Fin N) (Fin r) ℂ}
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ}
    (hV₁ : V₁.IsUnitaryCols) (hV₂ : V₂.IsUnitaryCols) (horth : V₁ᴴ * V₂ = 0) (d : Fin r → ℂ) :
    V₂ * (diagonal d * (V₁ᴴ * H * V₂))ᴴ = (1 - V₁ * V₁ᴴ) * Hᴴ * V₁ * (diagonal d)ᴴ := by
  calc
    V₂ * (diagonal d * (V₁ᴴ * H * V₂))ᴴ = (V₂ * V₂ᴴ) * Hᴴ * V₁ * (diagonal d)ᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (1 - V₁ * V₁ᴴ) * Hᴴ * V₁ * (diagonal d)ᴴ := by
      rw [complement_mul_conjTranspose_eq_one_sub hr hV₁ hV₂ horth]
section DenomAndLBlocks
variable {r N : ℕ}
/-- Top-right `r × (N - r)` block $L_{12}$ (`r ≤ N`) of `qLLGSylvesterL` for zero-padded
spectra, with entry `(j, ℓ)` equal to $-\mathrm{i}\kappa\lambda_{1,j}$. -/
noncomputable def qLLGBlockL12 (hr : r ≤ N) (kappa : ℝ) (lam₁ : Fin r → ℝ) :
    Matrix (Fin r) (Fin (N - r)) ℂ :=
  topRightBlock hr (qLLGSylvesterL kappa (zeroPadSpectrum hr lam₁))
lemma qLLGBlockL12_def (hr : r ≤ N) (kappa : ℝ) (lam₁ : Fin r → ℝ) :
    qLLGBlockL12 hr kappa lam₁ =
      topRightBlock hr (qLLGSylvesterL kappa (zeroPadSpectrum hr lam₁)) := by rfl
@[simp, grind =] lemma qLLGBlockL12_apply (hr : r ≤ N) (kappa : ℝ) (lam₁ : Fin r → ℝ)
    (j : Fin r) (ℓ : Fin (N - r)) :
    qLLGBlockL12 hr kappa lam₁ j ℓ = -(Complex.I * (kappa : ℂ)) * (lam₁ j : ℂ) := by
  simp [qLLGBlockL12_def, j.isLt]

/-- Top-left block of `qLLGSylvesterL kappa (zeroPadSpectrum hr lam₁)` equals
`qLLGSylvesterL kappa lam₁`. -/
theorem topLeftBlock_qLLGSylvesterL_zeroPadSpectrum (hr : r ≤ N) (kappa : ℝ) (lam₁ : Fin r → ℝ) :
    topLeftBlock hr (qLLGSylvesterL kappa (zeroPadSpectrum hr lam₁)) =
      qLLGSylvesterL kappa lam₁ := by ext j ℓ; simp [j.isLt]

/-- Top-right block of `qLLGSylvesterL kappa (zeroPadSpectrum hr lam₁)` equals
`qLLGBlockL12 hr kappa lam₁`. -/
theorem topRightBlock_qLLGSylvesterL_zeroPadSpectrum (hr : r ≤ N) (kappa : ℝ) (lam₁ : Fin r → ℝ) :
    topRightBlock hr (qLLGSylvesterL kappa (zeroPadSpectrum hr lam₁)) =
      qLLGBlockL12 hr kappa lam₁ := by rfl

/-- Bottom-left `(N - r) × r` block of `qLLGSylvesterL kappa (zeroPadSpectrum hr lam₁)` is `0`. -/
theorem botLeftBlock_qLLGSylvesterL_zeroPadSpectrum (hr : r ≤ N) (kappa : ℝ) (lam₁ : Fin r → ℝ) :
    botLeftBlock hr (qLLGSylvesterL kappa (zeroPadSpectrum hr lam₁)) = 0 := by
  ext i j
  rw [botLeftBlock_apply, Matrix.zero_apply,
    qLLGSylvesterL_zeroPadSpectrum_of_le hr kappa lam₁ (by dsimp; omega)]

/-- Bottom-right `(N - r) × (N - r)` block of `qLLGSylvesterL kappa (zeroPadSpectrum hr lam₁)` is
`0`. -/
theorem botRightBlock_qLLGSylvesterL_zeroPadSpectrum (hr : r ≤ N) (kappa : ℝ) (lam₁ : Fin r → ℝ) :
    botRightBlock hr (qLLGSylvesterL kappa (zeroPadSpectrum hr lam₁)) = 0 := by
  ext i j
  rw [botRightBlock_apply, Matrix.zero_apply,
    qLLGSylvesterL_zeroPadSpectrum_of_le hr kappa lam₁ (by dsimp; omega)]

/-- Active `r × r` Sylvester denominator block
$\Delta_{11, j\ell} = 1 - \mathrm{i}\kappa(\lambda_{1,j} - \lambda_{1,\ell}) =
(E_{11} + L_{11} + L_{11}^{\mathrm{H}})_{j\ell}$. -/
noncomputable def qLLGDenom11 (kappa : ℝ) (lam₁ : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  of fun j ℓ ↦ 1 - Complex.I * (kappa : ℂ) * ((lam₁ j : ℂ) - (lam₁ ℓ : ℂ))
lemma qLLGDenom11_def (kappa : ℝ) (lam₁ : Fin r → ℝ) :
    qLLGDenom11 kappa lam₁ =
      of fun j ℓ ↦ 1 - Complex.I * (kappa : ℂ) * ((lam₁ j : ℂ) - (lam₁ ℓ : ℂ)) := by rfl
@[simp, grind =] lemma qLLGDenom11_apply (kappa : ℝ) (lam₁ : Fin r → ℝ) (j ℓ : Fin r) :
    qLLGDenom11 kappa lam₁ j ℓ =
      1 - Complex.I * (kappa : ℂ) * ((lam₁ j : ℂ) - (lam₁ ℓ : ℂ)) := by rfl

/-- Identification of `qLLGDenom11` with `qLLGSylvesterDenom` on `Fin r`. -/
theorem qLLGDenom11_eq_qLLGSylvesterDenom (kappa : ℝ) (lam₁ : Fin r → ℝ) :
    qLLGDenom11 kappa lam₁ = qLLGSylvesterDenom kappa lam₁ := by ext; simp

/-- Decomposition $E_{11} + L_{11} + L_{11}^{\mathrm{H}}$ of `qLLGDenom11`. -/
theorem qLLGDenom11_eq_add_add_conjTranspose (kappa : ℝ) (lam₁ : Fin r → ℝ) :
    qLLGDenom11 kappa lam₁ =
      qLLGAllOnes (Fin r) + qLLGSylvesterL kappa lam₁ + (qLLGSylvesterL kappa lam₁)ᴴ := by
  rw [qLLGDenom11_eq_qLLGSylvesterDenom, qLLGSylvesterDenom_eq_add_add_conjTranspose]

/-- `qLLGDenom11 kappa lam₁` is Hermitian for all $\kappa$ and $\lambda_1$. -/
theorem isHermitian_qLLGDenom11 (kappa : ℝ) (lam₁ : Fin r → ℝ) :
    (qLLGDenom11 kappa lam₁).IsHermitian := by
  rw [qLLGDenom11_eq_qLLGSylvesterDenom]; exact isHermitian_qLLGSylvesterDenom kappa lam₁

/-- Unconditional entrywise nonvanishing of `qLLGDenom11`. -/
theorem qLLGDenom11_apply_ne_zero (kappa : ℝ) (lam₁ : Fin r → ℝ) (j ℓ : Fin r) :
    qLLGDenom11 kappa lam₁ j ℓ ≠ 0 := by
  rw [qLLGDenom11_apply, ← qLLGSylvesterDenom_apply]
  exact qLLGSylvesterDenom_apply_ne_zero kappa lam₁ j ℓ

/-- Top-right `r × (N - r)` Sylvester denominator block $E_{12} + L_{12}$ (`r ≤ N`), whose
`(j, ℓ)`-entry $1 - \mathrm{i}\kappa\lambda_{1,j}$ is independent of column index $\ell$. -/
noncomputable def qLLGDenom12 (hr : r ≤ N) (kappa : ℝ) (lam₁ : Fin r → ℝ) :
    Matrix (Fin r) (Fin (N - r)) ℂ :=
  topRightBlock hr (qLLGAllOnes (Fin N)) + qLLGBlockL12 hr kappa lam₁
lemma qLLGDenom12_def (hr : r ≤ N) (kappa : ℝ) (lam₁ : Fin r → ℝ) :
    qLLGDenom12 hr kappa lam₁ =
      topRightBlock hr (qLLGAllOnes (Fin N)) + qLLGBlockL12 hr kappa lam₁ := by rfl
@[simp, grind =] lemma qLLGDenom12_apply (hr : r ≤ N) (kappa : ℝ) (lam₁ : Fin r → ℝ)
    (j : Fin r) (ℓ : Fin (N - r)) :
    qLLGDenom12 hr kappa lam₁ j ℓ = 1 - Complex.I * (kappa : ℂ) * (lam₁ j : ℂ) := by
  rw [qLLGDenom12_def, Matrix.add_apply, topRightBlock_apply, qLLGAllOnes_apply,
    qLLGBlockL12_apply]; ring

/-- Unconditional entrywise nonvanishing of `qLLGDenom12` ($\mathrm{Re} = 1$). -/
theorem qLLGDenom12_apply_ne_zero (hr : r ≤ N) (kappa : ℝ) (lam₁ : Fin r → ℝ)
    (j : Fin r) (ℓ : Fin (N - r)) : qLLGDenom12 hr kappa lam₁ j ℓ ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  have h1 : (1 - Complex.I * (kappa : ℂ) * (lam₁ j : ℂ)).re = 1 := by
    rw [show 1 - Complex.I * (kappa : ℂ) * (lam₁ j : ℂ) =
        1 - Complex.I * ((kappa * lam₁ j : ℝ) : ℂ) by push_cast; ring]; simp
  rw [qLLGDenom12_apply, h1, Complex.zero_re] at hre; exact one_ne_zero hre

/-- Top-left block of `qLLGSylvesterDenom kappa (zeroPadSpectrum hr lam₁)` equals
`qLLGDenom11 kappa lam₁`. -/
theorem topLeftBlock_qLLGSylvesterDenom_zeroPadSpectrum (hr : r ≤ N) (kappa : ℝ)
    (lam₁ : Fin r → ℝ) :
    topLeftBlock hr (qLLGSylvesterDenom kappa (zeroPadSpectrum hr lam₁)) =
      qLLGDenom11 kappa lam₁ := by ext j ℓ; simp [j.isLt, ℓ.isLt]

/-- Top-right block of `qLLGSylvesterDenom kappa (zeroPadSpectrum hr lam₁)` equals
`qLLGDenom12 hr kappa lam₁`. -/
theorem topRightBlock_qLLGSylvesterDenom_zeroPadSpectrum (hr : r ≤ N) (kappa : ℝ)
    (lam₁ : Fin r → ℝ) :
    topRightBlock hr (qLLGSylvesterDenom kappa (zeroPadSpectrum hr lam₁)) =
      qLLGDenom12 hr kappa lam₁ := by
  ext j ℓ
  rw [topRightBlock_apply,
    qLLGSylvesterDenom_zeroPadSpectrum_of_lt_of_le hr kappa lam₁ j.isLt (by dsimp; omega),
    qLLGDenom12_def, Matrix.add_apply, topRightBlock_apply, qLLGAllOnes_apply, qLLGBlockL12_def,
    topRightBlock_apply]

/-- Bottom-left block of `qLLGSylvesterDenom kappa (zeroPadSpectrum hr lam₁)` equals
`(qLLGDenom12 hr kappa lam₁)ᴴ`. -/
theorem botLeftBlock_qLLGSylvesterDenom_zeroPadSpectrum (hr : r ≤ N) (kappa : ℝ)
    (lam₁ : Fin r → ℝ) :
    botLeftBlock hr (qLLGSylvesterDenom kappa (zeroPadSpectrum hr lam₁)) =
      (qLLGDenom12 hr kappa lam₁)ᴴ := by
  have hHerm := isHermitian_qLLGSylvesterDenom kappa (zeroPadSpectrum hr lam₁)
  rw [botLeftBlock_eq_conjTranspose_topRightBlock_of_isHermitian hr hHerm,
    topRightBlock_qLLGSylvesterDenom_zeroPadSpectrum]

/-- Bottom-right block of `qLLGSylvesterDenom kappa (zeroPadSpectrum hr lam₁)` equals
`qLLGAllOnes (Fin (N - r))`. -/
theorem botRightBlock_qLLGSylvesterDenom_zeroPadSpectrum (hr : r ≤ N) (kappa : ℝ)
    (lam₁ : Fin r → ℝ) :
    botRightBlock hr (qLLGSylvesterDenom kappa (zeroPadSpectrum hr lam₁)) =
      qLLGAllOnes (Fin (N - r)) := by
  ext i j
  rw [botRightBlock_apply, qLLGAllOnes_apply,
    qLLGSylvesterDenom_zeroPadSpectrum_of_le_of_le hr kappa lam₁
      (by dsimp; omega) (by dsimp; omega)]

/-- Top-left `r × r` Sylvester numerator block
$D_{11} = \frac{\mathrm{i}}{\hslash}(\widetilde{\Lambda} V_1^{\mathrm{H}} H V_1 -
V_1^{\mathrm{H}} H V_1 \widetilde{\Lambda})$. -/
noncomputable def qLLGBlockD11 (hbar : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  (Complex.I / (hbar : ℂ)) •
    (diagonal (fun k ↦ (lam₁ k : ℂ)) * (V₁ᴴ * H * V₁) -
      (V₁ᴴ * H * V₁) * diagonal (fun k ↦ (lam₁ k : ℂ)))
lemma qLLGBlockD11_def (hbar : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    qLLGBlockD11 hbar H V₁ lam₁ =
      (Complex.I / (hbar : ℂ)) •
        (diagonal (fun k ↦ (lam₁ k : ℂ)) * (V₁ᴴ * H * V₁) -
          (V₁ᴴ * H * V₁) * diagonal (fun k ↦ (lam₁ k : ℂ))) := by rfl
@[simp, grind =] lemma qLLGBlockD11_apply (hbar : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) (j ℓ : Fin r) :
    qLLGBlockD11 hbar H V₁ lam₁ j ℓ =
      (Complex.I / (hbar : ℂ)) * ((lam₁ j : ℂ) - (lam₁ ℓ : ℂ)) * (V₁ᴴ * H * V₁) j ℓ := by
  rw [qLLGBlockD11_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, smul_eq_mul]; ring

/-- When $H$ is Hermitian, `qLLGBlockD11 hbar H V₁ lam₁` is Hermitian. -/
theorem isHermitian_qLLGBlockD11 (hbar : ℝ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    (qLLGBlockD11 hbar H V₁ lam₁).IsHermitian := by
  have hM : (V₁ᴴ * H * V₁)ᴴ = V₁ᴴ * H * V₁ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  ext j ℓ
  rw [conjTranspose_apply, qLLGBlockD11_apply, qLLGBlockD11_apply, star_mul', star_mul',
    show star ((V₁ᴴ * H * V₁) ℓ j) = (V₁ᴴ * H * V₁) j ℓ from congr_fun (congr_fun hM j) ℓ,
    star_sub, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.star_def,
    star_I_div_ofReal_block]
  ring

/-- Top-right `r × (N - r)` Sylvester numerator block
$D_{12} = \frac{\mathrm{i}}{\hslash}\,\widetilde{\Lambda} V_1^{\mathrm{H}} H V_2$. -/
noncomputable def qLLGBlockD12 (hbar : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (V₂ : Matrix (Fin N) (Fin (N - r)) ℂ)
    (lam₁ : Fin r → ℝ) : Matrix (Fin r) (Fin (N - r)) ℂ :=
  (Complex.I / (hbar : ℂ)) • (diagonal (fun k ↦ (lam₁ k : ℂ)) * (V₁ᴴ * H * V₂))
lemma qLLGBlockD12_def (hbar : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (V₂ : Matrix (Fin N) (Fin (N - r)) ℂ) (lam₁ : Fin r → ℝ) :
    qLLGBlockD12 hbar H V₁ V₂ lam₁ =
      (Complex.I / (hbar : ℂ)) • (diagonal (fun k ↦ (lam₁ k : ℂ)) * (V₁ᴴ * H * V₂)) := by rfl
@[simp, grind =] lemma qLLGBlockD12_apply (hbar : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (V₂ : Matrix (Fin N) (Fin (N - r)) ℂ)
    (lam₁ : Fin r → ℝ) (j : Fin r) (ℓ : Fin (N - r)) :
    qLLGBlockD12 hbar H V₁ V₂ lam₁ j ℓ =
      (Complex.I / (hbar : ℂ)) * (lam₁ j : ℂ) * (V₁ᴴ * H * V₂) j ℓ := by
  rw [qLLGBlockD12_def, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul, mul_assoc]

/-- When $H$ is Hermitian, `(qLLGBlockD12 hbar H V₁ V₂ lam₁)ᴴ` equals
$-\frac{\mathrm{i}}{\hslash}\,V_2^{\mathrm{H}} H V_1 \widetilde{\Lambda}$. -/
theorem conjTranspose_qLLGBlockD12_of_isHermitian (hbar : ℝ)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (V₂ : Matrix (Fin N) (Fin (N - r)) ℂ) (lam₁ : Fin r → ℝ) :
    (qLLGBlockD12 hbar H V₁ V₂ lam₁)ᴴ =
      -(Complex.I / (hbar : ℂ)) • (V₂ᴴ * H * V₁ * diagonal (fun k ↦ (lam₁ k : ℂ))) := by
  rw [qLLGBlockD12_def, conjTranspose_smul, star_I_div_ofReal_block, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH.eq,
    diagonal_conjTranspose, show star (fun k : Fin r ↦ (lam₁ k : ℂ)) = fun k ↦ (lam₁ k : ℂ) from
      funext fun k ↦ Complex.conj_ofReal (lam₁ k)]
  simp only [Matrix.mul_assoc]

end DenomAndLBlocks

section LowRankCommutatorCompression
variable {r N : ℕ} {ρ : Matrix (Fin N) (Fin N) ℂ} {V₁ : Matrix (Fin N) (Fin r) ℂ}
  {lam₁ : Fin r → ℝ}

private lemma mul_support_eq (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁) :
    ρ * V₁ = V₁ * diagonal (fun k ↦ (lam₁ k : ℂ)) := by
  rw [h₁.eq_mul_diagonal_mul_conjTranspose, Matrix.mul_assoc,
    isUnitaryCols_iff.mp h₁.isUnitaryCols, Matrix.mul_one]

private lemma conjTranspose_support_mul_eq (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁) :
    V₁ᴴ * ρ = diagonal (fun k ↦ (lam₁ k : ℂ)) * V₁ᴴ := by
  calc V₁ᴴ * ρ = (V₁ᴴ * V₁) * diagonal (fun k ↦ (lam₁ k : ℂ)) * V₁ᴴ := by
        rw [h₁.eq_mul_diagonal_mul_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = diagonal (fun k ↦ (lam₁ k : ℂ)) * V₁ᴴ := by
        rw [isUnitaryCols_iff.mp h₁.isUnitaryCols, Matrix.one_mul]

private lemma mul_complement_eq_zero (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁)
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ} (horth : V₁ᴴ * V₂ = 0) : ρ * V₂ = 0 := by
  rw [h₁.eq_mul_diagonal_mul_conjTranspose, Matrix.mul_assoc, horth, Matrix.mul_zero]

private lemma conjTranspose_complement_mul_eq_zero (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁)
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ} (horth : V₁ᴴ * V₂ = 0) : V₂ᴴ * ρ = 0 := by
  have horth' : V₂ᴴ * V₁ = 0 := by
    rw [← conjTranspose_zero, ← horth, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h₁.eq_mul_diagonal_mul_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, horth',
    Matrix.zero_mul, Matrix.zero_mul]

private lemma conjTranspose_support_mul_lie_mul_support (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁)
    (M : Matrix (Fin N) (Fin N) ℂ) : V₁ᴴ * ⁅ρ, M⁆ * V₁ =
      diagonal (fun k ↦ (lam₁ k : ℂ)) * (V₁ᴴ * M * V₁) -
        (V₁ᴴ * M * V₁) * diagonal (fun k ↦ (lam₁ k : ℂ)) := by
  rw [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc V₁ᴴ ρ M,
    conjTranspose_support_mul_eq h₁]
  simp only [Matrix.mul_assoc, mul_support_eq h₁]

private lemma conjTranspose_support_mul_lie_mul_complement (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁)
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ} (horth : V₁ᴴ * V₂ = 0) (M : Matrix (Fin N) (Fin N) ℂ) :
    V₁ᴴ * ⁅ρ, M⁆ * V₂ = diagonal (fun k ↦ (lam₁ k : ℂ)) * (V₁ᴴ * M * V₂) := by
  rw [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc V₁ᴴ ρ M,
    conjTranspose_support_mul_eq h₁]
  simp only [Matrix.mul_assoc, mul_complement_eq_zero h₁ horth, Matrix.mul_zero, sub_zero]

private lemma conjTranspose_complement_mul_lie_mul_support (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁)
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ} (horth : V₁ᴴ * V₂ = 0) (M : Matrix (Fin N) (Fin N) ℂ) :
    V₂ᴴ * ⁅ρ, M⁆ * V₁ = -(V₂ᴴ * M * V₁ * diagonal (fun k ↦ (lam₁ k : ℂ))) := by
  rw [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc V₂ᴴ ρ M,
    conjTranspose_complement_mul_eq_zero h₁ horth]
  simp only [Matrix.zero_mul, zero_sub, Matrix.mul_assoc, mul_support_eq h₁]

private lemma conjTranspose_complement_mul_lie_mul_complement (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁)
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ} (horth : V₁ᴴ * V₂ = 0) (M : Matrix (Fin N) (Fin N) ℂ) :
    V₂ᴴ * ⁅ρ, M⁆ * V₂ = 0 := by
  rw [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc V₂ᴴ ρ M,
    conjTranspose_complement_mul_eq_zero h₁ horth]
  simp only [Matrix.zero_mul, Matrix.mul_assoc, mul_complement_eq_zero h₁ horth, Matrix.mul_zero,
    sub_self]

/-- Bottom-left `(N - r) × r` block of `qLLGSylvesterD hbar H ρ (concatOrthonormalCols hr V₁ V₂)`
equals `-(Complex.I / hbar) • (V₂ᴴ * H * V₁ * diagonal lam₁)` without requiring `H.IsHermitian`. -/
theorem botLeftBlock_qLLGSylvesterD_concatOrthonormalCols_eq_neg (hr : r ≤ N) (hbar : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁)
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ} (horth : V₁ᴴ * V₂ = 0) :
    botLeftBlock hr (qLLGSylvesterD hbar H ρ (concatOrthonormalCols hr V₁ V₂)) =
      -(Complex.I / (hbar : ℂ)) • (V₂ᴴ * H * V₁ * diagonal (fun k ↦ (lam₁ k : ℂ))) := by
  rw [qLLGSylvesterD_def, show ∀ (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ),
      botLeftBlock hr (c • A) = c • botLeftBlock hr A from fun _ _ ↦ by ext; simp,
    botLeftBlock_conjTranspose_concatOrthonormalCols_mul_mul,
    conjTranspose_complement_mul_lie_mul_support h₁ horth, smul_neg, neg_smul]

/-- Complete four-block characterization of `qLLGSylvesterD` for a completed low-rank
eigendecomposition: the four blocks are `D₁₁`, `D₁₂`, `D₁₂ᴴ`, and `0`. -/
theorem qLLGSylvesterD_blocks_of_isLowRankEigenDecomp (hr : r ≤ N) (hbar : ℝ)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁)
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ} (hV₂ : V₂.IsUnitaryCols) (horth : V₁ᴴ * V₂ = 0) :
    let V := concatOrthonormalCols hr V₁ V₂
    topLeftBlock hr (qLLGSylvesterD hbar H ρ V) = qLLGBlockD11 hbar H V₁ lam₁ ∧
    topRightBlock hr (qLLGSylvesterD hbar H ρ V) = qLLGBlockD12 hbar H V₁ V₂ lam₁ ∧
    botLeftBlock hr (qLLGSylvesterD hbar H ρ V) = (qLLGBlockD12 hbar H V₁ V₂ lam₁)ᴴ ∧
    botRightBlock hr (qLLGSylvesterD hbar H ρ V) = 0 := by
  have hHerm :=
    (h₁.isFullEigenDecomp_concatOrthonormalCols hr hV₂ horth).isHermitian_qLLGSylvesterD hbar hH
  have h12 : topRightBlock hr (qLLGSylvesterD hbar H ρ (concatOrthonormalCols hr V₁ V₂)) =
      qLLGBlockD12 hbar H V₁ V₂ lam₁ := by
    rw [qLLGSylvesterD_def, show ∀ (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ),
        topRightBlock hr (c • A) = c • topRightBlock hr A from fun _ _ ↦ by ext; simp,
      topRightBlock_conjTranspose_concatOrthonormalCols_mul_mul,
      conjTranspose_support_mul_lie_mul_complement h₁ horth, qLLGBlockD12_def]
  refine ⟨by rw [qLLGSylvesterD_def, show ∀ (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ),
      topLeftBlock hr (c • A) = c • topLeftBlock hr A from fun _ _ ↦ by ext; simp,
    topLeftBlock_conjTranspose_concatOrthonormalCols_mul_mul,
    conjTranspose_support_mul_lie_mul_support h₁, qLLGBlockD11_def],
    h12, (botLeftBlock_eq_conjTranspose_topRightBlock_of_isHermitian hr hHerm).trans
      (congr_arg Matrix.conjTranspose h12),
    by rw [qLLGSylvesterD_def, show ∀ (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ),
      botRightBlock hr (c • A) = c • botRightBlock hr A from fun _ _ ↦ by ext; simp,
    botRightBlock_conjTranspose_concatOrthonormalCols_mul_mul,
    conjTranspose_complement_mul_lie_mul_complement h₁ horth, smul_zero]⟩

end LowRankCommutatorCompression

section XBlocks
variable {r N : ℕ}

/-- Active `r × r` Sylvester solution block
$X_{11} = \mathrm{cwd}(D_{11}, E_{11} + L_{11} + L_{11}^{\mathrm{H}})$. -/
noncomputable def qLLGBlockX11 (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  cwd (qLLGBlockD11 hbar H V₁ lam₁) (qLLGDenom11 kappa lam₁)
lemma qLLGBlockX11_def (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    qLLGBlockX11 hbar kappa H V₁ lam₁ =
      cwd (qLLGBlockD11 hbar H V₁ lam₁) (qLLGDenom11 kappa lam₁) := by rfl
@[simp, grind =] lemma qLLGBlockX11_apply (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) (j ℓ : Fin r) :
    qLLGBlockX11 hbar kappa H V₁ lam₁ j ℓ =
      qLLGBlockD11 hbar H V₁ lam₁ j ℓ / qLLGDenom11 kappa lam₁ j ℓ := by
  rw [qLLGBlockX11_def, cwd_apply]

/-- When $H$ is Hermitian, `qLLGBlockX11 hbar kappa H V₁ lam₁` is Hermitian. -/
theorem isHermitian_qLLGBlockX11 (hbar kappa : ℝ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    (qLLGBlockX11 hbar kappa H V₁ lam₁).IsHermitian := by
  rw [IsHermitian, qLLGBlockX11_def, cwd_conjTranspose,
    (isHermitian_qLLGBlockD11 hbar hH V₁ lam₁).eq, (isHermitian_qLLGDenom11 kappa lam₁).eq]

/-- Top-right `r × (N - r)` Sylvester solution block
$X_{12} = \mathrm{cwd}(D_{12}, E_{12} + L_{12})$ (`r ≤ N`). -/
noncomputable def qLLGBlockX12 (hr : r ≤ N) (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (V₂ : Matrix (Fin N) (Fin (N - r)) ℂ) (lam₁ : Fin r → ℝ) :
    Matrix (Fin r) (Fin (N - r)) ℂ :=
  cwd (qLLGBlockD12 hbar H V₁ V₂ lam₁) (qLLGDenom12 hr kappa lam₁)
lemma qLLGBlockX12_def (hr : r ≤ N) (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (V₂ : Matrix (Fin N) (Fin (N - r)) ℂ) (lam₁ : Fin r → ℝ) :
    qLLGBlockX12 hr hbar kappa H V₁ V₂ lam₁ =
      cwd (qLLGBlockD12 hbar H V₁ V₂ lam₁) (qLLGDenom12 hr kappa lam₁) := by rfl
@[simp, grind =] lemma qLLGBlockX12_apply (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ)
    (V₂ : Matrix (Fin N) (Fin (N - r)) ℂ) (lam₁ : Fin r → ℝ) (j : Fin r) (ℓ : Fin (N - r)) :
    qLLGBlockX12 hr hbar kappa H V₁ V₂ lam₁ j ℓ =
      qLLGBlockD12 hbar H V₁ V₂ lam₁ j ℓ / qLLGDenom12 hr kappa lam₁ j ℓ := by
  rw [qLLGBlockX12_def, cwd_apply]

/-- Diagonal left-multiplication factorization of `qLLGBlockX12`: since
`(qLLGDenom12 hr kappa lam₁) j ℓ = 1 - i κ λ_{1,j}` is independent of `ℓ`, componentwise division
reduces to left multiplication by an `r × r` diagonal matrix. -/
theorem qLLGBlockX12_eq_diagonal_mul (hr : r ≤ N) (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (V₂ : Matrix (Fin N) (Fin (N - r)) ℂ) (lam₁ : Fin r → ℝ) :
    qLLGBlockX12 hr hbar kappa H V₁ V₂ lam₁ =
      diagonal (fun j ↦ ((Complex.I / (hbar : ℂ)) * (lam₁ j : ℂ)) /
        (1 - Complex.I * (kappa : ℂ) * (lam₁ j : ℂ))) * (V₁ᴴ * H * V₂) := by
  ext j ℓ
  rw [qLLGBlockX12_apply, qLLGBlockD12_apply, qLLGDenom12_apply, Matrix.diagonal_mul]
  simp only [div_eq_mul_inv]; ring

/-- Complete four-block characterization of `qLLGSylvesterSol` for a completed low-rank
eigendecomposition: the four blocks of $X$ are `qLLGBlockX11`, `qLLGBlockX12`, `(qLLGBlockX12)ᴴ`,
and `0`. -/
theorem qLLGSylvesterSol_blocks_of_isLowRankEigenDecomp (hr : r ≤ N) (hbar kappa : ℝ)
    {H ρ : Matrix (Fin N) (Fin N) ℂ} {V₁ : Matrix (Fin N) (Fin r) ℂ} {lam₁ : Fin r → ℝ}
    (hH : H.IsHermitian) (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁)
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ} (hV₂ : V₂.IsUnitaryCols) (horth : V₁ᴴ * V₂ = 0) :
    let V := concatOrthonormalCols hr V₁ V₂
    let lam := zeroPadSpectrum hr lam₁
    topLeftBlock hr (qLLGSylvesterSol hbar kappa H ρ V lam) = qLLGBlockX11 hbar kappa H V₁ lam₁ ∧
    topRightBlock hr (qLLGSylvesterSol hbar kappa H ρ V lam) =
      qLLGBlockX12 hr hbar kappa H V₁ V₂ lam₁ ∧
    botLeftBlock hr (qLLGSylvesterSol hbar kappa H ρ V lam) =
      (qLLGBlockX12 hr hbar kappa H V₁ V₂ lam₁)ᴴ ∧
    botRightBlock hr (qLLGSylvesterSol hbar kappa H ρ V lam) = 0 := by
  rcases qLLGSylvesterD_blocks_of_isLowRankEigenDecomp hr hbar hH h₁ hV₂ horth with
    ⟨hD11, hD12, hD21, hD22⟩
  refine ⟨by rw [qLLGSylvesterSol_def, topLeftBlock_cwd, hD11,
      topLeftBlock_qLLGSylvesterDenom_zeroPadSpectrum, qLLGBlockX11_def],
    by rw [qLLGSylvesterSol_def, topRightBlock_cwd, hD12,
      topRightBlock_qLLGSylvesterDenom_zeroPadSpectrum, qLLGBlockX12_def],
    by rw [qLLGSylvesterSol_def, botLeftBlock_cwd, hD21,
      botLeftBlock_qLLGSylvesterDenom_zeroPadSpectrum, ← cwd_conjTranspose, qLLGBlockX12_def],
    by rw [qLLGSylvesterSol_def, botRightBlock_cwd, hD22, cwd_zero_left]⟩

end XBlocks

/-! ### 3. Matrix-Free Householder Evaluation & Low-Rank Velocity Assembly for q-LLG -/

section MatrixFreeQLLG
variable {r N : ℕ}

/-- Matrix-free evaluation of $X_{12} \in M_{r \times (N - r)}(\mathbb{C})$ via factored
Householder updates (`Matrix.matrixFreeMulComplement`). -/
noncomputable def lreiQLLGX12MatrixFree (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    Matrix (Fin r) (Fin (N - r)) ℂ :=
  cwd ((Complex.I / (hbar : ℂ)) •
    (diagonal (fun k ↦ (lam₁ k : ℂ)) * matrixFreeMulComplement hr (V₁ᴴ * H) V₁))
    (qLLGDenom12 hr kappa lam₁)
lemma lreiQLLGX12MatrixFree_def (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    lreiQLLGX12MatrixFree hr hbar kappa H V₁ lam₁ =
      cwd ((Complex.I / (hbar : ℂ)) •
        (diagonal (fun k ↦ (lam₁ k : ℂ)) * matrixFreeMulComplement hr (V₁ᴴ * H) V₁))
        (qLLGDenom12 hr kappa lam₁) := by rfl
@[simp, grind =] lemma lreiQLLGX12MatrixFree_apply (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ)
    (j : Fin r) (ℓ : Fin (N - r)) :
    lreiQLLGX12MatrixFree hr hbar kappa H V₁ lam₁ j ℓ =
      ((Complex.I / (hbar : ℂ)) * (lam₁ j : ℂ) * matrixFreeMulComplement hr (V₁ᴴ * H) V₁ j ℓ) /
        qLLGDenom12 hr kappa lam₁ j ℓ := by
  rw [lreiQLLGX12MatrixFree_def, cwd_apply, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul,
    mul_assoc]

/-- Matrix-free evaluation of $W = \widehat{V} X_{12}^{\mathrm{H}} \in M_{N \times r}(\mathbb{C})$
for q-LLG via `Matrix.matrixFreeComplementMul`. -/
noncomputable def lreiQLLGW (hr : r ≤ N) (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) : Matrix (Fin N) (Fin r) ℂ :=
  matrixFreeComplementMul hr V₁ (lreiQLLGX12MatrixFree hr hbar kappa H V₁ lam₁)ᴴ
lemma lreiQLLGW_def (hr : r ≤ N) (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    lreiQLLGW hr hbar kappa H V₁ lam₁ =
      matrixFreeComplementMul hr V₁ (lreiQLLGX12MatrixFree hr hbar kappa H V₁ lam₁)ᴴ := by rfl
@[simp, grind =] lemma lreiQLLGW_apply (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ)
    (i : Fin N) (j : Fin r) :
    lreiQLLGW hr hbar kappa H V₁ lam₁ i j =
      matrixFreeComplementMul hr V₁ (lreiQLLGX12MatrixFree hr hbar kappa H V₁ lam₁)ᴴ i j := by rfl

/-- Primary low-rank q-LLG velocity factor $Z = V_1 X_{11} + W \in M_{N \times r}(\mathbb{C})$. -/
noncomputable def lreiQLLGZ (hr : r ≤ N) (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) : Matrix (Fin N) (Fin r) ℂ :=
  V₁ * qLLGBlockX11 hbar kappa H V₁ lam₁ + lreiQLLGW hr hbar kappa H V₁ lam₁
lemma lreiQLLGZ_def (hr : r ≤ N) (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    lreiQLLGZ hr hbar kappa H V₁ lam₁ =
      V₁ * qLLGBlockX11 hbar kappa H V₁ lam₁ + lreiQLLGW hr hbar kappa H V₁ lam₁ := by rfl
@[simp, grind =] lemma lreiQLLGZ_apply (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ)
    (i : Fin N) (j : Fin r) :
    lreiQLLGZ hr hbar kappa H V₁ lam₁ i j =
      (V₁ * qLLGBlockX11 hbar kappa H V₁ lam₁) i j + lreiQLLGW hr hbar kappa H V₁ lam₁ i j := by
  rfl

/-- Exact matrix-free right-product identity: `lreiQLLGX12MatrixFree` coincides identically with
`qLLGBlockX12` evaluated at `Matrix.householderComplement hr V₁`. -/
theorem lreiQLLGX12MatrixFree_eq_qLLGBlockX12 (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    lreiQLLGX12MatrixFree hr hbar kappa H V₁ lam₁ =
      qLLGBlockX12 hr hbar kappa H V₁ (householderComplement hr V₁) lam₁ := by
  rw [lreiQLLGX12MatrixFree_def, matrixFreeMulComplement_eq, ← qLLGBlockD12_def,
    ← qLLGBlockX12_def]

/-- Exact matrix-free left-product identity: `lreiQLLGW` coincides identically with
`householderComplement hr V₁` multiplied by `(qLLGBlockX12 ... (householderComplement hr V₁) ...)ᴴ`.
-/
theorem lreiQLLGW_eq_householderComplement_mul (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    lreiQLLGW hr hbar kappa H V₁ lam₁ =
      householderComplement hr V₁ *
        (qLLGBlockX12 hr hbar kappa H V₁ (householderComplement hr V₁) lam₁)ᴴ := by
  rw [lreiQLLGW_def, matrixFreeComplementMul_eq, lreiQLLGX12MatrixFree_eq_qLLGBlockX12]

/-- `lreiQLLGW` lies strictly in $\ker(V_1^{\mathrm{H}})$ for every `V₁`. -/
@[simp] theorem conjTranspose_mul_lreiQLLGW (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    V₁ᴴ * lreiQLLGW hr hbar kappa H V₁ lam₁ = 0 := by
  rw [lreiQLLGW_eq_householderComplement_mul, ← Matrix.mul_assoc,
    conjTranspose_mul_householderComplement, Matrix.zero_mul]

/-- Projector reduction of `V₂ * (qLLGBlockX12 ...)ᴴ` for any orthonormal complement `V₂` of `V₁`.
-/
theorem mul_conjTranspose_qLLGBlockX12 (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) {V₁ : Matrix (Fin N) (Fin r) ℂ}
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ}
    (hV₁ : V₁.IsUnitaryCols) (hV₂ : V₂.IsUnitaryCols) (horth : V₁ᴴ * V₂ = 0) (lam₁ : Fin r → ℝ) :
    V₂ * (qLLGBlockX12 hr hbar kappa H V₁ V₂ lam₁)ᴴ =
      (1 - V₁ * V₁ᴴ) * Hᴴ * V₁ *
        (diagonal (fun j ↦ ((Complex.I / (hbar : ℂ)) * (lam₁ j : ℂ)) /
          (1 - Complex.I * (kappa : ℂ) * (lam₁ j : ℂ))))ᴴ := by
  rw [qLLGBlockX12_eq_diagonal_mul, complement_mul_conjTranspose_diagonal_mul hr H hV₁ hV₂ horth]

/-- Projector reduction of `V₂ * (qLLGBlockX12 ...)ᴴ` when $H$ is Hermitian. -/
theorem mul_conjTranspose_qLLGBlockX12_of_isHermitian (hr : r ≤ N) (hbar kappa : ℝ)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) {V₁ : Matrix (Fin N) (Fin r) ℂ}
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ}
    (hV₁ : V₁.IsUnitaryCols) (hV₂ : V₂.IsUnitaryCols) (horth : V₁ᴴ * V₂ = 0) (lam₁ : Fin r → ℝ) :
    V₂ * (qLLGBlockX12 hr hbar kappa H V₁ V₂ lam₁)ᴴ =
      (1 - V₁ * V₁ᴴ) * H * V₁ *
        (diagonal (fun j ↦ ((Complex.I / (hbar : ℂ)) * (lam₁ j : ℂ)) /
          (1 - Complex.I * (kappa : ℂ) * (lam₁ j : ℂ))))ᴴ := by
  rw [mul_conjTranspose_qLLGBlockX12 hr hbar kappa H hV₁ hV₂ horth lam₁, hH.eq]

/-- **Universal complement-independence of $W$**: for *every* orthonormal complement `V₂` of `V₁`
(`V₁.IsUnitaryCols`, `V₂.IsUnitaryCols`, `V₁ᴴ * V₂ = 0`), `lreiQLLGW` equals
`V₂ * (qLLGBlockX12 hr hbar kappa H V₁ V₂ lam₁)ᴴ`, cancelling complex Householder phases. -/
theorem lreiQLLGW_eq_complement_mul (hr : r ≤ N) (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    {V₁ : Matrix (Fin N) (Fin r) ℂ} {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ}
    (hV₁ : V₁.IsUnitaryCols) (hV₂ : V₂.IsUnitaryCols) (horth : V₁ᴴ * V₂ = 0) (lam₁ : Fin r → ℝ) :
    lreiQLLGW hr hbar kappa H V₁ lam₁ = V₂ * (qLLGBlockX12 hr hbar kappa H V₁ V₂ lam₁)ᴴ := by
  rw [lreiQLLGW_eq_householderComplement_mul,
    mul_conjTranspose_qLLGBlockX12 hr hbar kappa H hV₁
      (isUnitaryCols_householderComplement hr V₁) (conjTranspose_mul_householderComplement hr V₁),
    ← mul_conjTranspose_qLLGBlockX12 hr hbar kappa H hV₁ hV₂ horth]

/-- Closed-form orthogonal-projector formula for `lreiQLLGW` when `V₁.IsUnitaryCols` and
`H.IsHermitian`. -/
theorem lreiQLLGW_eq_one_sub_proj_mul (hr : r ≤ N) (hbar kappa : ℝ)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) {V₁ : Matrix (Fin N) (Fin r) ℂ}
    (hV₁ : V₁.IsUnitaryCols) (lam₁ : Fin r → ℝ) :
    lreiQLLGW hr hbar kappa H V₁ lam₁ =
      (1 - V₁ * V₁ᴴ) * H * V₁ *
        (diagonal (fun j ↦ ((Complex.I / (hbar : ℂ)) * (lam₁ j : ℂ)) /
          (1 - Complex.I * (kappa : ℂ) * (lam₁ j : ℂ))))ᴴ := by
  rw [lreiQLLGW_eq_householderComplement_mul,
    mul_conjTranspose_qLLGBlockX12_of_isHermitian hr hbar kappa hH hV₁
      (isUnitaryCols_householderComplement hr V₁) (conjTranspose_mul_householderComplement hr V₁)]

/-- Universal complement-independence of $Z = V_1 X_{11} + V_2 X_{12}^{\mathrm{H}}$ across any
orthonormal complement `V₂` of `V₁`. -/
theorem lreiQLLGZ_eq_add_complement_mul (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) {V₁ : Matrix (Fin N) (Fin r) ℂ}
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ}
    (hV₁ : V₁.IsUnitaryCols) (hV₂ : V₂.IsUnitaryCols) (horth : V₁ᴴ * V₂ = 0) (lam₁ : Fin r → ℝ) :
    lreiQLLGZ hr hbar kappa H V₁ lam₁ =
      V₁ * qLLGBlockX11 hbar kappa H V₁ lam₁ + V₂ * (qLLGBlockX12 hr hbar kappa H V₁ V₂ lam₁)ᴴ := by
  rw [lreiQLLGZ_def, lreiQLLGW_eq_complement_mul hr hbar kappa H hV₁ hV₂ horth]

/-- **Low-rank block expansion of $V X V^{\mathrm{H}}$**: under `IsLowRankEigenDecomp ρ V₁ lam₁`
and `H.IsHermitian`, for any orthonormal complement `V₂`, `eiQLLGRHS` equals
`lreiQLLGZ * V₁ᴴ + V₁ * lreiQLLGWᴴ`. -/
theorem eiQLLGRHS_concatOrthonormalCols_eq_lreiQLLG (hr : r ≤ N) (hbar kappa : ℝ)
    {H ρ : Matrix (Fin N) (Fin N) ℂ} {V₁ : Matrix (Fin N) (Fin r) ℂ} {lam₁ : Fin r → ℝ}
    (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁) (hH : H.IsHermitian)
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ} (hV₂ : V₂.IsUnitaryCols) (horth : V₁ᴴ * V₂ = 0) :
    eiQLLGRHS hbar kappa H ρ (concatOrthonormalCols hr V₁ V₂) (zeroPadSpectrum hr lam₁) =
      lreiQLLGZ hr hbar kappa H V₁ lam₁ * V₁ᴴ + V₁ * (lreiQLLGW hr hbar kappa H V₁ lam₁)ᴴ := by
  rcases qLLGSylvesterSol_blocks_of_isLowRankEigenDecomp hr hbar kappa hH h₁ hV₂ horth with
    ⟨hX11, hX12, hX21, hX22⟩
  rw [eiQLLGRHS_def,
    concatOrthonormalCols_mul_mul_conjTranspose_of_botRight_eq_zero hr V₁ V₂
      (hX21.trans (congr_arg Matrix.conjTranspose hX12.symm)) hX22,
    hX11, hX12, ← lreiQLLGW_eq_complement_mul hr hbar kappa H h₁.isUnitaryCols hV₂ horth,
    ← lreiQLLGZ_def]

/-- **Exact LREI q-LLG velocity characterization**: under `IsLowRankEigenDecomp ρ V₁ lam₁` and
`H.IsHermitian`, `IsQLLGVelocity hbar kappa H ρ v ↔ v = lreiQLLGZ * V₁ᴴ + V₁ * lreiQLLGWᴴ`. -/
theorem isQLLGVelocity_iff_eq_lreiQLLG (hr : r ≤ N) (hbar kappa : ℝ)
    {H ρ : Matrix (Fin N) (Fin N) ℂ} {V₁ : Matrix (Fin N) (Fin r) ℂ} {lam₁ : Fin r → ℝ}
    (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁) (hH : H.IsHermitian) (v : Matrix (Fin N) (Fin N) ℂ) :
    IsQLLGVelocity hbar kappa H ρ v ↔
      v = lreiQLLGZ hr hbar kappa H V₁ lam₁ * V₁ᴴ + V₁ * (lreiQLLGW hr hbar kappa H V₁ lam₁)ᴴ := by
  have hfull := h₁.isFullEigenDecomp_concatOrthonormalCols hr
    (isUnitaryCols_householderComplement hr V₁) (conjTranspose_mul_householderComplement hr V₁)
  rw [hfull.isQLLGVelocity_iff_eq_eiQLLGRHS hbar kappa H v,
    eiQLLGRHS_concatOrthonormalCols_eq_lreiQLLG hr hbar kappa h₁ hH
      (isUnitaryCols_householderComplement hr V₁) (conjTranspose_mul_householderComplement hr V₁)]

/-- Direct verification that `lreiQLLGZ * V₁ᴴ + V₁ * lreiQLLGWᴴ` satisfies `IsQLLGVelocity`. -/
theorem isQLLGVelocity_lreiQLLG (hr : r ≤ N) (hbar kappa : ℝ)
    {H ρ : Matrix (Fin N) (Fin N) ℂ} {V₁ : Matrix (Fin N) (Fin r) ℂ} {lam₁ : Fin r → ℝ}
    (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁) (hH : H.IsHermitian) :
    IsQLLGVelocity hbar kappa H ρ
      (lreiQLLGZ hr hbar kappa H V₁ lam₁ * V₁ᴴ + V₁ * (lreiQLLGW hr hbar kappa H V₁ lam₁)ᴴ) :=
  (isQLLGVelocity_iff_eq_lreiQLLG hr hbar kappa h₁ hH _).mpr rfl

/-- Bridge from `IsQLLGVelocity` to `IsLowRankVelocityPair` via `(lreiQLLGZ, lreiQLLGW)`. -/
theorem IsQLLGVelocity.isLowRankVelocityPair_lreiQLLG (hr : r ≤ N) {hbar kappa : ℝ}
    {H ρ v : Matrix (Fin N) (Fin N) ℂ} {V₁ : Matrix (Fin N) (Fin r) ℂ} {lam₁ : Fin r → ℝ}
    (hv : IsQLLGVelocity hbar kappa H ρ v)
    (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁) (hH : H.IsHermitian) :
    IsLowRankVelocityPair v V₁
      (lreiQLLGZ hr hbar kappa H V₁ lam₁) (lreiQLLGW hr hbar kappa H V₁ lam₁) :=
  isLowRankVelocityPair_iff.mpr ((isQLLGVelocity_iff_eq_lreiQLLG hr hbar kappa h₁ hH v).mp hv)

/-- Under `H.IsHermitian`, the matrix-free LREI q-LLG velocity `Z V₁ᴴ + V₁ Wᴴ` is Hermitian. -/
theorem isHermitian_lreiQLLG (hr : r ≤ N) (hbar kappa : ℝ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    (lreiQLLGZ hr hbar kappa H V₁ lam₁ * V₁ᴴ +
      V₁ * (lreiQLLGW hr hbar kappa H V₁ lam₁)ᴴ).IsHermitian := by
  simp only [IsHermitian, lreiQLLGZ_def, Matrix.add_mul, add_assoc, conjTranspose_add,
    conjTranspose_mul, conjTranspose_conjTranspose,
    (isHermitian_qLLGBlockX11 hbar kappa hH V₁ lam₁).eq, Matrix.mul_assoc]
  abel

/-- Total scalar operation count $2 N r^2 + 4 N r^2 + 4 N r^2$ for Householder QR vectors together
with both matrix-free complement products $A \widehat{V}$ (`m = r`) and $\widehat{V} X_{12}^*$
(`p = r`). -/
def lreiComplementTotalFlops (N r : ℕ) : ℕ :=
  2 * N * r ^ 2 + householderRankOneSeqFlops r N r + householderRankOneSeqFlops r N r
lemma lreiComplementTotalFlops_def (N r : ℕ) :
    lreiComplementTotalFlops N r =
      2 * N * r ^ 2 + householderRankOneSeqFlops r N r + householderRankOneSeqFlops r N r := by rfl

/-- Exact Householder-complement arithmetic and memory complexity summary: QR plus one complement
sweep costs $6 N r^2$ flops, QR plus both sweeps costs $10 N r^2 < 2 N^2 r^2$ flops ($0 < r$,
$5 < N$), and Householder vector storage uses $N r$ entries ($< N^2$ and $< N(N - r)$ when
$2 r < N$). -/
theorem lreiComplement_flops_and_storage_summary (hr_pos : 0 < r) (hN5 : 5 < N) (hr2 : 2 * r < N) :
    2 * N * r ^ 2 + householderRankOneSeqFlops r N r = 6 * N * r ^ 2 ∧
    lreiComplementTotalFlops N r = 10 * N * r ^ 2 ∧
    lreiComplementTotalFlops N r < denseSeqMulFlops r N r ∧
    householderVecStorage N r = N * r ∧
    householderVecStorage N r < N ^ 2 ∧
    householderVecStorage N r < N * (N - r) := by
  have h10 : lreiComplementTotalFlops N r = 10 * N * r ^ 2 := by
    rw [lreiComplementTotalFlops_def, qr_add_householderRankOneSeqFlops,
      householderRankOneSeqFlops_self_left]; ring
  refine ⟨qr_add_householderRankOneSeqFlops N r, h10, ?_, householderVecStorage_def N r,
    householderVecStorage_lt_sq (by omega) (by omega),
    householderVecStorage_lt_complement_dense (by omega) hr2⟩
  rw [h10, denseSeqMulFlops_def]
  calc
    10 * N * r ^ 2 = (10 * N) * r ^ 2 := by ring
    _ < (2 * N ^ 2) * r ^ 2 := Nat.mul_lt_mul_of_pos_right (by nlinarith) (Nat.pow_pos hr_pos)
    _ = 2 * r * N ^ 2 * r := by ring
end MatrixFreeQLLG

/-! ### 4. Sylvester-Free Explicit Block Formulas and Matrix-Free LREI for q-LL -/

section MatrixFreeQLL
variable {r N : ℕ}

/-- Explicit Sylvester-free `r × r` top-left block $X_{11}$ for the q-LL equation. -/
noncomputable def qLLBlockX11 (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  let Λ : Matrix (Fin r) (Fin r) ℂ := diagonal (fun k ↦ (lam₁ k : ℂ))
  let M₁₁ : Matrix (Fin r) (Fin r) ℂ := V₁ᴴ * H * V₁
  (Complex.I / (hbar : ℂ)) • (Λ * M₁₁ - M₁₁ * Λ) -
    ((kappa : ℂ) / (hbar : ℂ)) • (Λ ^ 2 * M₁₁ + M₁₁ * Λ ^ 2) +
    (((2 * kappa : ℝ) : ℂ) / (hbar : ℂ)) • (Λ * M₁₁ * Λ)
lemma qLLBlockX11_def (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    qLLBlockX11 hbar kappa H V₁ lam₁ =
      (Complex.I / (hbar : ℂ)) •
          (diagonal (fun k ↦ (lam₁ k : ℂ)) * (V₁ᴴ * H * V₁) -
            (V₁ᴴ * H * V₁) * diagonal (fun k ↦ (lam₁ k : ℂ))) -
        ((kappa : ℂ) / (hbar : ℂ)) •
          (diagonal (fun k ↦ (lam₁ k : ℂ)) ^ 2 * (V₁ᴴ * H * V₁) +
            (V₁ᴴ * H * V₁) * diagonal (fun k ↦ (lam₁ k : ℂ)) ^ 2) +
        (((2 * kappa : ℝ) : ℂ) / (hbar : ℂ)) •
          (diagonal (fun k ↦ (lam₁ k : ℂ)) * (V₁ᴴ * H * V₁) *
            diagonal (fun k ↦ (lam₁ k : ℂ))) := by rfl
@[simp, grind =] lemma qLLBlockX11_apply (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) (j ℓ : Fin r) :
    qLLBlockX11 hbar kappa H V₁ lam₁ j ℓ =
      ((Complex.I / (hbar : ℂ)) * ((lam₁ j : ℂ) - (lam₁ ℓ : ℂ)) -
        ((kappa : ℂ) / (hbar : ℂ)) * ((lam₁ j : ℂ) - (lam₁ ℓ : ℂ)) ^ 2) *
        (V₁ᴴ * H * V₁) j ℓ := by
  have hsq : (diagonal (fun k : Fin r ↦ (lam₁ k : ℂ))) ^ 2 =
      diagonal (fun k ↦ (lam₁ k : ℂ) ^ 2) := by
    rw [sq, diagonal_mul_diagonal]; congr 1; funext k; rw [sq]
  rw [qLLBlockX11_def, hsq]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, smul_eq_mul]
  push_cast; simp only [div_eq_mul_inv]; ring

/-- Explicit Sylvester-free `r × (N - r)` top-right block
$X_{12} = \frac{1}{\hslash}(\mathrm{i} I_r - \kappa\widetilde{\Lambda})
(\widetilde{\Lambda} V_1^{\mathrm{H}} H V_2)$ for the q-LL equation. -/
noncomputable def qLLBlockX12 (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (V₂ : Matrix (Fin N) (Fin (N - r)) ℂ)
    (lam₁ : Fin r → ℝ) : Matrix (Fin r) (Fin (N - r)) ℂ :=
  let Λ : Matrix (Fin r) (Fin r) ℂ := diagonal (fun k ↦ (lam₁ k : ℂ))
  ((hbar : ℂ)⁻¹) •
    ((Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) - (kappa : ℂ) • Λ) * (Λ * (V₁ᴴ * H * V₂)))
lemma qLLBlockX12_def (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (V₂ : Matrix (Fin N) (Fin (N - r)) ℂ) (lam₁ : Fin r → ℝ) :
    qLLBlockX12 hbar kappa H V₁ V₂ lam₁ =
      ((hbar : ℂ)⁻¹) •
        ((Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) -
          (kappa : ℂ) • diagonal (fun k ↦ (lam₁ k : ℂ))) *
          (diagonal (fun k ↦ (lam₁ k : ℂ)) * (V₁ᴴ * H * V₂))) := by rfl
@[simp, grind =] lemma qLLBlockX12_apply (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (V₂ : Matrix (Fin N) (Fin (N - r)) ℂ)
    (lam₁ : Fin r → ℝ) (j : Fin r) (ℓ : Fin (N - r)) :
    qLLBlockX12 hbar kappa H V₁ V₂ lam₁ j ℓ =
      (hbar : ℂ)⁻¹ * (Complex.I - (kappa : ℂ) * (lam₁ j : ℂ)) * (lam₁ j : ℂ) *
        (V₁ᴴ * H * V₂) j ℓ := by
  have hdiag : Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) -
      (kappa : ℂ) • diagonal (fun k ↦ (lam₁ k : ℂ)) =
      diagonal (fun k ↦ Complex.I - (kappa : ℂ) * (lam₁ k : ℂ)) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  rw [qLLBlockX12_def, hdiag, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.diagonal_mul,
    smul_eq_mul]; ring

/-- Diagonal left-multiplication factorization of `qLLBlockX12`. -/
theorem qLLBlockX12_eq_diagonal_mul (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (V₂ : Matrix (Fin N) (Fin (N - r)) ℂ) (lam₁ : Fin r → ℝ) :
    qLLBlockX12 hbar kappa H V₁ V₂ lam₁ =
      diagonal (fun j ↦ (hbar : ℂ)⁻¹ * (Complex.I - (kappa : ℂ) * (lam₁ j : ℂ)) * (lam₁ j : ℂ)) *
        (V₁ᴴ * H * V₂) := by ext j ℓ; rw [qLLBlockX12_apply, Matrix.diagonal_mul]

/-- Complete four-block decomposition of `Vᴴ * qLLRHS hbar kappa H ρ * V` for
`V = concatOrthonormalCols hr V₁ V₂`: under `IsLowRankEigenDecomp ρ V₁ lam₁`, `H.IsHermitian`,
and `V₁ᴴ * V₂ = 0`, the four blocks are `qLLBlockX11`, `qLLBlockX12`, `(qLLBlockX12)ᴴ`, and `0`. -/
theorem qLLRHS_blocks_of_isLowRankEigenDecomp (hr : r ≤ N) (hbar kappa : ℝ)
    {H ρ : Matrix (Fin N) (Fin N) ℂ} {V₁ : Matrix (Fin N) (Fin r) ℂ} {lam₁ : Fin r → ℝ}
    (hH : H.IsHermitian) (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁)
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ} (horth : V₁ᴴ * V₂ = 0) :
    let V := concatOrthonormalCols hr V₁ V₂
    topLeftBlock hr (Vᴴ * qLLRHS hbar kappa H ρ * V) = qLLBlockX11 hbar kappa H V₁ lam₁ ∧
    topRightBlock hr (Vᴴ * qLLRHS hbar kappa H ρ * V) = qLLBlockX12 hbar kappa H V₁ V₂ lam₁ ∧
    botLeftBlock hr (Vᴴ * qLLRHS hbar kappa H ρ * V) = (qLLBlockX12 hbar kappa H V₁ V₂ lam₁)ᴴ ∧
    botRightBlock hr (Vᴴ * qLLRHS hbar kappa H ρ * V) = 0 := by
  let V := concatOrthonormalCols hr V₁ V₂
  have hHerm_conj : (Vᴴ * qLLRHS hbar kappa H ρ * V).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (isHermitian_qLLRHS hH h₁.isHermitian).eq, Matrix.mul_assoc]
  have h12 : topRightBlock hr (Vᴴ * qLLRHS hbar kappa H ρ * V) =
      qLLBlockX12 hbar kappa H V₁ V₂ lam₁ := by
    rw [topRightBlock_conjTranspose_concatOrthonormalCols_mul_mul, qLLRHS_def, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      conjTranspose_support_mul_lie_mul_complement h₁ horth H,
      conjTranspose_support_mul_lie_mul_complement h₁ horth ⁅ρ, H⁆,
      conjTranspose_support_mul_lie_mul_complement h₁ horth H]
    ext j ℓ
    simp only [qLLBlockX12_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul,
      smul_eq_mul, div_eq_mul_inv]; ring
  refine ⟨?_, h12, (botLeftBlock_eq_conjTranspose_topRightBlock_of_isHermitian hr hHerm_conj).trans
    (congr_arg Matrix.conjTranspose h12), ?_⟩
  · rw [topLeftBlock_conjTranspose_concatOrthonormalCols_mul_mul, qLLRHS_def, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      conjTranspose_support_mul_lie_mul_support h₁ H,
      conjTranspose_support_mul_lie_mul_support h₁ ⁅ρ, H⁆,
      conjTranspose_support_mul_lie_mul_support h₁ H]
    ext j ℓ
    simp only [qLLBlockX11_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, smul_eq_mul, div_eq_mul_inv]; ring
  · rw [botRightBlock_conjTranspose_concatOrthonormalCols_mul_mul, qLLRHS_def, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      conjTranspose_complement_mul_lie_mul_complement h₁ horth H,
      conjTranspose_complement_mul_lie_mul_complement h₁ horth ⁅ρ, H⁆, smul_zero, smul_zero,
      sub_zero]

/-- Matrix-free evaluation of the q-LL block $X_{12} \in M_{r \times (N - r)}(\mathbb{C})$ via
`Matrix.matrixFreeMulComplement`. -/
noncomputable def lreiQLLX12MatrixFree (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    Matrix (Fin r) (Fin (N - r)) ℂ :=
  let Λ : Matrix (Fin r) (Fin r) ℂ := diagonal (fun k ↦ (lam₁ k : ℂ))
  ((hbar : ℂ)⁻¹) • ((Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) - (kappa : ℂ) • Λ) *
    (Λ * matrixFreeMulComplement hr (V₁ᴴ * H) V₁))
lemma lreiQLLX12MatrixFree_def (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    lreiQLLX12MatrixFree hr hbar kappa H V₁ lam₁ =
      ((hbar : ℂ)⁻¹) •
        ((Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) -
          (kappa : ℂ) • diagonal (fun k ↦ (lam₁ k : ℂ))) *
          (diagonal (fun k ↦ (lam₁ k : ℂ)) * matrixFreeMulComplement hr (V₁ᴴ * H) V₁)) := by rfl
@[simp, grind =] lemma lreiQLLX12MatrixFree_apply (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ)
    (j : Fin r) (ℓ : Fin (N - r)) :
    lreiQLLX12MatrixFree hr hbar kappa H V₁ lam₁ j ℓ =
      (hbar : ℂ)⁻¹ * (Complex.I - (kappa : ℂ) * (lam₁ j : ℂ)) * (lam₁ j : ℂ) *
        matrixFreeMulComplement hr (V₁ᴴ * H) V₁ j ℓ := by
  have hdiag : Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ) -
      (kappa : ℂ) • diagonal (fun k ↦ (lam₁ k : ℂ)) =
      diagonal (fun k ↦ Complex.I - (kappa : ℂ) * (lam₁ k : ℂ)) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  rw [lreiQLLX12MatrixFree_def, hdiag, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.diagonal_mul, smul_eq_mul]; ring

/-- Matrix-free evaluation of $W = \widehat{V} X_{12}^{\mathrm{H}} \in M_{N \times r}(\mathbb{C})$
for the q-LL equation. -/
noncomputable def lreiQLLW (hr : r ≤ N) (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) : Matrix (Fin N) (Fin r) ℂ :=
  matrixFreeComplementMul hr V₁ (lreiQLLX12MatrixFree hr hbar kappa H V₁ lam₁)ᴴ
lemma lreiQLLW_def (hr : r ≤ N) (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    lreiQLLW hr hbar kappa H V₁ lam₁ =
      matrixFreeComplementMul hr V₁ (lreiQLLX12MatrixFree hr hbar kappa H V₁ lam₁)ᴴ := by rfl
@[simp, grind =] lemma lreiQLLW_apply (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ)
    (i : Fin N) (j : Fin r) :
    lreiQLLW hr hbar kappa H V₁ lam₁ i j =
      matrixFreeComplementMul hr V₁ (lreiQLLX12MatrixFree hr hbar kappa H V₁ lam₁)ᴴ i j := by rfl

/-- Primary low-rank q-LL velocity factor $Z = V_1 X_{11} + W \in M_{N \times r}(\mathbb{C})$. -/
noncomputable def lreiQLLZ (hr : r ≤ N) (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) : Matrix (Fin N) (Fin r) ℂ :=
  V₁ * qLLBlockX11 hbar kappa H V₁ lam₁ + lreiQLLW hr hbar kappa H V₁ lam₁
lemma lreiQLLZ_def (hr : r ≤ N) (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    lreiQLLZ hr hbar kappa H V₁ lam₁ =
      V₁ * qLLBlockX11 hbar kappa H V₁ lam₁ + lreiQLLW hr hbar kappa H V₁ lam₁ := by rfl
@[simp, grind =] lemma lreiQLLZ_apply (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ)
    (i : Fin N) (j : Fin r) :
    lreiQLLZ hr hbar kappa H V₁ lam₁ i j =
      (V₁ * qLLBlockX11 hbar kappa H V₁ lam₁) i j + lreiQLLW hr hbar kappa H V₁ lam₁ i j := by rfl

/-- Exact matrix-free right-product identity for q-LL: `lreiQLLX12MatrixFree` coincides with
`qLLBlockX12` evaluated at `Matrix.householderComplement hr V₁`. -/
theorem lreiQLLX12MatrixFree_eq_qLLBlockX12 (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    lreiQLLX12MatrixFree hr hbar kappa H V₁ lam₁ =
      qLLBlockX12 hbar kappa H V₁ (householderComplement hr V₁) lam₁ := by
  rw [lreiQLLX12MatrixFree_def, matrixFreeMulComplement_eq, ← qLLBlockX12_def]

/-- Exact matrix-free left-product identity for q-LL: `lreiQLLW` coincides with
`householderComplement hr V₁` multiplied by `(qLLBlockX12 ... (householderComplement hr V₁) ...)ᴴ`.
-/
theorem lreiQLLW_eq_householderComplement_mul (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    lreiQLLW hr hbar kappa H V₁ lam₁ =
      householderComplement hr V₁ *
        (qLLBlockX12 hbar kappa H V₁ (householderComplement hr V₁) lam₁)ᴴ := by
  rw [lreiQLLW_def, matrixFreeComplementMul_eq, lreiQLLX12MatrixFree_eq_qLLBlockX12]

/-- `lreiQLLW` lies strictly in $\ker(V_1^{\mathrm{H}})$ for every `V₁`. -/
@[simp] theorem conjTranspose_mul_lreiQLLW (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (V₁ : Matrix (Fin N) (Fin r) ℂ) (lam₁ : Fin r → ℝ) :
    V₁ᴴ * lreiQLLW hr hbar kappa H V₁ lam₁ = 0 := by
  rw [lreiQLLW_eq_householderComplement_mul, ← Matrix.mul_assoc,
    conjTranspose_mul_householderComplement, Matrix.zero_mul]

/-- Projector reduction of `V₂ * (qLLBlockX12 ...)ᴴ` for any orthonormal complement `V₂` of `V₁`. -/
theorem mul_conjTranspose_qLLBlockX12 (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) {V₁ : Matrix (Fin N) (Fin r) ℂ}
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ}
    (hV₁ : V₁.IsUnitaryCols) (hV₂ : V₂.IsUnitaryCols) (horth : V₁ᴴ * V₂ = 0) (lam₁ : Fin r → ℝ) :
    V₂ * (qLLBlockX12 hbar kappa H V₁ V₂ lam₁)ᴴ =
      (1 - V₁ * V₁ᴴ) * Hᴴ * V₁ *
        (diagonal (fun j ↦ (hbar : ℂ)⁻¹ * (Complex.I - (kappa : ℂ) * (lam₁ j : ℂ)) *
          (lam₁ j : ℂ)))ᴴ := by
  rw [qLLBlockX12_eq_diagonal_mul, complement_mul_conjTranspose_diagonal_mul hr H hV₁ hV₂ horth]

/-- **Universal complement-independence of `lreiQLLW`**: for *every* orthonormal complement `V₂`
of `V₁`, `lreiQLLW hr hbar kappa H V₁ lam₁ = V₂ * (qLLBlockX12 hbar kappa H V₁ V₂ lam₁)ᴴ`. -/
theorem lreiQLLW_eq_complement_mul (hr : r ≤ N) (hbar kappa : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    {V₁ : Matrix (Fin N) (Fin r) ℂ} {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ}
    (hV₁ : V₁.IsUnitaryCols) (hV₂ : V₂.IsUnitaryCols) (horth : V₁ᴴ * V₂ = 0) (lam₁ : Fin r → ℝ) :
    lreiQLLW hr hbar kappa H V₁ lam₁ = V₂ * (qLLBlockX12 hbar kappa H V₁ V₂ lam₁)ᴴ := by
  rw [lreiQLLW_eq_householderComplement_mul,
    mul_conjTranspose_qLLBlockX12 hr hbar kappa H hV₁
      (isUnitaryCols_householderComplement hr V₁) (conjTranspose_mul_householderComplement hr V₁),
    ← mul_conjTranspose_qLLBlockX12 hr hbar kappa H hV₁ hV₂ horth]

/-- Closed-form orthogonal-projector formula for `lreiQLLW` when `V₁.IsUnitaryCols` and
`H.IsHermitian`. -/
theorem lreiQLLW_eq_one_sub_proj_mul (hr : r ≤ N) (hbar kappa : ℝ)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) {V₁ : Matrix (Fin N) (Fin r) ℂ}
    (hV₁ : V₁.IsUnitaryCols) (lam₁ : Fin r → ℝ) :
    lreiQLLW hr hbar kappa H V₁ lam₁ =
      (1 - V₁ * V₁ᴴ) * H * V₁ *
        (diagonal (fun j ↦ (hbar : ℂ)⁻¹ * (Complex.I - (kappa : ℂ) * (lam₁ j : ℂ)) *
          (lam₁ j : ℂ)))ᴴ := by
  rw [lreiQLLW_eq_householderComplement_mul,
    mul_conjTranspose_qLLBlockX12 hr hbar kappa H hV₁
      (isUnitaryCols_householderComplement hr V₁) (conjTranspose_mul_householderComplement hr V₁),
    hH.eq]

/-- Universal complement-independence of `lreiQLLZ` across any orthonormal complement `V₂`.
-/
theorem lreiQLLZ_eq_add_complement_mul (hr : r ≤ N) (hbar kappa : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) {V₁ : Matrix (Fin N) (Fin r) ℂ}
    {V₂ : Matrix (Fin N) (Fin (N - r)) ℂ}
    (hV₁ : V₁.IsUnitaryCols) (hV₂ : V₂.IsUnitaryCols) (horth : V₁ᴴ * V₂ = 0) (lam₁ : Fin r → ℝ) :
    lreiQLLZ hr hbar kappa H V₁ lam₁ =
      V₁ * qLLBlockX11 hbar kappa H V₁ lam₁ + V₂ * (qLLBlockX12 hbar kappa H V₁ V₂ lam₁)ᴴ := by
  rw [lreiQLLZ_def, lreiQLLW_eq_complement_mul hr hbar kappa H hV₁ hV₂ horth]

/-- **Exact LREI q-LL right-hand side identity**: when `IsLowRankEigenDecomp ρ V₁ lam₁` and
`H.IsHermitian`, `qLLRHS hbar kappa H ρ = lreiQLLZ * V₁ᴴ + V₁ * lreiQLLWᴴ`. -/
theorem qLLRHS_eq_lreiQLL (hr : r ≤ N) (hbar kappa : ℝ)
    {H ρ : Matrix (Fin N) (Fin N) ℂ} {V₁ : Matrix (Fin N) (Fin r) ℂ} {lam₁ : Fin r → ℝ}
    (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁) (hH : H.IsHermitian) :
    qLLRHS hbar kappa H ρ =
      lreiQLLZ hr hbar kappa H V₁ lam₁ * V₁ᴴ + V₁ * (lreiQLLW hr hbar kappa H V₁ lam₁)ᴴ := by
  let V₂ := householderComplement hr V₁
  have hV₂ : V₂.IsUnitaryCols := isUnitaryCols_householderComplement hr V₁
  have horth : V₁ᴴ * V₂ = 0 := conjTranspose_mul_householderComplement hr V₁
  let V := concatOrthonormalCols hr V₁ V₂
  have hVV : V * Vᴴ = 1 :=
    (h₁.isFullEigenDecomp_concatOrthonormalCols hr hV₂ horth).mul_conjTranspose_self
  rcases qLLRHS_blocks_of_isLowRankEigenDecomp hr hbar kappa hH h₁ horth with
    ⟨hX11, hX12, hX21, hX22⟩
  calc
    qLLRHS hbar kappa H ρ = (V * Vᴴ) * qLLRHS hbar kappa H ρ * (V * Vᴴ) := by
        rw [hVV, Matrix.one_mul, Matrix.mul_one]
    _ = V * (Vᴴ * qLLRHS hbar kappa H ρ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = lreiQLLZ hr hbar kappa H V₁ lam₁ * V₁ᴴ + V₁ * (lreiQLLW hr hbar kappa H V₁ lam₁)ᴴ := by
        rw [concatOrthonormalCols_mul_mul_conjTranspose_of_botRight_eq_zero hr V₁ V₂
            (hX21.trans (congr_arg Matrix.conjTranspose hX12.symm)) hX22,
          hX11, hX12, ← lreiQLLW_eq_householderComplement_mul, ← lreiQLLZ_def]

/-- Bridge from `qLLRHS` to `IsLowRankVelocityPair` via `(lreiQLLZ, lreiQLLW)`. -/
theorem isLowRankVelocityPair_qLLRHS (hr : r ≤ N) (hbar kappa : ℝ)
    {H ρ : Matrix (Fin N) (Fin N) ℂ} {V₁ : Matrix (Fin N) (Fin r) ℂ} {lam₁ : Fin r → ℝ}
    (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁) (hH : H.IsHermitian) :
    IsLowRankVelocityPair (qLLRHS hbar kappa H ρ) V₁
      (lreiQLLZ hr hbar kappa H V₁ lam₁) (lreiQLLW hr hbar kappa H V₁ lam₁) :=
  isLowRankVelocityPair_iff.mpr (qLLRHS_eq_lreiQLL hr hbar kappa h₁ hH)

/-- Any state admitting a rank-`r` partial eigendecomposition has q-LL velocity rank at most `2 * r`
when $H$ is Hermitian. -/
theorem rank_qLLRHS_le_of_isLowRankEigenDecomp (hr : r ≤ N) (hbar kappa : ℝ)
    {H ρ : Matrix (Fin N) (Fin N) ℂ} {V₁ : Matrix (Fin N) (Fin r) ℂ} {lam₁ : Fin r → ℝ}
    (h₁ : IsLowRankEigenDecomp ρ V₁ lam₁) (hH : H.IsHermitian) :
    (qLLRHS hbar kappa H ρ).rank ≤ 2 * r := by
  simpa using (isLowRankVelocityPair_qLLRHS hr hbar kappa h₁ hH).rank_le

end MatrixFreeQLL
end QLLGBlocks

/-! ### 5. LREI-RK / LREI-AB Time-Integration Bridges and Concrete `Fin 2` Witnesses -/

section TimeIntegrationBridgesAndWitnesses

/-- Explicit $s$-stage conservative LREI-RK stage, final-step, and matrix-free Krylov operator
(`lreiMatVec`) identities for the q-LLG equation on rank-$r$ projected stage states
`lreiReconstruct lam₀ (V ℓ)` using `lreiQLLGZ` and `lreiQLLGW`. -/
theorem lreiRKStep_lreiQLLG_eq {s r N : ℕ} (hs : 0 < s) (hr : r ≤ N) (hbar kappa : ℝ) (h : ℝ)
    (T : ButcherTableau s) {H ρ₀ : Matrix (Fin N) (Fin N) ℂ}
    {V : Fin s → Matrix (Fin N) (Fin r) ℂ} {lam₀ : Fin r → ℝ} (hH : H.IsHermitian)
    (h₀ : IsLowRankEigenDecomp ρ₀ (V ⟨0, hs⟩) lam₀) (hV : ∀ ℓ : Fin s, (V ℓ).IsUnitaryCols)
    (f : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (hvel : ∀ ℓ : Fin s,
      IsQLLGVelocity hbar kappa H (lreiReconstruct lam₀ (V ℓ)) (f (lreiReconstruct lam₀ (V ℓ)))) :
    let Z := fun ℓ ↦ lreiQLLGZ hr hbar kappa H (V ℓ) lam₀
    let W := fun ℓ ↦ lreiQLLGW hr hbar kappa H (V ℓ) lam₀
    (∀ (m : Fin s) (hm : 0 < m.1),
      lreiSymSum (lreiRKStageA hm lam₀ h T V Z) (lreiRKStageB m h T W)
          (fun ℓ : Fin m.1 ↦ V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩) =
        ρ₀ + h • ∑ ℓ : Fin s,
          if ℓ.1 < m.1 then T.matrix m ℓ • f (lreiReconstruct lam₀ (V ℓ)) else 0) ∧
    lreiSymSum (lreiRKStepA hs lam₀ h T V Z) (lreiRKStepB h T W) V =
      ρ₀ + h • ∑ ℓ : Fin s, T.weights ℓ • f (lreiReconstruct lam₀ (V ℓ)) ∧
    ∀ x : Fin N → ℂ,
      lreiMatVec (lreiRKStepA hs lam₀ h T V Z) (lreiRKStepB h T W) V x =
        (ρ₀ + h • ∑ ℓ : Fin s, T.weights ℓ • f (lreiReconstruct lam₀ (V ℓ))) *ᵥ x := by
  have hpair : ∀ ℓ : Fin s, IsLowRankVelocityPair (f (lreiReconstruct lam₀ (V ℓ))) (V ℓ)
      (lreiQLLGZ hr hbar kappa H (V ℓ) lam₀) (lreiQLLGW hr hbar kappa H (V ℓ) lam₀) :=
    fun ℓ ↦ (hvel ℓ).isLowRankVelocityPair_lreiQLLG hr
      (h₀.isLowRankEigenDecomp_lreiReconstruct (hV ℓ)) hH
  have hstep : lreiSymSum
      (lreiRKStepA hs lam₀ h T V (fun ℓ ↦ lreiQLLGZ hr hbar kappa H (V ℓ) lam₀))
      (lreiRKStepB h T (fun ℓ ↦ lreiQLLGW hr hbar kappa H (V ℓ) lam₀)) V =
      ρ₀ + h • ∑ ℓ : Fin s, T.weights ℓ • f (lreiReconstruct lam₀ (V ℓ)) := by
    rw [lreiSymSum_lreiRKStep_lreiReconstruct hs lam₀ h T f V _ _ hpair, h₀.lreiReconstruct_self]
  refine ⟨fun m hm ↦ ?_, hstep, fun x ↦ by rw [lreiMatVec_eq_mulVec, hstep]⟩
  rw [lreiSymSum_lreiRKStage_lreiReconstruct hm lam₀ h T f V _ _ (fun ℓ _ ↦ hpair ℓ),
    show V ⟨0, lt_trans hm m.2⟩ = V ⟨0, hs⟩ from rfl, h₀.lreiReconstruct_self]

/-- Explicit $m$-step LREI-AB step and matrix-free Krylov operator (`lreiMatVec`) instantiation
for the q-LLG equation using `lreiQLLGZ` and `lreiQLLGW`. -/
theorem lreiABStep_lreiQLLG_eq {m r N : ℕ} (hm : 0 < m) (hr : r ≤ N) (hbar kappa : ℝ)
    (lam₀ : Fin r → ℝ) (bLag : Fin m → ℝ) (h : ℝ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (f : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (ρCurr : Matrix (Fin N) (Fin N) ℂ) (ρHist : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (VHist : Fin m → Matrix (Fin N) (Fin r) ℂ) (lamHist : Fin m → Fin r → ℝ)
    (hCurr : ρCurr = VHist ⟨0, hm⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) * (VHist ⟨0, hm⟩)ᴴ)
    (hdecomp : ∀ ℓ : Fin m, IsLowRankEigenDecomp (ρHist ℓ) (VHist ℓ) (lamHist ℓ))
    (hvel : ∀ ℓ : Fin m, IsQLLGVelocity hbar kappa H (ρHist ℓ) (f (ρHist ℓ))) :
    let ZHist := fun ℓ ↦ lreiQLLGZ hr hbar kappa H (VHist ℓ) (lamHist ℓ)
    let WHist := fun ℓ ↦ lreiQLLGW hr hbar kappa H (VHist ℓ) (lamHist ℓ)
    lreiSymSum (lreiABStepA hm lam₀ bLag h VHist ZHist) (lreiABStepB bLag h WHist) VHist =
      LinearMultistep.adamsBashforthStep bLag h ρCurr (fun ℓ ↦ f (ρHist ℓ)) ∧
    ∀ x : Fin N → ℂ,
      lreiMatVec (lreiABStepA hm lam₀ bLag h VHist ZHist) (lreiABStepB bLag h WHist) VHist x =
        LinearMultistep.adamsBashforthStep bLag h ρCurr (fun ℓ ↦ f (ρHist ℓ)) *ᵥ x := by
  have hsum := lreiSymSum_lreiABStep_of_isLowRankVelocityPair hm lam₀ bLag h f ρCurr ρHist VHist
    (fun ℓ ↦ lreiQLLGZ hr hbar kappa H (VHist ℓ) (lamHist ℓ))
    (fun ℓ ↦ lreiQLLGW hr hbar kappa H (VHist ℓ) (lamHist ℓ)) hCurr
    fun ℓ ↦ (hvel ℓ).isLowRankVelocityPair_lreiQLLG hr (hdecomp ℓ) hH
  exact ⟨hsum, fun x ↦ by rw [lreiMatVec_eq_mulVec, hsum]⟩

/-- Explicit $s$-stage conservative LREI-RK stage, final-step, and matrix-free Krylov operator
(`lreiMatVec`) identities for the q-LL equation on rank-$r$ projected stage states
`lreiReconstruct lam₀ (V ℓ)` using `lreiQLLZ` and `lreiQLLW`. -/
theorem lreiRKStep_lreiQLL_eq {s r N : ℕ} (hs : 0 < s) (hr : r ≤ N) (hbar kappa : ℝ) (h : ℝ)
    (T : ButcherTableau s) {H ρ₀ : Matrix (Fin N) (Fin N) ℂ}
    {V : Fin s → Matrix (Fin N) (Fin r) ℂ} {lam₀ : Fin r → ℝ} (hH : H.IsHermitian)
    (h₀ : IsLowRankEigenDecomp ρ₀ (V ⟨0, hs⟩) lam₀) (hV : ∀ ℓ : Fin s, (V ℓ).IsUnitaryCols) :
    let Z := fun ℓ ↦ lreiQLLZ hr hbar kappa H (V ℓ) lam₀
    let W := fun ℓ ↦ lreiQLLW hr hbar kappa H (V ℓ) lam₀
    (∀ (m : Fin s) (hm : 0 < m.1),
      lreiSymSum (lreiRKStageA hm lam₀ h T V Z) (lreiRKStageB m h T W)
          (fun ℓ : Fin m.1 ↦ V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩) =
        ρ₀ + h • ∑ ℓ : Fin s,
          if ℓ.1 < m.1 then T.matrix m ℓ • qLLRHS hbar kappa H (lreiReconstruct lam₀ (V ℓ))
          else 0) ∧
    lreiSymSum (lreiRKStepA hs lam₀ h T V Z) (lreiRKStepB h T W) V =
      ρ₀ + h • ∑ ℓ : Fin s, T.weights ℓ • qLLRHS hbar kappa H (lreiReconstruct lam₀ (V ℓ)) ∧
    ∀ x : Fin N → ℂ,
      lreiMatVec (lreiRKStepA hs lam₀ h T V Z) (lreiRKStepB h T W) V x =
        (ρ₀ + h • ∑ ℓ : Fin s, T.weights ℓ •
          qLLRHS hbar kappa H (lreiReconstruct lam₀ (V ℓ))) *ᵥ x := by
  have hpair : ∀ ℓ : Fin s,
      IsLowRankVelocityPair (qLLRHS hbar kappa H (lreiReconstruct lam₀ (V ℓ))) (V ℓ)
        (lreiQLLZ hr hbar kappa H (V ℓ) lam₀) (lreiQLLW hr hbar kappa H (V ℓ) lam₀) :=
    fun ℓ ↦ isLowRankVelocityPair_qLLRHS hr hbar kappa
      (h₀.isLowRankEigenDecomp_lreiReconstruct (hV ℓ)) hH
  have hstep : lreiSymSum
      (lreiRKStepA hs lam₀ h T V (fun ℓ ↦ lreiQLLZ hr hbar kappa H (V ℓ) lam₀))
      (lreiRKStepB h T (fun ℓ ↦ lreiQLLW hr hbar kappa H (V ℓ) lam₀)) V =
      ρ₀ + h • ∑ ℓ : Fin s, T.weights ℓ • qLLRHS hbar kappa H (lreiReconstruct lam₀ (V ℓ)) := by
    rw [lreiSymSum_lreiRKStep_lreiReconstruct hs lam₀ h T _ V _ _ hpair, h₀.lreiReconstruct_self]
  refine ⟨fun m hm ↦ ?_, hstep, fun x ↦ by rw [lreiMatVec_eq_mulVec, hstep]⟩
  rw [lreiSymSum_lreiRKStage_lreiReconstruct hm lam₀ h T _ V _ _ (fun ℓ _ ↦ hpair ℓ),
    show V ⟨0, lt_trans hm m.2⟩ = V ⟨0, hs⟩ from rfl, h₀.lreiReconstruct_self]

/-- Explicit $m$-step LREI-AB step and matrix-free Krylov operator (`lreiMatVec`) instantiation
for the q-LL equation using `lreiQLLZ` and `lreiQLLW`. -/
theorem lreiABStep_lreiQLL_eq {m r N : ℕ} (hm : 0 < m) (hr : r ≤ N) (hbar kappa : ℝ)
    (lam₀ : Fin r → ℝ) (bLag : Fin m → ℝ) (h : ℝ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (ρCurr : Matrix (Fin N) (Fin N) ℂ)
    (ρHist : Fin m → Matrix (Fin N) (Fin N) ℂ)
    (VHist : Fin m → Matrix (Fin N) (Fin r) ℂ) (lamHist : Fin m → Fin r → ℝ)
    (hCurr : ρCurr = VHist ⟨0, hm⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) * (VHist ⟨0, hm⟩)ᴴ)
    (hdecomp : ∀ ℓ : Fin m, IsLowRankEigenDecomp (ρHist ℓ) (VHist ℓ) (lamHist ℓ)) :
    let ZHist := fun ℓ ↦ lreiQLLZ hr hbar kappa H (VHist ℓ) (lamHist ℓ)
    let WHist := fun ℓ ↦ lreiQLLW hr hbar kappa H (VHist ℓ) (lamHist ℓ)
    lreiSymSum (lreiABStepA hm lam₀ bLag h VHist ZHist) (lreiABStepB bLag h WHist) VHist =
      LinearMultistep.adamsBashforthStep bLag h ρCurr (fun ℓ ↦ qLLRHS hbar kappa H (ρHist ℓ)) ∧
    ∀ x : Fin N → ℂ,
      lreiMatVec (lreiABStepA hm lam₀ bLag h VHist ZHist) (lreiABStepB bLag h WHist) VHist x =
        LinearMultistep.adamsBashforthStep bLag h ρCurr
          (fun ℓ ↦ qLLRHS hbar kappa H (ρHist ℓ)) *ᵥ x := by
  have hsum := lreiSymSum_lreiABStep_of_isLowRankVelocityPair hm lam₀ bLag h
    (qLLRHS hbar kappa H) ρCurr ρHist VHist
    (fun ℓ ↦ lreiQLLZ hr hbar kappa H (VHist ℓ) (lamHist ℓ))
    (fun ℓ ↦ lreiQLLW hr hbar kappa H (VHist ℓ) (lamHist ℓ)) hCurr
    fun ℓ ↦ isLowRankVelocityPair_qLLRHS hr hbar kappa (hdecomp ℓ) hH
  exact ⟨hsum, fun x ↦ by rw [lreiMatVec_eq_mulVec, hsum]⟩

private lemma fin_two_pauliX_basis_data :
    let hr : 1 ≤ 2 := by decide
    let H : Matrix (Fin 2) (Fin 2) ℂ := of fun i j ↦ if i = j then 0 else 1
    let V : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := fun ℓ ↦ of fun i _ ↦ if i = ℓ then 1 else 0
    let lam : Fin 1 → ℝ := ![1]
    let ρ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun ℓ ↦ lreiReconstruct lam (V ℓ)
    H.IsHermitian ∧ (∀ ℓ : Fin 2, (V ℓ).IsUnitaryCols) ∧
      (∀ ℓ : Fin 2, IsLowRankEigenDecomp (ρ ℓ) (V ℓ) lam) ∧
      (∀ ℓ : Fin 2, IsDensityMatrix (ρ ℓ)) ∧ ρ 0 ≠ ρ 1 ∧
      lreiQLLGW hr 1 1 H (V 0) lam 1 0 = (-1 - Complex.I) / 2 ∧
      lreiQLLW hr 1 1 H (V 0) lam 1 0 = -1 - Complex.I ∧
      ∀ ℓ : Fin 2,
        lreiQLLGW hr 1 1 H (V ℓ) lam ≠ 0 ∧ lreiQLLGZ hr 1 1 H (V ℓ) lam ≠ 0 ∧
        lreiQLLW hr 1 1 H (V ℓ) lam ≠ 0 ∧ lreiQLLZ hr 1 1 H (V ℓ) lam ≠ 0 := by
  intro hr H V lam ρ
  let opp : Fin 2 → Fin 2 := fun ℓ ↦ if ℓ = 0 then 1 else 0
  have hH : H.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hV : ∀ ℓ : Fin 2, (V ℓ).IsUnitaryCols := fun ℓ ↦ by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j
    fin_cases ℓ <;> simp [V, Matrix.mul_apply]
  have hdecomp : ∀ ℓ : Fin 2, IsLowRankEigenDecomp (ρ ℓ) (V ℓ) lam := fun ℓ ↦
    isLowRankEigenDecomp_iff.mpr
      ⟨hV ℓ, fun k ↦ by fin_cases k; simp [lam], lreiReconstruct_def lam (V ℓ)⟩
  have hdens : ∀ ℓ : Fin 2, IsDensityMatrix (ρ ℓ) :=
    fun ℓ ↦ (hdecomp ℓ).isDensityMatrix_iff.mpr (by simp [lam])
  have h01 : ρ 0 ≠ ρ 1 := fun h0 ↦ by simpa [ρ, V, lam] using congr_fun (congr_fun h0 0) 0
  have hVHV : ∀ ℓ : Fin 2, (V ℓ)ᴴ * H * V ℓ = 0 := fun ℓ ↦ by
    ext i j; fin_cases i; fin_cases j; fin_cases ℓ <;> simp [V, H, Matrix.mul_apply]
  have hproj : ∀ ℓ : Fin 2,
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) - V ℓ * (V ℓ)ᴴ) * H * V ℓ) (opp ℓ) 0 = 1 := fun ℓ ↦ by
    fin_cases ℓ <;> simp [opp, V, H, Matrix.mul_apply]
  have hWg : ∀ ℓ : Fin 2, lreiQLLGW hr 1 1 H (V ℓ) lam (opp ℓ) 0 = (-1 - Complex.I) / 2 :=
    fun ℓ ↦ by
      rw [lreiQLLGW_eq_one_sub_proj_mul hr 1 1 hH (hV ℓ) lam, Matrix.mul_apply, Fin.sum_univ_one,
        hproj ℓ, one_mul, conjTranspose_apply, diagonal_apply_eq]
      simp only [lam, Matrix.cons_val_zero, Complex.ofReal_one, div_one, mul_one, star_div₀,
        star_sub, star_one, Complex.star_def, Complex.conj_I, sub_neg_eq_add]
      rw [div_eq_iff (fun h0 ↦ by simpa using congr_arg Complex.im h0)]
      calc (-Complex.I : ℂ) = (-1 - Complex.I ^ 2) / 2 - Complex.I := by rw [Complex.I_sq]; ring
        _ = (-1 - Complex.I) / 2 * (1 + Complex.I) := by ring
  have hWl : ∀ ℓ : Fin 2, lreiQLLW hr 1 1 H (V ℓ) lam (opp ℓ) 0 = -1 - Complex.I := fun ℓ ↦ by
    rw [lreiQLLW_eq_one_sub_proj_mul hr 1 1 hH (hV ℓ) lam, Matrix.mul_apply, Fin.sum_univ_one,
      hproj ℓ, one_mul, conjTranspose_apply, diagonal_apply_eq]
    simp only [lam, Matrix.cons_val_zero, Complex.ofReal_one, inv_one, one_mul, mul_one, star_sub,
      Complex.star_def, Complex.conj_I, map_one]; ring
  have hne_im : ∀ (M : Matrix (Fin 2) (Fin 1) ℂ) (i : Fin 2) (z : ℂ),
      M i 0 = z → z.im ≠ 0 → M ≠ 0 := fun M i z hM hz h0 ↦ by
    have him := congr_arg Complex.im hM; rw [h0] at him; simp at him; exact hz him.symm
  refine ⟨hH, hV, hdecomp, hdens, h01, hWg 0, hWl 0, fun ℓ ↦
    ⟨hne_im _ _ _ (hWg ℓ) (by norm_num), ?_, hne_im _ _ _ (hWl ℓ) (by norm_num), ?_⟩⟩
  · have hX : qLLGBlockX11 1 1 H (V ℓ) lam = 0 := by
      ext i j; fin_cases i; fin_cases j; simp [hVHV ℓ]
    rw [lreiQLLGZ_def, hX, Matrix.mul_zero, zero_add]; exact hne_im _ _ _ (hWg ℓ) (by norm_num)
  · have hX : qLLBlockX11 1 1 H (V ℓ) lam = 0 := by ext i j; fin_cases i; fin_cases j; simp [hVHV ℓ]
    rw [lreiQLLZ_def, hX, Matrix.mul_zero, zero_add]; exact hne_im _ _ _ (hWl ℓ) (by norm_num)
/-- **Concrete `Fin 2` (`r = 1, N = 2`) witness** for the matrix-free LREI q-LLG and q-LL
algorithms: for Pauli-$X$ Hamiltonian $H = \sigma_x$ and spin-up pure density matrix
$\rho_0 = e_0 e_0^{\mathrm{H}}$ at $\hslash = \kappa = 1$, all four matrix-free low-rank factors
`lreiQLLGW`, `lreiQLLGZ`, `lreiQLLW`, and `lreiQLLZ` evaluate to explicit nonzero vectors in
$\mathbb{C}^{2 \times 1}$, and complex phase rotation $V_1'$ leaves the assembled q-LLG and q-LL
velocities invariant despite `householderUpperFactor hr V₁' 0 0 ≠ 1`. -/
theorem exists_lreiQLLG_and_lreiQLL_ne_zero_fin_two :
    ∃ (H ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (V₁ V₁' : Matrix (Fin 2) (Fin 1) ℂ) (lam₁ : Fin 1 → ℝ),
      let hr : 1 ≤ 2 := by decide
      H.IsHermitian ∧ IsDensityMatrix ρ₀ ∧
      IsLowRankEigenDecomp ρ₀ V₁ lam₁ ∧ IsLowRankEigenDecomp ρ₀ V₁' lam₁ ∧
      householderUpperFactor hr V₁' 0 0 ≠ 1 ∧
      lreiQLLGW hr 1 1 H V₁ lam₁ 1 0 = (-1 - Complex.I) / 2 ∧
      lreiQLLGW hr 1 1 H V₁ lam₁ ≠ 0 ∧ lreiQLLGZ hr 1 1 H V₁ lam₁ ≠ 0 ∧
      lreiQLLW hr 1 1 H V₁ lam₁ 1 0 = -1 - Complex.I ∧
      lreiQLLW hr 1 1 H V₁ lam₁ ≠ 0 ∧ lreiQLLZ hr 1 1 H V₁ lam₁ ≠ 0 ∧
      lreiQLLGZ hr 1 1 H V₁' lam₁ * V₁'ᴴ + V₁' * (lreiQLLGW hr 1 1 H V₁' lam₁)ᴴ =
        lreiQLLGZ hr 1 1 H V₁ lam₁ * V₁ᴴ + V₁ * (lreiQLLGW hr 1 1 H V₁ lam₁)ᴴ ∧
      lreiQLLZ hr 1 1 H V₁' lam₁ * V₁'ᴴ + V₁' * (lreiQLLW hr 1 1 H V₁' lam₁)ᴴ =
        qLLRHS 1 1 H ρ₀ := by
  let hr : 1 ≤ 2 := by decide
  obtain ⟨V₁', hV₁', -, hR_ne, -, hcomp0, hcomp1, -, hproj_sum⟩ :=
    exists_complex_phase_householderComplement_fin_two
  obtain ⟨hH, -, hdecomp, hdens, -, hW_qLLG_val, hW_qLL_val, hne⟩ := fin_two_pauliX_basis_data
  let H : Matrix (Fin 2) (Fin 2) ℂ := of fun i j ↦ if i = j then 0 else 1
  let V : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := fun ℓ ↦ of fun i _ ↦ if i = ℓ then 1 else 0
  let lam₁ : Fin 1 → ℝ := ![1]
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := lreiReconstruct lam₁ (V 0)
  have hρ₀_eq' : ρ₀ = V₁' * diagonal (fun k ↦ (lam₁ k : ℂ)) * V₁'ᴴ := by
    have h0 : householderSeqProd (householderQRVecs hr V₁') 0 1 = 0 := by simpa using hcomp0
    have h1 : householderSeqProd (householderQRVecs hr V₁') 1 1 = 1 := by simpa using hcomp1
    rw [show diagonal (fun k : Fin 1 ↦ (lam₁ k : ℂ)) = 1 from by
        ext i j; fin_cases i; fin_cases j; simp [lam₁],
      Matrix.mul_one, eq_sub_of_add_eq hproj_sum]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₀, V, lam₁, Matrix.mul_apply, h0, h1]
  have hdecomp' : IsLowRankEigenDecomp ρ₀ V₁' lam₁ :=
    isLowRankEigenDecomp_iff.mpr ⟨hV₁', fun k ↦ by fin_cases k; simp [lam₁], hρ₀_eq'⟩
  rcases hne 0 with ⟨hWg_ne, hZg_ne, hWl_ne, hZl_ne⟩
  exact ⟨H, ρ₀, V 0, V₁', lam₁, hH, hdens 0, hdecomp 0, hdecomp', hR_ne, hW_qLLG_val, hWg_ne,
    hZg_ne, hW_qLL_val, hWl_ne, hZl_ne,
    (isQLLGVelocity_lreiQLLG hr 1 1 hdecomp' hH).unique (hdecomp 0).isHermitian
      (isQLLGVelocity_lreiQLLG hr 1 1 (hdecomp 0) hH),
    (qLLRHS_eq_lreiQLL hr 1 1 hdecomp' hH).symm⟩
/-- **Joint `Fin 2` (`r = 1 < N = 2`) multi-stage (`s = 2`, `heunTableau`) and multi-step (`m = 2`,
`bLag = ![3 / 2, -1 / 2]`) witness** satisfying all hypotheses of `lreiRKStep_lreiQLLG_eq`,
`lreiRKStep_lreiQLL_eq`, `lreiABStep_lreiQLLG_eq`, and `lreiABStep_lreiQLL_eq` with $H = \sigma_x$,
$V_0 = e_0$, $V_1 = e_1$, distinct pure states
$\rho_0 = e_0 e_0^{\mathrm{H}} \ne e_1 e_1^{\mathrm{H}}$, nonzero low-rank velocity factors at
both steps, and all four full bridge conjunctions. -/
theorem exists_lreiRK_and_lreiAB_steps_fin_two :
    ∃ (H ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (ρHist : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (V : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ) (lam₀ : Fin 1 → ℝ)
      (f : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      let hs : 0 < 2 := Nat.zero_lt_two
      let hr : 1 ≤ 2 := by decide
      let bLag : Fin 2 → ℝ := ![3 / 2, -1 / 2]
      let Zg := fun ℓ ↦ lreiQLLGZ hr 1 1 H (V ℓ) lam₀
      let Wg := fun ℓ ↦ lreiQLLGW hr 1 1 H (V ℓ) lam₀
      let Zl := fun ℓ ↦ lreiQLLZ hr 1 1 H (V ℓ) lam₀
      let Wl := fun ℓ ↦ lreiQLLW hr 1 1 H (V ℓ) lam₀
      H.IsHermitian ∧ (∀ ℓ : Fin 2, IsDensityMatrix (ρHist ℓ)) ∧
      ρHist 0 = ρ₀ ∧ ρHist 0 ≠ ρHist 1 ∧
      IsLowRankEigenDecomp ρ₀ (V ⟨0, hs⟩) lam₀ ∧ (∀ ℓ : Fin 2, (V ℓ).IsUnitaryCols) ∧
      (∀ ℓ : Fin 2, IsLowRankEigenDecomp (ρHist ℓ) (V ℓ) lam₀) ∧
      (∀ ℓ : Fin 2,
        IsQLLGVelocity 1 1 H (lreiReconstruct lam₀ (V ℓ)) (f (lreiReconstruct lam₀ (V ℓ)))) ∧
      (∀ ℓ : Fin 2, IsQLLGVelocity 1 1 H (ρHist ℓ) (f (ρHist ℓ))) ∧
      (∀ ℓ : Fin 2, Wg ℓ ≠ 0 ∧ Zg ℓ ≠ 0 ∧ Wl ℓ ≠ 0 ∧ Zl ℓ ≠ 0) ∧
      ((∀ (m : Fin 2) (hm : 0 < m.1),
        lreiSymSum (lreiRKStageA hm lam₀ 1 heunTableau V Zg) (lreiRKStageB m 1 heunTableau Wg)
            (fun ℓ : Fin m.1 ↦ V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩) =
          ρ₀ + (1 : ℝ) • ∑ ℓ : Fin 2,
            if ℓ.1 < m.1 then heunTableau.matrix m ℓ • f (lreiReconstruct lam₀ (V ℓ)) else 0) ∧
      lreiSymSum (lreiRKStepA hs lam₀ 1 heunTableau V Zg) (lreiRKStepB 1 heunTableau Wg) V =
        ρ₀ + (1 : ℝ) • ∑ ℓ : Fin 2, heunTableau.weights ℓ • f (lreiReconstruct lam₀ (V ℓ)) ∧
      ∀ x : Fin 2 → ℂ, lreiMatVec (lreiRKStepA hs lam₀ 1 heunTableau V Zg)
        (lreiRKStepB 1 heunTableau Wg) V x =
        (ρ₀ + (1 : ℝ) • ∑ ℓ : Fin 2, heunTableau.weights ℓ • f (lreiReconstruct lam₀ (V ℓ))) *ᵥ x) ∧
      ((∀ (m : Fin 2) (hm : 0 < m.1),
        lreiSymSum (lreiRKStageA hm lam₀ 1 heunTableau V Zl) (lreiRKStageB m 1 heunTableau Wl)
            (fun ℓ : Fin m.1 ↦ V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩) =
          ρ₀ + (1 : ℝ) • ∑ ℓ : Fin 2, if ℓ.1 < m.1 then
            heunTableau.matrix m ℓ • qLLRHS 1 1 H (lreiReconstruct lam₀ (V ℓ)) else 0) ∧
      lreiSymSum (lreiRKStepA hs lam₀ 1 heunTableau V Zl) (lreiRKStepB 1 heunTableau Wl) V =
        ρ₀ + (1 : ℝ) • ∑ ℓ : Fin 2,
          heunTableau.weights ℓ • qLLRHS 1 1 H (lreiReconstruct lam₀ (V ℓ)) ∧
      ∀ x : Fin 2 → ℂ, lreiMatVec (lreiRKStepA hs lam₀ 1 heunTableau V Zl)
        (lreiRKStepB 1 heunTableau Wl) V x =
        (ρ₀ + (1 : ℝ) • ∑ ℓ : Fin 2,
          heunTableau.weights ℓ • qLLRHS 1 1 H (lreiReconstruct lam₀ (V ℓ))) *ᵥ x) ∧
      (lreiSymSum (lreiABStepA hs lam₀ bLag 1 V Zg) (lreiABStepB bLag 1 Wg) V =
        LinearMultistep.adamsBashforthStep bLag 1 ρ₀ (fun ℓ ↦ f (ρHist ℓ)) ∧
      ∀ x : Fin 2 → ℂ, lreiMatVec (lreiABStepA hs lam₀ bLag 1 V Zg) (lreiABStepB bLag 1 Wg) V x =
        LinearMultistep.adamsBashforthStep bLag 1 ρ₀ (fun ℓ ↦ f (ρHist ℓ)) *ᵥ x) ∧
      (lreiSymSum (lreiABStepA hs lam₀ bLag 1 V Zl) (lreiABStepB bLag 1 Wl) V =
        LinearMultistep.adamsBashforthStep bLag 1 ρ₀ (fun ℓ ↦ qLLRHS 1 1 H (ρHist ℓ)) ∧
      ∀ x : Fin 2 → ℂ, lreiMatVec (lreiABStepA hs lam₀ bLag 1 V Zl) (lreiABStepB bLag 1 Wl) V x =
        LinearMultistep.adamsBashforthStep bLag 1 ρ₀ (fun ℓ ↦ qLLRHS 1 1 H (ρHist ℓ)) *ᵥ x) := by
  let hs : 0 < 2 := Nat.zero_lt_two
  let hr : 1 ≤ 2 := by decide
  let bLag : Fin 2 → ℝ := ![3 / 2, -1 / 2]
  obtain ⟨hH, hV, hdecomp, hdens, h01, -, -, hne⟩ := fin_two_pauliX_basis_data
  let H : Matrix (Fin 2) (Fin 2) ℂ := of fun i j ↦ if i = j then 0 else 1
  let V : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ := fun ℓ ↦ of fun i _ ↦ if i = ℓ then 1 else 0
  let lam₀ : Fin 1 → ℝ := ![1]
  let ρHist : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun ℓ ↦ lreiReconstruct lam₀ (V ℓ)
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := ρHist 0
  let f : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun M ↦ if M = ρ₀ then
    lreiQLLGZ hr 1 1 H (V 0) lam₀ * (V 0)ᴴ + V 0 * (lreiQLLGW hr 1 1 H (V 0) lam₀)ᴴ else
    lreiQLLGZ hr 1 1 H (V 1) lam₀ * (V 1)ᴴ + V 1 * (lreiQLLGW hr 1 1 H (V 1) lam₀)ᴴ
  have hvel : ∀ ℓ : Fin 2,
      IsQLLGVelocity 1 1 H (lreiReconstruct lam₀ (V ℓ)) (f (lreiReconstruct lam₀ (V ℓ))) := by
    intro ℓ; by_cases hℓ : ℓ = 0
    · subst hℓ; dsimp only [f]; simp only [ρ₀, ρHist, ↓reduceIte]
      exact isQLLGVelocity_lreiQLLG hr 1 1 (hdecomp 0) hH
    · obtain rfl : ℓ = 1 := Fin.ext (by omega)
      dsimp only [f]; split_ifs with h
      · exact absurd h h01.symm
      · exact isQLLGVelocity_lreiQLLG hr 1 1 (hdecomp 1) hH
  exact ⟨H, ρ₀, ρHist, V, lam₀, f, hH, hdens, rfl, h01, hdecomp 0, hV, hdecomp, hvel, hvel, hne,
    lreiRKStep_lreiQLLG_eq hs hr 1 1 1 heunTableau hH (hdecomp 0) hV f hvel,
    lreiRKStep_lreiQLL_eq hs hr 1 1 1 heunTableau hH (hdecomp 0) hV,
    lreiABStep_lreiQLLG_eq hs hr 1 1 lam₀ bLag 1 hH f ρ₀ ρHist V (fun _ ↦ lam₀)
      (hdecomp 0).eq_mul_diagonal_mul_conjTranspose hdecomp hvel,
    lreiABStep_lreiQLL_eq hs hr 1 1 lam₀ bLag 1 hH ρ₀ ρHist V (fun _ ↦ lam₀)
      (hdecomp 0).eq_mul_diagonal_mul_conjTranspose hdecomp⟩

end TimeIntegrationBridgesAndWitnesses

end Papers.arxiv_2508_21200
