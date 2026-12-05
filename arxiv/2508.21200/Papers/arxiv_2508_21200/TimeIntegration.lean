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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta.ButcherOrder
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Adams
public import Papers.arxiv_2508_21200.ContinuousDynamics

import PaperLib.Analysis.Matrix.SchurTriangular

/-!
# Low-Rank Eigenvalue-Preserving Runge–Kutta and Adams–Bashforth Schemes

Low-rank velocity factorizations, matrix-free symmetric operator application, explicit one-step
Runge–Kutta (LREI-RK) and multi-step Adams–Bashforth (LREI-AB) low-rank factor expansions,
canonical order specializations (`RK1`–`RK4` and `AB1`–`AB4`), global convergence bounds, and
2-step Adams–Bashforth weight consistency separation from Mirzaei, Hashemi, and Azimi-Mousolou,
*LREI: A fast numerical solver for quantum Landau–Lifshitz equations* (`arXiv:2508.21200`).
Hermitian Lanczos decompositions and conservative spectral-projection rollout invariants live in
`Papers.arxiv_2508_21200.KrylovRollout`.

## Main declarations (in `namespace Papers.arxiv_2508_21200`)

- `IsLowRankVelocityPair`, `lreiSymSum`, `lreiMatVec`,
  `lreiMatVec_eq_mulVec`, `rank_lreiSymSum_le`, `isHermitian_lreiSymSum`,
  `exists_unitary_tridiagonal_lreiSymSum`: low-rank symmetric velocity factorization
  $v = Z V_1^{\mathrm{H}} + V_1 W^{\mathrm{H}}$, indexed low-rank symmetric sum, matrix-free
  operator $g(x)$, exact matrix-vector equivalence, rank bound $2 |\iota| |r|$, and Hermiticity
  and tridiagonalization properties.
- `lreiRKStageA`, `lreiRKStageB`, `lreiRKStepA`, `lreiRKStepB`,
  `lreiSymSum_lreiRKStage`, `lreiSymSum_lreiRKStep`,
  `lreiSymSum_lreiRKStage_eq_explicitStages`, `lreiSymSum_lreiRKStep_eq_explicitStep`,
  `lreiSymSum_forwardEulerTableau_eq_forwardEulerStep`,
  `lreiSymSum_heunTableau_eq_heunStep`, `lreiSymSum_kuttaRK3Tableau_eq_explicitStep`,
  `lreiSymSum_classicRK4Tableau_eq_rk4Step`, `lreiRK_canonical_orders`,
  `norm_lreiRKEuler_exact_rollout_sub_flowOfLipschitz_le`,
  `norm_lreiRKHeun_exact_rollout_sub_flowOfLipschitz_le`,
  `norm_lreiRK_exact_rollout_sub_le`: explicit $s$-stage LREI-RK stage and step low-rank
  factorizations, bridges to `ButcherTableau.explicitStages`, `ButcherTableau.explicitStep`,
  `forwardEulerStep`, `heunStep`, `ButcherTableau.kuttaRK3Tableau`, and `rk4Step`, canonical
  Butcher orders $1$–$4$ (`RK1`–`RK4`), and $O(h)$, $O(h^2)$, and general $O(h^p)$ global error
  bounds.
- `lreiABStepA`, `lreiABStepB`, `lreiSymSum_lreiABStep`,
  `lreiSymSum_lreiABStep_of_isLowRankVelocityPair`, `lreiMatVec_lreiABStep_eq_mulVec`,
  `lreiMatVec_lreiABStep_of_isLowRankVelocityPair_eq_mulVec`, `lreiAB_canonical_orders`,
  `norm_lreiAB_exact_rollout_sub_le`, `lreiAB2_weights_consistent_and_typo_inconsistent`:
  explicit $m$-step LREI-AB low-rank factorizations, exact identification with
  `LinearMultistep.adamsBashforthStep`, orders $1$–$4$ of `ab1`–`ab4`, $O(h^p)$ global error
  bound, and consistency separation of $(3/2, -1/2)$ vs. $(3/2, -3/2)$.

## Source correspondence

- `main_doc.tex`:
  - Section 3.4 and Section 3.7 (`\label{eq:g-func}`, lines 468–471
    and 538–544): `IsLowRankVelocityPair`, `lreiSymSum`, `lreiMatVec`,
    `lreiMatVec_eq_mulVec`, `rank_lreiSymSum_le`.
  - Section 3.7 (`\label{sect:rk}`, lines 451–519): `lreiRKStageA`, `lreiRKStageB`,
    `lreiRKStepA`, `lreiRKStepB`, `lreiSymSum_lreiRKStage`,
    `lreiSymSum_lreiRKStep`, `lreiSymSum_lreiRKStage_eq_explicitStages`,
    `lreiSymSum_lreiRKStep_eq_explicitStep`,
    `lreiSymSum_forwardEulerTableau_eq_forwardEulerStep`,
    `lreiSymSum_heunTableau_eq_heunStep`, `lreiSymSum_kuttaRK3Tableau_eq_explicitStep`,
    `lreiSymSum_classicRK4Tableau_eq_rk4Step`.
  - Section 3.8 (`\label{sect:ab}`, lines 550–574): `lreiABStepA`, `lreiABStepB`,
    `lreiSymSum_lreiABStep`, `lreiSymSum_lreiABStep_of_isLowRankVelocityPair`,
    `lreiMatVec_lreiABStep_eq_mulVec`,
    `lreiMatVec_lreiABStep_of_isLowRankVelocityPair_eq_mulVec`.
  - Section 3.7 (lines 516–517, 545–548), Section 3.8 (lines 572–573), and Section 5.1–5.2
    (lines 624–635): `lreiRK_canonical_orders`,
    `norm_lreiRKEuler_exact_rollout_sub_flowOfLipschitz_le`,
    `norm_lreiRKHeun_exact_rollout_sub_flowOfLipschitz_le`,
    `norm_lreiRK_exact_rollout_sub_le`, `lreiAB_canonical_orders`,
    `norm_lreiAB_exact_rollout_sub_le`, `lreiAB2_weights_consistent_and_typo_inconsistent`.

## Formalization notes

- In `main_doc.tex` line 557 (Section 3.8 `\label{sect:ab}`), the
  inline prose example for the 2-step Adams–Bashforth method prints $b_1 = \frac{3}{2}$,
  $b_2 = -\frac{3}{2}$ instead of the standard consistent order-2 weights $b_1 = \frac{3}{2}$,
  $b_2 = -\frac{1}{2}$ (`LinearMultistep.ab2`). The general $m$-step LREI-AB expansion in
  lines 563–570 is parameterized by arbitrary lag weights `bLag : Fin m → ℝ`, while
  `lreiAB2_weights_consistent_and_typo_inconsistent` records both the unique order-2 choice
  $(3/2, -1/2)$ and the inconsistency of $(3/2, -3/2)$. See `Papers/arxiv_2508_21200/README.md`
  (`## Formalization Notes`).
-/

public section

open Polynomial
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

open Matrix

namespace Papers.arxiv_2508_21200

/-! ### 1. Low-Rank Velocity Pair Interface and Matrix-Free Symmetric Sums -/

section LowRankVelocityAlgebraic
variable {N r : Type*} [Fintype r]

/-- Low-rank symmetric factor representation $v = Z V_1^{\mathrm{H}} + V_1 W^{\mathrm{H}}$ of a
velocity matrix $v \in M_N(\mathbb{C})$ relative to a support matrix
$V_1 \in M_{N \times r}(\mathbb{C})$ and factor pair $(Z, W) \in M_{N \times r}(\mathbb{C})^2$. -/
def IsLowRankVelocityPair (v : Matrix N N ℂ) (V₁ Z W : Matrix N r ℂ) : Prop :=
  v = Z * V₁ᴴ + V₁ * Wᴴ
/-- Definitional unfolding of `IsLowRankVelocityPair`. -/
lemma isLowRankVelocityPair_def (v : Matrix N N ℂ) (V₁ Z W : Matrix N r ℂ) :
    IsLowRankVelocityPair v V₁ Z W ↔ v = Z * V₁ᴴ + V₁ * Wᴴ := by rfl
@[simp, grind =]
lemma isLowRankVelocityPair_iff {v : Matrix N N ℂ} {V₁ Z W : Matrix N r ℂ} :
    IsLowRankVelocityPair v V₁ Z W ↔ v = Z * V₁ᴴ + V₁ * Wᴴ := by rfl
/-- Underlying matrix equality of `IsLowRankVelocityPair`. -/
lemma IsLowRankVelocityPair.eq {v : Matrix N N ℂ} {V₁ Z W : Matrix N r ℂ}
    (hv : IsLowRankVelocityPair v V₁ Z W) : v = Z * V₁ᴴ + V₁ * Wᴴ := hv
/-- Canonical tautological witness $Z V_1^{\mathrm{H}} + V_1 W^{\mathrm{H}}$ for
`IsLowRankVelocityPair`. -/
theorem isLowRankVelocityPair_self (V₁ Z W : Matrix N r ℂ) :
    IsLowRankVelocityPair (Z * V₁ᴴ + V₁ * Wᴴ) V₁ Z W := by rfl
/-- Zero velocity admits zero low-rank factors over any support $V_1$. -/
theorem isLowRankVelocityPair_zero (V₁ : Matrix N r ℂ) :
    IsLowRankVelocityPair 0 V₁ 0 0 := by simp
/-- Pointwise addition of velocities sharing a support $V_1$ adds their low-rank factor pairs. -/
theorem IsLowRankVelocityPair.add {v₁ v₂ : Matrix N N ℂ} {V₁ Z₁ W₁ Z₂ W₂ : Matrix N r ℂ}
    (h₁ : IsLowRankVelocityPair v₁ V₁ Z₁ W₁) (h₂ : IsLowRankVelocityPair v₂ V₁ Z₂ W₂) :
    IsLowRankVelocityPair (v₁ + v₂) V₁ (Z₁ + Z₂) (W₁ + W₂) := by
  rw [isLowRankVelocityPair_iff, h₁.eq, h₂.eq, Matrix.add_mul, conjTranspose_add, Matrix.mul_add]
  abel
/-- Real scalar multiplication scales both low-rank factors $(Z, W)$ identically. -/
theorem IsLowRankVelocityPair.smul_real {v : Matrix N N ℂ} {V₁ Z W : Matrix N r ℂ} (c : ℝ)
    (hv : IsLowRankVelocityPair v V₁ Z W) :
    IsLowRankVelocityPair (c • v) V₁ (c • Z) (c • W) := by
  rw [isLowRankVelocityPair_iff, hv.eq, smul_add, Matrix.smul_mul, conjTranspose_smul,
    star_trivial, Matrix.mul_smul]
/-- Conjugate transposition swaps the low-rank velocity factors $Z$ and $W$. -/
theorem IsLowRankVelocityPair.conjTranspose {v : Matrix N N ℂ} {V₁ Z W : Matrix N r ℂ}
    (hv : IsLowRankVelocityPair v V₁ Z W) : IsLowRankVelocityPair vᴴ V₁ W Z := by
  rw [isLowRankVelocityPair_iff, hv.eq, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose, add_comm]
/-- Any velocity with symmetric factor pair $Z = W$ is automatically Hermitian. -/
theorem IsLowRankVelocityPair.isHermitian_of_eq {v : Matrix N N ℂ} {V₁ Z : Matrix N r ℂ}
    (hv : IsLowRankVelocityPair v V₁ Z Z) : v.IsHermitian :=
  hv.conjTranspose.eq.trans hv.eq.symm
/-- Any Hermitian velocity admitting a low-rank pair $(Z, W)$ also admits the symmetric factor pair
$\bigl(\frac{1}{2}(Z + W), \frac{1}{2}(Z + W)\bigr)$. -/
theorem IsLowRankVelocityPair.symmetrize {v : Matrix N N ℂ} {V₁ Z W : Matrix N r ℂ}
    (hHerm : v.IsHermitian) (hv : IsLowRankVelocityPair v V₁ Z W) :
    IsLowRankVelocityPair v V₁ ((1 / 2 : ℝ) • (Z + W)) ((1 / 2 : ℝ) • (Z + W)) := by
  have hsum := (hv.add (hHerm.eq ▸ hv.conjTranspose)).smul_real (1 / 2 : ℝ)
  have hv2 : (1 / 2 : ℝ) • (v + v) = v := by rw [← two_smul ℝ v, smul_smul]; norm_num
  rw [hv2, add_comm W Z] at hsum; exact hsum

/-- Indexed low-rank symmetric sum $\sum_{\ell \in \iota} \bigl(A_\ell V_\ell^{\mathrm{H}} +
V_\ell B_\ell^{\mathrm{H}}\bigr) \in M_N(\mathbb{C})$. -/
def lreiSymSum {ι : Type*} [Fintype ι] (A B V : ι → Matrix N r ℂ) : Matrix N N ℂ :=
  ∑ ℓ : ι, (A ℓ * (V ℓ)ᴴ + V ℓ * (B ℓ)ᴴ)
/-- Definitional formula for `lreiSymSum`. -/
lemma lreiSymSum_def {ι : Type*} [Fintype ι] (A B V : ι → Matrix N r ℂ) :
    lreiSymSum A B V = ∑ ℓ : ι, (A ℓ * (V ℓ)ᴴ + V ℓ * (B ℓ)ᴴ) := by rfl
@[simp, grind =]
lemma lreiSymSum_apply {ι : Type*} [Fintype ι] (A B V : ι → Matrix N r ℂ) (i j : N) :
    lreiSymSum A B V i j =
      ∑ ℓ : ι, ∑ q : r, (A ℓ i q * star (V ℓ j q) + V ℓ i q * star (B ℓ j q)) := by
  simp only [lreiSymSum_def, Matrix.sum_apply, Matrix.add_apply, Matrix.mul_apply,
    conjTranspose_apply, Finset.sum_add_distrib]
/-- Conjugate transposition of `lreiSymSum` swaps the coefficient families $A$ and $B$. -/
theorem conjTranspose_lreiSymSum {ι : Type*} [Fintype ι] (A B V : ι → Matrix N r ℂ) :
    (lreiSymSum A B V)ᴴ = lreiSymSum B A V := by
  rw [lreiSymSum_def, lreiSymSum_def, conjTranspose_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, add_comm]
/-- `lreiSymSum A B V` is Hermitian whenever each summand
$A_\ell V_\ell^{\mathrm{H}} + V_\ell B_\ell^{\mathrm{H}}$ is Hermitian. -/
theorem isHermitian_lreiSymSum {ι : Type*} [Fintype ι] {A B V : ι → Matrix N r ℂ}
    (hHerm : ∀ ℓ : ι, (A ℓ * (V ℓ)ᴴ + V ℓ * (B ℓ)ᴴ).IsHermitian) :
    (lreiSymSum A B V).IsHermitian := by
  rw [IsHermitian, lreiSymSum_def, conjTranspose_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ (hHerm ℓ).eq
/-- `lreiSymSum A A V` is unconditionally Hermitian for any factor families $A, V$. -/
theorem isHermitian_lreiSymSum_of_eq {ι : Type*} [Fintype ι] (A V : ι → Matrix N r ℂ) :
    (lreiSymSum A A V).IsHermitian := conjTranspose_lreiSymSum A A V
/-- Every Hermitian low-rank symmetric sum on `Fin n` is unitarily similar to a Hermitian
tridiagonal matrix. -/
theorem exists_unitary_tridiagonal_lreiSymSum {n : ℕ} {ι : Type*} [Fintype ι]
    {A B V : ι → Matrix (Fin n) r ℂ}
    (hHerm : ∀ ℓ : ι, (A ℓ * (V ℓ)ᴴ + V ℓ * (B ℓ)ᴴ).IsHermitian) :
    ∃ Q ∈ unitaryGroup (Fin n) ℂ,
      (Qᴴ * lreiSymSum A B V * Q).IsHermitian ∧ (Qᴴ * lreiSymSum A B V * Q).IsTridiagonal :=
  exists_unitary_conj_isTridiagonal_of_isHermitian (isHermitian_lreiSymSum hHerm)
end LowRankVelocityAlgebraic

section LowRankVelocityFintype
variable {N r : Type*} [Fintype N] [Fintype r]

/-- Matrix-free action $v x = Z (V_1^{\mathrm{H}} x) + V_1 (W^{\mathrm{H}} x)$ of a low-rank
velocity pair. -/
theorem IsLowRankVelocityPair.mulVec {v : Matrix N N ℂ} {V₁ Z W : Matrix N r ℂ}
    (hv : IsLowRankVelocityPair v V₁ Z W) (x : N → ℂ) :
    v *ᵥ x = Z *ᵥ (V₁ᴴ *ᵥ x) + V₁ *ᵥ (Wᴴ *ᵥ x) := by
  rw [hv.eq, add_mulVec, mulVec_mulVec, mulVec_mulVec]
/-- Cyclic $r \times r$ trace reduction $\mathrm{Tr}(v) = \mathrm{Tr}(V_1^{\mathrm{H}} Z +
W^{\mathrm{H}} V_1)$ for a low-rank velocity pair. -/
theorem IsLowRankVelocityPair.trace_eq {v : Matrix N N ℂ} {V₁ Z W : Matrix N r ℂ}
    (hv : IsLowRankVelocityPair v V₁ Z W) : v.trace = (V₁ᴴ * Z + Wᴴ * V₁).trace := by
  rw [hv.eq, trace_add, trace_mul_comm Z V₁ᴴ, trace_mul_comm V₁ Wᴴ, ← trace_add]
/-- Rank bound $\mathrm{rank}(\mathrm{lreiSymSum}(A, B, V)) \le 2 |\iota| |r|$ obtained by
horizontal-vertical block factorization through $(\iota \times r) \oplus (\iota \times r)$. -/
theorem rank_lreiSymSum_le {ι : Type*} [Fintype ι] (A B V : ι → Matrix N r ℂ) :
    (lreiSymSum A B V).rank ≤ 2 * Fintype.card ι * Fintype.card r := by
  let L : Matrix N ((ι × r) ⊕ (ι × r)) ℂ := of fun i s ↦
    match s with | Sum.inl (ℓ, q) => A ℓ i q | Sum.inr (ℓ, q) => V ℓ i q
  let R : Matrix ((ι × r) ⊕ (ι × r)) N ℂ := of fun s j ↦
    match s with | Sum.inl (ℓ, q) => star (V ℓ j q) | Sum.inr (ℓ, q) => star (B ℓ j q)
  have hfac : lreiSymSum A B V = L * R := by
    ext i j
    rw [lreiSymSum_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [← Finset.sum_add_distrib]; rfl
  calc (lreiSymSum A B V).rank = (L * R).rank := by rw [hfac]
    _ ≤ L.rank := rank_mul_le_left L R
    _ ≤ Fintype.card ((ι × r) ⊕ (ι × r)) := rank_le_card_width L
    _ = 2 * Fintype.card ι * Fintype.card r := by rw [Fintype.card_sum, Fintype.card_prod]; ring
/-- Every matrix admitting `IsLowRankVelocityPair v V₁ Z W` has rank at most $2 |r|$. -/
theorem IsLowRankVelocityPair.rank_le {v : Matrix N N ℂ} {V₁ Z W : Matrix N r ℂ}
    (hv : IsLowRankVelocityPair v V₁ Z W) : v.rank ≤ 2 * Fintype.card r := by
  have heq : v = lreiSymSum (fun _ : Fin 1 ↦ Z) (fun _ : Fin 1 ↦ W) (fun _ : Fin 1 ↦ V₁) := by
    rw [hv.eq, lreiSymSum_def, Finset.univ_unique, Finset.sum_singleton]
  rw [heq]
  simpa using rank_lreiSymSum_le (fun _ : Fin 1 ↦ Z) (fun _ : Fin 1 ↦ W) (fun _ : Fin 1 ↦ V₁)

/-- Matrix-free low-rank operator $g(x) = \sum_{\ell \in \iota} \bigl(A_\ell (V_\ell^{\mathrm{H}} x)
+ V_\ell (B_\ell^{\mathrm{H}} x)\bigr)$ evaluating $(N \times r)$ and $(r \times N)$ products
without forming $N \times N$ matrices. -/
def lreiMatVec {ι : Type*} [Fintype ι] (A B V : ι → Matrix N r ℂ) (x : N → ℂ) : N → ℂ :=
  ∑ ℓ : ι, (A ℓ *ᵥ ((V ℓ)ᴴ *ᵥ x) + V ℓ *ᵥ ((B ℓ)ᴴ *ᵥ x))
/-- Definitional formula for `lreiMatVec`. -/
lemma lreiMatVec_def {ι : Type*} [Fintype ι] (A B V : ι → Matrix N r ℂ) (x : N → ℂ) :
    lreiMatVec A B V x = ∑ ℓ : ι, (A ℓ *ᵥ ((V ℓ)ᴴ *ᵥ x) + V ℓ *ᵥ ((B ℓ)ᴴ *ᵥ x)) := by rfl
@[simp, grind =]
lemma lreiMatVec_apply {ι : Type*} [Fintype ι] (A B V : ι → Matrix N r ℂ) (x : N → ℂ) (i : N) :
    lreiMatVec A B V x i = ∑ ℓ : ι, ((A ℓ *ᵥ ((V ℓ)ᴴ *ᵥ x)) i + (V ℓ *ᵥ ((B ℓ)ᴴ *ᵥ x)) i) := by
  simp only [lreiMatVec_def, Finset.sum_apply, Pi.add_apply]
@[simp]
lemma lreiMatVec_zero {ι : Type*} [Fintype ι] (A B V : ι → Matrix N r ℂ) :
    lreiMatVec A B V 0 = 0 := by simp [lreiMatVec_def]
/-- Exact matrix-free equivalence: `lreiMatVec A B V x` equals `(lreiSymSum A B V) *ᵥ x` for every
vector $x \in \mathbb{C}^N$. -/
theorem lreiMatVec_eq_mulVec {ι : Type*} [Fintype ι] (A B V : ι → Matrix N r ℂ) (x : N → ℂ) :
    lreiMatVec A B V x = (lreiSymSum A B V) *ᵥ x := by
  rw [lreiMatVec_def, lreiSymSum_def, sum_mulVec]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [add_mulVec, mulVec_mulVec, mulVec_mulVec]
/-- Additivity of the matrix-free operator `lreiMatVec` in the vector argument. -/
theorem lreiMatVec_add {ι : Type*} [Fintype ι] (A B V : ι → Matrix N r ℂ) (x y : N → ℂ) :
    lreiMatVec A B V (x + y) = lreiMatVec A B V x + lreiMatVec A B V y := by
  rw [lreiMatVec_eq_mulVec, lreiMatVec_eq_mulVec, lreiMatVec_eq_mulVec, mulVec_add]
/-- Complex-scalar homogeneity of the matrix-free operator `lreiMatVec`. -/
theorem lreiMatVec_smul {ι : Type*} [Fintype ι] (A B V : ι → Matrix N r ℂ) (c : ℂ) (x : N → ℂ) :
    lreiMatVec A B V (c • x) = c • lreiMatVec A B V x := by
  rw [lreiMatVec_eq_mulVec, lreiMatVec_eq_mulVec, mulVec_smul]
/-- Euclidean-space operator identification `(lreiSymSum A B V).toEuclideanLin x =
WithLp.toLp 2 (lreiMatVec A B V x.ofLp)`. -/
theorem toEuclideanLin_lreiSymSum_apply [DecidableEq N] {ι : Type*} [Fintype ι]
    (A B V : ι → Matrix N r ℂ) (x : EuclideanSpace ℂ N) :
    (lreiSymSum A B V).toEuclideanLin x = WithLp.toLp 2 (lreiMatVec A B V x.ofLp) := by
  rw [lreiMatVec_eq_mulVec]; rfl
end LowRankVelocityFintype

/-! ### 2. Explicit One-Step and $s$-Stage LREI-RK Low-Rank Factor Expansions -/

private lemma isHermitian_mul_diagonal_ofReal_conjTranspose {N r : Type*}
    [Fintype r] [DecidableEq r] (lam₀ : r → ℝ) (V₁ : Matrix N r ℂ) :
    (V₁ * diagonal (fun q ↦ (lam₀ q : ℂ)) * V₁ᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    diagonal_conjTranspose, show star (fun q : r ↦ (lam₀ q : ℂ)) = fun q ↦ (lam₀ q : ℂ) from
      funext fun q ↦ Complex.conj_ofReal (lam₀ q), Matrix.mul_assoc]

private lemma sum_fin_lt_eq_sum_ite {M : Type*} [AddCommMonoid M] {s k : ℕ} (hks : k ≤ s)
    (F : Fin s → M) :
    (∑ ℓ : Fin k, F ⟨ℓ.1, lt_of_lt_of_le ℓ.2 hks⟩) =
      ∑ j : Fin s, if j.1 < k then F j else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (ℓ : Fin k) _ ↦ (⟨ℓ.1, lt_of_lt_of_le ℓ.2 hks⟩ : Fin s))
    (fun ℓ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.2⟩)
    (fun a₁ _ a₂ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

section ExplicitLREIRKAlgebraic
variable {N r : Type*} [Fintype r] [DecidableEq r]

/-- Low-rank left factor family $A_\ell$ ($\ell \in \mathrm{Fin}\,m$) for the $(m+1)$-th explicit
Runge–Kutta stage $K_{m+1}$, absorbing $V_0 \mathrm{diag}(\lambda_0)$ into the $\ell = 0$ block. -/
noncomputable def lreiRKStageA {s : ℕ} {m : Fin s} (hm : 0 < m.1) (lam₀ : r → ℝ) (h : ℝ)
    (T : ButcherTableau s) (V Z : Fin s → Matrix N r ℂ) (ℓ : Fin m.1) : Matrix N r ℂ :=
  let j : Fin s := ⟨ℓ.1, lt_trans ℓ.2 m.2⟩
  if ℓ.1 = 0 then
    V ⟨0, lt_trans hm m.2⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) + (h * T.matrix m j) • Z j
  else (h * T.matrix m j) • Z j
/-- Definitional formula for `lreiRKStageA`. -/
lemma lreiRKStageA_def {s : ℕ} {m : Fin s} (hm : 0 < m.1) (lam₀ : r → ℝ) (h : ℝ)
    (T : ButcherTableau s) (V Z : Fin s → Matrix N r ℂ) (ℓ : Fin m.1) :
    lreiRKStageA hm lam₀ h T V Z ℓ =
      if ℓ.1 = 0 then
        V ⟨0, lt_trans hm m.2⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) +
          (h * T.matrix m ⟨ℓ.1, lt_trans ℓ.2 m.2⟩) • Z ⟨ℓ.1, lt_trans ℓ.2 m.2⟩
      else (h * T.matrix m ⟨ℓ.1, lt_trans ℓ.2 m.2⟩) • Z ⟨ℓ.1, lt_trans ℓ.2 m.2⟩ := by rfl
@[simp, grind =]
lemma lreiRKStageA_zero {s : ℕ} {m : Fin s} (hm : 0 < m.1) (lam₀ : r → ℝ) (h : ℝ)
    (T : ButcherTableau s) (V Z : Fin s → Matrix N r ℂ) :
    lreiRKStageA hm lam₀ h T V Z ⟨0, hm⟩ =
      V ⟨0, lt_trans hm m.2⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) +
        (h * T.matrix m ⟨0, lt_trans hm m.2⟩) • Z ⟨0, lt_trans hm m.2⟩ := by
  simp [lreiRKStageA_def]
lemma lreiRKStageA_of_ne_zero {s : ℕ} {m : Fin s} (hm : 0 < m.1) (lam₀ : r → ℝ) (h : ℝ)
    (T : ButcherTableau s) (V Z : Fin s → Matrix N r ℂ) {ℓ : Fin m.1} (hℓ : ℓ.1 ≠ 0) :
    lreiRKStageA hm lam₀ h T V Z ℓ =
      (h * T.matrix m ⟨ℓ.1, lt_trans ℓ.2 m.2⟩) • Z ⟨ℓ.1, lt_trans ℓ.2 m.2⟩ := by
  simp [lreiRKStageA_def, hℓ]

/-- Low-rank left factor family $A_\ell$ ($\ell \in \mathrm{Fin}\,s$) for the final explicit
Runge–Kutta step $\rho_{k+1}$, absorbing $V_0 \mathrm{diag}(\lambda_0)$ into the $\ell = 0$
block. -/
noncomputable def lreiRKStepA {s : ℕ} (hs : 0 < s) (lam₀ : r → ℝ) (h : ℝ) (T : ButcherTableau s)
    (V Z : Fin s → Matrix N r ℂ) (ℓ : Fin s) : Matrix N r ℂ :=
  if ℓ.1 = 0 then
    V ⟨0, hs⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) + (h * T.weights ⟨0, hs⟩) • Z ⟨0, hs⟩
  else (h * T.weights ℓ) • Z ℓ
/-- Definitional formula for `lreiRKStepA`. -/
lemma lreiRKStepA_def {s : ℕ} (hs : 0 < s) (lam₀ : r → ℝ) (h : ℝ) (T : ButcherTableau s)
    (V Z : Fin s → Matrix N r ℂ) (ℓ : Fin s) :
    lreiRKStepA hs lam₀ h T V Z ℓ =
      if ℓ.1 = 0 then
        V ⟨0, hs⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) + (h * T.weights ⟨0, hs⟩) • Z ⟨0, hs⟩
      else (h * T.weights ℓ) • Z ℓ := by rfl
@[simp, grind =]
lemma lreiRKStepA_zero {s : ℕ} (hs : 0 < s) (lam₀ : r → ℝ) (h : ℝ) (T : ButcherTableau s)
    (V Z : Fin s → Matrix N r ℂ) :
    lreiRKStepA hs lam₀ h T V Z ⟨0, hs⟩ =
      V ⟨0, hs⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) + (h * T.weights ⟨0, hs⟩) • Z ⟨0, hs⟩ := by
  simp [lreiRKStepA_def]
lemma lreiRKStepA_of_ne_zero {s : ℕ} (hs : 0 < s) (lam₀ : r → ℝ) (h : ℝ) (T : ButcherTableau s)
    (V Z : Fin s → Matrix N r ℂ) {ℓ : Fin s} (hℓ : ℓ.1 ≠ 0) :
    lreiRKStepA hs lam₀ h T V Z ℓ = (h * T.weights ℓ) • Z ℓ := by simp [lreiRKStepA_def, hℓ]
end ExplicitLREIRKAlgebraic

/-- Low-rank right factor family $B_\ell = (h a_{m,\ell}) W_\ell$ ($\ell \in \mathrm{Fin}\,m$) for
the $(m+1)$-th explicit Runge–Kutta stage $K_{m+1}$. -/
noncomputable def lreiRKStageB {N r : Type*} {s : ℕ}
    (m : Fin s) (h : ℝ) (T : ButcherTableau s) (W : Fin s → Matrix N r ℂ) (ℓ : Fin m.1) :
    Matrix N r ℂ := (h * T.matrix m ⟨ℓ.1, lt_trans ℓ.2 m.2⟩) • W ⟨ℓ.1, lt_trans ℓ.2 m.2⟩
/-- Definitional formula for `lreiRKStageB`. -/
lemma lreiRKStageB_def {N r : Type*} {s : ℕ} (m : Fin s) (h : ℝ) (T : ButcherTableau s)
    (W : Fin s → Matrix N r ℂ) (ℓ : Fin m.1) :
    lreiRKStageB m h T W ℓ =
      (h * T.matrix m ⟨ℓ.1, lt_trans ℓ.2 m.2⟩) • W ⟨ℓ.1, lt_trans ℓ.2 m.2⟩ := by rfl
@[simp, grind =]
lemma lreiRKStageB_apply {N r : Type*} {s : ℕ} (m : Fin s) (h : ℝ) (T : ButcherTableau s)
    (W : Fin s → Matrix N r ℂ) (ℓ : Fin m.1) (i : N) (q : r) :
    lreiRKStageB m h T W ℓ i q =
      (h * T.matrix m ⟨ℓ.1, lt_trans ℓ.2 m.2⟩) • W ⟨ℓ.1, lt_trans ℓ.2 m.2⟩ i q := by rfl

/-- Low-rank right factor family $B_\ell = (h b_\ell) W_\ell$ ($\ell \in \mathrm{Fin}\,s$) for the
final explicit Runge–Kutta step $\rho_{k+1}$. -/
noncomputable def lreiRKStepB {N r : Type*} {s : ℕ}
    (h : ℝ) (T : ButcherTableau s) (W : Fin s → Matrix N r ℂ) (ℓ : Fin s) : Matrix N r ℂ :=
  (h * T.weights ℓ) • W ℓ
/-- Definitional formula for `lreiRKStepB`. -/
lemma lreiRKStepB_def {N r : Type*} {s : ℕ}
    (h : ℝ) (T : ButcherTableau s) (W : Fin s → Matrix N r ℂ) (ℓ : Fin s) :
    lreiRKStepB h T W ℓ = (h * T.weights ℓ) • W ℓ := by rfl
@[simp, grind =]
lemma lreiRKStepB_apply {N r : Type*} {s : ℕ}
    (h : ℝ) (T : ButcherTableau s) (W : Fin s → Matrix N r ℂ) (ℓ : Fin s) (i : N) (q : r) :
    lreiRKStepB h T W ℓ i q = (h * T.weights ℓ) • W ℓ i q := by rfl

section ExplicitLREIRKTheorems
variable {N r : Type*} [Fintype r] [DecidableEq r]

/-- Exact low-rank stage expansion identity: the symmetric sum over `lreiRKStageA` and
`lreiRKStageB` equals $V_0 \mathrm{diag}(\lambda_0) V_0^{\mathrm{H}} + h \sum_{\ell < m} a_{m,\ell}
(Z_\ell V_\ell^{\mathrm{H}} + V_\ell W_\ell^{\mathrm{H}})$. -/
theorem lreiSymSum_lreiRKStage {s : ℕ} {m : Fin s} (hm : 0 < m.1) (lam₀ : r → ℝ) (h : ℝ)
    (T : ButcherTableau s) (V Z W : Fin s → Matrix N r ℂ) :
    lreiSymSum (lreiRKStageA hm lam₀ h T V Z) (lreiRKStageB m h T W)
        (fun ℓ : Fin m.1 ↦ V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩) =
      V ⟨0, lt_trans hm m.2⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) * (V ⟨0, lt_trans hm m.2⟩)ᴴ +
        h • ∑ ℓ : Fin s,
          if ℓ.1 < m.1 then T.matrix m ℓ • (Z ℓ * (V ℓ)ᴴ + V ℓ * (W ℓ)ᴴ) else 0 := by
  let i₀ : Fin s := ⟨0, lt_trans hm m.2⟩
  have hterm : ∀ ℓ : Fin m.1,
      lreiRKStageA hm lam₀ h T V Z ℓ * (V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩)ᴴ +
          V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩ * (lreiRKStageB m h T W ℓ)ᴴ =
        (if ℓ = ⟨0, hm⟩ then V i₀ * diagonal (fun q ↦ (lam₀ q : ℂ)) * (V i₀)ᴴ else 0) +
          h • (T.matrix m ⟨ℓ.1, lt_trans ℓ.2 m.2⟩ •
            (Z ⟨ℓ.1, lt_trans ℓ.2 m.2⟩ * (V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩)ᴴ +
              V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩ * (W ⟨ℓ.1, lt_trans ℓ.2 m.2⟩)ᴴ)) := fun ℓ ↦ by
    by_cases hℓ : ℓ = ⟨0, hm⟩
    · subst hℓ
      rw [lreiRKStageA_zero, lreiRKStageB_def, ite_eq_left rfl, Matrix.add_mul, add_assoc,
        conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul]
    · have hval : ℓ.1 ≠ 0 := fun hv ↦ hℓ (Fin.ext hv)
      rw [lreiRKStageA_of_ne_zero hm lam₀ h T V Z hval, lreiRKStageB_def, ite_eq_right hℓ, zero_add,
        conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul]
  rw [lreiSymSum_def, Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (⟨0, hm⟩ : Fin m.1), ite_eq_left (Finset.mem_univ _),
    ← Finset.smul_sum, sum_fin_lt_eq_sum_ite m.2.le
      (fun j : Fin s ↦ T.matrix m j • (Z j * (V j)ᴴ + V j * (W j)ᴴ))]

/-- Exact low-rank final-step expansion identity: the symmetric sum over `lreiRKStepA` and
`lreiRKStepB` equals $V_0 \mathrm{diag}(\lambda_0) V_0^{\mathrm{H}} + h \sum_{\ell=0}^{s-1} b_\ell
(Z_\ell V_\ell^{\mathrm{H}} + V_\ell W_\ell^{\mathrm{H}})$. -/
theorem lreiSymSum_lreiRKStep {s : ℕ} (hs : 0 < s) (lam₀ : r → ℝ) (h : ℝ) (T : ButcherTableau s)
    (V Z W : Fin s → Matrix N r ℂ) :
    lreiSymSum (lreiRKStepA hs lam₀ h T V Z) (lreiRKStepB h T W) V =
      V ⟨0, hs⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) * (V ⟨0, hs⟩)ᴴ +
        h • ∑ ℓ : Fin s, T.weights ℓ • (Z ℓ * (V ℓ)ᴴ + V ℓ * (W ℓ)ᴴ) := by
  have hterm : ∀ ℓ : Fin s,
      lreiRKStepA hs lam₀ h T V Z ℓ * (V ℓ)ᴴ + V ℓ * (lreiRKStepB h T W ℓ)ᴴ =
        (if ℓ = ⟨0, hs⟩ then V ⟨0, hs⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) * (V ⟨0, hs⟩)ᴴ else 0) +
          h • (T.weights ℓ • (Z ℓ * (V ℓ)ᴴ + V ℓ * (W ℓ)ᴴ)) := fun ℓ ↦ by
    by_cases hℓ : ℓ = ⟨0, hs⟩
    · subst hℓ
      rw [lreiRKStepA_zero, lreiRKStepB_def, ite_eq_left rfl, Matrix.add_mul, add_assoc,
        conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul]
    · have hval : ℓ.1 ≠ 0 := fun hv ↦ hℓ (Fin.ext hv)
      rw [lreiRKStepA_of_ne_zero hs lam₀ h T V Z hval, lreiRKStepB_def, ite_eq_right hℓ, zero_add,
        conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul]
  rw [lreiSymSum_def, Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (⟨0, hs⟩ : Fin s), ite_eq_left (Finset.mem_univ _),
    ← Finset.smul_sum]

/-- Bridge identifying the low-rank RK stage sum with `T.explicitStages f h ρ₀ m` when the active
velocities $f(K_\ell)$ ($\ell < m$) satisfy `IsLowRankVelocityPair`. -/
theorem lreiSymSum_lreiRKStage_eq_explicitStages {s : ℕ} {m : Fin s} (hm : 0 < m.1) (lam₀ : r → ℝ)
    (h : ℝ) (T : ButcherTableau s) (f : Matrix N N ℂ → Matrix N N ℂ) (ρ₀ : Matrix N N ℂ)
    (V Z W : Fin s → Matrix N r ℂ)
    (hρ₀ : ρ₀ = V ⟨0, lt_trans hm m.2⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) *
      (V ⟨0, lt_trans hm m.2⟩)ᴴ)
    (hvel : ∀ ℓ : Fin s, ℓ.1 < m.1 →
      IsLowRankVelocityPair (f (T.explicitStages f h ρ₀ ℓ)) (V ℓ) (Z ℓ) (W ℓ)) :
    lreiSymSum (lreiRKStageA hm lam₀ h T V Z) (lreiRKStageB m h T W)
        (fun ℓ : Fin m.1 ↦ V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩) =
      T.explicitStages f h ρ₀ m := by
  rw [lreiSymSum_lreiRKStage, ← hρ₀, T.explicitStages_apply f h ρ₀ m]; congr 2
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hℓ : ℓ.1 < m.1
  · rw [ite_eq_left hℓ, ite_eq_left hℓ, (hvel ℓ hℓ).eq]
  · rw [ite_eq_right hℓ, ite_eq_right hℓ]

/-- Bridge identifying the low-rank RK step sum with `T.explicitStep f h ρ₀` when all stage
velocities $f(K_\ell)$ satisfy `IsLowRankVelocityPair`. -/
theorem lreiSymSum_lreiRKStep_eq_explicitStep {s : ℕ} (hs : 0 < s) (lam₀ : r → ℝ) (h : ℝ)
    (T : ButcherTableau s) (f : Matrix N N ℂ → Matrix N N ℂ) (ρ₀ : Matrix N N ℂ)
    (V Z W : Fin s → Matrix N r ℂ)
    (hρ₀ : ρ₀ = V ⟨0, hs⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) * (V ⟨0, hs⟩)ᴴ)
    (hvel : ∀ ℓ : Fin s, IsLowRankVelocityPair (f (T.explicitStages f h ρ₀ ℓ)) (V ℓ) (Z ℓ) (W ℓ)) :
    lreiSymSum (lreiRKStepA hs lam₀ h T V Z) (lreiRKStepB h T W) V =
      T.explicitStep f h ρ₀ := by
  rw [lreiSymSum_lreiRKStep, ← hρ₀, T.explicitStep_eq_add_smul f h ρ₀]; congr 2
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [(hvel ℓ).eq]

/-- Explicit Forward Euler (`forwardEulerTableau`, $s = 1$, $b_1 = 1$) specialization of the
low-rank LREI-RK step, coinciding with `forwardEulerStep f h ρ₀ = ρ₀ + h • f ρ₀`. -/
theorem lreiSymSum_forwardEulerTableau_eq_forwardEulerStep (lam₀ : r → ℝ) (h : ℝ)
    (f : Matrix N N ℂ → Matrix N N ℂ) (ρ₀ : Matrix N N ℂ) (V Z W : Fin 1 → Matrix N r ℂ)
    (hρ₀ : ρ₀ = V 0 * diagonal (fun q ↦ (lam₀ q : ℂ)) * (V 0)ᴴ)
    (hvel : IsLowRankVelocityPair (f ρ₀) (V 0) (Z 0) (W 0)) :
    lreiSymSum (lreiRKStepA Nat.one_pos lam₀ h forwardEulerTableau V Z)
        (lreiRKStepB h forwardEulerTableau W) V =
      forwardEulerStep f h ρ₀ := by
  have hstage : ∀ ℓ : Fin 1,
      IsLowRankVelocityPair (f (forwardEulerTableau.explicitStages f h ρ₀ ℓ)) (V ℓ) (Z ℓ) (W ℓ) :=
    fun ℓ ↦ by rw [Subsingleton.elim ℓ 0, forwardEulerTableau.explicitStages_zero]; exact hvel
  rw [lreiSymSum_lreiRKStep_eq_explicitStep Nat.one_pos lam₀ h forwardEulerTableau f ρ₀ V Z W hρ₀
      hstage,
    forwardEulerTableau.explicitStep_eq_add_smul, Finset.univ_unique, Finset.sum_singleton,
    Fin.default_eq_zero, forwardEulerTableau_weights_apply, one_smul,
    forwardEulerTableau.explicitStages_zero, forwardEulerStep_apply]

/-- Explicit 2-stage Heun / RK2 (`heunTableau`, $a_{2,1} = 1$) predictor-stage specialization:
the stage-2 low-rank sum equals $\rho_0 + h f(\rho_0)$. -/
theorem lreiSymSum_heunTableau_stage_one (lam₀ : r → ℝ) (h : ℝ)
    (f : Matrix N N ℂ → Matrix N N ℂ) (ρ₀ : Matrix N N ℂ) (V Z W : Fin 2 → Matrix N r ℂ)
    (hρ₀ : ρ₀ = V 0 * diagonal (fun q ↦ (lam₀ q : ℂ)) * (V 0)ᴴ)
    (hvel₀ : IsLowRankVelocityPair (f ρ₀) (V 0) (Z 0) (W 0)) :
    lreiSymSum (lreiRKStageA (m := 1) Nat.one_pos lam₀ h heunTableau V Z)
        (lreiRKStageB 1 h heunTableau W)
        (fun ℓ : Fin (1 : Fin 2).1 ↦ V ⟨ℓ.1, lt_trans ℓ.2 (1 : Fin 2).2⟩) =
      ρ₀ + h • f ρ₀ := by
  rw [lreiSymSum_lreiRKStage_eq_explicitStages (m := 1) Nat.one_pos lam₀ h heunTableau f ρ₀ V Z W
      hρ₀,
    heunTableau_explicitStages_one]
  intro ℓ hℓ; have hℓ0 : ℓ = 0 := Fin.ext (Nat.lt_one_iff.mp hℓ); subst hℓ0
  rwa [heunTableau_explicitStages_zero]

/-- Explicit 2-stage Heun / RK2 (`heunTableau`, $a_{2,1} = 1$, $b_1 = b_2 = 1/2$) final-step
specialization: the low-rank LREI-RK step coincides with `heunStep f h ρ₀`. -/
theorem lreiSymSum_heunTableau_eq_heunStep (lam₀ : r → ℝ) (h : ℝ)
    (f : Matrix N N ℂ → Matrix N N ℂ) (ρ₀ : Matrix N N ℂ) (V Z W : Fin 2 → Matrix N r ℂ)
    (hρ₀ : ρ₀ = V 0 * diagonal (fun q ↦ (lam₀ q : ℂ)) * (V 0)ᴴ)
    (hvel₀ : IsLowRankVelocityPair (f ρ₀) (V 0) (Z 0) (W 0))
    (hvel₁ : IsLowRankVelocityPair (f (ρ₀ + h • f ρ₀)) (V 1) (Z 1) (W 1)) :
    lreiSymSum (lreiRKStepA (by decide) lam₀ h heunTableau V Z) (lreiRKStepB h heunTableau W) V =
      heunStep f h ρ₀ := by
  rw [lreiSymSum_lreiRKStep_eq_explicitStep (by decide) lam₀ h heunTableau f ρ₀ V Z W hρ₀,
    heunTableau_explicitStep_eq_heunStep]
  intro ℓ; fin_cases ℓ
  · dsimp; rwa [heunTableau_explicitStages_zero]
  · dsimp; rwa [heunTableau_explicitStages_one]

/-- Explicit 3-stage Kutta RK3 (`ButcherTableau.kuttaRK3Tableau`, $a_{2,1} = 1/2$, $a_{3,1} = -1$,
$a_{3,2} = 2$) final-step specialization: when the three RK3 stage velocities admit low-rank pairs
`(Z ℓ, W ℓ)` over `V ℓ`, the low-rank LREI-RK step coincides with
`ButcherTableau.kuttaRK3Tableau.explicitStep f h ρ₀`. -/
theorem lreiSymSum_kuttaRK3Tableau_eq_explicitStep (lam₀ : r → ℝ) (h : ℝ)
    (f : Matrix N N ℂ → Matrix N N ℂ) (ρ₀ : Matrix N N ℂ) (V Z W : Fin 3 → Matrix N r ℂ)
    (hρ₀ : ρ₀ = V 0 * diagonal (fun q ↦ (lam₀ q : ℂ)) * (V 0)ᴴ)
    (hvel₀ : IsLowRankVelocityPair (f ρ₀) (V 0) (Z 0) (W 0))
    (hvel₁ : IsLowRankVelocityPair (f (ρ₀ + (h / 2) • f ρ₀)) (V 1) (Z 1) (W 1))
    (hvel₂ : IsLowRankVelocityPair
      (f (ρ₀ + h • (-f ρ₀ + (2 : ℝ) • f (ρ₀ + (h / 2) • f ρ₀)))) (V 2) (Z 2) (W 2)) :
    lreiSymSum (lreiRKStepA (by decide) lam₀ h ButcherTableau.kuttaRK3Tableau V Z)
        (lreiRKStepB h ButcherTableau.kuttaRK3Tableau W) V =
      ButcherTableau.kuttaRK3Tableau.explicitStep f h ρ₀ := by
  have hY0 : ButcherTableau.kuttaRK3Tableau.explicitStages f h ρ₀ 0 = ρ₀ :=
    ButcherTableau.kuttaRK3Tableau.explicitStages_zero f h ρ₀
  have hY1 : ButcherTableau.kuttaRK3Tableau.explicitStages f h ρ₀ 1 = ρ₀ + (h / 2) • f ρ₀ := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]
    simp [ButcherTableau.kuttaRK3Tableau_matrix_apply, hY0, smul_smul, div_eq_mul_inv]
  have hY2 : ButcherTableau.kuttaRK3Tableau.explicitStages f h ρ₀ 2 =
      ρ₀ + h • (-f ρ₀ + (2 : ℝ) • f (ρ₀ + (h / 2) • f ρ₀)) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]
    simp [ButcherTableau.kuttaRK3Tableau_matrix_apply, hY0, hY1, smul_add, smul_smul]
  rw [lreiSymSum_lreiRKStep_eq_explicitStep (by decide) lam₀ h
    ButcherTableau.kuttaRK3Tableau f ρ₀ V Z W hρ₀]
  intro ℓ; fin_cases ℓ
  · dsimp; rwa [hY0]
  · dsimp; rwa [hY1]
  · dsimp; rwa [hY2]

/-- Explicit 4-stage Classical RK4 (`classicRK4Tableau`) final-step specialization: when the four
RK4 stage velocities admit low-rank pairs `(Z ℓ, W ℓ)` over `V ℓ`, the low-rank LREI-RK step
coincides with `rk4Step (fun _ ↦ f) h 0 ρ₀`. -/
theorem lreiSymSum_classicRK4Tableau_eq_rk4Step (lam₀ : r → ℝ) (h : ℝ)
    (f : Matrix N N ℂ → Matrix N N ℂ) (ρ₀ : Matrix N N ℂ) (V Z W : Fin 4 → Matrix N r ℂ)
    (hρ₀ : ρ₀ = V 0 * diagonal (fun q ↦ (lam₀ q : ℂ)) * (V 0)ᴴ)
    (hvel₀ : IsLowRankVelocityPair (f ρ₀) (V 0) (Z 0) (W 0))
    (hvel₁ : IsLowRankVelocityPair (f (ρ₀ + (h / 2) • f ρ₀)) (V 1) (Z 1) (W 1))
    (hvel₂ : IsLowRankVelocityPair
      (f (ρ₀ + (h / 2) • f (ρ₀ + (h / 2) • f ρ₀))) (V 2) (Z 2) (W 2))
    (hvel₃ : IsLowRankVelocityPair
      (f (ρ₀ + h • f (ρ₀ + (h / 2) • f (ρ₀ + (h / 2) • f ρ₀)))) (V 3) (Z 3) (W 3)) :
    lreiSymSum (lreiRKStepA (by decide) lam₀ h classicRK4Tableau V Z)
        (lreiRKStepB h classicRK4Tableau W) V =
      rk4Step (fun _ ↦ f) h 0 ρ₀ := by
  have hY0 : classicRK4Tableau.explicitStages f h ρ₀ 0 = ρ₀ :=
    classicRK4Tableau.explicitStages_zero f h ρ₀
  have hY1 : classicRK4Tableau.explicitStages f h ρ₀ 1 = ρ₀ + (h / 2) • f ρ₀ := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp [classicRK4Tableau_matrix_apply, hY0, smul_smul, div_eq_mul_inv]
  have hY2 : classicRK4Tableau.explicitStages f h ρ₀ 2 =
      ρ₀ + (h / 2) • f (ρ₀ + (h / 2) • f ρ₀) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp [classicRK4Tableau_matrix_apply, hY1, smul_smul, div_eq_mul_inv]
  have hY3 : classicRK4Tableau.explicitStages f h ρ₀ 3 =
      ρ₀ + h • f (ρ₀ + (h / 2) • f (ρ₀ + (h / 2) • f ρ₀)) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp [classicRK4Tableau_matrix_apply, hY2]
  rw [lreiSymSum_lreiRKStep_eq_explicitStep (by decide) lam₀ h classicRK4Tableau f ρ₀ V Z W hρ₀,
    NumericalAnalysis.RungeKutta.classicRK4Tableau_explicitStep_eq_rk4Step]
  intro ℓ; fin_cases ℓ
  · dsimp; rwa [hY0]
  · dsimp; rwa [hY1]
  · dsimp; rwa [hY2]
  · dsimp; rwa [hY3]

/-- Canonical Butcher order hierarchy $1, 2, 3, 4$ for Forward Euler (`forwardEulerTableau`),
Heun / RK2 (`heunTableau`), Kutta's RK3 (`ButcherTableau.kuttaRK3Tableau`), and Classical RK4
(`classicRK4Tableau`). -/
theorem lreiRK_canonical_orders :
    forwardEulerTableau.IsOrderOne ∧
      heunTableau.IsOrderTwo ∧
      ButcherTableau.kuttaRK3Tableau.IsOrderThree ∧
      classicRK4Tableau.IsOrderFour :=
  ⟨forwardEulerTableau_isOrderOne, heunTableau_isOrderTwo,
    ButcherTableau.kuttaRK3Tableau_isOrderThree,
    NumericalAnalysis.RungeKutta.classicRK4Tableau_isOrderFour⟩

/-- Hermiticity preservation of the $(m+1)$-th LREI-RK stage matrix when each active low-rank
velocity $Z_\ell V_\ell^{\mathrm{H}} + V_\ell W_\ell^{\mathrm{H}}$ ($\ell < m$) is Hermitian. -/
theorem isHermitian_lreiSymSum_lreiRKStage {s : ℕ} {m : Fin s} (hm : 0 < m.1) (lam₀ : r → ℝ)
    (h : ℝ) (T : ButcherTableau s) {V Z W : Fin s → Matrix N r ℂ}
    (hHerm : ∀ ℓ : Fin s, ℓ.1 < m.1 → (Z ℓ * (V ℓ)ᴴ + V ℓ * (W ℓ)ᴴ).IsHermitian) :
    (lreiSymSum (lreiRKStageA hm lam₀ h T V Z) (lreiRKStageB m h T W)
      (fun ℓ : Fin m.1 ↦ V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩)).IsHermitian := by
  rw [lreiSymSum_lreiRKStage, IsHermitian, conjTranspose_add,
    (isHermitian_mul_diagonal_ofReal_conjTranspose lam₀ _).eq, conjTranspose_smul, star_trivial,
    conjTranspose_sum]
  congr 2; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hℓ : ℓ.1 < m.1
  · rw [ite_eq_left hℓ, conjTranspose_smul, star_trivial, (hHerm ℓ hℓ).eq]
  · simp [hℓ]

/-- Hermiticity preservation of the final LREI-RK step matrix when each stage velocity
$Z_\ell V_\ell^{\mathrm{H}} + V_\ell W_\ell^{\mathrm{H}}$ is Hermitian. -/
theorem isHermitian_lreiSymSum_lreiRKStep {s : ℕ} (hs : 0 < s) (lam₀ : r → ℝ) (h : ℝ)
    (T : ButcherTableau s) {V Z W : Fin s → Matrix N r ℂ}
    (hHerm : ∀ ℓ : Fin s, (Z ℓ * (V ℓ)ᴴ + V ℓ * (W ℓ)ᴴ).IsHermitian) :
    (lreiSymSum (lreiRKStepA hs lam₀ h T V Z) (lreiRKStepB h T W) V).IsHermitian := by
  rw [lreiSymSum_lreiRKStep, IsHermitian, conjTranspose_add,
    (isHermitian_mul_diagonal_ofReal_conjTranspose lam₀ _).eq, conjTranspose_smul, star_trivial,
    conjTranspose_sum]
  congr 2
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [conjTranspose_smul, star_trivial, (hHerm ℓ).eq]
end ExplicitLREIRKTheorems

section ExplicitLREIRKFintype
variable {N r : Type*} [Fintype N] [Fintype r] [DecidableEq r]

/-- Matrix-free stage operator equivalence: `lreiMatVec` on `lreiRKStageA` and `lreiRKStageB`
evaluates `(T.explicitStages f h ρ₀ m) *ᵥ x`. -/
theorem lreiMatVec_lreiRKStage_eq_explicitStages_mulVec {s : ℕ} {m : Fin s} (hm : 0 < m.1)
    (lam₀ : r → ℝ) (h : ℝ) (T : ButcherTableau s) (f : Matrix N N ℂ → Matrix N N ℂ)
    (ρ₀ : Matrix N N ℂ) (V Z W : Fin s → Matrix N r ℂ)
    (hρ₀ : ρ₀ = V ⟨0, lt_trans hm m.2⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) *
      (V ⟨0, lt_trans hm m.2⟩)ᴴ)
    (hvel : ∀ ℓ : Fin s, ℓ.1 < m.1 →
      IsLowRankVelocityPair (f (T.explicitStages f h ρ₀ ℓ)) (V ℓ) (Z ℓ) (W ℓ))
    (x : N → ℂ) :
    lreiMatVec (lreiRKStageA hm lam₀ h T V Z) (lreiRKStageB m h T W)
        (fun ℓ : Fin m.1 ↦ V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩) x =
      (T.explicitStages f h ρ₀ m) *ᵥ x := by
  rw [lreiMatVec_eq_mulVec,
    lreiSymSum_lreiRKStage_eq_explicitStages hm lam₀ h T f ρ₀ V Z W hρ₀ hvel]

/-- Matrix-free final-step operator equivalence: `lreiMatVec` on `lreiRKStepA` and `lreiRKStepB`
evaluates `(T.explicitStep f h ρ₀) *ᵥ x`. -/
theorem lreiMatVec_lreiRKStep_eq_explicitStep_mulVec {s : ℕ} (hs : 0 < s) (lam₀ : r → ℝ) (h : ℝ)
    (T : ButcherTableau s) (f : Matrix N N ℂ → Matrix N N ℂ) (ρ₀ : Matrix N N ℂ)
    (V Z W : Fin s → Matrix N r ℂ)
    (hρ₀ : ρ₀ = V ⟨0, hs⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) * (V ⟨0, hs⟩)ᴴ)
    (hvel : ∀ ℓ : Fin s, IsLowRankVelocityPair (f (T.explicitStages f h ρ₀ ℓ)) (V ℓ) (Z ℓ) (W ℓ))
    (x : N → ℂ) :
    lreiMatVec (lreiRKStepA hs lam₀ h T V Z) (lreiRKStepB h T W) V x =
      (T.explicitStep f h ρ₀) *ᵥ x := by
  rw [lreiMatVec_eq_mulVec, lreiSymSum_lreiRKStep_eq_explicitStep hs lam₀ h T f ρ₀ V Z W hρ₀ hvel]

/-- Rank bound $\le 2 m |r|$ for the $(m+1)$-th LREI-RK stage matrix. -/
theorem rank_lreiSymSum_lreiRKStage_le {s : ℕ} {m : Fin s} (hm : 0 < m.1) (lam₀ : r → ℝ) (h : ℝ)
    (T : ButcherTableau s) (V Z W : Fin s → Matrix N r ℂ) :
    (lreiSymSum (lreiRKStageA hm lam₀ h T V Z) (lreiRKStageB m h T W)
      (fun ℓ : Fin m.1 ↦ V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩)).rank ≤ 2 * m.1 * Fintype.card r := by
  simpa using rank_lreiSymSum_le (lreiRKStageA hm lam₀ h T V Z) (lreiRKStageB m h T W)
    (fun ℓ : Fin m.1 ↦ V ⟨ℓ.1, lt_trans ℓ.2 m.2⟩)

/-- Rank bound $\le 2 s |r|$ for the final LREI-RK step matrix. -/
theorem rank_lreiSymSum_lreiRKStep_le {s : ℕ} (hs : 0 < s) (lam₀ : r → ℝ) (h : ℝ)
    (T : ButcherTableau s) (V Z W : Fin s → Matrix N r ℂ) :
    (lreiSymSum (lreiRKStepA hs lam₀ h T V Z) (lreiRKStepB h T W) V).rank ≤
      2 * s * Fintype.card r := by
  simpa using rank_lreiSymSum_le (lreiRKStepA hs lam₀ h T V Z) (lreiRKStepB h T W) V

/-- First-order $O(h)$ global Frobenius-norm error bound for an exact low-rank LREI-RK1
(`forwardEulerTableau`) rollout along `TauCeti.flowOfLipschitz`. -/
theorem norm_lreiRKEuler_exact_rollout_sub_flowOfLipschitz_le
    {f : Matrix N N ℂ → Matrix N N ℂ} {K : NNReal} (hf : LipschitzWith K f)
    {h T_end M₁ M₂ : ℝ} {n : ℕ} (ρSeq : ℕ → Matrix N N ℂ) (x₀ : Matrix N N ℂ)
    (VSeq ZSeq WSeq : ℕ → Fin 1 → Matrix N r ℂ) (lamSeq : ℕ → r → ℝ)
    (hstep : ∀ k < n,
      ρSeq k = VSeq k 0 * diagonal (fun q ↦ (lamSeq k q : ℂ)) * (VSeq k 0)ᴴ ∧
      IsLowRankVelocityPair (f (ρSeq k)) (VSeq k 0) (ZSeq k 0) (WSeq k 0) ∧
      ρSeq (k + 1) = lreiSymSum
        (lreiRKStepA Nat.one_pos (lamSeq k) h forwardEulerTableau (VSeq k) (ZSeq k))
        (lreiRKStepB h forwardEulerTableau (WSeq k)) (VSeq k))
    (hh_pos : 0 < h) (hnT : (n : ℝ) * h ≤ T_end)
    (hflow_c2 : ContDiffOn ℝ 2 (fun t ↦ TauCeti.flowOfLipschitz f hf t x₀) (Set.Icc 0 T_end))
    (hM₁ : ∀ t ∈ Set.Icc 0 T_end, ‖f (TauCeti.flowOfLipschitz f hf t x₀)‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc 0 T_end,
      ‖iteratedDerivWithin 2 (fun u ↦ TauCeti.flowOfLipschitz f hf u x₀)
        (Set.Icc 0 T_end) t‖ ≤ M₂) :
    ‖ρSeq n - TauCeti.flowOfLipschitz f hf (n * h) x₀‖ ≤
      Real.exp ((K : ℝ) * (n * h)) * ‖ρSeq 0 - x₀‖ +
        (M₂ / 2) * h * gronwallEnvelope (K : ℝ) (n * h) := by
  have hiter : ∀ k ≤ n, ρSeq k = (forwardEulerStep f h)^[k] (ρSeq 0) := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rcases hstep k (Nat.lt_of_succ_le hk) with ⟨hρ, hv₀, hnext⟩
      rw [Function.iterate_succ_apply', ← ih (Nat.le_of_succ_le hk), hnext,
        lreiSymSum_forwardEulerTableau_eq_forwardEulerStep (lamSeq k) h f (ρSeq k) (VSeq k)
          (ZSeq k) (WSeq k) hρ hv₀]
  have hf' : ∀ u v : Matrix N N ℂ, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ by
    simpa [dist_eq_norm] using hf.dist_le_mul u v
  have hθ : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hh0 : |h| * forwardEulerTableau.rowSumNorm * (K : ℝ) ≤ (0 : ℝ) := by
    simp [forwardEulerTableau_rowSumNorm]
  have hrk : forwardEulerTableau.rkStep hf' K.coe_nonneg hθ hh0 = forwardEulerStep f h :=
    funext fun y ↦ by
      rw [forwardEulerTableau.rkStep_eq_explicitStep forwardEulerTableau_isExplicit hf' K.coe_nonneg
          hθ hh0 y,
        forwardEulerTableau.explicitStep_eq_add_smul, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, forwardEulerTableau_weights_apply, one_smul,
        forwardEulerTableau.explicitStages_zero, forwardEulerStep_apply]
  have hbound := NumericalAnalysis.RungeKutta.rk_global_error_orderOne_flowOfLipschitz
    forwardEulerTableau forwardEulerTableau_isOrderOne hf (ρSeq 0) x₀ hθ hh_pos hh0 hnT
    hflow_c2 hM₁ hM₂
  simpa [hiter n le_rfl, hrk, forwardEulerTableau_weightNorm, forwardEulerTableau_rowSumNorm]
    using hbound

/-- Second-order $O(h^2)$ global Frobenius-norm error bound for an exact low-rank LREI-RK2
(`heunTableau`) rollout along `TauCeti.flowOfLipschitz`. -/
theorem norm_lreiRKHeun_exact_rollout_sub_flowOfLipschitz_le
    {f : Matrix N N ℂ → Matrix N N ℂ} {K : NNReal} (hf : LipschitzWith K f)
    (hf_cd : ContDiff ℝ 3 f) {h₀ T M₂ M₃ h : ℝ} {n : ℕ}
    (ρSeq : ℕ → Matrix N N ℂ) (x₀ : Matrix N N ℂ)
    (VSeq : ℕ → Fin 2 → Matrix N r ℂ) (ZSeq WSeq : ℕ → Fin 2 → Matrix N r ℂ)
    (lamSeq : ℕ → r → ℝ)
    (hstep : ∀ k < n,
      ρSeq k = VSeq k 0 * diagonal (fun q ↦ (lamSeq k q : ℂ)) * (VSeq k 0)ᴴ ∧
      IsLowRankVelocityPair (f (ρSeq k)) (VSeq k 0) (ZSeq k 0) (WSeq k 0) ∧
      IsLowRankVelocityPair (f (ρSeq k + h • f (ρSeq k))) (VSeq k 1) (ZSeq k 1) (WSeq k 1) ∧
      ρSeq (k + 1) = lreiSymSum (lreiRKStepA (by decide) (lamSeq k) h heunTableau (VSeq k) (ZSeq k))
        (lreiRKStepB h heunTableau (WSeq k)) (VSeq k))
    (hM₂ : ∀ t ∈ Set.Icc 0 T,
      ‖iteratedDeriv 2 (fun s ↦ TauCeti.flowOfLipschitz f hf s x₀) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Set.Icc 0 T,
      ‖iteratedDeriv 3 (fun s ↦ TauCeti.flowOfLipschitz f hf s x₀) t‖ ≤ M₃)
    (hh : h ∈ Set.Ioc 0 h₀) (hnT : (n : ℝ) * h ≤ T) :
    let Λ : ℝ := (K : ℝ) + h₀ * (K : ℝ) ^ 2 / 2
    ‖ρSeq n - TauCeti.flowOfLipschitz f hf (n * h) x₀‖ ≤
      Real.exp (Λ * (n * h)) * ‖ρSeq 0 - x₀‖ +
        ((K : ℝ) * M₂ / 4 + M₃ / 12) * h ^ 2 * gronwallEnvelope Λ (n * h) := by
  have hiter : ∀ k ≤ n, ρSeq k = (heunStep f h)^[k] (ρSeq 0) := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rcases hstep k (Nat.lt_of_succ_le hk) with ⟨hρ, hv₀, hv₁, hnext⟩
      rw [Function.iterate_succ_apply', ← ih (Nat.le_of_succ_le hk), hnext,
        lreiSymSum_heunTableau_eq_heunStep (lamSeq k) h f (ρSeq k) (VSeq k) (ZSeq k) (WSeq k)
          hρ hv₀ hv₁]
  rw [hiter n le_rfl]
  exact norm_heunStep_iterate_sub_flowOfLipschitz_le hf hf_cd (ρSeq 0) x₀ hM₂ hM₃ hh hnT

/-- General $s$-stage LREI-RK global $O(h^p)$ Frobenius-norm convergence bound (covering
`ButcherTableau.kuttaRK3Tableau` and `classicRK4Tableau`) along any trajectory `y` obeying
single-step local truncation error `‖T.explicitStep f h (y (m * h)) - y ((m + 1) * h)‖ ≤
C_loc * h ^ (p + 1)`. -/
theorem norm_lreiRK_exact_rollout_sub_le {s p n : ℕ} (hs : 0 < s) (T : ButcherTableau s)
    {f : Matrix N N ℂ → Matrix N N ℂ} {y : ℝ → Matrix N N ℂ} {L h₀ h C_loc : ℝ}
    (ρSeq : ℕ → Matrix N N ℂ) (VSeq ZSeq WSeq : ℕ → Fin s → Matrix N r ℂ) (lamSeq : ℕ → r → ℝ)
    (hf : ∀ u v : Matrix N N ℂ, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hh : h ∈ Set.Ioc 0 h₀) (hC : 0 ≤ C_loc)
    (hstep : ∀ k < n,
      ρSeq k = VSeq k ⟨0, hs⟩ * diagonal (fun q ↦ (lamSeq k q : ℂ)) * (VSeq k ⟨0, hs⟩)ᴴ ∧
      (∀ ℓ : Fin s,
        IsLowRankVelocityPair (f (T.explicitStages f h (ρSeq k) ℓ))
          (VSeq k ℓ) (ZSeq k ℓ) (WSeq k ℓ)) ∧
      ρSeq (k + 1) = lreiSymSum (lreiRKStepA hs (lamSeq k) h T (VSeq k) (ZSeq k))
        (lreiRKStepB h T (WSeq k)) (VSeq k))
    (hloc : ∀ m < n,
      ‖T.explicitStep f h (y (m * h)) - y (((m : ℝ) + 1) * h)‖ ≤ C_loc * h ^ (p + 1)) :
    let Λ : ℝ := T.weightNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1)
    ‖ρSeq n - y (n * h)‖ ≤
      Real.exp (Λ * (n * h)) * ‖ρSeq 0 - y 0‖ + C_loc * h ^ p * gronwallEnvelope Λ (n * h) := by
  have hiter : ∀ k ≤ n, ρSeq k = (T.explicitStep f h)^[k] (ρSeq 0) := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rcases hstep k (Nat.lt_of_succ_le hk) with ⟨hρ, hvel, hnext⟩
      rw [Function.iterate_succ_apply', ← ih (Nat.le_of_succ_le hk), hnext,
        lreiSymSum_lreiRKStep_eq_explicitStep hs (lamSeq k) h T f (ρSeq k)
          (VSeq k) (ZSeq k) (WSeq k) hρ hvel]
  rw [hiter n le_rfl]
  exact NumericalAnalysis.RungeKutta.explicitRK_global_error_bound T (ρSeq 0) hf hL hh hC hloc
end ExplicitLREIRKFintype

/-! ### 3. Explicit Multi-Step LREI-AB Low-Rank Factor Expansion -/

/-- Low-rank right factor family $B_\ell = (h b_\ell) W_{\mathrm{hist},\ell}$ for an $m$-step
explicit Adams–Bashforth (LREI-AB) update. -/
noncomputable def lreiABStepB {N r : Type*} {m : ℕ}
    (bLag : Fin m → ℝ) (h : ℝ) (WHist : Fin m → Matrix N r ℂ) (ℓ : Fin m) : Matrix N r ℂ :=
  (h * bLag ℓ) • WHist ℓ
/-- Definitional formula for `lreiABStepB`. -/
lemma lreiABStepB_def {N r : Type*} {m : ℕ}
    (bLag : Fin m → ℝ) (h : ℝ) (WHist : Fin m → Matrix N r ℂ) (ℓ : Fin m) :
    lreiABStepB bLag h WHist ℓ = (h * bLag ℓ) • WHist ℓ := by rfl
@[simp, grind =]
lemma lreiABStepB_apply {N r : Type*} {m : ℕ}
    (bLag : Fin m → ℝ) (h : ℝ) (WHist : Fin m → Matrix N r ℂ) (ℓ : Fin m) (i : N) (q : r) :
    lreiABStepB bLag h WHist ℓ i q = (h * bLag ℓ) • WHist ℓ i q := by rfl

section ExplicitLREIABAlgebraic
variable {N r : Type*} [Fintype r] [DecidableEq r]

/-- Low-rank left factor family $A_\ell$ ($\ell \in \mathrm{Fin}\,m$) for an $m$-step explicit
Adams–Bashforth (LREI-AB) update, absorbing $V_{\mathrm{hist},0}\,\mathrm{diag}(\lambda_0)$ into
lag index $\ell = 0$. -/
noncomputable def lreiABStepA {m : ℕ} (hm : 0 < m) (lam₀ : r → ℝ) (bLag : Fin m → ℝ) (h : ℝ)
    (VHist ZHist : Fin m → Matrix N r ℂ) (ℓ : Fin m) : Matrix N r ℂ :=
  if ℓ.1 = 0 then
    VHist ⟨0, hm⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) + (h * bLag ⟨0, hm⟩) • ZHist ⟨0, hm⟩
  else (h * bLag ℓ) • ZHist ℓ
/-- Definitional formula for `lreiABStepA`. -/
lemma lreiABStepA_def {m : ℕ} (hm : 0 < m) (lam₀ : r → ℝ) (bLag : Fin m → ℝ) (h : ℝ)
    (VHist ZHist : Fin m → Matrix N r ℂ) (ℓ : Fin m) :
    lreiABStepA hm lam₀ bLag h VHist ZHist ℓ =
      if ℓ.1 = 0 then
        VHist ⟨0, hm⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) + (h * bLag ⟨0, hm⟩) • ZHist ⟨0, hm⟩
      else (h * bLag ℓ) • ZHist ℓ := by rfl
@[simp, grind =]
lemma lreiABStepA_zero {m : ℕ} (hm : 0 < m) (lam₀ : r → ℝ) (bLag : Fin m → ℝ) (h : ℝ)
    (VHist ZHist : Fin m → Matrix N r ℂ) :
    lreiABStepA hm lam₀ bLag h VHist ZHist ⟨0, hm⟩ =
      VHist ⟨0, hm⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) + (h * bLag ⟨0, hm⟩) • ZHist ⟨0, hm⟩ := by
  simp [lreiABStepA_def]
lemma lreiABStepA_of_ne_zero {m : ℕ} (hm : 0 < m) (lam₀ : r → ℝ) (bLag : Fin m → ℝ) (h : ℝ)
    (VHist ZHist : Fin m → Matrix N r ℂ) {ℓ : Fin m} (hℓ : ℓ.1 ≠ 0) :
    lreiABStepA hm lam₀ bLag h VHist ZHist ℓ = (h * bLag ℓ) • ZHist ℓ := by
  simp [lreiABStepA_def, hℓ]

/-- Exact algebraic equivalence between the low-rank LREI-AB symmetric sum and
`LinearMultistep.adamsBashforthStep`. -/
theorem lreiSymSum_lreiABStep {m : ℕ} (hm : 0 < m) (lam₀ : r → ℝ) (bLag : Fin m → ℝ) (h : ℝ)
    (VHist ZHist WHist : Fin m → Matrix N r ℂ) :
    lreiSymSum (lreiABStepA hm lam₀ bLag h VHist ZHist) (lreiABStepB bLag h WHist) VHist =
      LinearMultistep.adamsBashforthStep bLag h
        (VHist ⟨0, hm⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) * (VHist ⟨0, hm⟩)ᴴ)
        (fun ℓ ↦ ZHist ℓ * (VHist ℓ)ᴴ + VHist ℓ * (WHist ℓ)ᴴ) := by
  have hterm : ∀ ℓ : Fin m,
      lreiABStepA hm lam₀ bLag h VHist ZHist ℓ * (VHist ℓ)ᴴ +
          VHist ℓ * (lreiABStepB bLag h WHist ℓ)ᴴ =
        (if ℓ = ⟨0, hm⟩ then
          VHist ⟨0, hm⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) * (VHist ⟨0, hm⟩)ᴴ else 0) +
          (h * bLag ℓ) • (ZHist ℓ * (VHist ℓ)ᴴ + VHist ℓ * (WHist ℓ)ᴴ) := fun ℓ ↦ by
    by_cases hℓ : ℓ = ⟨0, hm⟩
    · subst hℓ
      rw [lreiABStepA_zero, lreiABStepB_def, ite_eq_left rfl, Matrix.add_mul, add_assoc,
        conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    · have hval : ℓ.1 ≠ 0 := fun hv ↦ hℓ (Fin.ext hv)
      rw [lreiABStepA_of_ne_zero hm lam₀ bLag h VHist ZHist hval, lreiABStepB_def,
        ite_eq_right hℓ, zero_add, conjTranspose_smul, star_trivial, Matrix.smul_mul,
        Matrix.mul_smul, ← smul_add]
  rw [lreiSymSum_def, Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (⟨0, hm⟩ : Fin m), ite_eq_left (Finset.mem_univ _),
    LinearMultistep.adamsBashforthStep_apply]

/-- Bridge identifying the low-rank LREI-AB symmetric sum with
`LinearMultistep.adamsBashforthStep bLag h ρCurr (fun ℓ ↦ f (ρHist ℓ))` when each history
velocity satisfies `IsLowRankVelocityPair`. -/
theorem lreiSymSum_lreiABStep_of_isLowRankVelocityPair {m : ℕ} (hm : 0 < m) (lam₀ : r → ℝ)
    (bLag : Fin m → ℝ) (h : ℝ) (f : Matrix N N ℂ → Matrix N N ℂ) (ρCurr : Matrix N N ℂ)
    (ρHist : Fin m → Matrix N N ℂ) (VHist ZHist WHist : Fin m → Matrix N r ℂ)
    (hCurr : ρCurr = VHist ⟨0, hm⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) * (VHist ⟨0, hm⟩)ᴴ)
    (hvel : ∀ ℓ : Fin m, IsLowRankVelocityPair (f (ρHist ℓ)) (VHist ℓ) (ZHist ℓ) (WHist ℓ)) :
    lreiSymSum (lreiABStepA hm lam₀ bLag h VHist ZHist) (lreiABStepB bLag h WHist) VHist =
      LinearMultistep.adamsBashforthStep bLag h ρCurr (fun ℓ ↦ f (ρHist ℓ)) := by
  rw [lreiSymSum_lreiABStep, ← hCurr]; congr 1; funext ℓ; exact (hvel ℓ).eq.symm

/-- Hermiticity preservation of the LREI-AB step matrix when every history velocity
$Z_{\mathrm{hist},\ell} V_{\mathrm{hist},\ell}^{\mathrm{H}} +
V_{\mathrm{hist},\ell} W_{\mathrm{hist},\ell}^{\mathrm{H}}$ is Hermitian. -/
theorem isHermitian_lreiSymSum_lreiABStep {m : ℕ} (hm : 0 < m) (lam₀ : r → ℝ) (bLag : Fin m → ℝ)
    (h : ℝ) {VHist ZHist WHist : Fin m → Matrix N r ℂ}
    (hHerm : ∀ ℓ : Fin m, (ZHist ℓ * (VHist ℓ)ᴴ + VHist ℓ * (WHist ℓ)ᴴ).IsHermitian) :
    (lreiSymSum (lreiABStepA hm lam₀ bLag h VHist ZHist) (lreiABStepB bLag h WHist)
      VHist).IsHermitian := by
  rw [lreiSymSum_lreiABStep, LinearMultistep.adamsBashforthStep_apply, IsHermitian,
    conjTranspose_add, (isHermitian_mul_diagonal_ofReal_conjTranspose lam₀ _).eq,
    conjTranspose_sum]
  congr 1
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [conjTranspose_smul, star_trivial, (hHerm ℓ).eq]
end ExplicitLREIABAlgebraic

section ExplicitLREIABFintype
variable {N r : Type*} [Fintype N] [Fintype r] [DecidableEq r]

/-- Matrix-free equivalence for `lreiABStepA` and `lreiABStepB`: `lreiMatVec` evaluates
`LinearMultistep.adamsBashforthStep` applied to any vector $x \in \mathbb{C}^N$. -/
theorem lreiMatVec_lreiABStep_eq_mulVec {m : ℕ} (hm : 0 < m) (lam₀ : r → ℝ) (bLag : Fin m → ℝ)
    (h : ℝ) (VHist ZHist WHist : Fin m → Matrix N r ℂ) (x : N → ℂ) :
    lreiMatVec (lreiABStepA hm lam₀ bLag h VHist ZHist) (lreiABStepB bLag h WHist) VHist x =
      LinearMultistep.adamsBashforthStep bLag h
        (VHist ⟨0, hm⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) * (VHist ⟨0, hm⟩)ᴴ)
        (fun ℓ ↦ ZHist ℓ * (VHist ℓ)ᴴ + VHist ℓ * (WHist ℓ)ᴴ) *ᵥ x := by
  rw [lreiMatVec_eq_mulVec, lreiSymSum_lreiABStep]

/-- Direct matrix-free `adamsBashforthStep` equivalence: when history velocities satisfy
`IsLowRankVelocityPair`, `lreiMatVec` on `lreiABStepA` and `lreiABStepB` evaluates
`LinearMultistep.adamsBashforthStep bLag h ρCurr (fun ℓ ↦ f (ρHist ℓ)) *ᵥ x`. -/
theorem lreiMatVec_lreiABStep_of_isLowRankVelocityPair_eq_mulVec {m : ℕ} (hm : 0 < m)
    (lam₀ : r → ℝ) (bLag : Fin m → ℝ) (h : ℝ) (f : Matrix N N ℂ → Matrix N N ℂ)
    (ρCurr : Matrix N N ℂ) (ρHist : Fin m → Matrix N N ℂ)
    (VHist ZHist WHist : Fin m → Matrix N r ℂ)
    (hCurr : ρCurr = VHist ⟨0, hm⟩ * diagonal (fun q ↦ (lam₀ q : ℂ)) * (VHist ⟨0, hm⟩)ᴴ)
    (hvel : ∀ ℓ : Fin m, IsLowRankVelocityPair (f (ρHist ℓ)) (VHist ℓ) (ZHist ℓ) (WHist ℓ))
    (x : N → ℂ) :
    lreiMatVec (lreiABStepA hm lam₀ bLag h VHist ZHist) (lreiABStepB bLag h WHist) VHist x =
      LinearMultistep.adamsBashforthStep bLag h ρCurr (fun ℓ ↦ f (ρHist ℓ)) *ᵥ x := by
  rw [lreiMatVec_eq_mulVec,
    lreiSymSum_lreiABStep_of_isLowRankVelocityPair hm lam₀ bLag h f ρCurr ρHist VHist ZHist WHist
      hCurr hvel]

/-- Rank bound $\le 2 m |r|$ for the $m$-step LREI-AB update matrix. -/
theorem rank_lreiSymSum_lreiABStep_le {m : ℕ} (hm : 0 < m) (lam₀ : r → ℝ) (bLag : Fin m → ℝ)
    (h : ℝ) (VHist ZHist WHist : Fin m → Matrix N r ℂ) :
    (lreiSymSum (lreiABStepA hm lam₀ bLag h VHist ZHist) (lreiABStepB bLag h WHist) VHist).rank ≤
      2 * m * Fintype.card r := by
  simpa using rank_lreiSymSum_le (lreiABStepA hm lam₀ bLag h VHist ZHist)
    (lreiABStepB bLag h WHist) VHist

/-- Global $O(h^p)$ Frobenius-norm convergence bound for an exact $m$-step low-rank LREI-AB
rollout (`m ≥ 1`, `p ≥ 1`). -/
theorem norm_lreiAB_exact_rollout_sub_le {m p KSteps : ℕ} (hm : 0 < m) (hp : 1 ≤ p)
    {bLag : Fin m → ℝ} (hcons : (LinearMultistep.adamsBashforth m bLag).IsConsistentOfOrder p)
    {f : Matrix N N ℂ → Matrix N N ℂ} {L : NNReal} (hf : LipschitzWith L f)
    {y : ℝ → Matrix N N ℂ} (hy : ContDiff ℝ (p + 1 : ℕ) y)
    {ρSeq : ℕ → Matrix N N ℂ} {h M_bound : ℝ} (hh : 0 < h)
    (VSeq : ℕ → Fin m → Matrix N r ℂ) (ZSeq WSeq : ℕ → Fin m → Matrix N r ℂ)
    (lamSeq : ℕ → r → ℝ)
    (hy_ode : ∀ s ∈ Set.Icc 0 (((KSteps + m - 1 : ℕ) : ℝ) * h), deriv y s = f (y s))
    (hy_bound : ∀ s ∈ Set.Icc 0 (((KSteps + m - 1 : ℕ) : ℝ) * h),
      ‖iteratedDeriv (p + 1) y s‖ ≤ M_bound)
    (hstep : ∀ n < KSteps,
      ρSeq (n + m - 1) =
        VSeq n ⟨0, hm⟩ * diagonal (fun q ↦ (lamSeq n q : ℂ)) * (VSeq n ⟨0, hm⟩)ᴴ ∧
      (∀ ℓ : Fin m, IsLowRankVelocityPair (f (ρSeq (n + m - 1 - ℓ.1)))
        (VSeq n ℓ) (ZSeq n ℓ) (WSeq n ℓ)) ∧
      ρSeq (n + m) = lreiSymSum (lreiABStepA hm (lamSeq n) bLag h (VSeq n) (ZSeq n))
        (lreiABStepB bLag h (WSeq n)) (VSeq n)) :
    let B : ℝ := ∑ ℓ : Fin m, |bLag ℓ|
    let Λ_star : ℝ := 2 * B * (L : ℝ)
    let C_loc : ℝ := M_bound * LinearMultistep.adamsBashforthDefectFactor bLag p
    ∀ n ≤ KSteps, ∀ j : Fin m,
      ‖ρSeq (n + (j : ℕ)) - y (((n + (j : ℕ) : ℕ) : ℝ) * h)‖ ≤
        Real.exp (Λ_star * (n : ℝ) * h) *
            ‖fun i : Fin m ↦ ρSeq (i : ℕ) - y ((i : ℝ) * h)‖ +
          2 * C_loc * h ^ p * gronwallEnvelope Λ_star ((n : ℝ) * h) := by
  refine LinearMultistep.adamsBashforth_global_error_bound hm hp hcons hf hy hh hy_ode hy_bound
    fun n hn ↦ ?_
  rcases hstep n hn with ⟨hCurr, hvel, hnext⟩
  rw [hnext, lreiSymSum_lreiABStep_of_isLowRankVelocityPair hm (lamSeq n) bLag h f
    (ρSeq (n + m - 1)) (fun ℓ ↦ ρSeq (n + m - 1 - ℓ.1)) (VSeq n) (ZSeq n) (WSeq n) hCurr hvel]
end ExplicitLREIABFintype

/-- Canonical consistency orders $1, 2, 3, 4$ of the explicit Adams–Bashforth schemes `ab1`, `ab2`,
`ab3`, and `ab4` used in LREI-AB. -/
theorem lreiAB_canonical_orders :
    LinearMultistep.ab1.IsConsistentOfOrder 1 ∧
      LinearMultistep.ab2.IsConsistentOfOrder 2 ∧
      LinearMultistep.ab3.IsConsistentOfOrder 3 ∧
      LinearMultistep.ab4.IsConsistentOfOrder 4 :=
  ⟨LinearMultistep.isConsistentOfOrder_ab1, LinearMultistep.isConsistentOfOrder_ab2,
    LinearMultistep.isConsistentOfOrder_ab3, LinearMultistep.isConsistentOfOrder_ab4⟩

/-- Exact consistency separation for 2-step LREI-AB weights: $(b_1, b_2) = (\frac{3}{2},
-\frac{1}{2})$ (`LinearMultistep.ab2`) is the unique order-2 2-step Adams–Bashforth weight vector,
whereas $(\frac{3}{2}, -\frac{3}{2})$ is inconsistent. -/
theorem lreiAB2_weights_consistent_and_typo_inconsistent :
    (∀ bLag : Fin 2 → ℝ,
      (LinearMultistep.adamsBashforth 2 bLag).IsConsistentOfOrder 2 ↔
        bLag 0 = 3 / 2 ∧ bLag 1 = -1 / 2) ∧
      ¬ (LinearMultistep.adamsBashforth 2 ![3 / 2, -3 / 2]).IsConsistent :=
  ⟨fun _ ↦ LinearMultistep.isConsistentOfOrder_two_adamsBashforth_two_iff,
    LinearMultistep.not_isConsistent_adamsBashforth_two_neg_three_halves.1⟩

end Papers.arxiv_2508_21200
