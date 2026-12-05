module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Optimization.Compression.TopK
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Problem Formulation, Contractive Compressors, and Core Protocol Structures

Core definitions, oracle assumptions, canonical compression operators, and algorithm/protocol state
structures for `arXiv:2505.06053v1` (*Safe-EF: Error Feedback for Nonsmooth Constrained
Optimization*):

1. **Distributed objective and constraint set**: `distAverage`, `feasibleSet`, and convexity.
2. **Convexity and bounded subgradient oracles**: `IsConvexSubgradOracle`,
   `HasBoundedSubgradOracle`, and `InProblemClassRM`.
3. **Contractive compression operators**: `IsContractiveCompressor`, `IsRandContractiveCompressor`,
   bridges to `Optimization.IsDetContractiveCompressor` and `Optimization.IsContractiveCompressor`,
   and the Young-perturbed contraction inequality (`IsContractiveCompressor.norm_add_sub_sq_le`).
4. **Coordinate-mask and Top-$K$ sparsification**: `coordMaskCompressor` and `topKCompressor`
   (defined via `Optimization.topKRankFin`), measurability (`measurable_topKCompressor`), and
   $(K/d)$-contractivity (`isContractiveCompressor_topKCompressor`).
5. **Algorithm state and compressed protocol structures**: `EF21State`, `SafeEFState`,
   `CompressedProtocolTrace`, `IsLiteralZeroRespecting`, `IsBroadcastZeroRespecting`, and
   `CausalSharedRandKProtocol`.

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Source correspondence

From `main.tex` (`arXiv:2505.06053v1`):

- `\label{eq:problem}`, `\label{eq:constraints}`: `distAverage`, `feasibleSet`.
- `\label{asmp:convexity}`, `\label{asmp:bounded_grad}`: `IsConvexSubgradOracle`,
  `HasBoundedSubgradOracle`, `InProblemClassRM`.
- `\label{def:contractive_comp}`, `\label{eq:contractive_comp}`: `IsContractiveCompressor`,
  `IsRandContractiveCompressor`, `topKCompressor`, `isContractiveCompressor_topKCompressor`.
- `\label{eq:EF21}`, `\label{alg:ef14}`: `EF21State`, `SafeEFState`.
- Appendix E.1–E.2: `CompressedProtocolTrace`, `IsLiteralZeroRespecting`,
  `IsBroadcastZeroRespecting`, `CausalSharedRandKProtocol`, `protocolTrace`.

## Formalization Notes

See `README.md#formalization-notes` for `IsLiteralZeroRespecting` vs.
`IsBroadcastZeroRespecting`.
-/

@[expose] public section

open Finset BigOperators Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2505_06053

/-! ### 1. Distributed problem and constraint feasible set -/

section DistributedProblem

variable {E : Type*}

/-- Distributed average $f(x) = \frac{1}{n} \sum_{i=1}^n f_i(x)$ across $n$ workers. -/
noncomputable def distAverage (n : ℕ) (f : Fin n → E → ℝ) (x : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i x

/-- Definitional unfolding of `distAverage`. -/
theorem distAverage_def (n : ℕ) (f : Fin n → E → ℝ) (x : E) :
    distAverage n f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := rfl

@[simp, grind =] theorem distAverage_apply (n : ℕ) (f : Fin n → E → ℝ) (x : E) :
    distAverage n f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := rfl

/-- In the identical-function regime $f_i = \varphi$ for all $i$ with $0 < n$, the distributed
average coincides with $\varphi$. -/
theorem distAverage_const {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ} (φ : E → ℝ)
    (hf : ∀ i : Fin n, f i = φ) (x : E) : distAverage n f x = φ x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [hf, hn0]

/-- If each local function $f_i$ is convex on $s$, then `distAverage n f` is convex on $s$. -/
theorem convexOn_distAverage [AddCommMonoid E] [Module ℝ E] {n : ℕ} {f : Fin n → E → ℝ}
    {s : Set E} (hs : Convex ℝ s) (hf : ∀ i : Fin n, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (distAverage n f) := by
  have hsum : ConvexOn ℝ s (fun x ↦ ∑ i : Fin n, f i x) := by
    induction n with
    | zero => simpa using convexOn_const (0 : ℝ) hs
    | succ m ih =>
      have h1 : ConvexOn ℝ s (fun x ↦ (∑ i : Fin m, f (Fin.castSucc i) x) + f (Fin.last m) x) :=
        (ih (fun i ↦ hf (Fin.castSucc i))).add (hf (Fin.last m))
      simpa [Fin.sum_univ_castSucc, add_comm] using h1
  exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Functional constraint feasible set $\mathcal{X} = \{x \in E \mid g(x) \le 0\}$ where
$g = \frac{1}{n} \sum_{i=1}^n g_i$ is the distributed average constraint function. -/
def feasibleSet (n : ℕ) (g : Fin n → E → ℝ) : Set E := {x : E | distAverage n g x ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def (n : ℕ) (g : Fin n → E → ℝ) :
    feasibleSet n g = {x : E | distAverage n g x ≤ 0} := rfl

@[simp, grind =] theorem mem_feasibleSet_iff {n : ℕ} {g : Fin n → E → ℝ} {x : E} :
    x ∈ feasibleSet n g ↔ distAverage n g x ≤ 0 := Iff.rfl

/-- If each local constraint function $g_i$ is convex on `Set.univ`, then `feasibleSet n g` is
convex. -/
theorem convex_feasibleSet [AddCommMonoid E] [Module ℝ E] {n : ℕ} {g : Fin n → E → ℝ}
    (hg : ∀ i : Fin n, ConvexOn ℝ Set.univ (g i)) : Convex ℝ (feasibleSet n g) := by
  simpa [feasibleSet_def] using (convexOn_distAverage convex_univ hg).convex_le 0

end DistributedProblem

/-! ### 2. Convexity and $M$-bounded subgradient oracle assumptions -/

section SubgradOracles

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order convexity and subgradient oracle condition: $f'(x) \in \partial f(x)$ for every
$x \in E$, i.e., $f(x) + \langle f'(x), y - x \rangle \le f(y)$ for all $x, y \in E$. -/
def IsConvexSubgradOracle (f : E → ℝ) (f' : E → E) : Prop :=
  ∀ x y : E, f x + ⟪f' x, y - x⟫_ℝ ≤ f y

/-- Definitional unfolding of `IsConvexSubgradOracle`. -/
theorem isConvexSubgradOracle_def (f : E → ℝ) (f' : E → E) :
    IsConvexSubgradOracle f f' = ∀ x y : E, f x + ⟪f' x, y - x⟫_ℝ ≤ f y := rfl

@[simp, grind =] theorem isConvexSubgradOracle_iff {f : E → ℝ} {f' : E → E} :
    IsConvexSubgradOracle f f' ↔ ∀ x y : E, f x + ⟪f' x, y - x⟫_ℝ ≤ f y := Iff.rfl

/-- `IsConvexSubgradOracle f f'` holds iff $f'(x)$ belongs to the global Hilbert subdifferential
`hilbertSubdiff f x` at every $x \in E$. -/
theorem isConvexSubgradOracle_iff_mem_hilbertSubdiff {f : E → ℝ} {f' : E → E} :
    IsConvexSubgradOracle f f' ↔ ∀ x : E, f' x ∈ hilbertSubdiff f x := by
  simp [isConvexSubgradOracle_iff, mem_hilbertSubdiff_iff]

/-- Every point query of a convex subgradient oracle belongs to `hilbertSubdiff f x`. -/
theorem IsConvexSubgradOracle.mem_hilbertSubdiff {f : E → ℝ} {f' : E → E}
    (h : IsConvexSubgradOracle f f') (x : E) : f' x ∈ hilbertSubdiff f x :=
  isConvexSubgradOracle_iff_mem_hilbertSubdiff.mp h x

/-- Rearranged subgradient inequality $f(x) - f(y) \le \langle f'(x), x - y \rangle$. -/
theorem IsConvexSubgradOracle.sub_le_inner {f : E → ℝ} {f' : E → E}
    (h : IsConvexSubgradOracle f f') (x y : E) : f x - f y ≤ ⟪f' x, x - y⟫_ℝ := by
  have hneg : ⟪f' x, y - x⟫_ℝ = -⟪f' x, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  linarith [h x y]

/-- Any function equipped with a global subgradient oracle is subdifferentiable on `Set.univ`. -/
theorem IsConvexSubgradOracle.isSubdifferentiableOn_univ {f : E → ℝ} {f' : E → E}
    (h : IsConvexSubgradOracle f f') : IsSubdifferentiableOn Set.univ f :=
  fun x _ ↦ ⟨f' x, h.mem_hilbertSubdiff x⟩

/-- Any function equipped with a global subgradient oracle is convex on `Set.univ`. -/
theorem IsConvexSubgradOracle.convexOn_univ {f : E → ℝ} {f' : E → E}
    (h : IsConvexSubgradOracle f f') : ConvexOn ℝ Set.univ f :=
  h.isSubdifferentiableOn_univ.convexOn convex_univ

/-- Averaging local convex subgradient oracles across $n$ workers yields a convex subgradient
oracle for `distAverage n f`. -/
theorem IsConvexSubgradOracle.distAverage {n : ℕ} {f : Fin n → E → ℝ} {f' : Fin n → E → E}
    (hf : ∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i)) :
    IsConvexSubgradOracle (distAverage n f)
      (fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, f' i x) := by
  intro x y
  simp only [distAverage_apply]
  rw [real_inner_smul_left, sum_inner, ← mul_add, ← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hf i x y)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

end SubgradOracles

section BoundedSubgradOracle

variable {E : Type*} [SeminormedAddCommGroup E]

/-- $M$-bounded subgradient oracle condition: $\|f'(x)\| \le M$ for all $x \in E$. -/
def HasBoundedSubgradOracle (M : ℝ) (f' : E → E) : Prop := ∀ x : E, ‖f' x‖ ≤ M

/-- Definitional unfolding of `HasBoundedSubgradOracle`. -/
theorem hasBoundedSubgradOracle_def (M : ℝ) (f' : E → E) :
    HasBoundedSubgradOracle M f' = ∀ x : E, ‖f' x‖ ≤ M := rfl

@[simp, grind =] theorem hasBoundedSubgradOracle_iff {M : ℝ} {f' : E → E} :
    HasBoundedSubgradOracle M f' ↔ ∀ x : E, ‖f' x‖ ≤ M := Iff.rfl

/-- On a nonempty space, any subgradient norm bound $M$ is nonnegative. -/
theorem HasBoundedSubgradOracle.nonneg [Nonempty E] {M : ℝ} {f' : E → E}
    (h : HasBoundedSubgradOracle M f') : 0 ≤ M :=
  let ⟨x⟩ := ‹Nonempty E›; (norm_nonneg (f' x)).trans (h x)

/-- If $0 < n$ and each local oracle $f'_i$ is $M$-bounded, then their average has norm at most
$M$. -/
theorem HasBoundedSubgradOracle.avg_norm_le [Module ℝ E] [NormSMulClass ℝ E] {n : ℕ} (hn : 0 < n)
    {M : ℝ} {f' : Fin n → E → E} (hf : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i)) (x : E) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, f' i x‖ ≤ M := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hsum : ‖∑ i : Fin n, f' i x‖ ≤ (n : ℝ) * M := by
    calc ‖∑ i : Fin n, f' i x‖
      _ ≤ ∑ i : Fin n, ‖f' i x‖ := norm_sum_le univ (fun i ↦ f' i x)
      _ ≤ ∑ _i : Fin n, M := sum_le_sum fun i _ ↦ hf i x
      _ = (n : ℝ) * M := by simp
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, f' i x‖
    _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * M) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    _ = M := inv_mul_cancel_left₀ hn_pos.ne' M

end BoundedSubgradOracle

section ProblemClass

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Membership of a distributed constrained problem instance $(f, g, f', g', x^0, x^*)$ in the
problem class $\mathcal{H}_{R, M}$: each $f_i, g_i$ has a convex $M$-bounded subgradient oracle
$f'_i, g'_i$, $x^*$ is an optimal feasible solution of `distAverage n f` over `feasibleSet n g`,
and $\|x^0 - x^*\| \le R$. -/
def InProblemClassRM (n : ℕ) (R M : ℝ) (f g : Fin n → E → ℝ) (f' g' : Fin n → E → E)
    (x0 xStar : E) : Prop :=
  (∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i)) ∧
  (∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i)) ∧
  (∀ i : Fin n, HasBoundedSubgradOracle M (f' i)) ∧
  (∀ i : Fin n, HasBoundedSubgradOracle M (g' i)) ∧
  xStar ∈ feasibleSet n g ∧
  (∀ x ∈ feasibleSet n g, distAverage n f xStar ≤ distAverage n f x) ∧
  ‖x0 - xStar‖ ≤ R

/-- Definitional unfolding of `InProblemClassRM`. -/
theorem inProblemClassRM_def (n : ℕ) (R M : ℝ) (f g : Fin n → E → ℝ) (f' g' : Fin n → E → E)
    (x0 xStar : E) :
    InProblemClassRM n R M f g f' g' x0 xStar =
      ((∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i)) ∧
      (∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i)) ∧
      (∀ i : Fin n, HasBoundedSubgradOracle M (f' i)) ∧
      (∀ i : Fin n, HasBoundedSubgradOracle M (g' i)) ∧
      xStar ∈ feasibleSet n g ∧
      (∀ x ∈ feasibleSet n g, distAverage n f xStar ≤ distAverage n f x) ∧
      ‖x0 - xStar‖ ≤ R) := rfl

@[simp, grind =] theorem inProblemClassRM_iff {n : ℕ} {R M : ℝ} {f g : Fin n → E → ℝ}
    {f' g' : Fin n → E → E} {x0 xStar : E} :
    InProblemClassRM n R M f g f' g' x0 xStar ↔
      (∀ i : Fin n, IsConvexSubgradOracle (f i) (f' i)) ∧
      (∀ i : Fin n, IsConvexSubgradOracle (g i) (g' i)) ∧
      (∀ i : Fin n, HasBoundedSubgradOracle M (f' i)) ∧
      (∀ i : Fin n, HasBoundedSubgradOracle M (g' i)) ∧
      xStar ∈ feasibleSet n g ∧
      (∀ x ∈ feasibleSet n g, distAverage n f xStar ≤ distAverage n f x) ∧
      ‖x0 - xStar‖ ≤ R := Iff.rfl

end ProblemClass

/-! ### 3. Contractive compression operators and `PaperLib` bridges -/

section ContractiveCompressors

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Deterministic $\delta$-contractive compression operator $\mathcal{C} : E \to E$ satisfying
$\delta \in (0, 1]$ and $\|\mathcal{C}(x) - x\|^2 \le (1 - \delta) \|x\|^2$ for all $x \in E$. -/
def IsContractiveCompressor (δ : ℝ) (C : E → E) : Prop :=
  δ ∈ Set.Ioc 0 1 ∧ ∀ x : E, ‖C x - x‖ ^ 2 ≤ (1 - δ) * ‖x‖ ^ 2

/-- Definitional unfolding of `IsContractiveCompressor`. -/
theorem isContractiveCompressor_def (δ : ℝ) (C : E → E) :
    IsContractiveCompressor δ C =
      (δ ∈ Set.Ioc 0 1 ∧ ∀ x : E, ‖C x - x‖ ^ 2 ≤ (1 - δ) * ‖x‖ ^ 2) := rfl

@[simp, grind =] theorem isContractiveCompressor_iff {δ : ℝ} {C : E → E} :
    IsContractiveCompressor δ C ↔
      δ ∈ Set.Ioc 0 1 ∧ ∀ x : E, ‖C x - x‖ ^ 2 ≤ (1 - δ) * ‖x‖ ^ 2 := Iff.rfl

/-- The contraction parameter $\delta$ of a contractive compressor is strictly positive. -/
theorem IsContractiveCompressor.delta_pos {δ : ℝ} {C : E → E}
    (h : IsContractiveCompressor δ C) : 0 < δ := h.1.1

/-- The contraction parameter $\delta$ of a contractive compressor is at most $1$. -/
theorem IsContractiveCompressor.delta_le_one {δ : ℝ} {C : E → E}
    (h : IsContractiveCompressor δ C) : δ ≤ 1 := h.1.2

/-- For any contractive compressor, $0 \le 1 - \delta$. -/
theorem IsContractiveCompressor.one_sub_delta_nonneg {δ : ℝ} {C : E → E}
    (h : IsContractiveCompressor δ C) : 0 ≤ 1 - δ := sub_nonneg.mpr h.1.2

/-- Pointwise squared-error contraction bound
$\|\mathcal{C}(x) - x\|^2 \le (1 - \delta) \|x\|^2$. -/
theorem IsContractiveCompressor.norm_sub_sq_le {δ : ℝ} {C : E → E}
    (h : IsContractiveCompressor δ C) (x : E) : ‖C x - x‖ ^ 2 ≤ (1 - δ) * ‖x‖ ^ 2 := h.2 x

/-- Symmetric pointwise squared-error contraction bound
$\|x - \mathcal{C}(x)\|^2 \le (1 - \delta) \|x\|^2$. -/
theorem IsContractiveCompressor.norm_self_sub_sq_le {δ : ℝ} {C : E → E}
    (h : IsContractiveCompressor δ C) (x : E) : ‖x - C x‖ ^ 2 ≤ (1 - δ) * ‖x‖ ^ 2 := by
  rw [norm_sub_rev]; exact h.2 x

/-- Every contractive compressor on a normed group maps $0$ to $0$. -/
theorem IsContractiveCompressor.map_zero {F : Type*} [NormedAddCommGroup F] {δ : ℝ} {C : F → F}
    (h : IsContractiveCompressor δ C) : C 0 = 0 := by
  have hle : ‖C 0‖ ^ 2 ≤ 0 := by simpa using h.2 0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

/-- The identity operator is a $1$-contractive compressor. -/
theorem isContractiveCompressor_id : IsContractiveCompressor 1 (id : E → E) :=
  ⟨⟨zero_lt_one, le_rfl⟩, fun x ↦ by simp⟩

/-- Young-perturbed contraction inequality for a $\delta$-contractive compressor $\mathcal{C}$:
$\|u + v - \mathcal{C}(u + v)\|^2 \le (1 - \delta / 2) \|u\|^2 +
  \frac{2(1 - \delta)}{\delta} \|v\|^2$. -/
theorem IsContractiveCompressor.norm_add_sub_sq_le {δ : ℝ} {C : E → E}
    (hC : IsContractiveCompressor δ C) (u v : E) :
    ‖u + v - C (u + v)‖ ^ 2 ≤ (1 - δ / 2) * ‖u‖ ^ 2 + (2 * (1 - δ) / δ) * ‖v‖ ^ 2 := by
  have hδ_pos : 0 < δ := hC.delta_pos
  have h1δ : 0 ≤ 1 - δ := hC.one_sub_delta_nonneg
  have hstep1 : ‖u + v - C (u + v)‖ ^ 2 ≤ (1 - δ) * ‖u + v‖ ^ 2 :=
    hC.norm_self_sub_sq_le (u + v)
  have htri : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]) (norm_add_le u v)
  have hstep2 : (1 - δ) * ‖u + v‖ ^ 2 ≤ (1 - δ) * (‖u‖ + ‖v‖) ^ 2 :=
    mul_le_mul_of_nonneg_left htri h1δ
  have hdiff :
      (1 - δ / 2) * ‖u‖ ^ 2 + (2 * (1 - δ) / δ) * ‖v‖ ^ 2 - (1 - δ) * (‖u‖ + ‖v‖) ^ 2 =
        ((δ * ‖u‖ - 2 * (1 - δ) * ‖v‖) ^ 2 + 2 * δ * (1 - δ) * ‖v‖ ^ 2) / (2 * δ) := by
    field_simp [hδ_pos.ne']; ring
  have hnonneg :
      0 ≤ ((δ * ‖u‖ - 2 * (1 - δ) * ‖v‖) ^ 2 + 2 * δ * (1 - δ) * ‖v‖ ^ 2) / (2 * δ) := by
    positivity
  linarith

/-- Randomized $\delta$-contractive compression operator $\mathcal{C} : \Omega \to E \to E$ on a
measure space $(\Omega, P)$: $\delta \in (0, 1]$ and for every $x \in E$,
$\omega \mapsto \|\mathcal{C}(\omega, x) - x\|^2$ is $P$-integrable with
$\int \|\mathcal{C}(\omega, x) - x\|^2 \, dP(\omega) \le (1 - \delta) \|x\|^2$. -/
def IsRandContractiveCompressor {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ) (C : Ω → E → E)
    (P : MeasureTheory.Measure Ω) : Prop :=
  δ ∈ Set.Ioc 0 1 ∧ ∀ x : E,
    MeasureTheory.Integrable (fun ω ↦ ‖C ω x - x‖ ^ 2) P ∧
      (∫ ω, ‖C ω x - x‖ ^ 2 ∂P) ≤ (1 - δ) * ‖x‖ ^ 2

/-- Definitional unfolding of `IsRandContractiveCompressor`. -/
theorem isRandContractiveCompressor_def {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ) (C : Ω → E → E)
    (P : MeasureTheory.Measure Ω) :
    IsRandContractiveCompressor δ C P =
      (δ ∈ Set.Ioc 0 1 ∧ ∀ x : E,
        MeasureTheory.Integrable (fun ω ↦ ‖C ω x - x‖ ^ 2) P ∧
          (∫ ω, ‖C ω x - x‖ ^ 2 ∂P) ≤ (1 - δ) * ‖x‖ ^ 2) := rfl

@[simp, grind =] theorem isRandContractiveCompressor_iff {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ}
    {C : Ω → E → E} {P : MeasureTheory.Measure Ω} :
    IsRandContractiveCompressor δ C P ↔
      δ ∈ Set.Ioc 0 1 ∧ ∀ x : E,
        MeasureTheory.Integrable (fun ω ↦ ‖C ω x - x‖ ^ 2) P ∧
          (∫ ω, ‖C ω x - x‖ ^ 2 ∂P) ≤ (1 - δ) * ‖x‖ ^ 2 := Iff.rfl

/-- Every deterministic $\delta$-contractive compressor induces a constant randomized
$\delta$-contractive compressor on any probability space $(\Omega, P)$. -/
theorem IsContractiveCompressor.isRandContractiveCompressor {Ω : Type*} [MeasurableSpace Ω]
    {δ : ℝ} {C : E → E} (hC : IsContractiveCompressor δ C) (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] :
    IsRandContractiveCompressor δ (fun _ ↦ C) P :=
  ⟨hC.1, fun x ↦ ⟨MeasureTheory.integrable_const _, by simpa using hC.2 x⟩⟩

end ContractiveCompressors

section CompressionBridges

/-- Bridge between paper `IsContractiveCompressor` and `Optimization.IsDetContractiveCompressor`.
-/
theorem isContractiveCompressor_iff_isDetContractiveCompressor {H : Type*}
    [NormedAddCommGroup H] {δ : ℝ} {C : H → H} :
    IsContractiveCompressor δ C ↔
      δ ∈ Set.Ioc 0 1 ∧ Optimization.IsDetContractiveCompressor C δ :=
  Iff.rfl

/-- Every paper `IsContractiveCompressor` satisfies `Optimization.IsDetContractiveCompressor`. -/
theorem IsContractiveCompressor.isDetContractiveCompressor {H : Type*} [NormedAddCommGroup H]
    {δ : ℝ} {C : H → H} (hC : IsContractiveCompressor δ C) :
    Optimization.IsDetContractiveCompressor C δ := hC.2

/-- Every canonical `Optimization.IsContractiveCompressor` on a finite measure space with
$\delta \in (0, 1]$ satisfies `IsRandContractiveCompressor`. -/
theorem isRandContractiveCompressor_of_optimization {Ω H : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure P] [NormedAddCommGroup H]
    {δ : ℝ} {C : Ω → H → H} (hδ : δ ∈ Set.Ioc 0 1)
    (hC : Optimization.IsContractiveCompressor C P δ) :
    IsRandContractiveCompressor δ C P := by
  refine ⟨hδ, fun x ↦ ⟨?_, hC.integral_norm_sub_sq_le x⟩⟩
  have hmem := hC.memLp_sub x
  exact (MeasureTheory.memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem

/-- Under a.e. strong measurability on a finite measure space, `IsRandContractiveCompressor` is
equivalent to $\delta \in (0, 1] \wedge \mathrm{Optimization.IsContractiveCompressor}$. -/
theorem isRandContractiveCompressor_iff_optimization {Ω H : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure P] [NormedAddCommGroup H]
    {δ : ℝ} {C : Ω → H → H}
    (hC_meas : ∀ x : H, MeasureTheory.AEStronglyMeasurable (fun ω ↦ C ω x) P) :
    IsRandContractiveCompressor δ C P ↔
      δ ∈ Set.Ioc 0 1 ∧ Optimization.IsContractiveCompressor C P δ := by
  refine ⟨fun ⟨hδ, h⟩ ↦ ⟨hδ, fun x ↦ ?_, fun x ↦ (h x).2⟩,
    fun ⟨hδ, h⟩ ↦ isRandContractiveCompressor_of_optimization hδ h⟩
  have hsub_meas : MeasureTheory.AEStronglyMeasurable (fun ω ↦ C ω x - x) P :=
    (hC_meas x).sub MeasureTheory.aestronglyMeasurable_const
  have hsub_mem : MeasureTheory.MemLp (fun ω ↦ C ω x - x) 2 P :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hsub_meas).mpr (h x).1
  simpa [Pi.add_def] using hsub_mem.add (MeasureTheory.memLp_const x)

end CompressionBridges

/-! ### 4. Coordinate-mask sparsification and Top-$K$ compressor via `Optimization.topKRankFin` -/

section TopKCompressor

/-- Coordinate-mask sparsifier on `EuclideanSpace ℝ (Fin d)` retaining coordinates in
$S \subseteq \mathrm{Fin}\, d$ and zeroing coordinates outside $S$. -/
def coordMaskCompressor {d : ℕ} (S : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ if j ∈ S then x j else 0)

/-- Definitional unfolding of `coordMaskCompressor`. -/
theorem coordMaskCompressor_def {d : ℕ} (S : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    coordMaskCompressor S x =
      (WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ if j ∈ S then x j else 0) := rfl

@[simp, grind =] theorem coordMaskCompressor_apply {d : ℕ} (S : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordMaskCompressor S x j = if j ∈ S then x j else 0 := rfl

/-- Squared Euclidean norm of `coordMaskCompressor S x`. -/
theorem norm_coordMaskCompressor_sq {d : ℕ} (S : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖coordMaskCompressor S x‖ ^ 2 = ∑ j ∈ S, (x j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ j : Fin d, ‖coordMaskCompressor S x j‖ ^ 2 = if j ∈ S then (x j) ^ 2 else 0 :=
    fun j ↦ by by_cases hj : j ∈ S <;> simp [hj, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

/-- Squared Euclidean compression error of `coordMaskCompressor S x`. -/
theorem norm_coordMaskCompressor_sub_self_sq {d : ℕ} (S : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖coordMaskCompressor S x - x‖ ^ 2 = ∑ j ∈ Sᶜ, (x j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm :
      ∀ j : Fin d, ‖(coordMaskCompressor S x - x) j‖ ^ 2 = if j ∈ Sᶜ then (x j) ^ 2 else 0 :=
    fun j ↦ by by_cases hj : j ∈ S <;> simp [hj, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

/-- Greedy Top-$K$ sparsification operator on `EuclideanSpace ℝ (Fin d)` retaining the $K$
coordinates of largest magnitude (breaking ties by smaller index via
`Optimization.topKRankFin`). -/
noncomputable def topKCompressor {d : ℕ} (K : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  coordMaskCompressor (Finset.univ.filter fun j : Fin d ↦ topKRankFin x j < K) x

/-- Definitional unfolding of `topKCompressor`. -/
theorem topKCompressor_def {d : ℕ} (K : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    topKCompressor K x =
      coordMaskCompressor (Finset.univ.filter fun j : Fin d ↦ topKRankFin x j < K) x := rfl

@[simp, grind =] theorem topKCompressor_apply {d K : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    topKCompressor K x j = if topKRankFin x j < K then x j else 0 := by
  simp [topKCompressor_def]

/-- Borel measurability of `topKCompressor` on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_topKCompressor {d K : ℕ} :
    Measurable (topKCompressor (d := d) K) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ ?_)
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | topKRankFin x j < K} :=
    measurableSet_Iio.preimage (measurable_topKRankFin j)
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      if j ∈ Finset.univ.filter (fun l : Fin d ↦ topKRankFin x l < K) then x j else 0) =
      fun x ↦ if topKRankFin x j < K then x j else 0 := by
    ext x; simp
  rw [heq]
  exact Measurable.ite hset (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable
    measurable_const

/-- On $\mathbb{R}^2$, whenever $|x_1| \le |x_0|$, the Top-$1$ compressor preserves coordinate $0$
and zeroes coordinate $1$. -/
theorem topKCompressor_one_fin_two_of_abs_le {x : EuclideanSpace ℝ (Fin 2)}
    (h : |x 1| ≤ |x 0|) :
    topKCompressor 1 x 0 = x 0 ∧ topKCompressor 1 x 1 = 0 := by
  have hrank0 : topKRankFin x 0 = 0 := by
    rw [topKRankFin_def, card_eq_zero, filter_eq_empty_iff]
    intro l _; fin_cases l
    · simp
    · simp only [not_or, not_lt, not_and]; exact ⟨h, fun _ ↦ by decide⟩
  have hrank1 : 1 ≤ topKRankFin x 1 := by
    rw [topKRankFin_def]
    refine one_le_card.mpr ⟨0, ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    exact (lt_or_eq_of_le h).elim Or.inl (fun heq ↦ Or.inr ⟨heq, by decide⟩)
  exact ⟨by simp [hrank0], by simp [not_lt.mpr hrank1]⟩

/-- On $\mathbb{R}^2$, whenever $|x_0| < |x_1|$, the Top-$1$ compressor zeroes coordinate $0$ and
retains coordinate $1$. -/
theorem topKCompressor_one_fin_two_of_abs_lt {x : EuclideanSpace ℝ (Fin 2)}
    (h : |x 0| < |x 1|) :
    topKCompressor 1 x 0 = 0 ∧ topKCompressor 1 x 1 = x 1 := by
  have hrank1 : topKRankFin x 1 = 0 := by
    rw [topKRankFin_def, card_eq_zero, filter_eq_empty_iff]
    intro l _; fin_cases l
    · simp only [not_or, not_lt, not_and]; exact ⟨h.le, fun heq ↦ (h.ne heq.symm).elim⟩
    · simp
  have hrank0 : 1 ≤ topKRankFin x 0 := by
    rw [topKRankFin_def]
    refine one_le_card.mpr ⟨1, ?_⟩
    simp only [mem_filter, mem_univ, true_and]; exact Or.inl h
  exact ⟨by simp [not_lt.mpr hrank0], by simp [hrank1]⟩

/-- For $1 \le K \le d$, the greedy Top-$K$ compressor `topKCompressor K` on
`EuclideanSpace ℝ (Fin d)` is $(K / d)$-contractive. -/
theorem isContractiveCompressor_topKCompressor {d K : ℕ} (hK : 1 ≤ K) (hKd : K ≤ d) :
    IsContractiveCompressor ((K : ℝ) / (d : ℝ)) (topKCompressor (d := d) K) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hK.trans hKd))
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK)
  refine ⟨⟨div_pos hK_pos hd_pos, (div_le_one hd_pos).mpr (Nat.cast_le.mpr hKd)⟩, fun x ↦ ?_⟩
  set S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ topKRankFin x j < K
  have hcardS : #S = K := by
    rw [← card_image_of_injective S (topKRankFin_injective x)]
    have himg : image (topKRankFin x) S = range K := by
      ext m
      simp only [S, mem_image, mem_filter, mem_univ, true_and, mem_range]
      refine ⟨fun ⟨_, hj, hmj⟩ ↦ hmj ▸ hj, fun hm ↦ ?_⟩
      obtain ⟨j, hj⟩ := exists_topKRankFin_eq x (hm.trans_le hKd)
      exact ⟨j, hj.symm ▸ hm, hj⟩
    rw [himg, card_range]
  have hcardSc : #Sᶜ = d - K := by rw [card_compl, Fintype.card_fin, hcardS]
  have hsq_le : ∀ i ∈ S, ∀ j ∈ Sᶜ, (x j) ^ 2 ≤ (x i) ^ 2 := fun i hi j hj ↦ by
    have hi_lt : topKRankFin x i < K := (mem_filter.mp hi).2
    have hj_ge : K ≤ topKRankFin x j := not_lt.mp (by simpa [S, mem_compl] using hj)
    have habs : |x j| ≤ |x i| := le_abs_of_topKRankFin_lt x (hi_lt.trans_le hj_ge)
    simpa only [sq_abs] using sq_le_sq.mpr habs
  have hcross :
      (K : ℝ) * ∑ j ∈ Sᶜ, (x j) ^ 2 ≤ ((d : ℝ) - (K : ℝ)) * ∑ i ∈ S, (x i) ^ 2 := by
    have h1 : ∑ i ∈ S, ∑ j ∈ Sᶜ, (x j) ^ 2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, (x i) ^ 2 :=
      sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ hsq_le i hi j hj
    have h2 : ∑ i ∈ S, ∑ j ∈ Sᶜ, (x j) ^ 2 = (K : ℝ) * ∑ j ∈ Sᶜ, (x j) ^ 2 := by
      rw [sum_const, hcardS, nsmul_eq_mul]
    have h3 : ∑ i ∈ S, ∑ j ∈ Sᶜ, (x i) ^ 2 = ((d : ℝ) - (K : ℝ)) * ∑ i ∈ S, (x i) ^ 2 := by
      have hinner : ∀ i ∈ S, ∑ _j ∈ Sᶜ, (x i) ^ 2 = ((d : ℝ) - (K : ℝ)) * (x i) ^ 2 := fun i _ ↦ by
        rw [sum_const, hcardSc, nsmul_eq_mul, Nat.cast_sub hKd]
      rw [sum_congr rfl hinner, ← mul_sum]
    linarith
  have hnorm_split : ‖x‖ ^ 2 = (∑ i ∈ S, (x i) ^ 2) + ∑ j ∈ Sᶜ, (x j) ^ 2 := by
    rw [← norm_coordMaskCompressor_sq S x, ← norm_coordMaskCompressor_sub_self_sq S x,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ S <;> simp [hj]
  have herr : ‖topKCompressor K x - x‖ ^ 2 = ∑ j ∈ Sᶜ, (x j) ^ 2 := by
    rw [topKCompressor_def, norm_coordMaskCompressor_sub_self_sq]
  rw [herr, hnorm_split,
    show (1 - (K : ℝ) / (d : ℝ)) * ((∑ i ∈ S, (x i) ^ 2) + ∑ j ∈ Sᶜ, (x j) ^ 2) =
      (((d : ℝ) - (K : ℝ)) * ((∑ i ∈ S, (x i) ^ 2) + ∑ j ∈ Sᶜ, (x j) ^ 2)) / (d : ℝ) by
      field_simp [hd_pos.ne'],
    le_div_iff₀ hd_pos]
  linarith

end TopKCompressor

/-! ### 5. Algorithm states and compressed zero-respecting protocol structures -/

section CoreStructures

/-- Joint primal model and local gradient-estimator state $(x^t, (v_i^t)_{i=1}^n)$ of `EF21`. -/
@[ext]
structure EF21State (n : ℕ) (E : Type*) where
  /-- Current model parameter $x^t \in E$. -/
  x : E
  /-- Worker gradient estimators $v_i^t \in E$ for $i \in \mathrm{Fin}\, n$. -/
  v : Fin n → E

/-- State $(x^t, w^t, (e_i^t)_{i=1}^n)$ of `Safe-EF` with bidirectional compression, consisting of
the broadcast model $x^t$, the server auxiliary model $w^t$, and the worker error memories
$e_i^t$. -/
@[ext]
structure SafeEFState (n : ℕ) (E : Type*) where
  /-- Current broadcast worker model $x^t \in E$. -/
  x : E
  /-- Current server model $w^t \in E$. -/
  w : E
  /-- Local error feedback memories $e_i^t \in E$ for $i \in \mathrm{Fin}\, n$. -/
  e : Fin n → E

/-- Execution trace of a centralized synchronous distributed first-order algorithm with
unidirectional compression over `T` rounds on `n` workers in `EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure CompressedProtocolTrace (n d T : ℕ) where
  /-- Subgradient oracle query points $y_i^t$ of worker $i$ at round $t$. -/
  y : Fin n → ℕ → EuclideanSpace ℝ (Fin d)
  /-- Function-value oracle query points $z_i^t$ of worker $i$ at round $t$. -/
  z : Fin n → ℕ → EuclideanSpace ℝ (Fin d)
  /-- Local worker models $x_i^t$ at worker $i$ after `t` rounds. -/
  x : Fin n → ℕ → EuclideanSpace ℝ (Fin d)
  /-- Pre-compression messages $\mathcal{V}_{w_i \to s}^t$ prepared by worker $i$ in round $t$. -/
  preMsgs : Fin n → ℕ → Finset (EuclideanSpace ℝ (Fin d))
  /-- Compressed messages $\mathcal{V}_{w_i \to s}^{t,\star}$ sent by worker $i$ in round $t$. -/
  compMsgs : Fin n → ℕ → Finset (EuclideanSpace ℝ (Fin d))
  /-- Round-dependent worker-to-server compression operators $\mathcal{C}_{t, i}$. -/
  compressors : ℕ → Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Compressed messages are the images of `preMsgs i t` under `compressors t i`. -/
  compMsgs_mem_iff : ∀ i t v, v ∈ compMsgs i t ↔ ∃ w ∈ preMsgs i t, compressors t i w = v
  /-- Broadcast messages $\mathcal{V}_{s \to w}^t$ sent by the server in round $t$. -/
  bcasts : ℕ → Finset (EuclideanSpace ℝ (Fin d))
  /-- Final algorithm output $\hat{x}^T$ after `T` rounds. -/
  output : EuclideanSpace ℝ (Fin d)
  /-- The output lies in the span of local worker models across rounds `0 ≤ s ≤ T`. -/
  output_mem_span :
    output ∈ Submodule.span ℝ
      {v : EuclideanSpace ℝ (Fin d) | ∃ (i : Fin n) (s : ℕ), s ≤ T ∧ v = x i s}

/-- Characterization of `CompressedProtocolTrace.compMsgs` as `Finset.image` of `preMsgs`. -/
theorem CompressedProtocolTrace.compMsgs_eq {n d T : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (tr : CompressedProtocolTrace n d T) (i : Fin n) (t : ℕ) :
    tr.compMsgs i t = (tr.preMsgs i t).image (tr.compressors t i) := by
  ext v; simp [Finset.mem_image, tr.compMsgs_mem_iff]

/-- Literal 4-clause zero-respecting property (Appendix E.1 of `arXiv:2505.06053v1`, lines
1538–1579) in 0-indexed rounds `0 ≤ t < T` from `x^0 = 0`, relative to oracles `f', g'`. -/
structure IsLiteralZeroRespecting {n d T : ℕ}
    (f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tr : CompressedProtocolTrace n d T) : Prop where
  /-- All workers initialize at $x_i^0 = 0$. -/
  init_zero : ∀ i : Fin n, tr.x i 0 = 0
  /-- Query `y i t` only has nonzero coordinates from prior rounds `r < t`. -/
  query_support : ∀ t < T, ∀ i : Fin n, ∀ j : Fin d, tr.y i t j ≠ 0 →
    (∃ s < t, tr.x i s j ≠ 0) ∨ (∃ s < t, f' i (tr.y i s) j ≠ 0 ∨ g' i (tr.y i s) j ≠ 0) ∨
    (∃ r < t, ∃ v ∈ tr.bcasts r, v j ≠ 0) ∨ (∃ r < t, ∃ v ∈ tr.preMsgs i r, v j ≠ 0) ∨
    (∃ r < t, ∃ v ∈ tr.compMsgs i r, v j ≠ 0)
  /-- Updated model `x i (t + 1)` only has nonzero coordinates from rounds `≤ t`. -/
  model_support : ∀ t < T, ∀ i : Fin n, ∀ j : Fin d, tr.x i (t + 1) j ≠ 0 →
    (∃ s ≤ t, tr.x i s j ≠ 0) ∨ (∃ s ≤ t, f' i (tr.y i s) j ≠ 0 ∨ g' i (tr.y i s) j ≠ 0) ∨
    (∃ r ≤ t, ∃ v ∈ tr.bcasts r, v j ≠ 0) ∨ (∃ r ≤ t, ∃ v ∈ tr.preMsgs i r, v j ≠ 0) ∨
    (∃ r ≤ t, ∃ v ∈ tr.compMsgs i r, v j ≠ 0)
  /-- Pre-messages `preMsgs i t` only use coords from models/grads ≤ `t` or prior msgs. -/
  preMsg_support : ∀ t < T, ∀ i : Fin n, ∀ v ∈ tr.preMsgs i t, ∀ j : Fin d, v j ≠ 0 →
    (∃ s ≤ t, tr.x i s j ≠ 0) ∨ (∃ s ≤ t, f' i (tr.y i s) j ≠ 0 ∨ g' i (tr.y i s) j ≠ 0) ∨
    (∃ r < t, ∃ w ∈ tr.bcasts r, w j ≠ 0) ∨ (∃ r < t, ∃ w ∈ tr.preMsgs i r, w j ≠ 0) ∨
    (∃ r < t, ∃ w ∈ tr.compMsgs i r, w j ≠ 0)
  /-- Server broadcasts `bcasts t` only use coords from compressed messages up to `t`. -/
  bcast_support : ∀ t < T, ∀ v ∈ tr.bcasts t, ∀ j : Fin d,
    v j ≠ 0 → ∃ s ≤ t, ∃ i : Fin n, ∃ w ∈ tr.compMsgs i s, w j ≠ 0

/-- Equivalence between `IsLiteralZeroRespecting` and its explicit conjunction of clauses. -/
theorem isLiteralZeroRespecting_iff {n d T : ℕ}
    {f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {tr : CompressedProtocolTrace n d T} :
    IsLiteralZeroRespecting f' g' tr ↔
      (∀ i : Fin n, tr.x i 0 = 0) ∧
      (∀ t < T, ∀ i : Fin n, ∀ j : Fin d, tr.y i t j ≠ 0 →
        (∃ s < t, tr.x i s j ≠ 0) ∨ (∃ s < t, f' i (tr.y i s) j ≠ 0 ∨ g' i (tr.y i s) j ≠ 0) ∨
        (∃ r < t, ∃ v ∈ tr.bcasts r, v j ≠ 0) ∨ (∃ r < t, ∃ v ∈ tr.preMsgs i r, v j ≠ 0) ∨
        (∃ r < t, ∃ v ∈ tr.compMsgs i r, v j ≠ 0)) ∧
      (∀ t < T, ∀ i : Fin n, ∀ j : Fin d, tr.x i (t + 1) j ≠ 0 →
        (∃ s ≤ t, tr.x i s j ≠ 0) ∨ (∃ s ≤ t, f' i (tr.y i s) j ≠ 0 ∨ g' i (tr.y i s) j ≠ 0) ∨
        (∃ r ≤ t, ∃ v ∈ tr.bcasts r, v j ≠ 0) ∨ (∃ r ≤ t, ∃ v ∈ tr.preMsgs i r, v j ≠ 0) ∨
        (∃ r ≤ t, ∃ v ∈ tr.compMsgs i r, v j ≠ 0)) ∧
      (∀ t < T, ∀ i : Fin n, ∀ v ∈ tr.preMsgs i t, ∀ j : Fin d, v j ≠ 0 →
        (∃ s ≤ t, tr.x i s j ≠ 0) ∨ (∃ s ≤ t, f' i (tr.y i s) j ≠ 0 ∨ g' i (tr.y i s) j ≠ 0) ∨
        (∃ r < t, ∃ w ∈ tr.bcasts r, w j ≠ 0) ∨ (∃ r < t, ∃ w ∈ tr.preMsgs i r, w j ≠ 0) ∨
        (∃ r < t, ∃ w ∈ tr.compMsgs i r, w j ≠ 0)) ∧
      (∀ t < T, ∀ v ∈ tr.bcasts t, ∀ j : Fin d, v j ≠ 0 →
        ∃ s ≤ t, ∃ i : Fin n, ∃ w ∈ tr.compMsgs i s, w j ≠ 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h0, h1, h2, h3, h4⟩ ↦ ⟨h0, h1, h2, h3, h4⟩⟩

/-- Broadcast-coupled zero-respecting property (Step 3 and Lemma E.2 of `arXiv:2505.06053v1`,
lines 1648–1659 and 1709–1713): query points `y i t` depend only on prior broadcasts or
compressed messages (`r < t`), ensuring support progression is bottlenecked by compression. -/
structure IsBroadcastZeroRespecting {n d T : ℕ}
    (f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tr : CompressedProtocolTrace n d T) : Prop where
  /-- All workers initialize at $x_i^0 = 0$. -/
  init_zero : ∀ i : Fin n, tr.x i 0 = 0
  /-- Query `y i t` only uses coords from prior broadcasts or compressed messages (`r < t`). -/
  query_support : ∀ t < T, ∀ i : Fin n, ∀ j : Fin d, tr.y i t j ≠ 0 →
    (∃ r < t, ∃ v ∈ tr.bcasts r, v j ≠ 0) ∨ (∃ r < t, ∃ v ∈ tr.compMsgs i r, v j ≠ 0)
  /-- Model `x i (t + 1)` only uses coords from broadcasts/compMsgs (`≤ t`) or subgrads. -/
  model_support : ∀ t < T, ∀ i : Fin n, ∀ j : Fin d, tr.x i (t + 1) j ≠ 0 →
    (∃ r ≤ t, ∃ v ∈ tr.bcasts r, v j ≠ 0) ∨ (∃ r ≤ t, ∃ v ∈ tr.compMsgs i r, v j ≠ 0) ∨
    (∃ s ≤ t, f' i (tr.y i s) j ≠ 0 ∨ g' i (tr.y i s) j ≠ 0)
  /-- Pre-message `preMsgs i t` only uses coords from prior bcasts/compMsgs or subgrads. -/
  preMsg_support : ∀ t < T, ∀ i : Fin n, ∀ v ∈ tr.preMsgs i t, ∀ j : Fin d, v j ≠ 0 →
    (∃ r < t, ∃ w ∈ tr.bcasts r, w j ≠ 0) ∨ (∃ r < t, ∃ w ∈ tr.compMsgs i r, w j ≠ 0) ∨
    (∃ s ≤ t, f' i (tr.y i s) j ≠ 0 ∨ g' i (tr.y i s) j ≠ 0)
  /-- Server broadcasts `bcasts t` only use coords from compressed messages up to `t`. -/
  bcast_support : ∀ t < T, ∀ v ∈ tr.bcasts t, ∀ j : Fin d,
    v j ≠ 0 → ∃ s ≤ t, ∃ i : Fin n, ∃ w ∈ tr.compMsgs i s, w j ≠ 0

/-- Equivalence between `IsBroadcastZeroRespecting` and its explicit conjunction of clauses. -/
theorem isBroadcastZeroRespecting_iff {n d T : ℕ}
    {f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {tr : CompressedProtocolTrace n d T} :
    IsBroadcastZeroRespecting f' g' tr ↔
      (∀ i : Fin n, tr.x i 0 = 0) ∧
      (∀ t < T, ∀ i : Fin n, ∀ j : Fin d, tr.y i t j ≠ 0 →
        (∃ r < t, ∃ v ∈ tr.bcasts r, v j ≠ 0) ∨ (∃ r < t, ∃ v ∈ tr.compMsgs i r, v j ≠ 0)) ∧
      (∀ t < T, ∀ i : Fin n, ∀ j : Fin d, tr.x i (t + 1) j ≠ 0 →
        (∃ r ≤ t, ∃ v ∈ tr.bcasts r, v j ≠ 0) ∨ (∃ r ≤ t, ∃ v ∈ tr.compMsgs i r, v j ≠ 0) ∨
        (∃ s ≤ t, f' i (tr.y i s) j ≠ 0 ∨ g' i (tr.y i s) j ≠ 0)) ∧
      (∀ t < T, ∀ i : Fin n, ∀ v ∈ tr.preMsgs i t, ∀ j : Fin d, v j ≠ 0 →
        (∃ r < t, ∃ w ∈ tr.bcasts r, w j ≠ 0) ∨ (∃ r < t, ∃ w ∈ tr.compMsgs i r, w j ≠ 0) ∨
        (∃ s ≤ t, f' i (tr.y i s) j ≠ 0 ∨ g' i (tr.y i s) j ≠ 0)) ∧
      (∀ t < T, ∀ v ∈ tr.bcasts t, ∀ j : Fin d, v j ≠ 0 →
        ∃ s ≤ t, ∃ i : Fin n, ∃ w ∈ tr.compMsgs i s, w j ≠ 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h0, h1, h2, h3, h4⟩ ↦ ⟨h0, h1, h2, h3, h4⟩⟩

/-- Every broadcast-coupled zero-respecting trace satisfies `IsLiteralZeroRespecting`. -/
theorem IsBroadcastZeroRespecting.isLiteralZeroRespecting {n d T : ℕ}
    {f' g' : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {tr : CompressedProtocolTrace n d T} (h : IsBroadcastZeroRespecting f' g' tr) :
    IsLiteralZeroRespecting f' g' tr :=
  ⟨h.init_zero,
   fun t ht i j hj ↦ (h.query_support t ht i j hj).elim
     (fun hb ↦ Or.inr (Or.inr (Or.inl hb))) (fun hc ↦ Or.inr (Or.inr (Or.inr (Or.inr hc)))),
   fun t ht i j hj ↦ (h.model_support t ht i j hj).elim (fun hb ↦ Or.inr (Or.inr (Or.inl hb)))
     (Or.elim · (fun hc ↦ Or.inr (Or.inr (Or.inr (Or.inr hc)))) (fun hg ↦ Or.inr (Or.inl hg))),
   fun t ht i v hv j hj ↦ (h.preMsg_support t ht i v hv j hj).elim
     (fun hb ↦ Or.inr (Or.inr (Or.inl hb)))
     (Or.elim · (fun hc ↦ Or.inr (Or.inr (Or.inr (Or.inr hc)))) (fun hg ↦ Or.inr (Or.inl hg))),
   h.bcast_support⟩

/-- A causal interactive unidirectional compressed protocol using shared Rand-`K` masks across
`T` rounds: round-`t` query points and pre-messages depend only on `(ω 0, ..., ω (t - 1))`,
round-`t` compressors are `coordMaskCompressor (ω t)`, and server broadcasts / updated models
depend only on `(ω 0, ..., ω t)`. -/
structure CausalSharedRandKProtocol (n d T : ℕ) where
  /-- Execution trace generated by realization `ω : Fin T → Finset (Fin d)`. -/
  trace : (Fin T → Finset (Fin d)) → CompressedProtocolTrace n d T
  /-- Each worker `i` in round `t < T` uses the shared mask compressor `ω ⟨t, ht⟩`. -/
  compressors_eq : ∀ ω (t : ℕ) (ht : t < T) (i : Fin n),
    (trace ω).compressors t i = coordMaskCompressor (ω ⟨t, ht⟩)
  /-- Round-0 models are deterministic. -/
  x_zero_causal : ∀ ω₁ ω₂ (i : Fin n), (trace ω₁).x i 0 = (trace ω₂).x i 0
  /-- Subgradient query points `y i t` depend only on masks from rounds `< t`. -/
  y_causal : ∀ ⦃ω₁ ω₂ : Fin T → Finset (Fin d)⦄ ⦃t : ℕ⦄ (ht : t < T),
    (∀ (s : ℕ) (hs : s < t), ω₁ ⟨s, hs.trans ht⟩ = ω₂ ⟨s, hs.trans ht⟩) →
    ∀ i : Fin n, (trace ω₁).y i t = (trace ω₂).y i t
  /-- Function-value query points `z i t` depend only on masks from rounds `< t`. -/
  z_causal : ∀ ⦃ω₁ ω₂ : Fin T → Finset (Fin d)⦄ ⦃t : ℕ⦄ (ht : t < T),
    (∀ (s : ℕ) (hs : s < t), ω₁ ⟨s, hs.trans ht⟩ = ω₂ ⟨s, hs.trans ht⟩) →
    ∀ i : Fin n, (trace ω₁).z i t = (trace ω₂).z i t
  /-- Pre-compression messages `preMsgs i t` depend only on masks from rounds `< t`. -/
  preMsgs_causal : ∀ ⦃ω₁ ω₂ : Fin T → Finset (Fin d)⦄ ⦃t : ℕ⦄ (ht : t < T),
    (∀ (s : ℕ) (hs : s < t), ω₁ ⟨s, hs.trans ht⟩ = ω₂ ⟨s, hs.trans ht⟩) →
    ∀ i : Fin n, (trace ω₁).preMsgs i t = (trace ω₂).preMsgs i t
  /-- Server broadcasts `bcasts t` depend only on masks from rounds `≤ t`. -/
  bcasts_causal : ∀ ⦃ω₁ ω₂ : Fin T → Finset (Fin d)⦄ ⦃t : ℕ⦄ (ht : t < T),
    (∀ (s : ℕ) (hs : s ≤ t), ω₁ ⟨s, lt_of_le_of_lt hs ht⟩ = ω₂ ⟨s, lt_of_le_of_lt hs ht⟩) →
    (trace ω₁).bcasts t = (trace ω₂).bcasts t
  /-- Updated models `x i (t + 1)` depend only on masks from rounds `≤ t`. -/
  x_succ_causal : ∀ ⦃ω₁ ω₂ : Fin T → Finset (Fin d)⦄ ⦃t : ℕ⦄ (ht : t < T),
    (∀ (s : ℕ) (hs : s ≤ t), ω₁ ⟨s, lt_of_le_of_lt hs ht⟩ = ω₂ ⟨s, lt_of_le_of_lt hs ht⟩) →
    ∀ i : Fin n, (trace ω₁).x i (t + 1) = (trace ω₂).x i (t + 1)

/-- Execution trace `protocolTrace τ ω` of a causal shared Rand-`K` protocol `τ` on `ω`. -/
def protocolTrace {n d T : ℕ} (τ : CausalSharedRandKProtocol n d T)
    (ω : Fin T → Finset (Fin d)) : CompressedProtocolTrace n d T :=
  τ.trace ω

/-- Definitional unfolding of `protocolTrace`. -/
theorem protocolTrace_def {n d T : ℕ} (τ : CausalSharedRandKProtocol n d T)
    (ω : Fin T → Finset (Fin d)) : protocolTrace τ ω = τ.trace ω := rfl

end CoreStructures

end Papers.arxiv_2505_06053
