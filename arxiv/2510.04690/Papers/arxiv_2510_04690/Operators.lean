module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, Ryszard Szwarc,
   "Indeterminate Jacobi operators II", arXiv:2510.04690, https://arxiv.org/abs/2510.04690v2, DOI:
   https://doi.org/10.1007/s43036-026-00537-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04690.Approximants
public import PaperLib.Analysis.UnboundedOperator.Deficiency
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Cayley
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Closed Jacobi Operator, Conjugation Invariance, and Determinacy Criterion

This module formalizes the unbounded Hilbert-space operator framework for half-line Jacobi
matrices from Section 1 of `arXiv:2510.04690` (`besz10.tex`):

1. The closed symmetric Jacobi operator `jacobiClosure a b` ($T = \overline{(J, \mathcal{F})}$),
   the approximating-sequence characterization of its domain and action, conjugation invariance
   $T \overline{c} = \overline{Tc}$, and the adjoint identities $T^* = J_{\max}$ and $T^{**} = T$.
2. Determinacy (`IsDeterminate`) and indeterminacy (`IsIndeterminate`), together with the unitary
   isometry $U_\mu : \ell^2 \to_{\mathbb{C}} L^2(\mu)$ sending $e_n \mapsto p_n$.
3. Complete proof via the Cayley transform on $\ell^2$, Stone–Weierstrass on `Circle`, and
   Riesz–Markov–Kakutani uniqueness that essential self-adjointness implies determinacy
   (`isDeterminate_of_isEssentiallySelfAdjoint`).

## Main declarations

* `Papers.arxiv_2510_04690.jacobiClosure`: closed Jacobi operator $(T, D(T))$.
* `Papers.arxiv_2510_04690.conjVec`: coordinatewise complex conjugation on $\ell^2$.
* `Papers.arxiv_2510_04690.IsDeterminate`, `Papers.arxiv_2510_04690.IsIndeterminate`.
* `Papers.arxiv_2510_04690.polyIsometry`: isometric embedding $\ell^2 \to L^2(\mu)$.
* `Papers.arxiv_2510_04690.isDeterminate_of_isEssentiallySelfAdjoint`: essential
  self-adjointness implies `momentSet a b` is a subsingleton.

## Source correspondence

Corresponds to `besz10.tex` (`arXiv:2510.04690`):
* Section 1 (`besz10.tex:87-111`): `jacobiClosure`, `mem_jacobiClosure_iff`,
  `conjVec_mem_jacobiClosure`, `adjoint_jacobiClosure_eq_maximal`, `IsDeterminate`,
  `IsIndeterminate`, `isDeterminate_of_isEssentiallySelfAdjoint`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial JacobiOperator Filter
open scoped ENNReal InnerProductSpace LinearPMap Topology

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Closed Jacobi Operator and Adjoint Identities -/

/-- The closed symmetric Jacobi operator $(T, D(T))$ on $\ell^2(\mathbb{N}; \mathbb{C})$,
defined as the operator closure of `(minimalHalfLineJacobi a b)`. -/
def jacobiClosure (a b : ℕ → ℝ) : ℓ² →ₗ.[ℂ] ℓ² :=
  (minimalHalfLineJacobi a b).closure

lemma jacobiClosure_def (a b : ℕ → ℝ) :
    jacobiClosure a b = (minimalHalfLineJacobi a b).closure := by rfl

lemma dense_minimalHalfLineJacobi_domain (a b : ℕ → ℝ) :
    Dense ((minimalHalfLineJacobi a b).domain : Set ℓ²) := by
  rw [minimalHalfLineJacobi_domain]
  exact dense_finiteSupportSubmodule

theorem isClosable_minimalHalfLineJacobi (a b : ℕ → ℝ) :
    (minimalHalfLineJacobi a b).IsClosable :=
  (isFormalAdjoint_minimalHalfLineJacobi a b).isClosable (dense_minimalHalfLineJacobi_domain a b)

theorem jacobiClosure_isClosed (a b : ℕ → ℝ) :
    (jacobiClosure a b).IsClosed :=
  (isClosable_minimalHalfLineJacobi a b).closure_isClosed

theorem jacobiClosure_isFormalAdjoint (a b : ℕ → ℝ) :
    (jacobiClosure a b).IsFormalAdjoint (jacobiClosure a b) :=
  (isFormalAdjoint_minimalHalfLineJacobi a b).closure

theorem dense_jacobiClosure_domain (a b : ℕ → ℝ) :
    Dense ((jacobiClosure a b).domain : Set ℓ²) :=
  LinearPMap.dense_closure_domain (dense_minimalHalfLineJacobi_domain a b)

theorem minimalHalfLineJacobi_le_jacobiClosure (a b : ℕ → ℝ) :
    minimalHalfLineJacobi a b ≤ jacobiClosure a b :=
  (minimalHalfLineJacobi a b).le_closure

theorem jacobiClosure_le_maximalHalfLineJacobi (a b : ℕ → ℝ) :
    jacobiClosure a b ≤ maximalHalfLineJacobi a b := by
  have hcl : (maximalHalfLineJacobi a b).IsClosed := by
    rw [← adjoint_minimalHalfLineJacobi]
    exact LinearPMap.adjoint_isClosed (dense_minimalHalfLineJacobi_domain a b)
  have hle : minimalHalfLineJacobi a b ≤ maximalHalfLineJacobi a b :=
    minimalHalfLineJacobi_le_maximalHalfLineJacobi a b
  rw [jacobiClosure_def]
  simpa only [hcl.closure_eq] using hcl.isClosable.closure_mono hle

/-- The adjoint of $T$ is the maximal Jacobi operator $J_{\max}(a, b)$ (`besz10.tex:109`). -/
theorem adjoint_jacobiClosure_eq_maximal (a b : ℕ → ℝ) :
    (jacobiClosure a b)† = maximalHalfLineJacobi a b := by
  rw [jacobiClosure_def,
    (isClosable_minimalHalfLineJacobi a b).adjoint_closure (dense_minimalHalfLineJacobi_domain a b),
    adjoint_minimalHalfLineJacobi]

/-- The adjoint of $J_{\max}(a, b)$ is $T = T^{**}$. -/
theorem adjoint_maximal_eq_jacobiClosure (a b : ℕ → ℝ) :
    (maximalHalfLineJacobi a b)† = jacobiClosure a b := by
  rw [← adjoint_minimalHalfLineJacobi,
    (isClosable_minimalHalfLineJacobi a b).adjoint_adjoint (dense_minimalHalfLineJacobi_domain a b),
    jacobiClosure_def]

/-- Sequential graph-closure characterization (`besz10.tex:101-103`): $c \in D(T)$ and $Tc = d$
iff there exists a sequence $c^{(k)} \in \mathcal{F}$ with $c^{(k)} \to c$ and
$J c^{(k)} \to d$ in $\ell^2$. -/
theorem mem_jacobiClosure_iff (a b : ℕ → ℝ) (c d : ℓ²) :
    (∃ hc : c ∈ (jacobiClosure a b).domain, jacobiClosure a b ⟨c, hc⟩ = d) ↔
      ∃ (seq : ℕ → ℓ²) (hdom : ∀ k, seq k ∈ (minimalHalfLineJacobi a b).domain),
        Tendsto seq atTop (𝓝 c) ∧
        Tendsto (fun k ↦ minimalHalfLineJacobi a b ⟨seq k, hdom k⟩) atTop (𝓝 d) := by
  have hgr : (jacobiClosure a b).graph = (minimalHalfLineJacobi a b).graph.topologicalClosure :=
    (isClosable_minimalHalfLineJacobi a b).graph_closure_eq_closure_graph.symm
  constructor
  · rintro ⟨hc, rfl⟩
    have hmem : (c, jacobiClosure a b ⟨c, hc⟩) ∈
        _root_.closure ((minimalHalfLineJacobi a b).graph : Set (ℓ² × ℓ²)) := by
      rw [← Submodule.topologicalClosure_coe, ← hgr]
      exact (jacobiClosure a b).mem_graph ⟨c, hc⟩
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hmem
    have hu_dom : ∀ k, (u k).1 ∈ (minimalHalfLineJacobi a b).domain := fun k ↦ by
      obtain ⟨x, hx1, _⟩ := (minimalHalfLineJacobi a b).mem_graph_iff.mp (hu_mem k)
      rw [← hx1]
      exact x.2
    refine ⟨fun k ↦ (u k).1, hu_dom, ?_, ?_⟩
    · exact (continuous_fst.tendsto _).comp hu_tend
    · have h2 : (fun k ↦ minimalHalfLineJacobi a b ⟨(u k).1, hu_dom k⟩) = fun k ↦ (u k).2 := by
        ext1 k
        obtain ⟨x, hx1, hx2⟩ := (minimalHalfLineJacobi a b).mem_graph_iff.mp (hu_mem k)
        have hx1' : (x : ℓ²) = (u k).1 := hx1
        rw [← hx2]
        exact congrArg (minimalHalfLineJacobi a b) (Subtype.ext hx1'.symm)
      rw [h2]
      exact (continuous_snd.tendsto _).comp hu_tend
  · rintro ⟨seq, hdom, hc, hd⟩
    have hmem_g : ∀ k, (seq k, minimalHalfLineJacobi a b ⟨seq k, hdom k⟩) ∈
        ((minimalHalfLineJacobi a b).graph : Set (ℓ² × ℓ²)) := fun k ↦
      (minimalHalfLineJacobi a b).mem_graph ⟨seq k, hdom k⟩
    have hmem_cl : (c, d) ∈ ((jacobiClosure a b).graph : Set (ℓ² × ℓ²)) := by
      rw [hgr, Submodule.topologicalClosure_coe]
      exact mem_closure_of_tendsto (hc.prodMk_nhds hd) (Eventually.of_forall hmem_g)
    obtain ⟨x, hx1, hx2⟩ := (jacobiClosure a b).mem_graph_iff.mp hmem_cl
    have hx1' : (x : ℓ²) = c := hx1
    refine ⟨hx1' ▸ x.2, ?_⟩
    calc jacobiClosure a b ⟨c, hx1' ▸ x.2⟩ = jacobiClosure a b x :=
          congrArg (jacobiClosure a b) (Subtype.ext hx1'.symm)
      _ = d := hx2

/-! ### Coordinatewise Complex Conjugation on $\ell^2$ -/

private lemma memℓp_conj {c : ℕ → ℂ} (hc : Memℓp c 2) :
    Memℓp (fun n ↦ star (c n)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hc ⊢
  simpa only [norm_star] using hc

/-- Coordinatewise complex conjugation on $\ell^2(\mathbb{N}; \mathbb{C})$. -/
def conjVec (c : ℓ²) : ℓ² :=
  ⟨fun n ↦ star (c n), memℓp_conj c.2⟩

@[simp]
lemma conjVec_apply (c : ℓ²) (n : ℕ) : conjVec c n = star (c n) := by rfl

@[simp]
lemma conjVec_conjVec (c : ℓ²) : conjVec (conjVec c) = c := by
  ext n; simp

@[simp]
lemma norm_conjVec (c : ℓ²) : ‖conjVec c‖ = ‖c‖ := by
  have h : ‖conjVec c‖ ^ 2 = ‖c‖ ^ 2 := by
    have h1 : (‖conjVec c‖ ^ 2 : ℝ) = (⟪conjVec c, conjVec c⟫_ℂ).re := by
      simpa using (@norm_sq_eq_re_inner ℂ ℓ² _ _ _ (conjVec c))
    have h2 : (‖c‖ ^ 2 : ℝ) = (⟪c, c⟫_ℂ).re := by
      simpa using (@norm_sq_eq_re_inner ℂ ℓ² _ _ _ c)
    rw [h1, h2, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine congrArg Complex.re (tsum_congr fun n ↦ ?_)
    simp only [conjVec_apply, RCLike.inner_apply, RCLike.star_def, starRingEnd_self_apply]
    ring
  nlinarith [norm_nonneg (conjVec c), norm_nonneg c]

lemma conjVec_add (c d : ℓ²) : conjVec (c + d) = conjVec c + conjVec d := by
  ext n; simp

lemma conjVec_sub (c d : ℓ²) : conjVec (c - d) = conjVec c - conjVec d := by
  ext n; simp

lemma conjVec_smul (α : ℂ) (c : ℓ²) : conjVec (α • c) = star α • conjVec c := by
  ext n; simp

lemma continuous_conjVec : Continuous conjVec := by
  rw [Metric.continuous_iff]
  intro c ε hε
  refine ⟨ε, hε, fun d hd ↦ ?_⟩
  simpa only [dist_eq_norm, ← conjVec_sub, norm_conjVec] using hd

lemma inner_conjVec_conjVec (c d : ℓ²) :
    ⟪conjVec c, conjVec d⟫_ℂ = star ⟪c, d⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, RCLike.star_def, Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [conjVec_apply, RCLike.inner_apply, RCLike.star_def, starRingEnd_self_apply, map_mul]

lemma inner_conjVec_left (c d : ℓ²) :
    ⟪conjVec c, d⟫_ℂ = ∑' n : ℕ, c n * d n := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [conjVec_apply, RCLike.inner_apply, RCLike.star_def, starRingEnd_self_apply]
  ring

lemma conjVec_mem_finiteSupport {c : ℓ²} (hc : c ∈ finiteSupportSubmodule) :
    conjVec c ∈ finiteSupportSubmodule := by
  rw [mem_finiteSupportSubmodule_iff] at hc ⊢
  refine hc.subset fun n hn ↦ ?_
  simpa [Function.mem_support] using hn

lemma conjVec_mem_minimal_domain (a b : ℕ → ℝ) {c : ℓ²}
    (hc : c ∈ (minimalHalfLineJacobi a b).domain) :
    conjVec c ∈ (minimalHalfLineJacobi a b).domain := by
  rw [minimalHalfLineJacobi_domain] at hc ⊢
  exact conjVec_mem_finiteSupport hc

lemma minimalHalfLineJacobi_conjVec (a b : ℕ → ℝ) {c : ℓ²}
    (hc : c ∈ (minimalHalfLineJacobi a b).domain) :
    minimalHalfLineJacobi a b ⟨conjVec c, conjVec_mem_minimal_domain a b hc⟩ =
      conjVec (minimalHalfLineJacobi a b ⟨c, hc⟩) := by
  ext n
  rw [minimalHalfLineJacobi_apply, conjVec_apply, minimalHalfLineJacobi_apply]
  exact halfLineFormalDiff_conj a b (c : ℕ → ℂ) n

theorem conjVec_mem_maximalHalfLineJacobi (a b : ℕ → ℝ) {c : ℓ²}
    (hc : c ∈ (maximalHalfLineJacobi a b).domain) :
    conjVec c ∈ (maximalHalfLineJacobi a b).domain ∧
      ∀ hcc : conjVec c ∈ (maximalHalfLineJacobi a b).domain,
        maximalHalfLineJacobi a b ⟨conjVec c, hcc⟩ =
          conjVec (maximalHalfLineJacobi a b ⟨c, hc⟩) := by
  have hmem : conjVec c ∈ (maximalHalfLineJacobi a b).domain := by
    rw [mem_maximalHalfLineJacobi_domain_iff]
    have hfun : halfLineFormalDiff a b (conjVec c : ℕ → ℂ) =
        (conjVec (maximalHalfLineJacobi a b ⟨c, hc⟩) : ℕ → ℂ) := by
      ext n
      rw [conjVec_apply, maximalHalfLineJacobi_apply]
      exact halfLineFormalDiff_conj a b (c : ℕ → ℂ) n
    rw [hfun]
    exact (conjVec _).2
  refine ⟨hmem, fun hcc ↦ ?_⟩
  ext n
  rw [maximalHalfLineJacobi_apply, conjVec_apply, maximalHalfLineJacobi_apply]
  exact halfLineFormalDiff_conj a b (c : ℕ → ℂ) n

/-- Complex conjugation preserves $D(T)$ and commutes with $T$ (`besz10.tex:104-107`). -/
theorem conjVec_mem_jacobiClosure (a b : ℕ → ℝ) {c : ℓ²}
    (hc : c ∈ (jacobiClosure a b).domain) :
    conjVec c ∈ (jacobiClosure a b).domain ∧
      ∀ hcc : conjVec c ∈ (jacobiClosure a b).domain,
        jacobiClosure a b ⟨conjVec c, hcc⟩ = conjVec (jacobiClosure a b ⟨c, hc⟩) := by
  obtain ⟨seq, hdom, hc_tend, hd_tend⟩ :=
    (mem_jacobiClosure_iff a b c (jacobiClosure a b ⟨c, hc⟩)).mp ⟨hc, rfl⟩
  have hconj : ∃ hcc : conjVec c ∈ (jacobiClosure a b).domain,
      jacobiClosure a b ⟨conjVec c, hcc⟩ = conjVec (jacobiClosure a b ⟨c, hc⟩) := by
    rw [mem_jacobiClosure_iff]
    refine ⟨fun k ↦ conjVec (seq k), fun k ↦ conjVec_mem_minimal_domain a b (hdom k),
      (continuous_conjVec.tendsto c).comp hc_tend, ?_⟩
    have heq : (fun k ↦ minimalHalfLineJacobi a b
          ⟨conjVec (seq k), conjVec_mem_minimal_domain a b (hdom k)⟩) =
        fun k ↦ conjVec (minimalHalfLineJacobi a b ⟨seq k, hdom k⟩) := by
      ext1 k
      exact minimalHalfLineJacobi_conjVec a b (hdom k)
    rw [heq]
    exact (continuous_conjVec.tendsto _).comp hd_tend
  obtain ⟨hcc, hval⟩ := hconj
  exact ⟨hcc, fun hcc' ↦ (congrArg (jacobiClosure a b) (Subtype.ext rfl)).trans hval⟩

/-! ### Determinacy, Indeterminacy, and Essential Self-Adjointness -/

/-- The moment problem for $(a, b)$ is *determinate* if there is at most one representing Borel
measure in `momentSet a b`. -/
def IsDeterminate (a b : ℕ → ℝ) : Prop :=
  (momentSet a b).Subsingleton

lemma isDeterminate_def (a b : ℕ → ℝ) :
    IsDeterminate a b ↔ (momentSet a b).Subsingleton := by rfl

/-- The moment problem for $(a, b)$ is *indeterminate* if `momentSet a b` contains more than
one measure (`besz10.tex:99-100`). -/
def IsIndeterminate (a b : ℕ → ℝ) : Prop :=
  ¬ IsDeterminate a b

lemma isIndeterminate_def (a b : ℕ → ℝ) :
    IsIndeterminate a b ↔ ¬ (momentSet a b).Subsingleton := by rfl

private lemma memLp_orthoPoly_of_mem_momentSet {a b : ℕ → ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ momentSet a b) (n : ℕ) :
    MemLp (fun x : ℝ ↦ (((orthoPoly a b n).eval x : ℝ) : ℂ)) 2 μ := by
  have _ : IsFiniteMeasure μ := (mem_momentSet_iff.mp hμ).isFiniteMeasure
  refine (memLp_two_iff_integrable_sq_norm
    ((Complex.continuous_ofReal.comp
      (orthoPoly a b n).continuous).measurable).aestronglyMeasurable).mpr ?_
  refine ((integral_eval_eq_favardFunctional_of_mem_momentSet hμ
    (orthoPoly a b n * orthoPoly a b n)).1).congr (Eventually.of_forall fun x ↦ ?_)
  change (orthoPoly a b n * orthoPoly a b n).eval x = ‖(((orthoPoly a b n).eval x : ℝ) : ℂ)‖ ^ 2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, eval_mul, sq]

private def orthoPolyLp {a b : ℕ → ℝ} {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (n : ℕ) :
    Lp ℂ 2 μ :=
  (memLp_orthoPoly_of_mem_momentSet hμ n).toLp _

private lemma orthoPolyLp_coeFn {a b : ℕ → ℝ} {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (n : ℕ) :
    (orthoPolyLp hμ n : ℝ → ℂ) =ᵐ[μ] fun x : ℝ ↦ (((orthoPoly a b n).eval x : ℝ) : ℂ) :=
  (memLp_orthoPoly_of_mem_momentSet hμ n).coeFn_toLp

private lemma orthonormal_orthoPolyLp {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) {μ : Measure ℝ}
    (hμ : μ ∈ momentSet a b) : Orthonormal ℂ (orthoPolyLp hμ) := by
  have _ : IsFiniteMeasure μ := (mem_momentSet_iff.mp hμ).isFiniteMeasure
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hae : (fun x : ℝ ↦ ⟪orthoPolyLp hμ m x, orthoPolyLp hμ n x⟫_ℂ) =ᵐ[μ]
      fun x : ℝ ↦ Complex.ofRealCLM ((orthoPoly a b m).eval x * (orthoPoly a b n).eval x) := by
    filter_upwards [orthoPolyLp_coeFn hμ m, orthoPolyLp_coeFn hμ n] with x hxm hxn
    rw [hxm, hxn, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofRealCLM_apply,
      Complex.ofReal_mul, mul_comm]
  rw [integral_congr_ae hae]
  have hint : Integrable (fun x : ℝ ↦ (orthoPoly a b m).eval x * (orthoPoly a b n).eval x) μ := by
    simpa only [eval_mul] using
      (integral_eval_eq_favardFunctional_of_mem_momentSet hμ
        (orthoPoly a b m * orthoPoly a b n)).1
  rw [Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply,
    integral_orthoPoly_mul_orthoPoly ha hμ m n]
  split_ifs <;> simp

/-- Canonical isometric embedding $U_\mu : \ell^2 \to_{\mathbb{C}} L^2(\mu)$ sending
$e_n \mapsto p_n$ for any $\mu \in V(a, b)$. -/
def polyIsometry {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) {μ : Measure ℝ}
    (hμ : μ ∈ momentSet a b) : ℓ² →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  (orthonormal_orthoPolyLp ha hμ).orthogonalFamily.linearIsometry

theorem polyIsometry_single_ae {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) {μ : Measure ℝ}
    (hμ : μ ∈ momentSet a b) (n : ℕ) :
    (polyIsometry ha hμ (lp.single 2 n (1 : ℂ)) : ℝ → ℂ) =ᵐ[μ]
      fun x : ℝ ↦ (((orthoPoly a b n).eval x : ℝ) : ℂ) := by
  change (((orthonormal_orthoPolyLp ha hμ).orthogonalFamily.linearIsometry
    (lp.single 2 n (1 : ℂ))) : ℝ → ℂ) =ᵐ[μ] _
  rw [OrthogonalFamily.linearIsometry_apply_single]
  simpa using orthoPolyLp_coeFn hμ n

private lemma memLp_mul_of_norm_le_one {μ : Measure ℝ} {g : ℝ → ℂ} (hgm : Measurable g)
    (hg1 : ∀ x : ℝ, ‖g x‖ ≤ 1) (f : Lp ℂ 2 μ) :
    MemLp (fun x ↦ g x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (hgm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hg1 x) (norm_nonneg (f x)))

private def mulUnitOp (μ : Measure ℝ) (g : ℝ → ℂ) (hgm : Measurable g)
    (hg1 : ∀ x : ℝ, ‖g x‖ ≤ 1) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mul_of_norm_le_one hgm hg1 f).toLp _
      map_add' := fun f₁ f₂ ↦ by
        ext1
        filter_upwards [(memLp_mul_of_norm_le_one hgm hg1 (f₁ + f₂)).coeFn_toLp,
          (memLp_mul_of_norm_le_one hgm hg1 f₁).coeFn_toLp,
          (memLp_mul_of_norm_le_one hgm hg1 f₂).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_of_norm_le_one hgm hg1 f₁).toLp _)
            ((memLp_mul_of_norm_le_one hgm hg1 f₂).toLp _),
          Lp.coeFn_add f₁ f₂] with x hx h1 h2 hsum hf
        rw [hx, hsum, hf, Pi.add_apply, Pi.add_apply, h1, h2, mul_add]
      map_smul' := fun c f ↦ by
        ext1
        filter_upwards [(memLp_mul_of_norm_le_one hgm hg1 (c • f)).coeFn_toLp,
          (memLp_mul_of_norm_le_one hgm hg1 f).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_of_norm_le_one hgm hg1 f).toLp _),
          Lp.coeFn_smul c f] with x hx hf hsmul hcf
        rw [RingHom.id_apply, hx, hsmul, hcf, Pi.smul_apply, Pi.smul_apply, hf,
          smul_eq_mul, smul_eq_mul]
        ring }
    1
    (fun f ↦ by
      rw [one_mul, Lp.norm_def]
      change ‖(memLp_mul_of_norm_le_one hgm hg1 f).toLp _‖ ≤ (eLpNorm f 2 μ).toReal
      rw [Lp.norm_toLp]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      refine eLpNorm_mono_ae (memLp_mul_of_norm_le_one hgm hg1 f).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg (f x)) (hg1 x))

private lemma mulUnitOp_ae {μ : Measure ℝ} {g : ℝ → ℂ} (hgm : Measurable g)
    (hg1 : ∀ x : ℝ, ‖g x‖ ≤ 1) (f : Lp ℂ 2 μ) :
    (mulUnitOp μ g hgm hg1 f : ℝ → ℂ) =ᵐ[μ] fun x ↦ g x * f x :=
  (memLp_mul_of_norm_le_one hgm hg1 f).coeFn_toLp

private lemma mulUnitOp_pow_ae {μ : Measure ℝ} {g : ℝ → ℂ} (hgm : Measurable g)
    (hg1 : ∀ x : ℝ, ‖g x‖ ≤ 1) (n : ℕ) (f : Lp ℂ 2 μ) :
    (((mulUnitOp μ g hgm hg1 ^ n) f) : ℝ → ℂ) =ᵐ[μ] fun x ↦ g x ^ n * f x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change (mulUnitOp μ g hgm hg1 ((mulUnitOp μ g hgm hg1 ^ k) f) : ℝ → ℂ) =ᵐ[μ] _
    filter_upwards [mulUnitOp_ae hgm hg1 ((mulUnitOp μ g hgm hg1 ^ k) f), ih] with x hx1 hx2
    rw [hx1, hx2, pow_succ']
    ring

private lemma polyIsometry_minimalHalfLineJacobi_ae {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) {y : ℓ²}
    (hy : y ∈ (minimalHalfLineJacobi a b).domain) :
    (polyIsometry ha hμ (minimalHalfLineJacobi a b ⟨y, hy⟩) : ℝ → ℂ) =ᵐ[μ]
      fun x : ℝ ↦ (x : ℂ) * (polyIsometry ha hμ y : ℝ → ℂ) x := by
  have ha0 : ∀ k, a k ≠ 0 := fun k ↦ (ha k).ne'
  have hy_mem : y ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) := by
    rwa [minimalHalfLineJacobi_domain, finiteSupportSubmodule_def] at hy
  have hmem : ∀ w, w ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) →
      w ∈ (minimalHalfLineJacobi a b).domain := fun w hw ↦ by
    rwa [minimalHalfLineJacobi_domain, finiteSupportSubmodule_def]
  refine Submodule.span_induction
    (p := fun w hw ↦
      (polyIsometry ha hμ (minimalHalfLineJacobi a b ⟨w, hmem w hw⟩) : ℝ → ℂ) =ᵐ[μ]
        fun x : ℝ ↦ (x : ℂ) * (polyIsometry ha hμ w : ℝ → ℂ) x)
    ?_ ?_ ?_ ?_ hy_mem
  · rintro _ ⟨n, rfl⟩
    rw [minimalHalfLineJacobi_apply_single a b n (hmem _ (Submodule.subset_span ⟨n, rfl⟩))]
    cases n with
    | zero =>
      simp only [map_add, map_smul]
      filter_upwards [polyIsometry_single_ae ha hμ 0, polyIsometry_single_ae ha hμ 1,
        Lp.coeFn_add ((a 0 : ℂ) • polyIsometry ha hμ (lp.single 2 1 (1 : ℂ)))
          ((b 0 : ℂ) • polyIsometry ha hμ (lp.single 2 0 (1 : ℂ))),
        Lp.coeFn_smul (a 0 : ℂ) (polyIsometry ha hμ (lp.single 2 1 (1 : ℂ))),
        Lp.coeFn_smul (b 0 : ℂ) (polyIsometry ha hμ (lp.single 2 0 (1 : ℂ)))]
        with x hx0 hx1 hadd hs1 hs0
      rw [hadd, Pi.add_apply, hs1, hs0, Pi.smul_apply, Pi.smul_apply, hx0, hx1,
        smul_eq_mul, smul_eq_mul]
      have hrec := congrArg (eval x) (orthoPoly_threeTerm_zero b (ha0 0))
      simp only [eval_mul, eval_X, eval_add, eval_C] at hrec
      exact_mod_cast hrec.symm
    | succ k =>
      simp only [map_add, map_smul]
      filter_upwards [polyIsometry_single_ae ha hμ k, polyIsometry_single_ae ha hμ (k + 1),
        polyIsometry_single_ae ha hμ (k + 2),
        Lp.coeFn_add ((a (k + 1) : ℂ) • polyIsometry ha hμ (lp.single 2 (k + 2) (1 : ℂ)) +
            (b (k + 1) : ℂ) • polyIsometry ha hμ (lp.single 2 (k + 1) (1 : ℂ)))
          ((a k : ℂ) • polyIsometry ha hμ (lp.single 2 k (1 : ℂ))),
        Lp.coeFn_add ((a (k + 1) : ℂ) • polyIsometry ha hμ (lp.single 2 (k + 2) (1 : ℂ)))
          ((b (k + 1) : ℂ) • polyIsometry ha hμ (lp.single 2 (k + 1) (1 : ℂ))),
        Lp.coeFn_smul (a (k + 1) : ℂ) (polyIsometry ha hμ (lp.single 2 (k + 2) (1 : ℂ))),
        Lp.coeFn_smul (b (k + 1) : ℂ) (polyIsometry ha hμ (lp.single 2 (k + 1) (1 : ℂ))),
        Lp.coeFn_smul (a k : ℂ) (polyIsometry ha hμ (lp.single 2 k (1 : ℂ)))]
        with x hxk hxk1 hxk2 hadd12 hadd1 hs2 hs1 hs0
      rw [hadd12, Pi.add_apply, hadd1, Pi.add_apply, hs2, hs1, hs0, Pi.smul_apply,
        Pi.smul_apply, Pi.smul_apply, hxk, hxk1, hxk2, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hrec := congrArg (eval x) (orthoPoly_threeTerm_succ b ha0 k)
      simp only [eval_mul, eval_X, eval_add, eval_C] at hrec
      exact_mod_cast hrec.symm
  · have hzero : minimalHalfLineJacobi a b ⟨0, hmem 0 (Submodule.zero_mem _)⟩ = 0 :=
      (minimalHalfLineJacobi a b).map_zero
    rw [hzero, map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [hx]
    simp only [Pi.zero_apply, mul_zero]
  · intro u v hu hv ihu ihv
    have hL : minimalHalfLineJacobi a b ⟨u + v, hmem _ (Submodule.add_mem _ hu hv)⟩ =
        minimalHalfLineJacobi a b ⟨u, hmem u hu⟩ + minimalHalfLineJacobi a b ⟨v, hmem v hv⟩ :=
      (minimalHalfLineJacobi a b).map_add ⟨u, hmem u hu⟩ ⟨v, hmem v hv⟩
    rw [hL, map_add, map_add]
    filter_upwards [ihu, ihv,
      Lp.coeFn_add (polyIsometry ha hμ (minimalHalfLineJacobi a b ⟨u, hmem u hu⟩))
        (polyIsometry ha hμ (minimalHalfLineJacobi a b ⟨v, hmem v hv⟩)),
      Lp.coeFn_add (polyIsometry ha hμ u) (polyIsometry ha hμ v)] with x hxu hxv haddL haddR
    rw [haddL, haddR, Pi.add_apply, Pi.add_apply, hxu, hxv, mul_add]
  · intro c u hu ihu
    have hL : minimalHalfLineJacobi a b ⟨c • u, hmem _ (Submodule.smul_mem _ c hu)⟩ =
        c • minimalHalfLineJacobi a b ⟨u, hmem u hu⟩ :=
      (minimalHalfLineJacobi a b).map_smul c ⟨u, hmem u hu⟩
    rw [hL, map_smul, map_smul]
    filter_upwards [ihu,
      Lp.coeFn_smul c (polyIsometry ha hμ (minimalHalfLineJacobi a b ⟨u, hmem u hu⟩)),
      Lp.coeFn_smul c (polyIsometry ha hμ u)] with x hxu hsL hsR
    rw [hsL, hsR, Pi.smul_apply, Pi.smul_apply, hxu, smul_eq_mul, smul_eq_mul]
    ring

private lemma map_boundaryCayley_eq_of_integral_pow_eq {ν₁ ν₂ : Measure Circle}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hpow : ∀ n : ℕ, ∫ c : Circle, (c : ℂ) ^ n ∂ν₁ = ∫ c : Circle, (c : ℂ) ^ n ∂ν₂) :
    ν₁ = ν₂ := by
  let idC : C(Circle, ℂ) := ⟨fun c ↦ (c : ℂ), continuous_subtype_val⟩
  have hidC_star : idC * star idC = 1 := by
    ext c
    change (c : ℂ) * starRingEnd ℂ (c : ℂ) = 1
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  let gen : Set C(Circle, ℂ) :=
    Set.range (fun n : ℕ ↦ idC ^ n) ∪ Set.range (fun n : ℕ ↦ (star idC) ^ n)
  let S₀ : Submodule ℂ C(Circle, ℂ) := Submodule.span ℂ gen
  have hid_pow : ∀ j k : ℕ, idC ^ j * (star idC) ^ k ∈ S₀ := by
    intro j
    induction j with
    | zero => intro k; simpa using Submodule.subset_span (Or.inr ⟨k, rfl⟩)
    | succ j ih =>
      intro k
      cases k with
      | zero => simpa using Submodule.subset_span (Or.inl ⟨j + 1, rfl⟩)
      | succ k =>
        have hstep : idC ^ (j + 1) * (star idC) ^ (k + 1) = idC ^ j * (star idC) ^ k := by
          calc idC ^ (j + 1) * (star idC) ^ (k + 1)
              = idC ^ j * (idC * star idC) * (star idC) ^ k := by ring
            _ = idC ^ j * (star idC) ^ k := by rw [hidC_star, mul_one]
        rw [hstep]
        exact ih k
  have hmul_gen : ∀ {f g : C(Circle, ℂ)}, f ∈ gen → g ∈ gen → f * g ∈ S₀ := by
    rintro f g (⟨m, rfl⟩ | ⟨m, rfl⟩) (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · rw [← pow_add]
      exact Submodule.subset_span (Or.inl ⟨m + n, rfl⟩)
    · exact hid_pow m n
    · rw [mul_comm]
      exact hid_pow n m
    · rw [← pow_add]
      exact Submodule.subset_span (Or.inr ⟨m + n, rfl⟩)
  have hmul_S₀ : ∀ {f g : C(Circle, ℂ)}, f ∈ S₀ → g ∈ S₀ → f * g ∈ S₀ := by
    intro f g hf hg
    induction hf using Submodule.span_induction generalizing g with
    | mem x hx =>
      induction hg using Submodule.span_induction with
      | mem y hy => exact hmul_gen hx hy
      | zero => simp
      | add y z _ _ ihy ihz => rw [mul_add]; exact S₀.add_mem ihy ihz
      | smul c y _ ihy => rw [mul_smul_comm]; exact S₀.smul_mem c ihy
    | zero => simp
    | add x y _ _ ihx ihy => rw [add_mul]; exact S₀.add_mem (ihx hg) (ihy hg)
    | smul c x _ ihx => rw [smul_mul_assoc]; exact S₀.smul_mem c (ihx hg)
  have hstar_S₀ : ∀ {f : C(Circle, ℂ)}, f ∈ S₀ → star f ∈ S₀ := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · simpa using Submodule.subset_span (Or.inr ⟨n, rfl⟩)
      · simpa using Submodule.subset_span (Or.inl ⟨n, rfl⟩)
    | zero => simp
    | add x y _ _ ihx ihy => rw [star_add]; exact S₀.add_mem ihx ihy
    | smul c x _ ihx => rw [star_smul]; exact S₀.smul_mem (star c) ihx
  have hone_S₀ : (1 : C(Circle, ℂ)) ∈ S₀ := by
    change (1 : C(Circle, ℂ)) ∈ Submodule.span ℂ gen
    rw [← pow_zero idC]
    exact Submodule.subset_span (Or.inl ⟨0, rfl⟩)
  let A : StarSubalgebra ℂ C(Circle, ℂ) :=
    { carrier := S₀
      mul_mem' := fun hf hg ↦ hmul_S₀ hf hg
      one_mem' := hone_S₀
      add_mem' := fun hf hg ↦ S₀.add_mem hf hg
      zero_mem' := S₀.zero_mem
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact S₀.smul_mem c hone_S₀
      star_mem' := fun hf ↦ hstar_S₀ hf }
  have hsep : A.SeparatesPoints := by
    intro c₁ c₂ hne
    refine ⟨idC, ?_, ?_⟩
    · refine ⟨idC, ?_, rfl⟩
      change idC ∈ S₀
      rw [← pow_one idC]
      exact Submodule.subset_span (Or.inl ⟨1, rfl⟩)
    · exact Circle.coe_inj.ne.mpr hne
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hint_eq_gen : ∀ f ∈ gen, ∫ c : Circle, f c ∂ν₁ = ∫ c : Circle, f c ∂ν₂ := by
    rintro f (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · have heq : (fun c : Circle ↦ (idC ^ n) c) = fun c : Circle ↦ (c : ℂ) ^ n := rfl
      simp_rw [heq]
      exact hpow n
    · have hconj : ∀ (ν : Measure Circle),
          ∫ c : Circle, ((star idC ^ n : C(Circle, ℂ)) c) ∂ν =
            star (∫ c : Circle, (c : ℂ) ^ n ∂ν) := fun ν ↦ by
        have heq : (fun c : Circle ↦ ((star idC ^ n : C(Circle, ℂ)) c)) =
            fun c : Circle ↦ star ((c : ℂ) ^ n) := funext fun c ↦ by
          rw [← star_pow]; rfl
        simp_rw [heq]
        rw [RCLike.star_def, integral_conj]
      rw [hconj ν₁, hconj ν₂, hpow n]
  have hint_eq_S₀ : ∀ f ∈ A, ∫ c : Circle, f c ∂ν₁ = ∫ c : Circle, f c ∂ν₂ := by
    intro f hf
    change f ∈ S₀ at hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hint_eq_gen x hx
    | zero => simp
    | add x y _ _ ihx ihy =>
      simp only [ContinuousMap.add_apply]
      rw [integral_add
          (x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (y.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        integral_add
          (x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (y.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        ihx, ihy]
    | smul c x _ ihx =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul, ihx]
  have hint_cont : ∀ ν : Measure Circle, IsProbabilityMeasure ν →
      Continuous (fun f : C(Circle, ℂ) ↦ ∫ c : Circle, f c ∂ν) := fun ν _ ↦ by
    let L : C(Circle, ℂ) →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ ∫ c : Circle, f c ∂ν
          map_add' := fun f g ↦ integral_add
            (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          map_smul' := fun c f ↦ by simp [integral_const_mul] }
        1 fun f ↦ by
          rw [one_mul]
          calc ‖∫ c : Circle, f c ∂ν‖ ≤ ∫ c : Circle, ‖f c‖ ∂ν :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _ : Circle, ‖f‖ ∂ν :=
                integral_mono
                  (f.continuous.norm.integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _))
                  (integrable_const _) fun c ↦ f.norm_coe_le_norm c
            _ = ‖f‖ := by simp
    exact L.continuous
  have hint_eq_all : ∀ f : C(Circle, ℂ), ∫ c : Circle, f c ∂ν₁ = ∫ c : Circle, f c ∂ν₂ := by
    intro f
    have hf : f ∈ (A.topologicalClosure : Set C(Circle, ℂ)) := by rw [htop]; trivial
    rw [StarSubalgebra.topologicalClosure_coe] at hf
    exact (isClosed_eq (hint_cont ν₁ inferInstance)
      (hint_cont ν₂ inferInstance)).closure_subset_iff.mpr (fun g hg ↦ hint_eq_S₀ g hg) hf
  refine MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let fc : C(Circle, ℂ) := ⟨fun c ↦ (f c : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hfc := congrArg Complex.re (hint_eq_all fc)
  have hre : ∀ (ν : Measure Circle) [IsFiniteMeasure ν],
      (∫ c : Circle, fc c ∂ν).re = ∫ c : Circle, f c ∂ν := fun ν _ ↦ by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
      (fc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    rfl
  rwa [hre ν₁, hre ν₂] at hfc

/-- **Essential self-adjointness implies determinacy** (`besz10.tex:99-100`): if
`minimalHalfLineJacobi a b` is essentially self-adjoint, then `momentSet a b` is a subsingleton.
Proved via the unitary Cayley transform on $\ell^2$ intertwined with multiplication by
`(x - i)/(x + i)` on $L^2(\mu)$, Stone–Weierstrass on `Circle`, and Riesz–Markov–Kakutani. -/
theorem isDeterminate_of_isEssentiallySelfAdjoint {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hesa : (minimalHalfLineJacobi a b).IsEssentiallySelfAdjoint) : IsDeterminate a b := by
  intro μ₁ hμ₁ μ₂ hμ₂
  have hTsa : IsSelfAdjoint (jacobiClosure a b) := hesa.isSelfAdjoint_closure
  let gCay : ℝ → ℂ := fun x ↦ (TauCeti.boundaryCayley x : ℂ)
  have hgCay_apply : ∀ x : ℝ, gCay x = ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) := fun x ↦
    TauCeti.coe_boundaryCayley x
  have hgCay_cont : Continuous gCay := by
    have heq : gCay = fun x : ℝ ↦ ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) :=
      funext hgCay_apply
    rw [heq]
    exact (Complex.continuous_ofReal.sub continuous_const).div
      (Complex.continuous_ofReal.add continuous_const) fun x ↦
        TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
  have hCay_cont : Continuous TauCeti.boundaryCayley :=
    Continuous.subtype_mk hgCay_cont _
  have hgCay_meas : Measurable gCay := hgCay_cont.measurable
  have hgCay_norm : ∀ x : ℝ, ‖gCay x‖ ≤ 1 := fun x ↦ (TauCeti.boundaryCayley x).norm_coe.le
  have hInter : ∀ {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (g : ℓ²),
      mulUnitOp μ gCay hgCay_meas hgCay_norm (polyIsometry ha hμ g) =
        polyIsometry ha hμ ((jacobiClosure a b).cayley g) := by
    intro μ hμ g
    have hdom_dense : ∀ y : (jacobiClosure a b).domain,
        mulUnitOp μ gCay hgCay_meas hgCay_norm
          (polyIsometry ha hμ (-Complex.I • (y : ℓ²) - jacobiClosure a b y)) =
          polyIsometry ha hμ (Complex.I • (y : ℓ²) - jacobiClosure a b y) := by
      intro y
      obtain ⟨seq, hdom, hy_tend, hJ_tend⟩ :=
        (mem_jacobiClosure_iff a b (y : ℓ²) (jacobiClosure a b y)).mp ⟨y.2, rfl⟩
      have hseq_step : ∀ k : ℕ,
          mulUnitOp μ gCay hgCay_meas hgCay_norm
            (polyIsometry ha hμ (-Complex.I • seq k -
              minimalHalfLineJacobi a b ⟨seq k, hdom k⟩)) =
            polyIsometry ha hμ (Complex.I • seq k -
              minimalHalfLineJacobi a b ⟨seq k, hdom k⟩) := fun k ↦ by
        ext1
        filter_upwards
          [mulUnitOp_ae hgCay_meas hgCay_norm
            (polyIsometry ha hμ (-Complex.I • seq k -
              minimalHalfLineJacobi a b ⟨seq k, hdom k⟩)),
          polyIsometry_minimalHalfLineJacobi_ae ha hμ (hdom k),
          Lp.coeFn_sub (polyIsometry ha hμ (-Complex.I • seq k))
            (polyIsometry ha hμ (minimalHalfLineJacobi a b ⟨seq k, hdom k⟩)),
          Lp.coeFn_sub (polyIsometry ha hμ (Complex.I • seq k))
            (polyIsometry ha hμ (minimalHalfLineJacobi a b ⟨seq k, hdom k⟩)),
          Lp.coeFn_smul (-Complex.I) (polyIsometry ha hμ (seq k)),
          Lp.coeFn_smul Complex.I (polyIsometry ha hμ (seq k))]
          with x hM hJ hsub1 hsub2 hs1 hs2
        rw [hM, map_sub, map_sub, hsub1, hsub2, Pi.sub_apply, Pi.sub_apply, map_smul, map_smul,
          hs1, hs2, Pi.smul_apply, Pi.smul_apply, hJ, smul_eq_mul, smul_eq_mul, hgCay_apply]
        have hden : (x : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
        field_simp [hden]
        ring
      have hL_tend : Tendsto (fun k ↦ mulUnitOp μ gCay hgCay_meas hgCay_norm
            (polyIsometry ha hμ (-Complex.I • seq k -
              minimalHalfLineJacobi a b ⟨seq k, hdom k⟩))) atTop
          (𝓝 (mulUnitOp μ gCay hgCay_meas hgCay_norm
            (polyIsometry ha hμ (-Complex.I • (y : ℓ²) - jacobiClosure a b y)))) :=
        ((mulUnitOp μ gCay hgCay_meas hgCay_norm).continuous.comp
          (polyIsometry ha hμ).continuous).continuousAt.tendsto.comp
            ((tendsto_const_nhds.smul hy_tend).sub hJ_tend)
      have hR_tend : Tendsto (fun k ↦ polyIsometry ha hμ
            (Complex.I • seq k - minimalHalfLineJacobi a b ⟨seq k, hdom k⟩)) atTop
          (𝓝 (polyIsometry ha hμ (Complex.I • (y : ℓ²) - jacobiClosure a b y))) :=
        (polyIsometry ha hμ).continuous.continuousAt.tendsto.comp
          ((tendsto_const_nhds.smul hy_tend).sub hJ_tend)
      exact tendsto_nhds_unique hL_tend
        (hR_tend.congr' (Eventually.of_forall fun k ↦ (hseq_step k).symm))
    obtain ⟨y, hy⟩ := hTsa.smul_sub_surjective (c := -Complex.I) (by simp) g
    have hcay := LinearPMap.cayley_neg_I_smul_sub_apply hTsa.neg_I_mem_resolventSet y
    dsimp only at hy
    rw [← hy, hcay]
    exact hdom_dense y
  have hInter_pow : ∀ {μ : Measure ℝ} (hμ : μ ∈ momentSet a b) (n : ℕ) (g : ℓ²),
      ((mulUnitOp μ gCay hgCay_meas hgCay_norm ^ n) (polyIsometry ha hμ g)) =
        polyIsometry ha hμ (((jacobiClosure a b).cayley ^ n) g) := by
    intro μ hμ n
    induction n with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      rw [pow_succ', pow_succ']
      change mulUnitOp μ gCay hgCay_meas hgCay_norm
          ((mulUnitOp μ gCay hgCay_meas hgCay_norm ^ k) (polyIsometry ha hμ g)) =
        polyIsometry ha hμ ((jacobiClosure a b).cayley (((jacobiClosure a b).cayley ^ k) g))
      rw [ih, hInter hμ]
  let coeC : Circle → ℂ := fun c ↦ (c : ℂ)
  have hcoeC_cont : Continuous coeC := continuous_subtype_val
  have hcoeC_meas : Measurable coeC := hcoeC_cont.measurable
  have hpow_eq : ∀ n : ℕ,
      ∫ c : Circle, (c : ℂ) ^ n ∂(μ₁.map TauCeti.boundaryCayley) =
        ∫ c : Circle, (c : ℂ) ^ n ∂(μ₂.map TauCeti.boundaryCayley) := fun n ↦ by
    have hside : ∀ {μ : Measure ℝ} (hμ : μ ∈ momentSet a b),
        ∫ c : Circle, (c : ℂ) ^ n ∂(μ.map TauCeti.boundaryCayley) =
          ⟪lp.single 2 0 (1 : ℂ), ((jacobiClosure a b).cayley ^ n) (lp.single 2 0 (1 : ℂ))⟫_ℂ := by
      intro μ hμ
      have _ : IsFiniteMeasure μ := (mem_momentSet_iff.mp hμ).isFiniteMeasure
      have heq : (fun c : Circle ↦ (c : ℂ) ^ n) = coeC ^ n := rfl
      rw [heq, integral_map hCay_cont.measurable.aemeasurable
        ((hcoeC_cont.pow n).measurable.aestronglyMeasurable)]
      dsimp only [Pi.pow_apply]
      have he0 : (polyIsometry ha hμ (lp.single 2 0 (1 : ℂ)) : ℝ → ℂ) =ᵐ[μ] fun _ ↦ (1 : ℂ) := by
        filter_upwards [polyIsometry_single_ae ha hμ 0] with x hx
        simpa [orthoPoly_zero] using hx
      have hinner : ⟪polyIsometry ha hμ (lp.single 2 0 (1 : ℂ)),
            ((mulUnitOp μ gCay hgCay_meas hgCay_norm ^ n)
              (polyIsometry ha hμ (lp.single 2 0 (1 : ℂ))))⟫_ℂ =
          ∫ x : ℝ, gCay x ^ n ∂μ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [he0, mulUnitOp_pow_ae hgCay_meas hgCay_norm n
          (polyIsometry ha hμ (lp.single 2 0 (1 : ℂ)))] with x hx0 hpowx
        rw [hpowx, hx0]
        simp [gCay]
      rw [← hinner, hInter_pow hμ n, (polyIsometry ha hμ).inner_map_map]
    rw [hside hμ₁, hside hμ₂]
  have hprob₁ : IsProbabilityMeasure (μ₁.map TauCeti.boundaryCayley) := by
    have _ := isProbabilityMeasure_of_mem_momentSet hμ₁
    exact ⟨by rw [Measure.map_apply hCay_cont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hprob₂ : IsProbabilityMeasure (μ₂.map TauCeti.boundaryCayley) := by
    have _ := isProbabilityMeasure_of_mem_momentSet hμ₂
    exact ⟨by rw [Measure.map_apply hCay_cont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hmap_eq : μ₁.map TauCeti.boundaryCayley = μ₂.map TauCeti.boundaryCayley :=
    map_boundaryCayley_eq_of_integral_pow_eq hpow_eq
  let gInv : Circle → ℝ := fun c ↦ (Complex.I * (1 + coeC c) / (1 - coeC c)).re
  have hgInv_meas : Measurable gInv :=
    Complex.continuous_re.measurable.comp
      ((measurable_const.mul (measurable_const.add hcoeC_meas)).div
        (measurable_const.sub hcoeC_meas))
  ext s hs
  let t : Set Circle := (gInv ⁻¹' s) \ {1}
  have ht_meas : MeasurableSet t := (hs.preimage hgInv_meas).diff (MeasurableSet.singleton 1)
  have hpre : TauCeti.boundaryCayley ⁻¹' t = s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff, t, gInv, coeC,
      TauCeti.boundaryCayley_ne_one, not_false_eq_true, and_true,
      TauCeti.coe_boundaryCayley,
      TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
        (TauCeti.add_I_ne_zero_of_im_nonneg (by simp : (0 : ℝ) ≤ (x : ℂ).im)),
      Complex.ofReal_re]
  rw [← hpre, ← Measure.map_apply hCay_cont.measurable ht_meas, hmap_eq,
    Measure.map_apply hCay_cont.measurable ht_meas]

end Papers.arxiv_2510_04690

end
