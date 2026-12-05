module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Makin, "On a necessary condition
   of convergence of spectral expansions corresponding to the Dirac operators",
   arXiv:2506.17102, https://arxiv.org/abs/2506.17102v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Normed.Module.Bases
public import Papers.arxiv_2506_17102.Operator

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Biorthogonal Systems, Rank-One Operators, and Resonance Divergence in $\mathbb{H}$

This module formalizes the Hilbert-space basis, biorthogonal system, rank-one operator, and
Banach–Steinhaus resonance machinery used in the proof of Theorem 1 of Alexander Makin,
*"On a necessary condition of convergence of spectral expansions corresponding to the Dirac
operators"* (`arXiv:2506.17102v1`):

* Completeness (`IsCompleteSystem`), biorthogonality (`IsBiorthogonalSystem`), minimality
  (`IsMinimalSystem`), and the classical ordered Schauder basis property (`IsSchauderBasis`,
  bridged to Mathlib's `SchauderBasis ℂ DiracHilbert`) in $\mathbb{H} = L_2(0, \pi) \oplus
  L_2(0, \pi)$ (`DiracHilbert`), together with the characterization of completeness via vanishing
  inner products, minimality of biorthogonal systems, and uniform boundedness of biorthogonal
  expansion terms `‖⟨f, zₙ⟩‖ * ‖yₙ‖` along a Schauder basis.
* The rank-one operator $\mathbf{y}\mathbf{z} : \mathbf{f} \mapsto \langle \mathbf{f}, \mathbf{z}
  \rangle \mathbf{y}$ (`rankOneOp`, equation `(27)`), Makin's explicit componentwise operator-norm
  lower bounds (equations `(28)`, `(29)`, and `(30)`), and the exact operator norm identity
  $\|\mathbf{y}\mathbf{z}\| = \|\mathbf{y}\|_{\mathbb{H}} \|\mathbf{z}\|_{\mathbb{H}}$.
* Resonance divergence via `banach_steinhaus`
  (`exists_unbounded_biorthogonal_term_of_frequently_ge`) and the resulting non-basis criteria when
  $\overline{\lim}_{n \to \infty} \|\mathbf{y}_n \mathbf{z}_n\| = \infty$
  (`not_isSchauderBasis_of_biorthogonal_frequently_ge`,
  `not_isSchauderBasis_of_biorthogonal_limsup_eq_top`, and Mathlib `SchauderBasis` versions).
* A concrete sharpness witness (`fourierBasisVec`) given by the orthonormal trigonometric basis on
  $\mathbb{H}$, verifying completeness, minimality, self-biorthogonality, and unit rank-one norms
  $\|\mathbf{y}_n \mathbf{y}_n\| = 1$.

## Main declarations

* `IsCompleteSystem`, `isCompleteSystem_def`, `isCompleteSystem_iff_forall_diracInner_eq_zero`:
  complete systems in $\mathbb{H}$ and orthogonal-complement characterization.
* `IsBiorthogonalSystem`, `isBiorthogonalSystem_def`, `IsBiorthogonalSystem.self`,
  `IsBiorthogonalSystem.of_ne`: biorthogonal systems in $\mathbb{H}$.
* `IsMinimalSystem`, `isMinimalSystem_def`, `IsMinimalSystem.of_biorthogonal`: minimal systems
  and minimality of biorthogonal systems.
* `IsSchauderBasis`, `isSchauderBasis_def`, `IsSchauderBasis.of_schauderBasis`,
  `IsSchauderBasis.isCompleteSystem`, `IsSchauderBasis.coeff_eq_diracInner`,
  `IsSchauderBasis.tendsto_diracInner`, `IsSchauderBasis.bddAbove_term_norm`: ordered Schauder
  bases in $\mathbb{H}$, bridge to Mathlib's `SchauderBasis`, and boundedness of biorthogonal
  expansion terms.
* `rankOneOp`, `rankOneOp_apply`, `rankOneOp_norm_ge_component_two`,
  `rankOneOp_norm_ge_component_one`, `rankOneOp_norm_ge_components`,
  `rankOneOp_norm_ge_mul_div_two_sqrt_two`, `norm_rankOneOp_eq`: rank-one operator `(27)`, Makin's
  bounds `(28)`–`(30)`, and exact norm.
* `exists_unbounded_biorthogonal_term_of_frequently_ge`,
  `not_isSchauderBasis_of_biorthogonal_frequently_ge`,
  `not_isSchauderBasis_of_biorthogonal_limsup_eq_top`,
  `not_exists_schauderBasis_of_biorthogonal_limsup_eq_top`: Banach–Steinhaus resonance and
  non-basis theorems.
* `fourierScalar`, `fourierBasisVec`, `fourierBasisVec_isBiorthogonal`,
  `fourierBasisVec_isComplete`, `fourierBasisVec_isMinimal`, `norm_rankOneOp_fourierBasisVec`:
  orthonormal Fourier sharpness witness.

## Source correspondence

* `Makin_arXiv-25.tex`, Section 1 (lines 147–148): root function
  systems in $\mathbb{H}$ and the basis property.
* `Makin_arXiv-25.tex`, Section 2, Theorem 1 and proof (lines
  492–561, equations `(27)`–`(30)`): complete minimal biorthogonal systems, rank-one operator
  $\mathbf{y}\mathbf{z}$, componentwise lower bounds `(28)`–`(30)`, Banach–Steinhaus resonance
  argument, and non-basis conclusion.

## Formalization Notes

None.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2506_17102

/-! ### Completeness, minimality, biorthogonality, and Schauder bases in $\mathbb{H}$ -/

/-- A sequence $\{\mathbf{y}_n\}_{n \in \mathbb{N}}$ in $\mathbb{H}$ is *complete* if the
complex linear span of $\{\mathbf{y}_n : n \in \mathbb{N}\}$ is dense in $\mathbb{H}$. -/
def IsCompleteSystem (y : ℕ → DiracHilbert) : Prop :=
  Dense (Submodule.span ℂ (Set.range y) : Set DiracHilbert)

/-- Unfolding lemma for `IsCompleteSystem`. -/
theorem isCompleteSystem_def (y : ℕ → DiracHilbert) :
    IsCompleteSystem y ↔ Dense (Submodule.span ℂ (Set.range y) : Set DiracHilbert) :=
  Iff.rfl

/-- A sequence in $\mathbb{H}$ is complete if and only if the only vector in $\mathbb{H}$
orthogonal to every $\mathbf{y}_n$ is $\mathbf{0}$. -/
theorem isCompleteSystem_iff_forall_diracInner_eq_zero (y : ℕ → DiracHilbert) :
    IsCompleteSystem y ↔ ∀ f : DiracHilbert, (∀ n, diracInner f (y n) = 0) → f = 0 := by
  let S : Submodule ℂ DiracHilbert := Submodule.span ℂ (Set.range y)
  have hdense : IsCompleteSystem y ↔ S.topologicalClosure = ⊤ := by
    rw [isCompleteSystem_def, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
    exact ⟨fun h ↦ SetLike.ext' h, fun h ↦ congrArg SetLike.coe h⟩
  have horth : ∀ f : DiracHilbert, f ∈ Sᗮ ↔ ∀ n, diracInner f (y n) = 0 := by
    intro f
    rw [Submodule.mem_orthogonal]
    refine ⟨fun h n ↦ ?_, fun h v hv ↦ ?_⟩
    · rw [diracInner_def]
      exact h (y n) (Submodule.subset_span ⟨n, rfl⟩)
    · induction hv using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨n, rfl⟩
        simpa [diracInner_def] using h n
      | zero => simp
      | add u w _ _ hu hw => simp [inner_add_left, hu, hw]
      | smul c u _ hu => simp [inner_smul_left, hu]
  rw [hdense]
  constructor
  · intro htop f hf
    have hfS : f ∈ Sᗮ := (horth f).mpr hf
    have hcl : Sᗮ = ⊥ := by
      have h1 : Sᗮᗮ = ⊤ := by rwa [Submodule.orthogonal_orthogonal_eq_closure]
      have h2 := congrArg Submodule.orthogonal h1
      simpa using h2
    rwa [hcl, Submodule.mem_bot] at hfS
  · intro hzero
    have hbot : Sᗮ = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun f hf ↦ hzero f ((horth f).mp hf)
    have h1 := congrArg Submodule.orthogonal hbot
    rw [Submodule.orthogonal_orthogonal_eq_closure, Submodule.bot_orthogonal_eq_top] at h1
    exact h1

/-- Two sequences $\{\mathbf{y}_n\}_{n \in \mathbb{N}}$ and $\{\mathbf{z}_n\}_{n \in \mathbb{N}}$
in $\mathbb{H}$ form a *biorthogonal system* if
$\langle \mathbf{y}_n, \mathbf{z}_k \rangle = \delta_{n,k}$ for all $n, k \in \mathbb{N}$. -/
def IsBiorthogonalSystem (y z : ℕ → DiracHilbert) : Prop :=
  ∀ n k : ℕ, diracInner (y n) (z k) = if n = k then 1 else 0

/-- Unfolding lemma for `IsBiorthogonalSystem`. -/
theorem isBiorthogonalSystem_def (y z : ℕ → DiracHilbert) :
    IsBiorthogonalSystem y z ↔ ∀ n k : ℕ, diracInner (y n) (z k) = if n = k then 1 else 0 :=
  Iff.rfl

/-- Diagonal pairing $\langle \mathbf{y}_n, \mathbf{z}_n \rangle = 1$ in a biorthogonal
system. -/
@[simp]
theorem IsBiorthogonalSystem.self {y z : ℕ → DiracHilbert} (hb : IsBiorthogonalSystem y z) (n : ℕ) :
    diracInner (y n) (z n) = 1 := by
  simpa using hb n n

/-- Off-diagonal orthogonality $\langle \mathbf{y}_n, \mathbf{z}_k \rangle = 0$ ($n \ne k$) in
a biorthogonal system. -/
@[simp]
theorem IsBiorthogonalSystem.of_ne {y z : ℕ → DiracHilbert} (hb : IsBiorthogonalSystem y z)
    {n k : ℕ} (hnk : n ≠ k) : diracInner (y n) (z k) = 0 := by
  simpa [hnk] using hb n k

/-- Symmetry of biorthogonality in $\mathbb{H}$. -/
theorem IsBiorthogonalSystem.symm {y z : ℕ → DiracHilbert} (hb : IsBiorthogonalSystem y z) :
    IsBiorthogonalSystem z y := by
  intro n k
  have h := congrArg star (hb k n)
  rw [star_diracInner] at h
  by_cases hnk : n = k
  · subst hnk; simpa using h
  · have hkn : k ≠ n := Ne.symm hnk
    simpa [hnk, hkn] using h

/-- A sequence $\{\mathbf{y}_n\}_{n \in \mathbb{N}}$ in $\mathbb{H}$ is *minimal* if no element
$\mathbf{y}_n$ lies in the closed linear span of $\{\mathbf{y}_k : k \ne n\}$. -/
def IsMinimalSystem (y : ℕ → DiracHilbert) : Prop :=
  ∀ n : ℕ, y n ∉ closure (Submodule.span ℂ (y '' {k | k ≠ n}) : Set DiracHilbert)

/-- Unfolding lemma for `IsMinimalSystem`. -/
theorem isMinimalSystem_def (y : ℕ → DiracHilbert) :
    IsMinimalSystem y ↔
      ∀ n : ℕ, y n ∉ closure (Submodule.span ℂ (y '' {k | k ≠ n}) : Set DiracHilbert) :=
  Iff.rfl

/-- Every sequence admitting a biorthogonal system in $\mathbb{H}$ is minimal. -/
theorem IsMinimalSystem.of_biorthogonal {y z : ℕ → DiracHilbert} (hb : IsBiorthogonalSystem y z) :
    IsMinimalSystem y := by
  intro n hmem
  let M : Submodule ℂ DiracHilbert := Submodule.span ℂ (y '' {k | k ≠ n})
  have hsub : (M : Set DiracHilbert) ⊆ (fun v ↦ diracInner v (z n)) ⁻¹' {0} := by
    intro v hv
    change diracInner v (z n) = 0
    induction hv using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨k, hkn, rfl⟩
      exact hb.of_ne hkn
    | zero => simp
    | add u w _ _ hu hw => simp [hu, hw]
    | smul c u _ hu => simp [hu]
  have hclosed : IsClosed ((fun v ↦ diracInner v (z n)) ⁻¹' ({0} : Set ℂ)) :=
    isClosed_singleton.preimage (continuous_diracInner_left (z n))
  have h1 : diracInner (y n) (z n) = 0 := closure_minimal hsub hclosed hmem
  rw [hb.self n] at h1
  exact one_ne_zero h1

/-- A sequence $\{\mathbf{y}_n\}_{n \in \mathbb{N}}$ in $\mathbb{H}$ is a classical ordered
*Schauder basis* if every $\mathbf{f} \in \mathbb{H}$ admits a unique sequence of complex scalars
$(c_n)_{n \in \mathbb{N}}$ whose partial sums $\sum_{n=0}^{N-1} c_n \mathbf{y}_n$ converge to
$\mathbf{f}$ in $\mathbb{H}$. -/
def IsSchauderBasis (y : ℕ → DiracHilbert) : Prop :=
  ∀ f : DiracHilbert, ∃! c : ℕ → ℂ,
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • y n) atTop (𝓝 f)

/-- Unfolding lemma for `IsSchauderBasis`. -/
theorem isSchauderBasis_def (y : ℕ → DiracHilbert) :
    IsSchauderBasis y ↔ ∀ f : DiracHilbert, ∃! c : ℕ → ℂ,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • y n) atTop (𝓝 f) :=
  Iff.rfl

/-- Equivalence between `IsSchauderBasis` and unique conditional `HasSum` expansion along
`SummationFilter.conditional ℕ`. -/
theorem isSchauderBasis_iff_hasSum_conditional (y : ℕ → DiracHilbert) :
    IsSchauderBasis y ↔ ∀ f : DiracHilbert, ∃! c : ℕ → ℂ,
      HasSum (fun n ↦ c n • y n) f (SummationFilter.conditional ℕ) := by
  simp only [isSchauderBasis_def, HasSum, SummationFilter.conditional_filter_eq_map_range,
    Tendsto, Filter.map_map, Function.comp_def]

private lemma coeff_eq_of_tendsto_sum_range {L : DiracHilbert →L[ℂ] ℂ} {y : ℕ → DiracHilbert}
    (k : ℕ) (hL : ∀ n : ℕ, L (y n) = if n = k then 1 else 0) {f : DiracHilbert} {c : ℕ → ℂ}
    (hc : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • y n) atTop (𝓝 f)) :
    c k = L f := by
  have hlim : Tendsto (fun N ↦ L (∑ n ∈ Finset.range N, c n • y n)) atTop (𝓝 (L f)) :=
    (L.continuous.tendsto f).comp hc
  have hev : ∀ᶠ N in atTop, L (∑ n ∈ Finset.range N, c n • y n) = c k := by
    rw [Filter.eventually_atTop]
    refine ⟨k + 1, fun N hN ↦ ?_⟩
    rw [map_sum]
    have hsum : (∑ n ∈ Finset.range N, L (c n • y n)) =
        ∑ n ∈ Finset.range N, if n = k then c k else 0 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_smul, smul_eq_mul, hL n]
      split_ifs with hnk
      · subst hnk; ring
      · ring
    rw [hsum, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hN) h]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) hlim

/-- Any Mathlib `SchauderBasis ℂ DiracHilbert` yields an `IsSchauderBasis` sequence. -/
theorem IsSchauderBasis.of_schauderBasis (b : SchauderBasis ℂ DiracHilbert) :
    IsSchauderBasis b := by
  intro f
  refine ⟨fun n ↦ b.coord n f, (b.tendsto_proj f).congr (fun n ↦ b.proj_apply n f), fun c hc ↦ ?_⟩
  ext k
  refine coeff_eq_of_tendsto_sum_range k (L := b.coord k) (fun n ↦ ?_) hc
  have ho := b.ortho k n
  simp only [Pi.single, Function.update] at ho
  by_cases hnk : n = k
  · subst hnk; simp [ho]
  · simp [hnk, Ne.symm hnk, ho]

/-- Every `IsSchauderBasis` sequence in $\mathbb{H}$ is complete in $\mathbb{H}$. -/
theorem IsSchauderBasis.isCompleteSystem {y : ℕ → DiracHilbert} (hy : IsSchauderBasis y) :
    IsCompleteSystem y := by
  rw [isCompleteSystem_def, dense_iff_closure_eq]
  ext f
  simp only [Set.mem_univ, iff_true]
  obtain ⟨c, hc, _⟩ := hy f
  refine mem_closure_of_tendsto hc (Eventually.of_forall fun N ↦ ?_)
  exact Submodule.sum_mem _ fun n _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

private lemma coeff_eq_diracInner_of_tendsto {y z : ℕ → DiracHilbert}
    (hb : IsBiorthogonalSystem y z) {f : DiracHilbert} {c : ℕ → ℂ}
    (hc : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n • y n) atTop (𝓝 f)) (k : ℕ) :
    c k = diracInner f (z k) := by
  let L : DiracHilbert →L[ℂ] ℂ :=
    { toFun := fun v ↦ diracInner v (z k)
      map_add' := fun a b ↦ diracInner_add_left a b (z k)
      map_smul' := fun r a ↦ by
        change diracInner (r • a) (z k) = r * diracInner a (z k)
        exact diracInner_smul_left r a (z k)
      cont := continuous_diracInner_left (z k) }
  exact coeff_eq_of_tendsto_sum_range k (L := L)
    (fun n ↦ by by_cases hnk : n = k <;> simp [L, hnk, hb.self, hb.of_ne]) hc

/-- Along a Schauder basis $\{\mathbf{y}_n\}$ with biorthogonal system $\{\mathbf{z}_n\}$, the
unique expansion coefficients of $\mathbf{f} \in \mathbb{H}$ are
$c_k = \langle \mathbf{f}, \mathbf{z}_k \rangle$. -/
theorem IsSchauderBasis.coeff_eq_diracInner {y z : ℕ → DiracHilbert}
    (hy : IsSchauderBasis y) (hb : IsBiorthogonalSystem y z) (f : DiracHilbert) (k : ℕ) :
    ((isSchauderBasis_def y).mp hy f).choose k = diracInner f (z k) :=
  coeff_eq_diracInner_of_tendsto hb ((isSchauderBasis_def y).mp hy f).choose_spec.1 k

/-- Every $\mathbf{f} \in \mathbb{H}$ expands as
$\lim_{N\to\infty} \sum_{n=0}^{N-1} \langle \mathbf{f}, \mathbf{z}_n \rangle \mathbf{y}_n =
\mathbf{f}$ when $\{\mathbf{y}_n\}$ is a Schauder basis with biorthogonal system
$\{\mathbf{z}_n\}$. -/
theorem IsSchauderBasis.tendsto_diracInner {y z : ℕ → DiracHilbert}
    (hy : IsSchauderBasis y) (hb : IsBiorthogonalSystem y z) (f : DiracHilbert) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, diracInner f (z n) • y n) atTop (𝓝 f) := by
  simpa only [← hy.coeff_eq_diracInner hb f] using
    ((isSchauderBasis_def y).mp hy f).choose_spec.1

/-- If $\{\mathbf{y}_n\}$ is a Schauder basis with biorthogonal system $\{\mathbf{z}_n\}$, then
for every $\mathbf{f} \in \mathbb{H}$ the sequence
$|\langle \mathbf{f}, \mathbf{z}_n \rangle| \|\mathbf{y}_n\|_{\mathbb{H}}$ is uniformly bounded
in $n \in \mathbb{N}$. -/
theorem IsSchauderBasis.bddAbove_term_norm {y z : ℕ → DiracHilbert}
    (hy : IsSchauderBasis y) (hb : IsBiorthogonalSystem y z) (f : DiracHilbert) :
    ∃ C : ℝ, ∀ n : ℕ, ‖diracInner f (z n)‖ * ‖y n‖ ≤ C := by
  have hsn := hy.tendsto_diracInner hb f
  have hsn1 : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), diracInner f (z k) • y k)
      atTop (𝓝 f) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsn
  have ht0 : Tendsto (fun n ↦ diracInner f (z n) • y n) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦
        (∑ k ∈ Finset.range (n + 1), diracInner f (z k) • y k) -
          ∑ k ∈ Finset.range n, diracInner f (z k) • y k) atTop (𝓝 (f - f)) :=
      hsn1.sub hsn
    simpa only [Finset.sum_range_succ_sub_sum, sub_self] using hsub
  have htnorm : Tendsto (fun n ↦ ‖diracInner f (z n)‖ * ‖y n‖) atTop (𝓝 0) := by
    simpa only [norm_smul, norm_zero] using ht0.norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htnorm 1 zero_lt_one
  let s : Finset ℕ := Finset.range (N + 1)
  have hs : s.Nonempty := ⟨0, by simp [s]⟩
  refine ⟨max 1 (s.sup' hs fun n ↦ ‖diracInner f (z n)‖ * ‖y n‖), fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact le_trans (Finset.le_sup' (fun k ↦ ‖diracInner f (z k)‖ * ‖y k‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_right _ _)
  · have hlt : ‖diracInner f (z n)‖ * ‖y n‖ < 1 := by
      have hdist := hN n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist
    exact le_trans hlt.le (le_max_left _ _)

/-! ### Rank-one operators $\mathbf{y}\mathbf{z}$ and norm bounds (equations `(27)`–`(30)`) -/

/-- The rank-one bounded linear operator $\mathbf{y}\mathbf{z} : \mathbb{H} \to \mathbb{H}$
acting by $\mathbf{f} \mapsto \langle \mathbf{f}, \mathbf{z} \rangle \mathbf{y}$ (equation
`(27)`). -/
@[expose] def rankOneOp (y z : DiracHilbert) : DiracHilbert →L[ℂ] DiracHilbert where
  toFun f := diracInner f z • y
  map_add' f₁ f₂ := by simp [add_smul]
  map_smul' c f := by simp [smul_smul]
  cont := (continuous_diracInner_left z).smul continuous_const

/-- Evaluation of `rankOneOp y z` on $\mathbf{f} \in \mathbb{H}$ (equation `(27)`). -/
@[simp]
theorem rankOneOp_apply (y z f : DiracHilbert) :
    rankOneOp y z f = diracInner f z • y :=
  rfl

/-- Makin's first componentwise lower bound on $\|\mathbf{y}\mathbf{z}\|$ (equation `(28)`):
$\|z_2\| (\|y_1\| + \|y_2\|) / \sqrt{2} \le \|\mathbf{y}\mathbf{z}\|$. -/
theorem rankOneOp_norm_ge_component_two (y z : DiracHilbert) :
    ‖z.ofLp 1‖ * (‖y.ofLp 0‖ + ‖y.ofLp 1‖) / Real.sqrt 2 ≤ ‖rankOneOp y z‖ := by
  by_cases hz : ‖z.ofLp 1‖ = 0
  · simp [hz]
  · have hz_pos : 0 < ‖z.ofLp 1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    let f : DiracHilbert := WithLp.toLp 2 ![0, (‖z.ofLp 1‖ : ℂ)⁻¹ • z.ofLp 1]
    have hf0 : f.ofLp 0 = 0 := rfl
    have hf1 : f.ofLp 1 = (‖z.ofLp 1‖ : ℂ)⁻¹ • z.ofLp 1 := rfl
    have hf_norm : ‖f‖ = 1 := by
      have hsq : ‖f‖ ^ 2 = 1 ^ 2 := by
        rw [norm_sq_eq_add_norm_sq, hf0, hf1, norm_zero, norm_smul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg hz_pos.le, inv_mul_cancel₀ hz]
        ring
      nlinarith [norm_nonneg f]
    have hinner : diracInner f z = (‖z.ofLp 1‖ : ℂ) := by
      rw [diracInner_def, PiLp.inner_apply, Fin.sum_univ_two, hf0, hf1, inner_zero_right,
        zero_add, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have hne : (‖z.ofLp 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
      field_simp [hne]
      norm_cast
    have hop : ‖z.ofLp 1‖ * ‖y‖ ≤ ‖rankOneOp y z‖ := by
      have h1 : ‖rankOneOp y z f‖ ≤ ‖rankOneOp y z‖ * ‖f‖ :=
        ContinuousLinearMap.le_opNorm (rankOneOp y z) f
      rw [rankOneOp_apply, hinner, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hz_pos.le, hf_norm, mul_one] at h1
      exact h1
    calc
      ‖z.ofLp 1‖ * (‖y.ofLp 0‖ + ‖y.ofLp 1‖) / Real.sqrt 2
        = ‖z.ofLp 1‖ * ((‖y.ofLp 0‖ + ‖y.ofLp 1‖) / Real.sqrt 2) := by ring
      _ ≤ ‖z.ofLp 1‖ * ‖y‖ :=
        mul_le_mul_of_nonneg_left (add_norm_ofLp_div_sqrt_two_le y) hz_pos.le
      _ ≤ ‖rankOneOp y z‖ := hop

/-- Makin's second componentwise lower bound on $\|\mathbf{y}\mathbf{z}\|$ (equation `(29)`):
$\|z_1\| (\|y_1\| + \|y_2\|) / \sqrt{2} \le \|\mathbf{y}\mathbf{z}\|$. -/
theorem rankOneOp_norm_ge_component_one (y z : DiracHilbert) :
    ‖z.ofLp 0‖ * (‖y.ofLp 0‖ + ‖y.ofLp 1‖) / Real.sqrt 2 ≤ ‖rankOneOp y z‖ := by
  by_cases hz : ‖z.ofLp 0‖ = 0
  · simp [hz]
  · have hz_pos : 0 < ‖z.ofLp 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    let f : DiracHilbert := WithLp.toLp 2 ![(‖z.ofLp 0‖ : ℂ)⁻¹ • z.ofLp 0, 0]
    have hf0 : f.ofLp 0 = (‖z.ofLp 0‖ : ℂ)⁻¹ • z.ofLp 0 := rfl
    have hf1 : f.ofLp 1 = 0 := rfl
    have hf_norm : ‖f‖ = 1 := by
      have hsq : ‖f‖ ^ 2 = 1 ^ 2 := by
        rw [norm_sq_eq_add_norm_sq, hf0, hf1, norm_zero, norm_smul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg hz_pos.le, inv_mul_cancel₀ hz]
        ring
      nlinarith [norm_nonneg f]
    have hinner : diracInner f z = (‖z.ofLp 0‖ : ℂ) := by
      rw [diracInner_def, PiLp.inner_apply, Fin.sum_univ_two, hf0, hf1, inner_zero_right,
        add_zero, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have hne : (‖z.ofLp 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
      field_simp [hne]
      norm_cast
    have hop : ‖z.ofLp 0‖ * ‖y‖ ≤ ‖rankOneOp y z‖ := by
      have h1 : ‖rankOneOp y z f‖ ≤ ‖rankOneOp y z‖ * ‖f‖ :=
        ContinuousLinearMap.le_opNorm (rankOneOp y z) f
      rw [rankOneOp_apply, hinner, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hz_pos.le, hf_norm, mul_one] at h1
      exact h1
    calc
      ‖z.ofLp 0‖ * (‖y.ofLp 0‖ + ‖y.ofLp 1‖) / Real.sqrt 2
        = ‖z.ofLp 0‖ * ((‖y.ofLp 0‖ + ‖y.ofLp 1‖) / Real.sqrt 2) := by ring
      _ ≤ ‖z.ofLp 0‖ * ‖y‖ :=
        mul_le_mul_of_nonneg_left (add_norm_ofLp_div_sqrt_two_le y) hz_pos.le
      _ ≤ ‖rankOneOp y z‖ := hop

/-- Averaged componentwise lower bound on $\|\mathbf{y}\mathbf{z}\|$ (first inequality of
equation `(30)`):
$(\|z_1\| + \|z_2\|) (\|y_1\| + \|y_2\|) / (2\sqrt{2}) \le \|\mathbf{y}\mathbf{z}\|$. -/
theorem rankOneOp_norm_ge_components (y z : DiracHilbert) :
    (‖z.ofLp 0‖ + ‖z.ofLp 1‖) * (‖y.ofLp 0‖ + ‖y.ofLp 1‖) / (2 * Real.sqrt 2) ≤
      ‖rankOneOp y z‖ := by
  have h1 := rankOneOp_norm_ge_component_one y z
  have h2 := rankOneOp_norm_ge_component_two y z
  have havg :
      (‖z.ofLp 0‖ * (‖y.ofLp 0‖ + ‖y.ofLp 1‖) / Real.sqrt 2 +
        ‖z.ofLp 1‖ * (‖y.ofLp 0‖ + ‖y.ofLp 1‖) / Real.sqrt 2) / 2 ≤ ‖rankOneOp y z‖ := by
    linarith
  have hid :
      (‖z.ofLp 0‖ * (‖y.ofLp 0‖ + ‖y.ofLp 1‖) / Real.sqrt 2 +
        ‖z.ofLp 1‖ * (‖y.ofLp 0‖ + ‖y.ofLp 1‖) / Real.sqrt 2) / 2 =
      (‖z.ofLp 0‖ + ‖z.ofLp 1‖) * (‖y.ofLp 0‖ + ‖y.ofLp 1‖) / (2 * Real.sqrt 2) := by
    ring
  rwa [hid] at havg

/-- Norm-product lower bound on $\|\mathbf{y}\mathbf{z}\|$ (second inequality of equation `(30)`):
$\|\mathbf{y}\|_{\mathbb{H}} \|\mathbf{z}\|_{\mathbb{H}} / (2\sqrt{2}) \le
\|\mathbf{y}\mathbf{z}\|$. -/
theorem rankOneOp_norm_ge_mul_div_two_sqrt_two (y z : DiracHilbert) :
    ‖y‖ * ‖z‖ / (2 * Real.sqrt 2) ≤ ‖rankOneOp y z‖ := by
  have hden : 0 < 2 * Real.sqrt 2 := by positivity
  have hmul :
      ‖y‖ * ‖z‖ ≤ (‖z.ofLp 0‖ + ‖z.ofLp 1‖) * (‖y.ofLp 0‖ + ‖y.ofLp 1‖) := by
    rw [mul_comm ‖y‖ ‖z‖]
    exact mul_le_mul (norm_le_add_norm_ofLp z) (norm_le_add_norm_ofLp y)
      (norm_nonneg y) (by positivity)
  exact le_trans (div_le_div_of_nonneg_right hmul hden.le) (rankOneOp_norm_ge_components y z)

/-- Exact operator norm of the rank-one operator $\mathbf{y}\mathbf{z}$ on $\mathbb{H}$:
$\|\mathbf{y}\mathbf{z}\| = \|\mathbf{y}\|_{\mathbb{H}} \|\mathbf{z}\|_{\mathbb{H}}$. -/
theorem norm_rankOneOp_eq (y z : DiracHilbert) :
    ‖rankOneOp y z‖ = ‖y‖ * ‖z‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg y) (norm_nonneg z)) ?_
    intro f
    rw [rankOneOp_apply, norm_smul]
    calc
      ‖diracInner f z‖ * ‖y‖ ≤ (‖f‖ * ‖z‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (norm_diracInner_le f z) (norm_nonneg y)
      _ = ‖y‖ * ‖z‖ * ‖f‖ := by ring
  · by_cases hz : z = 0
    · simp [hz]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let f : DiracHilbert := (‖z‖ : ℂ)⁻¹ • z
      have hf_norm : ‖f‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
          inv_mul_cancel₀ hz_pos.ne']
      have hinner : diracInner f z = (‖z‖ : ℂ) := by
        rw [diracInner_smul_left, diracInner_self_eq_norm_sq]
        have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
        field_simp [hne]
      have h1 : ‖rankOneOp y z f‖ ≤ ‖rankOneOp y z‖ * ‖f‖ :=
        ContinuousLinearMap.le_opNorm (rankOneOp y z) f
      rw [rankOneOp_apply, hinner, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hz_pos.le, hf_norm, mul_one, mul_comm] at h1
      exact h1

/-! ### Banach–Steinhaus resonance divergence and non-basis criterion -/

/-- Banach–Steinhaus resonance theorem: if $\|\mathbf{y}_n \mathbf{z}_n\|$ is frequently
arbitrarily large as $n \to \infty$, then there exists $\mathbf{f} \in \mathbb{H}$ for which
$|\langle \mathbf{f}, \mathbf{z}_n \rangle| \|\mathbf{y}_n\|_{\mathbb{H}}$ is frequently
arbitrarily large. -/
theorem exists_unbounded_biorthogonal_term_of_frequently_ge {y z : ℕ → DiracHilbert}
    (hfreq : ∀ M : ℝ, ∃ᶠ n in atTop, M ≤ ‖rankOneOp (y n) (z n)‖) :
    ∃ f : DiracHilbert, ∀ M : ℝ, ∃ᶠ n in atTop, M ≤ ‖diracInner f (z n)‖ * ‖y n‖ := by
  by_contra hno
  push Not at hno
  have hpt : ∀ f : DiracHilbert, ∃ C : ℝ, ∀ n : ℕ, ‖rankOneOp (y n) (z n) f‖ ≤ C := by
    intro f
    obtain ⟨M, hM⟩ := hno f
    rw [Filter.eventually_atTop] at hM
    obtain ⟨N, hN⟩ := hM
    let s : Finset ℕ := Finset.range (N + 1)
    have hs : s.Nonempty := ⟨0, by simp [s]⟩
    refine ⟨max M (s.sup' hs fun n ↦ ‖diracInner f (z n)‖ * ‖y n‖), fun n ↦ ?_⟩
    rw [rankOneOp_apply, norm_smul]
    by_cases hn : n ≤ N
    · exact le_trans (Finset.le_sup' (fun k ↦ ‖diracInner f (z k)‖ * ‖y k‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_right _ _)
    · exact le_trans (hN n (by omega)).le (le_max_left _ _)
  obtain ⟨C', hC'⟩ := banach_steinhaus (g := fun n ↦ rankOneOp (y n) (z n)) hpt
  obtain ⟨n, hn⟩ := (hfreq (C' + 1)).exists
  linarith [hC' n]

/-- If $\{\mathbf{y}_n\}$ and $\{\mathbf{z}_n\}$ are biorthogonal in $\mathbb{H}$ and
$\|\mathbf{y}_n \mathbf{z}_n\|$ is frequently arbitrarily large, then $\{\mathbf{y}_n\}$ is
not a Schauder basis of $\mathbb{H}$. -/
theorem not_isSchauderBasis_of_biorthogonal_frequently_ge {y z : ℕ → DiracHilbert}
    (hb : IsBiorthogonalSystem y z)
    (hfreq : ∀ M : ℝ, ∃ᶠ n in atTop, M ≤ ‖rankOneOp (y n) (z n)‖) :
    ¬ IsSchauderBasis y := by
  intro hy
  obtain ⟨f, hf⟩ := exists_unbounded_biorthogonal_term_of_frequently_ge hfreq
  obtain ⟨C, hC⟩ := hy.bddAbove_term_norm hb f
  obtain ⟨n, hn⟩ := (hf (C + 1)).exists
  linarith [hC n]

/-- If $\{\mathbf{y}_n\}$ and $\{\mathbf{z}_n\}$ are biorthogonal in $\mathbb{H}$ and
$\overline{\lim}_{n \to \infty} \|\mathbf{y}_n \mathbf{z}_n\| = \infty$, then $\{\mathbf{y}_n\}$
is not a Schauder basis of $\mathbb{H}$. -/
theorem not_isSchauderBasis_of_biorthogonal_limsup_eq_top {y z : ℕ → DiracHilbert}
    (hb : IsBiorthogonalSystem y z)
    (hlim : Filter.limsup (fun n ↦ (‖rankOneOp (y n) (z n)‖ : EReal)) atTop = ⊤) :
    ¬ IsSchauderBasis y := by
  refine not_isSchauderBasis_of_biorthogonal_frequently_ge hb fun M ↦ ?_
  have hlt : (M : EReal) < Filter.limsup (fun n ↦ (‖rankOneOp (y n) (z n)‖ : EReal)) atTop := by
    rw [hlim]
    exact EReal.coe_lt_top M
  exact (Filter.frequently_lt_of_lt_limsup (u := fun n ↦ (‖rankOneOp (y n) (z n)‖ : EReal))
    (by isBoundedDefault) hlt).mono fun n hn ↦ (EReal.coe_lt_coe_iff.mp hn).le

/-- Mathlib `SchauderBasis` non-existence form of
`not_isSchauderBasis_of_biorthogonal_frequently_ge`. -/
theorem not_exists_schauderBasis_of_biorthogonal_frequently_ge {y z : ℕ → DiracHilbert}
    (hb : IsBiorthogonalSystem y z)
    (hfreq : ∀ M : ℝ, ∃ᶠ n in atTop, M ≤ ‖rankOneOp (y n) (z n)‖) :
    ¬ ∃ b : SchauderBasis ℂ DiracHilbert, ⇑b = y := by
  rintro ⟨b, rfl⟩
  exact not_isSchauderBasis_of_biorthogonal_frequently_ge hb hfreq
    (IsSchauderBasis.of_schauderBasis b)

/-- Mathlib `SchauderBasis` non-existence form of
`not_isSchauderBasis_of_biorthogonal_limsup_eq_top`. -/
theorem not_exists_schauderBasis_of_biorthogonal_limsup_eq_top {y z : ℕ → DiracHilbert}
    (hb : IsBiorthogonalSystem y z)
    (hlim : Filter.limsup (fun n ↦ (‖rankOneOp (y n) (z n)‖ : EReal)) atTop = ⊤) :
    ¬ ∃ b : SchauderBasis ℂ DiracHilbert, ⇑b = y := by
  rintro ⟨b, rfl⟩
  exact not_isSchauderBasis_of_biorthogonal_limsup_eq_top hb hlim
    (IsSchauderBasis.of_schauderBasis b)

/-! ### Sharpness witness: orthonormal Fourier system on $\mathbb{H}$ -/

private def natToInt (m : ℕ) : ℤ :=
  if m % 2 = 0 then (m / 2 : ℕ) else -((m / 2 + 1 : ℕ) : ℤ)

private def intToNat (k : ℤ) : ℕ :=
  if 0 ≤ k then 2 * k.toNat else 2 * (-k - 1).toNat + 1

private lemma natToInt_intToNat (k : ℤ) : natToInt (intToNat k) = k := by
  unfold natToInt intToNat
  split_ifs with hk hmod
  · have hdiv : (2 * k.toNat) / 2 = k.toNat := by omega
    rw [hdiv, Int.toNat_of_nonneg hk]
  · exfalso; omega
  · exfalso; omega
  · have hdiv : (2 * (-k - 1).toNat + 1) / 2 = (-k - 1).toNat := by omega
    rw [hdiv]
    have hnonneg : 0 ≤ -k - 1 := by omega
    have hcast : (((-k - 1).toNat : ℕ) : ℤ) = -k - 1 := Int.toNat_of_nonneg hnonneg
    omega

private lemma intToNat_natToInt (m : ℕ) : intToNat (natToInt m) = m := by
  unfold natToInt intToNat
  split_ifs with hmod hnonneg
  · have htoNat : (((m / 2 : ℕ) : ℤ)).toNat = m / 2 := Int.toNat_natCast (m / 2)
    rw [htoNat]; omega
  · exfalso; omega
  · exfalso; omega
  · have hsub : -(-((m / 2 + 1 : ℕ) : ℤ)) - 1 = ((m / 2 : ℕ) : ℤ) := by push_cast; ring
    rw [hsub, Int.toNat_natCast]
    omega

private def fourierFun (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * (k : ℂ) * (x : ℂ) * Complex.I) / (Real.sqrt Real.pi : ℂ)

private lemma continuous_fourierFun (k : ℤ) : Continuous (fourierFun k) := by
  unfold fourierFun
  fun_prop

/-- The normalized $k$-th trigonometric mode $x \mapsto \frac{1}{\sqrt{\pi}} e^{2ikx}$ in
$L_2(0, \pi)$. -/
def fourierScalar (k : ℤ) : L2Dirac :=
  ofContinuousOn1 (fourierFun k) (continuous_fourierFun k).continuousOn

private def fourierBasisFun (n : ℕ) (i : Fin 2) (x : ℝ) : ℂ :=
  if i.val = n % 2 then fourierFun (natToInt (n / 2)) x else 0

private lemma continuousOn_fourierBasisFun (n : ℕ) (i : Fin 2) :
    ContinuousOn (fourierBasisFun n i) (Icc 0 Real.pi) := by
  unfold fourierBasisFun
  split_ifs
  · exact (continuous_fourierFun _).continuousOn
  · exact continuousOn_const

/-- Orthonormal Fourier basis of $\mathbb{H} = L_2(0, \pi) \oplus L_2(0, \pi)$ obtained by
interleaving $(\frac{1}{\sqrt{\pi}} e^{2ikx}, 0)$ and $(0, \frac{1}{\sqrt{\pi}} e^{2ikx})$ for
$k \in \mathbb{Z}$. -/
def fourierBasisVec (n : ℕ) : DiracHilbert :=
  ofContinuousOn (fourierBasisFun n) (continuousOn_fourierBasisFun n)

private lemma fourierBasisVec_ofLp_eq (n : ℕ) (i : Fin 2) (hi : i.val = n % 2) :
    (fourierBasisVec n).ofLp i = fourierScalar (natToInt (n / 2)) := by
  rw [fourierBasisVec, ofContinuousOn_ofLp]
  unfold fourierScalar
  have h1 := coeFn_ofContinuousOn1 (fourierBasisFun n i) (continuousOn_fourierBasisFun n i)
  have h2 := coeFn_ofContinuousOn1 (fourierFun (natToInt (n / 2)))
    (continuous_fourierFun (natToInt (n / 2))).continuousOn
  refine Lp.ext_iff.mpr (h1.trans (h2.symm.mono fun x h2x ↦ ?_))
  simp [fourierBasisFun, hi, h2x]

private lemma fourierBasisVec_ofLp_ne (n : ℕ) (i : Fin 2) (hi : i.val ≠ n % 2) :
    (fourierBasisVec n).ofLp i = 0 := by
  rw [fourierBasisVec, ofContinuousOn_ofLp]
  have h1 := coeFn_ofContinuousOn1 (fourierBasisFun n i) (continuousOn_fourierBasisFun n i)
  have h2 := Lp.coeFn_zero ℂ 2 diracMeasure
  refine Lp.ext_iff.mpr (h1.trans (h2.symm.mono fun x h2x ↦ ?_))
  simpa [fourierBasisFun, hi] using h2x

private lemma integral_fourierFun_mul_star (k₁ k₂ : ℤ) :
    (∫ x in (0 : ℝ)..Real.pi, fourierFun k₁ x * star (fourierFun k₂ x)) =
      if k₁ = k₂ then 1 else 0 := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt_sq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hprod : ∀ x : ℝ,
      fourierFun k₁ x * star (fourierFun k₂ x) =
        Complex.exp (2 * ((k₁ - k₂ : ℤ) : ℂ) * (x : ℂ) * Complex.I) / (Real.pi : ℂ) := by
    intro x
    unfold fourierFun
    rw [star_div₀, Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]
    have hconj :
        starRingEnd ℂ (2 * (k₂ : ℂ) * (x : ℂ) * Complex.I) =
          -(2 * (k₂ : ℂ) * (x : ℂ) * Complex.I) := by
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, map_intCast, Complex.conj_I]
      ring
    rw [hconj, div_mul_div_comm, ← Complex.exp_add, hsqrt_sq]
    congr 2
    push_cast
    ring
  simp_rw [hprod]
  by_cases hk : k₁ = k₂
  · subst hk
    simp [hpi_ne]
  · simp only [hk, ↓reduceIte]
    have hdiff : ((k₁ - k₂ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hk)
    let c : ℂ := 2 * ((k₁ - k₂ : ℤ) : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hdiff) Complex.I_ne_zero
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / (c * (Real.pi : ℂ)))
          (Complex.exp (2 * ((k₁ - k₂ : ℤ) : ℂ) * (x : ℂ) * Complex.I) / (Real.pi : ℂ)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1
      have h3 := h2.div_const (c * (Real.pi : ℂ))
      dsimp only [Function.comp_def] at h3
      convert h3 using 1
      have hexp_eq : c * (x : ℂ) = 2 * ((k₁ - k₂ : ℤ) : ℂ) * (x : ℂ) * Complex.I := by
        dsimp [c]; ring
      rw [hexp_eq]
      field_simp [hc, hpi_ne]
    have hint : IntervalIntegrable
        (fun x : ℝ ↦
          Complex.exp (2 * ((k₁ - k₂ : ℤ) : ℂ) * (x : ℂ) * Complex.I) / (Real.pi : ℂ))
        volume 0 Real.pi :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (2 * ((k₁ - k₂ : ℤ) : ℂ) * (x : ℂ) * Complex.I) /
          (Real.pi : ℂ)).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp_pi : Complex.exp (c * (Real.pi : ℂ)) = 1 := by
      have harg : c * (Real.pi : ℂ) = ((k₁ - k₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (k₁ - k₂)
    simp [hexp_pi]

/-- The interleaved Fourier system `fourierBasisVec` is self-biorthogonal (orthonormal) in
$\mathbb{H}$. -/
theorem fourierBasisVec_isBiorthogonal :
    IsBiorthogonalSystem fourierBasisVec fourierBasisVec := by
  intro n₁ n₂
  rw [fourierBasisVec, fourierBasisVec, diracInner_ofContinuousOn]
  have hint : ∀ x : ℝ,
      (fourierBasisFun n₁ 0 x * star (fourierBasisFun n₂ 0 x) +
        fourierBasisFun n₁ 1 x * star (fourierBasisFun n₂ 1 x)) =
      if n₁ % 2 = n₂ % 2 then
        fourierFun (natToInt (n₁ / 2)) x * star (fourierFun (natToInt (n₂ / 2)) x)
      else 0 := by
    intro x
    unfold fourierBasisFun
    have hm1 : n₁ % 2 = 0 ∨ n₁ % 2 = 1 := by omega
    have hm2 : n₂ % 2 = 0 ∨ n₂ % 2 = 1 := by omega
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> simp [h1, h2]
  simp_rw [hint]
  by_cases hp : n₁ % 2 = n₂ % 2
  · simp only [hp, ↓reduceIte, integral_fourierFun_mul_star]
    by_cases hn : n₁ = n₂
    · subst hn; simp
    · have hdiv : n₁ / 2 ≠ n₂ / 2 := by omega
      have hki : natToInt (n₁ / 2) ≠ natToInt (n₂ / 2) := by
        intro heq
        exact hdiv (by simpa [intToNat_natToInt] using congrArg intToNat heq)
      simp [hn, hki]
  · have hn : n₁ ≠ n₂ := fun h ↦ hp (by simp [h])
    simp [hp, hn]

/-- The interleaved Fourier system `fourierBasisVec` is minimal in $\mathbb{H}$. -/
theorem fourierBasisVec_isMinimal : IsMinimalSystem fourierBasisVec :=
  IsMinimalSystem.of_biorthogonal fourierBasisVec_isBiorthogonal

private lemma eq_zero_of_forall_inner_fourierScalar_eq_zero (g : L2Dirac)
    (hg : ∀ k : ℤ, ⟪fourierScalar k, g⟫_ℂ = 0) : g = 0 := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hmemIoc : MemLp (g : ℝ → ℂ) 2 (volume.restrict (Ioc 0 (0 + Real.pi))) := by
    rw [zero_add, ← diracMeasure_eq_restrict_Ioc]
    exact Lp.memLp g
  have hmemCircle : MemLp (AddCircle.liftIoc Real.pi 0 (g : ℝ → ℂ)) 2 AddCircle.haarAddCircle :=
    hmemIoc.memLp_liftIoc.haarAddCircle
  let G : Lp ℂ 2 (@AddCircle.haarAddCircle Real.pi _) := hmemCircle.toLp _
  have hcoeff : ∀ k : ℤ, fourierBasis.repr G k = 0 := by
    intro k
    rw [fourierBasis_repr, fourierCoeff_congr_ae hmemCircle.coeFn_toLp,
      fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral, zero_add, sub_zero, one_div,
      Complex.real_smul]
    have hinner :
        ⟪fourierScalar k, g⟫_ℂ =
          ∫ x in (0 : ℝ)..Real.pi, star (fourierFun k x) * (g : ℝ → ℂ) x := by
      rw [L2.inner_def, ← integral_diracMeasure_eq_intervalIntegral]
      refine integral_congr_ae ?_
      have hf := coeFn_ofContinuousOn1 (fourierFun k) (continuous_fourierFun k).continuousOn
      filter_upwards [hf] with x hx
      simp [fourierScalar, hx, mul_comm]
    have hfun : ∀ x : ℝ,
        fourier (-k) (x : AddCircle Real.pi) • (g : ℝ → ℂ) x =
          (Real.sqrt Real.pi : ℂ) * (star (fourierFun k x) * (g : ℝ → ℂ) x) := by
      intro x
      rw [smul_eq_mul, fourier_coe_apply]
      unfold fourierFun
      rw [star_div₀, Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]
      have hconj :
          starRingEnd ℂ (2 * (k : ℂ) * (x : ℂ) * Complex.I) =
            2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ) / (Real.pi : ℂ) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, map_intCast, Complex.conj_I]
        field_simp [hpi]
      rw [hconj]
      have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hsqrt_ne]
    simp_rw [hfun]
    rw [intervalIntegral.integral_const_mul, ← hinner, hg k, mul_zero, mul_zero]
  have hG0 : G = 0 := by
    apply fourierBasis.repr.injective
    ext k
    simp [hcoeff k]
  have hL2norm : ‖G‖ ^ 2 = 0 := by simp [hG0]
  have hintG :
      ‖G‖ ^ 2 = ∫ t : AddCircle Real.pi, ‖(G : AddCircle Real.pi → ℂ) t‖ ^ 2
        ∂AddCircle.haarAddCircle := by
    have hre := (RCLike.ext_iff.mp (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) G)).1
    rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) G G)] at hre
    simpa [inner_self_eq_norm_sq, ← Complex.ofReal_pow] using hre.symm
  have hae_lift :
      (G : AddCircle Real.pi → ℂ) =ᵐ[AddCircle.haarAddCircle]
        AddCircle.liftIoc Real.pi 0 (g : ℝ → ℂ) := hmemCircle.coeFn_toLp
  have hcongr_circle :
      (∫ t : AddCircle Real.pi, ‖(G : AddCircle Real.pi → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∫ t : AddCircle Real.pi, AddCircle.liftIoc Real.pi 0 (fun x ↦ ‖(g : ℝ → ℂ) x‖ ^ 2) t
        ∂AddCircle.haarAddCircle :=
    integral_congr_ae (hae_lift.mono fun t ht ↦ by
      change ‖(G : AddCircle Real.pi → ℂ) t‖ ^ 2 = ‖AddCircle.liftIoc Real.pi 0 (g : ℝ → ℂ) t‖ ^ 2
      rw [ht])
  conv_rhs at hcongr_circle =>
    rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
      AddCircle.integral_liftIoc_eq_intervalIntegral, zero_add]
  have hzero_int : (Real.pi)⁻¹ * ∫ x in (0 : ℝ)..Real.pi, ‖(g : ℝ → ℂ) x‖ ^ 2 = 0 := by
    linarith [hL2norm, hintG, hcongr_circle]
  have hgnorm : ‖g‖ ^ 2 = 0 := by
    rw [norm_sq_l2Dirac_eq_integral]
    exact (mul_eq_zero.mp hzero_int).resolve_left (inv_ne_zero Real.pi_ne_zero)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hgnorm)

/-- The interleaved Fourier system `fourierBasisVec` is complete in $\mathbb{H}$. -/
theorem fourierBasisVec_isComplete : IsCompleteSystem fourierBasisVec := by
  rw [isCompleteSystem_iff_forall_diracInner_eq_zero]
  intro f hf
  have hcomp0 : ∀ k : ℤ, ⟪fourierScalar k, f.ofLp 0⟫_ℂ = 0 := by
    intro k
    let m := intToNat k
    have h0 := hf (2 * m)
    rw [diracInner_def, PiLp.inner_apply, Fin.sum_univ_two,
      fourierBasisVec_ofLp_eq (2 * m) 0 (by omega),
      fourierBasisVec_ofLp_ne (2 * m) 1 (by omega), inner_zero_left, add_zero] at h0
    have hm : natToInt ((2 * m) / 2) = k := by
      have hdiv : (2 * m) / 2 = m := by omega
      rw [hdiv]
      exact natToInt_intToNat k
    rwa [hm] at h0
  have hcomp1 : ∀ k : ℤ, ⟪fourierScalar k, f.ofLp 1⟫_ℂ = 0 := by
    intro k
    let m := intToNat k
    have h1 := hf (2 * m + 1)
    rw [diracInner_def, PiLp.inner_apply, Fin.sum_univ_two,
      fourierBasisVec_ofLp_ne (2 * m + 1) 0 (by omega),
      fourierBasisVec_ofLp_eq (2 * m + 1) 1 (by omega), inner_zero_left, zero_add] at h1
    have hm : natToInt ((2 * m + 1) / 2) = k := by
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]
      exact natToInt_intToNat k
    rwa [hm] at h1
  ext i : 1
  fin_cases i
  · exact eq_zero_of_forall_inner_fourierScalar_eq_zero (f.ofLp 0) hcomp0
  · exact eq_zero_of_forall_inner_fourierScalar_eq_zero (f.ofLp 1) hcomp1

/-- Each element of `fourierBasisVec` has unit norm in $\mathbb{H}$. -/
@[simp]
theorem norm_fourierBasisVec (n : ℕ) : ‖fourierBasisVec n‖ = 1 := by
  have h1 : (‖fourierBasisVec n‖ : ℂ) ^ 2 = 1 := by
    rw [← diracInner_self_eq_norm_sq, fourierBasisVec_isBiorthogonal.self n]
  have h2 : ‖fourierBasisVec n‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg (fourierBasisVec n)]

/-- Sharpness witness: for the orthonormal Fourier basis `fourierBasisVec`, every diagonal
rank-one operator has unit norm $\|\mathbf{y}_n \mathbf{y}_n\| = 1$. -/
@[simp]
theorem norm_rankOneOp_fourierBasisVec (n : ℕ) :
    ‖rankOneOp (fourierBasisVec n) (fourierBasisVec n)‖ = 1 := by
  rw [norm_rankOneOp_eq, norm_fourierBasisVec, mul_one]

end Papers.arxiv_2506_17102
