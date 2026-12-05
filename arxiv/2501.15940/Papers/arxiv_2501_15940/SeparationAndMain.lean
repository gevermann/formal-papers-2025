module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Sun, Zhenghe Zhang, "Equivalent
   Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences", arXiv:2501.15940,
   https://arxiv.org/abs/2501.15940, DOI: https://doi.org/10.3934/dcds.2025128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15940.InvariantDirections

import Papers.arxiv_2501_15940.DominationToSingular
import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Metric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Hull Compactness, Separation of $E^s$ and $E^u$, Domination, and Main Theorem

This module formalizes Section 4.2 (L820–966) and Theorem `\label{t:main}` (Section 1, L165–167)
of `main.tex` (`arXiv:2501.15940`):

1. **Sequence hull compactness and shift homeomorphism** (Section 4.2, L820–833): proves
   `seqHull_isCompact` by Tychonoff's theorem on $\prod_{\mathbb{Z}} \overline{B}_M(0)$, constructs
   the restricted shift homeomorphism `hullShift : seqHull B ≃ₜ seqHull B` and evaluation map
   `hullEvalOn B`, identifies its cocycle orbits and products, and proves density of the shift
   orbit `hullPoint B`.
2. **Transfer of (SVG) and (FI) to the hull cocycle (`\label{p:seq_to_cocycle_svgFI}`)**: proves
   `HasSVGAndFI B ↔ CocycleHasSVGAndFI (hullShift B) (hullEvalOn B)` and uniform inheritance of
   boundedness, (SVG), and (FI) by every $\omega \in \mathrm{Hull}(B)$.
3. **Continuous invariant cocycle bundles (`cocycleSLim`, `cocycleULim`)**: for any topological
   cocycle $(T, A)$ with continuous uniformly bounded $A$ satisfying `CocycleHasSVGWith`, proves
   uniform exponential convergence from `sDir`/`uDir`, continuity (`continuous_cocycleSLim`,
   `continuous_cocycleULim`), and cocycle invariance (`cocycleSLim_invariant`,
   `cocycleULim_invariant`).
4. **Uniform separation of $E^s$ and $E^u$ (`\label{l:EsAwayFromEu}`)**: handles Case I
   ($\inf_j \lvert\det B(j)\rvert > 0$) by rescaling to $\mathrm{SL}(2, \mathbb{C})$ and the
   `(UEG)` / upper-bound termination argument, handles Case II ($\inf_j \lvert\det B(j)\rvert = 0$)
   via a singular hull limit $\tilde\omega \in \mathrm{Hull}(B)$ and density of the shift orbit,
   combines with the singular case to deduce $E^u(j) \neq E^s(j)$ for all $j$, and obtains
   $\inf_j d(E^u(j), E^s(j)) > 0$ by compactness of $\mathrm{Hull}(B)$.
5. **Domination of $E^u$ over $E^s$ (`\label{l:EuDominatesEs}`)**: proves the uniform-in-`(M, C,
   \mu, \delta)` domination threshold `exists_domination_of_sep_and_svg` and deduces condition (b)
   for bounded sequences satisfying (SVG) and (FI).
6. **Main Theorem (`\label{t:main}`)**: combines the sufficiency construction with Section 3
   (`hasSVGAndFI_of_dominatedSplitting`) to establish `HasDominatedSplitting B ↔ HasSVGAndFI B` for
   all bounded $\mathrm{M}(2, \mathbb{C})$-sequences.

## Main declarations

* `Papers.«arxiv-2501.15940».norm_le_of_mem_seqHull`,
  `Papers.«arxiv-2501.15940».seqHull_isCompact`, `Papers.«arxiv-2501.15940».hullShift`,
  `Papers.«arxiv-2501.15940».hullEvalOn`, `Papers.«arxiv-2501.15940».hullPoint`,
  `Papers.«arxiv-2501.15940».dense_range_hullPoint`.
* `Papers.«arxiv-2501.15940».cocycleHasSVGAndFI_hull_iff` (`\label{p:seq_to_cocycle_svgFI}`),
  `Papers.«arxiv-2501.15940».cocycleOrbit_hasSVGAndFI_of_mem_seqHull`.
* `Papers.«arxiv-2501.15940».cocycleSLim`, `Papers.«arxiv-2501.15940».cocycleULim`,
  `Papers.«arxiv-2501.15940».continuous_cocycleSLim`,
  `Papers.«arxiv-2501.15940».continuous_cocycleULim`,
  `Papers.«arxiv-2501.15940».cocycleSLim_invariant`,
  `Papers.«arxiv-2501.15940».cocycleULim_invariant`.
* `Papers.«arxiv-2501.15940».uLim_ne_sLim_of_det_ne_zero`,
  `Papers.«arxiv-2501.15940».uLim_ne_sLim_of_svg_fi`,
  `Papers.«arxiv-2501.15940».exists_pos_le_cp1Dist_uLim_sLim`,
  `Papers.«arxiv-2501.15940».inf_cp1Dist_uLim_sLim_pos` (`\label{l:EsAwayFromEu}`).
* `Papers.«arxiv-2501.15940».exists_domination_of_sep_and_svg`,
  `Papers.«arxiv-2501.15940».exists_domination_of_svg_fi` (`\label{l:EuDominatesEs}`).
* `Papers.«arxiv-2501.15940».hasDominatedSplitting_of_svg_fi`,
  `Papers.«arxiv-2501.15940».hasDominatedSplitting_iff_svg_fi` (`\label{t:main}`).

## Source correspondence

Citing `main.tex` (`arXiv:2501.15940`):
* Section 4.2 (L820–833): `seqHull_isCompact`, `hullShift`, `hullEvalOn`, `hullPoint`,
  `dense_range_hullPoint`.
* Proposition `\label{p:seq_to_cocycle_svgFI}` (L834–852): `cocycleHasSVGAndFI_hull_iff`.
* Lemma `\label{l:EsAwayFromEu}` (L854–945): `uLim_ne_sLim_of_det_ne_zero`,
  `uLim_ne_sLim_of_svg_fi`, `exists_pos_le_cp1Dist_uLim_sLim`, `inf_cp1Dist_uLim_sLim_pos`.
* Lemma `\label{l:EuDominatesEs}` (L948–966): `exists_domination_of_sep_and_svg`,
  `exists_domination_of_svg_fi`.
* Theorem `\label{t:main}` (Section 1, L165–167): `hasDominatedSplitting_of_svg_fi`,
  `hasDominatedSplitting_iff_svg_fi`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2501_15940

open TauCeti.ComplexProjectiveSpace

/-! ### 1. Sequence hull compactness and shift homeomorphism (L820–833) -/

section HullCompactness

/-- Uniform norm bound transfers from $B$ to every sequence $\omega \in \mathrm{Hull}(B)$. -/
theorem norm_le_of_mem_seqHull {B : ℤ → Mat2ℂ} {M : ℝ} (hB : ∀ j : ℤ, ‖B j‖ ≤ M)
    {ω : ℤ → Mat2ℂ} (hω : ω ∈ seqHull B) (k : ℤ) : ‖ω k‖ ≤ M := by
  rw [seqHull_def] at hω
  let S : Set (ℤ → Mat2ℂ) := Set.pi Set.univ fun _ : ℤ ↦ Metric.closedBall (0 : Mat2ℂ) M
  have hS_closed : IsClosed S := isClosed_set_pi fun _ _ ↦ Metric.isClosed_closedBall
  have hrange : Set.range (fun n : ℤ ↦ homeoIter leftShift n B) ⊆ S := by
    rintro _ ⟨n, rfl⟩ m _
    simp only [Metric.mem_closedBall, dist_zero_right, homeoIter_leftShift_apply]
    exact hB (m + n)
  have hmem : ω ∈ S := closure_minimal hrange hS_closed hω
  simpa [S, Metric.mem_closedBall, dist_zero_right] using hmem k (Set.mem_univ k)

/-- Compactness of the sequence hull $\mathrm{Hull}(B)$ for every bounded sequence $B$
(Section 4.2, L820–832). -/
theorem seqHull_isCompact {B : ℤ → Mat2ℂ} (hB : IsBoundedSeq B) : IsCompact (seqHull B) := by
  rcases (isBoundedSeq_def B).1 hB with ⟨M, _, hM⟩
  have : ProperSpace Mat2ℂ := FiniteDimensional.proper ℂ Mat2ℂ
  let S : Set (ℤ → Mat2ℂ) := Set.pi Set.univ fun _ : ℤ ↦ Metric.closedBall (0 : Mat2ℂ) M
  have hS_compact : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : Mat2ℂ) M
  have hsub : seqHull B ⊆ S := fun ω hω k _ ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      norm_le_of_mem_seqHull (fun j ↦ (hM j).le) hω k
  have hclosed : IsClosed (seqHull B) := by rw [seqHull_def]; exact isClosed_closure
  exact hS_compact.of_isClosed_subset hclosed hsub

/-- `seqHull B` is invariant under the forward left shift. -/
theorem leftShift_mem_seqHull {B : ℤ → Mat2ℂ} {ω : ℤ → Mat2ℂ} (hω : ω ∈ seqHull B) :
    leftShift ω ∈ seqHull B := by
  rw [seqHull_def] at hω ⊢
  have himg : leftShift '' Set.range (fun n : ℤ ↦ homeoIter leftShift n B) ⊆
      Set.range (fun n : ℤ ↦ homeoIter leftShift n B) := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n + 1, homeoIter_add_one leftShift n B⟩
  exact closure_mono himg
    (image_closure_subset_closure_image leftShift.continuous ⟨ω, hω, rfl⟩)

/-- `seqHull B` is invariant under the backward left shift. -/
theorem leftShift_symm_mem_seqHull {B : ℤ → Mat2ℂ} {ω : ℤ → Mat2ℂ} (hω : ω ∈ seqHull B) :
    leftShift.symm ω ∈ seqHull B := by
  rw [seqHull_def] at hω ⊢
  have himg : leftShift.symm '' Set.range (fun n : ℤ ↦ homeoIter leftShift n B) ⊆
      Set.range (fun n : ℤ ↦ homeoIter leftShift n B) := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n - 1, homeoIter_sub_one leftShift n B⟩
  exact closure_mono himg
    (image_closure_subset_closure_image leftShift.symm.continuous ⟨ω, hω, rfl⟩)

/-- Restricted left-shift homeomorphism $T : \mathrm{Hull}(B) \simeq_t \mathrm{Hull}(B)$
(Section 4.2, L832). -/
def hullShift (B : ℤ → Mat2ℂ) : seqHull B ≃ₜ seqHull B where
  toFun ω := ⟨leftShift ω.1, leftShift_mem_seqHull ω.2⟩
  invFun ω := ⟨leftShift.symm ω.1, leftShift_symm_mem_seqHull ω.2⟩
  left_inv ω := Subtype.ext (leftShift.left_inv ω.1)
  right_inv ω := Subtype.ext (leftShift.right_inv ω.1)
  continuous_toFun := (leftShift.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (leftShift.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Coordinate evaluation of `hullShift`. -/
@[simp, grind =]
theorem hullShift_apply (B : ℤ → Mat2ℂ) (ω : seqHull B) (k : ℤ) :
    (hullShift B ω).1 k = ω.1 (k + 1) :=
  leftShift_apply ω.1 k

/-- Coordinate evaluation of `(hullShift B).symm`. -/
@[simp, grind =]
theorem hullShift_symm_apply (B : ℤ → Mat2ℂ) (ω : seqHull B) (k : ℤ) :
    ((hullShift B).symm ω).1 k = ω.1 (k - 1) :=
  leftShift_symm_apply ω.1 k

/-- Integer iterates of `hullShift`: `(homeoIter (hullShift B) j ω).1 k = ω.1 (k + j)`. -/
@[simp, grind =]
theorem hullShift_iter (B : ℤ → Mat2ℂ) (j : ℤ) (ω : seqHull B) (k : ℤ) :
    (homeoIter (hullShift B) j ω).1 k = ω.1 (k + j) := by
  induction j using Int.induction_on generalizing k with
  | zero => simp
  | succ i ih =>
    rw [homeoIter_add_one, hullShift_apply, ih]
    exact congrArg ω.1 (by ring)
  | pred i ih =>
    rw [homeoIter_sub_one, hullShift_symm_apply, ih]
    exact congrArg ω.1 (by ring)

/-- Coordinate-0 evaluation map $F : \mathrm{Hull}(B) \to \mathrm{M}(2, \mathbb{C})$,
$F(\omega) = \omega_0$ (Section 4.2, L832). -/
def hullEvalOn (B : ℤ → Mat2ℂ) (ω : seqHull B) : Mat2ℂ :=
  hullEval ω.1

/-- Unfolding identity for `hullEvalOn`. -/
theorem hullEvalOn_def (B : ℤ → Mat2ℂ) (ω : seqHull B) :
    hullEvalOn B ω = ω.1 0 :=
  hullEval_def ω.1

/-- Continuity of `hullEvalOn B`. -/
@[continuity, fun_prop]
theorem continuous_hullEvalOn (B : ℤ → Mat2ℂ) : Continuous (hullEvalOn B) :=
  continuous_hullEval.comp continuous_subtype_val

/-- The cocycle orbit of $\omega \in \mathrm{Hull}(B)$ under `(hullShift B, hullEvalOn B)` is
$\omega$ itself. -/
@[simp, grind =]
theorem cocycleOrbit_hullEvalOn (B : ℤ → Mat2ℂ) (ω : seqHull B) :
    cocycleOrbit (hullShift B) (hullEvalOn B) ω = ω.1 := by
  funext j
  simp [cocycleOrbit_def, hullEvalOn_def]

/-- The cocycle product along `(hullShift B, hullEvalOn B)` equals `seqProd ω.1 n 0`. -/
@[simp, grind =]
theorem cocycleProd_hullEvalOn (B : ℤ → Mat2ℂ) (n : ℕ) (ω : seqHull B) :
    cocycleProd (hullShift B) (hullEvalOn B) n ω = seqProd ω.1 n 0 := by
  rw [cocycleProd_def, cocycleOrbit_hullEvalOn]

/-- Every shifted sequence `fun k ↦ B (k + j)` belongs to `seqHull B`. -/
theorem mem_seqHull_shift (B : ℤ → Mat2ℂ) (j : ℤ) :
    (fun k ↦ B (k + j)) ∈ seqHull B := by
  have heq : (fun k ↦ B (k + j)) = homeoIter leftShift j B := by
    funext k; simp
  rw [heq]
  exact homeoIter_leftShift_mem_seqHull B j

/-- The $j$-th shifted point $T^j(B)$ viewed as an element of `seqHull B`. -/
def hullPoint (B : ℤ → Mat2ℂ) (j : ℤ) : seqHull B :=
  ⟨homeoIter leftShift j B, homeoIter_leftShift_mem_seqHull B j⟩

/-- Coordinate evaluation of `hullPoint B j`. -/
@[simp, grind =]
theorem hullPoint_apply (B : ℤ → Mat2ℂ) (j k : ℤ) :
    (hullPoint B j).1 k = B (k + j) := by
  simp [hullPoint]

/-- Action of `hullShift` on `hullPoint`: $T(T^j B) = T^{j + 1} B$. -/
@[simp, grind =]
theorem hullShift_hullPoint (B : ℤ → Mat2ℂ) (j : ℤ) :
    hullShift B (hullPoint B j) = hullPoint B (j + 1) := by
  apply Subtype.ext
  funext k
  rw [hullShift_apply, hullPoint_apply, hullPoint_apply]
  congr 1; ring

/-- `hullPoint B j` is the $j$-th iterate of `hullPoint B 0` under `hullShift B`. -/
theorem hullPoint_eq_homeoIter (B : ℤ → Mat2ℂ) (j : ℤ) :
    hullPoint B j = homeoIter (hullShift B) j (hullPoint B 0) := by
  apply Subtype.ext
  funext k
  simp [hullShift_iter]

/-- Cocycle product evaluated at `hullPoint B j` equals $B_n(j)$. -/
theorem cocycleProd_hullPoint (B : ℤ → Mat2ℂ) (n : ℕ) (j : ℤ) :
    cocycleProd (hullShift B) (hullEvalOn B) n (hullPoint B j) = seqProd B n j := by
  rw [cocycleProd_hullEvalOn]
  have heq : (hullPoint B j).1 = fun k ↦ B (k + j) := funext (hullPoint_apply B j)
  rw [heq, seqProd_shift, zero_add]

/-- The shift orbit $\{T^j(B) : j \in \mathbb{Z}\}$ is dense in `seqHull B`. -/
theorem dense_range_hullPoint (B : ℤ → Mat2ℂ) : DenseRange (hullPoint B) := by
  intro ω
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have himg : Subtype.val '' Set.range (hullPoint B) =
      Set.range (fun j : ℤ ↦ homeoIter leftShift j B) := by
    ext x
    simp [hullPoint]
  rw [himg, ← seqHull_def]
  exact ω.2

end HullCompactness

/-! ### 2. Transfer of (SVG) and (FI) to the hull cocycle (`\label{p:seq_to_cocycle_svgFI}`) -/

section HullSVGFI

/-- Helper: an inequality between continuous real-valued functions holding on a dense range holds
everywhere. -/
private theorem le_of_denseRange {α ι : Type*} [TopologicalSpace α] {p : ι → α}
    (hp : DenseRange p) {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ i : ι, f (p i) ≤ g (p i)) (x : α) : f x ≤ g x := by
  have hclosed : IsClosed {y : α | f y ≤ g y} := isClosed_le hf hg
  have hsub : Set.range p ⊆ {y : α | f y ≤ g y} := by
    rintro _ ⟨i, rfl⟩; exact hle i
  have hcl : closure (Set.range p) ⊆ {y : α | f y ≤ g y} := closure_minimal hsub hclosed
  rw [hp.closure_eq] at hcl
  exact hcl (Set.mem_univ x)

/-- Exact-parameter transfer of (SVG) and (FI) from a sequence $B$ to its hull cocycle
`(hullShift B, hullEvalOn B)` (forward half of Proposition `\label{p:seq_to_cocycle_svgFI}`). -/
theorem cocycleHasSVGWith_and_FIWith_hull {B : ℤ → Mat2ℂ} {C μ ε : ℝ}
    (hsvg : HasSVGWith B C μ) (hfi : HasFIWith B C μ ε) :
    CocycleHasSVGWith (hullShift B) (hullEvalOn B) C μ ∧
      CocycleHasFIWith (hullShift B) (hullEvalOn B) C μ ε := by
  obtain ⟨hC, hμ, hne_B⟩ := hsvg.pos_and_ne
  obtain ⟨_, _, hε, hεμ⟩ := hfi.pos_params
  have hcont_prod : ∀ m : ℕ, Continuous (cocycleProd (hullShift B) (hullEvalOn B) m) :=
    continuous_cocycleProd (hullShift B) (continuous_hullEvalOn B)
  have hne_hull : ∀ (n : ℕ) (ω : seqHull B),
      cocycleProd (hullShift B) (hullEvalOn B) (n + 1) ω ≠ 0 := by
    intro n ω
    obtain ⟨c, hc_pos, hc_le⟩ := exists_lower_bound_seqProd_of_svg_fi hsvg hfi (n + 1)
    have hlow : c ≤ sigma1 (cocycleProd (hullShift B) (hullEvalOn B) (n + 1) ω) :=
      le_of_denseRange (dense_range_hullPoint B) continuous_const
        (continuous_sigma1.comp (hcont_prod (n + 1))) (fun j ↦ by
          dsimp only [Function.comp_apply]
          rw [cocycleProd_hullPoint, sigma1_def]
          exact hc_le j) ω
    exact sigma1_pos_iff.1 (lt_of_lt_of_le hc_pos hlow)
  have hpass : ∀ (n : ℕ) (M_n : ℝ) (σ : Mat2ℂ → ℝ), Continuous σ →
      (∀ j : ℤ, max (σ (seqProd B n j) / sigma1 (seqProd B (n + 1) j))
        (σ (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j)) ≤ M_n) →
      ∀ ω : seqHull B,
        max (σ (cocycleProd (hullShift B) (hullEvalOn B) n ω) /
            sigma1 (cocycleProd (hullShift B) (hullEvalOn B) (n + 1) ω))
          (σ (cocycleProd (hullShift B) (hullEvalOn B) n (hullShift B ω)) /
            sigma1 (cocycleProd (hullShift B) (hullEvalOn B) (n + 1) ω)) ≤ M_n := by
    intro n M_n σ hσ hMn ω
    have hs1_pos : 0 < sigma1 (cocycleProd (hullShift B) (hullEvalOn B) (n + 1) ω) :=
      sigma1_pos_iff.2 (hne_hull n ω)
    have h1 : σ (cocycleProd (hullShift B) (hullEvalOn B) n ω) ≤
        M_n * sigma1 (cocycleProd (hullShift B) (hullEvalOn B) (n + 1) ω) :=
      le_of_denseRange (dense_range_hullPoint B) (hσ.comp (hcont_prod n))
        (continuous_const.mul (continuous_sigma1.comp (hcont_prod (n + 1)))) (fun j ↦ by
          dsimp only [Function.comp_apply, Pi.mul_apply]
          rw [cocycleProd_hullPoint, cocycleProd_hullPoint]
          exact (div_le_iff₀ (sigma1_pos_iff.2 (hne_B n j))).1 ((le_max_left _ _).trans (hMn j))) ω
    have h2 : σ (cocycleProd (hullShift B) (hullEvalOn B) n (hullShift B ω)) ≤
        M_n * sigma1 (cocycleProd (hullShift B) (hullEvalOn B) (n + 1) ω) :=
      le_of_denseRange (dense_range_hullPoint B)
        (hσ.comp ((hcont_prod n).comp (hullShift B).continuous))
        (continuous_const.mul (continuous_sigma1.comp (hcont_prod (n + 1)))) (fun j ↦ by
          dsimp only [Function.comp_apply, Pi.mul_apply]
          rw [hullShift_hullPoint, cocycleProd_hullPoint, cocycleProd_hullPoint]
          exact (div_le_iff₀ (sigma1_pos_iff.2 (hne_B n j))).1 ((le_max_right _ _).trans (hMn j))) ω
    exact max_le ((div_le_iff₀ hs1_pos).2 h1) ((div_le_iff₀ hs1_pos).2 h2)
  constructor
  · rw [cocycleHasSVGWith_def]
    refine ⟨hC, hμ, hne_hull, fun n ↦ ?_⟩
    rcases (hasSVGWith_def B C μ).1 hsvg with ⟨_, _, _, hbound⟩
    rcases hbound n with ⟨M_n, hMn_lt, hMn_le⟩
    exact ⟨M_n, hMn_lt, hpass n M_n sigma2 continuous_sigma2 hMn_le⟩
  · rw [cocycleHasFIWith_def]
    refine ⟨hC, hμ, hε, hεμ, hne_hull, fun n hn ↦ ?_⟩
    rcases (hasFIWith_def B C μ ε).1 hfi with ⟨_, _, _, _, _, hbound⟩
    rcases hbound n hn with ⟨M_n, hMn_lt, hMn_le⟩
    exact ⟨M_n, hMn_lt, hpass n M_n sigma1 continuous_sigma1 hMn_le⟩

/-- Proposition `\label{p:seq_to_cocycle_svgFI}` (L834–852): a sequence $B$ satisfies (SVG) and
(FI) if and only if its hull cocycle `(hullShift B, hullEvalOn B)` satisfies (SVG) and (FI). -/
theorem cocycleHasSVGAndFI_hull_iff (B : ℤ → Mat2ℂ) :
    HasSVGAndFI B ↔ CocycleHasSVGAndFI (hullShift B) (hullEvalOn B) := by
  constructor
  · intro h
    rcases (hasSVGAndFI_def B).1 h with ⟨C, μ, ε, hsvg, hfi⟩
    rw [cocycleHasSVGAndFI_def]
    exact ⟨C, μ, ε, cocycleHasSVGWith_and_FIWith_hull hsvg hfi⟩
  · intro h
    rcases (cocycleHasSVGAndFI_def _ _).1 h with ⟨C, μ, ε, hsvg, hfi⟩
    have horb : cocycleOrbit (hullShift B) (hullEvalOn B) (hullPoint B 0) = B := by
      funext j; simp
    rw [hasSVGAndFI_def]
    refine ⟨C, μ, ε, ?_, ?_⟩
    · simpa [horb] using hsvg.orbit (hullPoint B 0)
    · simpa [horb] using hfi.orbit (hullPoint B 0)

/-- Exact-parameter transfer of (SVG) and (FI) to every element $\omega \in \mathrm{Hull}(B)$. -/
theorem hasSVGWith_and_FIWith_of_mem_seqHull {B : ℤ → Mat2ℂ} {C μ ε : ℝ}
    (hsvg : HasSVGWith B C μ) (hfi : HasFIWith B C μ ε)
    {ω : ℤ → Mat2ℂ} (hω : ω ∈ seqHull B) :
    HasSVGWith ω C μ ∧ HasFIWith ω C μ ε := by
  obtain ⟨hsvg_hull, hfi_hull⟩ := cocycleHasSVGWith_and_FIWith_hull hsvg hfi
  have h1 := hsvg_hull.orbit ⟨ω, hω⟩
  have h2 := hfi_hull.orbit ⟨ω, hω⟩
  rw [cocycleOrbit_hullEvalOn] at h1 h2
  exact ⟨h1, h2⟩

/-- Every element $\omega \in \mathrm{Hull}(B)$ of a bounded (SVG)+(FI) sequence is again bounded
and satisfies (SVG) and (FI). -/
theorem cocycleOrbit_hasSVGAndFI_of_mem_seqHull {B : ℤ → Mat2ℂ}
    (hB : IsBoundedSeq B) (hsvgfi : HasSVGAndFI B) {ω : ℤ → Mat2ℂ} (hω : ω ∈ seqHull B) :
    IsBoundedSeq ω ∧ HasSVGAndFI ω := by
  rcases (isBoundedSeq_def B).1 hB with ⟨M, hM, hBM⟩
  rcases (hasSVGAndFI_def B).1 hsvgfi with ⟨C, μ, ε, hsvg, hfi⟩
  refine ⟨?_, ?_⟩
  · rw [isBoundedSeq_def]
    refine ⟨M + 1, by linarith, fun k ↦ ?_⟩
    have hle := norm_le_of_mem_seqHull (fun j ↦ (hBM j).le) hω k
    linarith
  · rw [hasSVGAndFI_def]
    exact ⟨C, μ, ε, hasSVGWith_and_FIWith_of_mem_seqHull hsvg hfi hω⟩

end HullSVGFI

/-! ### 3. Continuous invariant bundles for topological cocycles -/

section CocycleBundles

/-- Stable invariant bundle $E^s(\omega) = E^s_{B^\omega}(0)$ of a cocycle $(T, A)$. -/
def cocycleSLim {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ) (ω : Ω) : CP1 :=
  sLim (cocycleOrbit T A ω) 0

/-- Unfolding identity for `cocycleSLim`. -/
theorem cocycleSLim_def {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ) (ω : Ω) :
    cocycleSLim T A ω = sLim (cocycleOrbit T A ω) 0 := by rfl

/-- Unstable invariant bundle $E^u(\omega) = E^u_{B^\omega}(0)$ of a cocycle $(T, A)$. -/
def cocycleULim {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ) (ω : Ω) : CP1 :=
  uLim (cocycleOrbit T A ω) 0

/-- Unfolding identity for `cocycleULim`. -/
theorem cocycleULim_def {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ) (ω : Ω) :
    cocycleULim T A ω = uLim (cocycleOrbit T A ω) 0 := by rfl

/-- Orbit shift compatibility for `cocycleSLim`:
`cocycleSLim T A (homeoIter T j ω) = sLim (cocycleOrbit T A ω) j`. -/
theorem cocycleSLim_homeoIter {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ)
    (j : ℤ) (ω : Ω) :
    cocycleSLim T A (homeoIter T j ω) = sLim (cocycleOrbit T A ω) j := by
  have horb : cocycleOrbit T A (homeoIter T j ω) = fun k ↦ cocycleOrbit T A ω (k + j) := by
    funext k; simp [cocycleOrbit_def, homeoIter_add]
  rw [cocycleSLim_def, horb, sLim_shift, zero_add]

/-- Orbit shift compatibility for `cocycleULim`:
`cocycleULim T A (homeoIter T j ω) = uLim (cocycleOrbit T A ω) j`. -/
theorem cocycleULim_homeoIter {Ω : Type*} [TopologicalSpace Ω] (T : Ω ≃ₜ Ω) (A : Ω → Mat2ℂ)
    (j : ℤ) (ω : Ω) :
    cocycleULim T A (homeoIter T j ω) = uLim (cocycleOrbit T A ω) j := by
  have horb : cocycleOrbit T A (homeoIter T j ω) = fun k ↦ cocycleOrbit T A ω (k + j) := by
    funext k; simp [cocycleOrbit_def, homeoIter_add]
  rw [cocycleULim_def, horb, uLim_shift, zero_add]

/-- Uniform exponential convergence rate `\eqref{eq:Cocycle_unUnivConvEu}` (stable part):
$d(s(A_n(\omega)), E^s(\omega)) \le \frac{4 M C}{1 - \mu^{-1}} \mu^{-n}$. -/
theorem cp1Dist_sDir_cocycleProd_cocycleSLim_le {Ω : Type*} [TopologicalSpace Ω]
    {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ} {M C μ : ℝ}
    (hM : 0 < M) (hA_norm : ∀ ω : Ω, ‖A ω‖ ≤ M) (hsvg : CocycleHasSVGWith T A C μ)
    (n : ℕ) (ω : Ω) :
    cp1Dist (sDir (cocycleProd T A n ω)) (cocycleSLim T A ω) ≤
      (4 * M * C / (1 - μ⁻¹)) * μ ^ (-(n : ℤ)) := by
  have horb_norm : ∀ j : ℤ, ‖cocycleOrbit T A ω j‖ ≤ M := fun j ↦ by
    rw [cocycleOrbit_def]; exact hA_norm (homeoIter T j ω)
  have h := cp1Dist_sSeq_sLim_le hM horb_norm (hsvg.orbit ω) n 0
  simpa [sSeq_def, cocycleProd_def, cocycleSLim_def] using h

/-- Uniform exponential convergence rate `\eqref{eq:Cocycle_unUnivConvEu}` (unstable part):
$d(u(A_n(T^{-n} \omega)), E^u(\omega)) \le \frac{4 M C}{1 - \mu^{-1}} \mu^{-n}$. -/
theorem cp1Dist_uDir_cocycleProd_cocycleULim_le {Ω : Type*} [TopologicalSpace Ω]
    {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ} {M C μ : ℝ}
    (hM : 0 < M) (hA_norm : ∀ ω : Ω, ‖A ω‖ ≤ M) (hsvg : CocycleHasSVGWith T A C μ)
    (n : ℕ) (ω : Ω) :
    cp1Dist (uDir (cocycleProd T A n (homeoIter T (-(n : ℤ)) ω))) (cocycleULim T A ω) ≤
      (4 * M * C / (1 - μ⁻¹)) * μ ^ (-(n : ℤ)) := by
  have horb_norm : ∀ j : ℤ, ‖cocycleOrbit T A ω j‖ ≤ M := fun j ↦ by
    rw [cocycleOrbit_def]; exact hA_norm (homeoIter T j ω)
  have h := cp1Dist_uSeq_uLim_le hM horb_norm (hsvg.orbit ω) n 0
  have hprod : seqProd (cocycleOrbit T A ω) n (0 - (n : ℤ)) =
      cocycleProd T A n (homeoIter T (-(n : ℤ)) ω) := by
    rw [zero_sub, seqProd_cocycleOrbit]
  rw [uSeq_def, hprod, ← cocycleULim_def] at h
  exact h

/-- Helper: a uniform `cp1Dist`-limit of eventually continuous maps into `CP1` is continuous. -/
private theorem continuous_of_uniform_cp1Dist {Ω : Type*} [TopologicalSpace Ω]
    {f : ℕ → Ω → CP1} {g : Ω → CP1} {N₀ : ℕ}
    (hcont : ∀ n : ℕ, N₀ ≤ n → Continuous (f n))
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ (n : ℕ) (ω : Ω), N ≤ n → cp1Dist (f n ω) (g ω) < ε) :
    Continuous g := by
  have hwc : Continuous (fun ω ↦ WithChordal.ofProj (g ω)) := by
    rw [continuous_iff_continuousAt]
    intro ω₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hunif (ε / 2) (by positivity)
    let n : ℕ := max N₀ N₁
    have hn₀ : N₀ ≤ n := le_max_left _ _
    have hn₁ : N₁ ≤ n := le_max_right _ _
    have hfn : Continuous (fun ω ↦ WithChordal.ofProj (f n ω)) := by
      simpa only [Function.comp_def, withChordalHomeomorph_apply] using
        (withChordalHomeomorph 1).continuous.comp (hcont n hn₀)
    have hev := Metric.continuousAt_iff'.1 (hfn.continuousAt (x := ω₀)) (ε / 2) (by positivity)
    refine hev.mono fun ω hω ↦ ?_
    have hd1 : dist (WithChordal.ofProj (g ω)) (WithChordal.ofProj (f n ω)) < ε / 4 := by
      rw [dist_withChordal_ofProj, chordalDist_comm]
      have h1 := hN₁ n ω hn₁
      rw [cp1Dist_def] at h1
      linarith
    have hd2 : dist (WithChordal.ofProj (f n ω₀)) (WithChordal.ofProj (g ω₀)) < ε / 4 := by
      rw [dist_withChordal_ofProj]
      have h1 := hN₁ n ω₀ hn₁
      rw [cp1Dist_def] at h1
      linarith
    calc dist (WithChordal.ofProj (g ω)) (WithChordal.ofProj (g ω₀))
        ≤ dist (WithChordal.ofProj (g ω)) (WithChordal.ofProj (f n ω)) +
            dist (WithChordal.ofProj (f n ω)) (WithChordal.ofProj (g ω₀)) := dist_triangle _ _ _
      _ ≤ dist (WithChordal.ofProj (g ω)) (WithChordal.ofProj (f n ω)) +
            (dist (WithChordal.ofProj (f n ω)) (WithChordal.ofProj (f n ω₀)) +
              dist (WithChordal.ofProj (f n ω₀)) (WithChordal.ofProj (g ω₀))) :=
            add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε / 4 + (ε / 2 + ε / 4) := add_lt_add hd1 (add_lt_add hω hd2)
      _ = ε := by ring
  simpa only [Function.comp_def, withChordalHomeomorph_symm_apply] using
    (withChordalHomeomorph 1).symm.continuous.comp hwc

/-- Helper: geometric tail bound implies uniform `cp1Dist`-convergence. -/
private theorem uniform_cp1Dist_of_geom {Ω : Type*} {f : ℕ → Ω → CP1} {g : Ω → CP1} {K μ : ℝ}
    (hK : 0 ≤ K) (hμ : 1 < μ)
    (hbound : ∀ (n : ℕ) (ω : Ω), cp1Dist (f n ω) (g ω) ≤ K * μ ^ (-(n : ℤ))) :
    ∀ ε > 0, ∃ N : ℕ, ∀ (n : ℕ) (ω : Ω), N ≤ n → cp1Dist (f n ω) (g ω) < ε := by
  intro ε hε
  have hinv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
  have hlim : Tendsto (fun n : ℕ ↦ K * (μ⁻¹) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith))
      hinv_lt).const_mul K
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨N, fun n ω hn ↦ ?_⟩
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hK (pow_nonneg (inv_nonneg.2 (by linarith)) _))] at hdist
  refine lt_of_le_of_lt (hbound n ω) ?_
  simpa [_root_.zpow_neg, zpow_natCast, inv_pow] using hdist

/-- Continuity of the stable cocycle bundle `cocycleSLim T A` under continuity, uniform norm
boundedness, and cocycle (SVG) (Section 4.2, L931). -/
theorem continuous_cocycleSLim {Ω : Type*} [TopologicalSpace Ω] {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ}
    {M C μ : ℝ} (hA : Continuous A) (hM : 0 < M) (hA_norm : ∀ ω : Ω, ‖A ω‖ ≤ M)
    (hsvg : CocycleHasSVGWith T A C μ) :
    Continuous (cocycleSLim T A) := by
  rcases (cocycleHasSVGWith_def T A C μ).1 hsvg with ⟨hC, hμ, _, _⟩
  obtain ⟨N₀, hN₀⟩ := exists_nondeg_threshold_of_svg hM hC hμ
  have hcont : ∀ n : ℕ, N₀ ≤ n → Continuous (fun ω : Ω ↦ sDir (cocycleProd T A n ω)) := by
    intro n hn
    refine continuousOn_sDir.comp_continuous (continuous_cocycleProd T hA n) fun ω ↦ ?_
    have horb_norm : ∀ j : ℤ, ‖cocycleOrbit T A ω j‖ ≤ M := fun j ↦ by
      rw [cocycleOrbit_def]; exact hA_norm (homeoIter T j ω)
    change ¬ IsDegenerate (cocycleProd T A n ω)
    rw [cocycleProd_def]
    exact hN₀ (cocycleOrbit T A ω) horb_norm (hsvg.orbit ω) n 0 hn
  have hK : 0 ≤ 4 * M * C / (1 - μ⁻¹) :=
    div_nonneg (by positivity) (by linarith [inv_lt_one_of_one_lt₀ hμ])
  exact continuous_of_uniform_cp1Dist hcont
    (uniform_cp1Dist_of_geom hK hμ (cp1Dist_sDir_cocycleProd_cocycleSLim_le hM hA_norm hsvg))

/-- Continuity of the unstable cocycle bundle `cocycleULim T A` under continuity, uniform norm
boundedness, and cocycle (SVG) (Section 4.2, L931). -/
theorem continuous_cocycleULim {Ω : Type*} [TopologicalSpace Ω] {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ}
    {M C μ : ℝ} (hA : Continuous A) (hM : 0 < M) (hA_norm : ∀ ω : Ω, ‖A ω‖ ≤ M)
    (hsvg : CocycleHasSVGWith T A C μ) :
    Continuous (cocycleULim T A) := by
  rcases (cocycleHasSVGWith_def T A C μ).1 hsvg with ⟨hC, hμ, _, _⟩
  obtain ⟨N₀, hN₀⟩ := exists_nondeg_threshold_of_svg hM hC hμ
  have hcont : ∀ n : ℕ, N₀ ≤ n →
      Continuous (fun ω : Ω ↦ uDir (cocycleProd T A n (homeoIter T (-(n : ℤ)) ω))) := by
    intro n hn
    refine continuousOn_uDir.comp_continuous
      ((continuous_cocycleProd T hA n).comp (continuous_homeoIter T (-(n : ℤ)))) fun ω ↦ ?_
    have horb_norm : ∀ j : ℤ, ‖cocycleOrbit T A ω j‖ ≤ M := fun j ↦ by
      rw [cocycleOrbit_def]; exact hA_norm (homeoIter T j ω)
    have hnd := hN₀ (cocycleOrbit T A ω) horb_norm (hsvg.orbit ω) n (-(n : ℤ)) hn
    rwa [seqProd_cocycleOrbit] at hnd
  have hK : 0 ≤ 4 * M * C / (1 - μ⁻¹) :=
    div_nonneg (by positivity) (by linarith [inv_lt_one_of_one_lt₀ hμ])
  exact continuous_of_uniform_cp1Dist hcont
    (uniform_cp1Dist_of_geom hK hμ (cp1Dist_uDir_cocycleProd_cocycleULim_le hM hA_norm hsvg))

/-- Cocycle invariance of `cocycleSLim`: $A(\omega)[E^s(\omega)] \subseteq E^s(T \omega)$
(Section 4.2, L927–930). -/
theorem cocycleSLim_invariant {Ω : Type*} [TopologicalSpace Ω] {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ}
    {M C μ : ℝ} (hM : 0 < M) (hA_norm : ∀ ω : Ω, ‖A ω‖ ≤ M)
    (hsvg : CocycleHasSVGWith T A C μ) (ω : Ω) :
    LineInvariant (A ω) (cocycleSLim T A ω) (cocycleSLim T A (T ω)) := by
  have hB : IsBoundedSeq (cocycleOrbit T A ω) := by
    rw [isBoundedSeq_def]
    refine ⟨M + 1, by linarith, fun j ↦ ?_⟩
    rw [cocycleOrbit_def]
    exact lt_of_le_of_lt (hA_norm (homeoIter T j ω)) (by linarith)
  have hsvg_orb : HasSVG (cocycleOrbit T A ω) := by
    rw [hasSVG_def]; exact ⟨C, μ, hsvg.orbit ω⟩
  have hinv := (isBInvariant_def _ _).1 (isBInvariant_sLim hB hsvg_orb) 0
  rw [cocycleOrbit_def, homeoIter_zero, zero_add] at hinv
  have hT : cocycleSLim T A (T ω) = sLim (cocycleOrbit T A ω) 1 := by
    simpa [homeoIter_one] using cocycleSLim_homeoIter T A 1 ω
  rw [cocycleSLim_def, hT]
  exact hinv

/-- Cocycle invariance of `cocycleULim`: $A(\omega)[E^u(\omega)] \subseteq E^u(T \omega)$
(Section 4.2, L930). -/
theorem cocycleULim_invariant {Ω : Type*} [TopologicalSpace Ω] {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ}
    {M C μ : ℝ} (hM : 0 < M) (hA_norm : ∀ ω : Ω, ‖A ω‖ ≤ M)
    (hsvg : CocycleHasSVGWith T A C μ) (ω : Ω) :
    LineInvariant (A ω) (cocycleULim T A ω) (cocycleULim T A (T ω)) := by
  have hB : IsBoundedSeq (cocycleOrbit T A ω) := by
    rw [isBoundedSeq_def]
    refine ⟨M + 1, by linarith, fun j ↦ ?_⟩
    rw [cocycleOrbit_def]
    exact lt_of_le_of_lt (hA_norm (homeoIter T j ω)) (by linarith)
  have hsvg_orb : HasSVG (cocycleOrbit T A ω) := by
    rw [hasSVG_def]; exact ⟨C, μ, hsvg.orbit ω⟩
  have hinv := (isBInvariant_def _ _).1 (isBInvariant_uLim hB hsvg_orb) 0
  rw [cocycleOrbit_def, homeoIter_zero, zero_add] at hinv
  have hT : cocycleULim T A (T ω) = uLim (cocycleOrbit T A ω) 1 := by
    simpa [homeoIter_one] using cocycleULim_homeoIter T A 1 ω
  rw [cocycleULim_def, hT]
  exact hinv

end CocycleBundles

/-! ### 4. Separation of $E^s$ and $E^u$ (`\label{l:EsAwayFromEu}`, L854–945) -/

section Separation

/-- Helper: continuity of `Matrix.det : Mat2ℂ → ℂ`. -/
private theorem continuous_mat2Det : Continuous (Matrix.det : Mat2ℂ → ℂ) := by
  have heq : (Matrix.det : Mat2ℂ → ℂ) = fun A ↦ A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    ext A; exact Matrix.det_fin_two A
  rw [heq]
  have h00 := continuous_mat2Entry 0 0
  have h01 := continuous_mat2Entry 0 1
  have h10 := continuous_mat2Entry 1 0
  have h11 := continuous_mat2Entry 1 1
  fun_prop

/-- Helper: when every $B(j)$ is invertible, coincidence $E^u(j) = E^s(j)$ propagates across all
indices $j \in \mathbb{Z}$. -/
private theorem uLim_eq_sLim_forall_of_det_ne_zero {B : ℤ → Mat2ℂ}
    (hB : IsBoundedSeq B) (hsvg : HasSVG B) (hdet : ∀ k : ℤ, (B k).det ≠ 0)
    {j₀ : ℤ} (heq₀ : uLim B j₀ = sLim B j₀) (j : ℤ) :
    uLim B j = sLim B j := by
  have hinv_u := isBInvariant_uLim hB hsvg
  have hinv_s := isBInvariant_sLim hB hsvg
  have hstep_fwd : ∀ k : ℤ, uLim B k = sLim B k → uLim B (k + 1) = sLim B (k + 1) := by
    intro k hk
    have hu := (lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero (hdet k) _)).1
      ((isBInvariant_def _ _).1 hinv_u k)
    have hs := (lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero (hdet k) _)).1
      ((isBInvariant_def _ _).1 hinv_s k)
    rw [← hu, ← hs, hk]
  have hstep_bwd : ∀ k : ℤ, uLim B (k + 1) = sLim B (k + 1) → uLim B k = sLim B k := by
    intro k hk
    have hu := (lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero (hdet k) _)).1
      ((isBInvariant_def _ _).1 hinv_u k)
    have hs := (lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero (hdet k) _)).1
      ((isBInvariant_def _ _).1 hinv_s k)
    have h1 : matAct (B k) (uLim B k) = matAct (B k) (sLim B k) := by rw [hu, hs, hk]
    have h2 := congrArg (matAct (B k)⁻¹) h1
    rwa [matAct_inv_matAct (hdet k), matAct_inv_matAct (hdet k)] at h2
  have hind : ∀ m : ℤ, uLim B (j₀ + m) = sLim B (j₀ + m) := by
    intro m
    induction m using Int.induction_on with
    | zero => simpa using heq₀
    | succ k ih =>
      rw [show j₀ + ((k : ℤ) + 1) = (j₀ + k) + 1 by ring]
      exact hstep_fwd _ ih
    | pred k ih =>
      have hidx : (j₀ + (-(k : ℤ) - 1)) + 1 = j₀ + (-(k : ℤ)) := by ring
      exact hstep_bwd _ (hidx.symm ▸ ih)
  simpa using hind (j - j₀)

/-- Helper: every $\mathrm{SL}(2, \mathbb{C})$ matrix has operator norm $\ge 1$ and
$\sigma_2(A) = \sigma_1(A)^{-1}$. -/
private theorem sl2_norm_ge_one_and_sigma2 {X : Mat2ℂ} (hdet : X.det = 1) :
    1 ≤ sigma1 X ∧ sigma2 X = (sigma1 X)⁻¹ := by
  have hprod : sigma1 X * sigma2 X = 1 := by rw [sigma1_mul_sigma2, hdet, norm_one]
  have hs1_sq : 1 ≤ sigma1 X ^ 2 := by
    calc (1 : ℝ) = sigma1 X * sigma2 X := hprod.symm
      _ ≤ sigma1 X * sigma1 X := mul_le_mul_of_nonneg_left (sigma2_le_sigma1 X) (sigma1_nonneg X)
      _ = sigma1 X ^ 2 := by ring
  have hs1 : 1 ≤ sigma1 X := by nlinarith [sigma1_nonneg X]
  refine ⟨hs1, ?_⟩
  rw [sigma2_def, hdet, norm_one, one_div, sigma1_def]

/-- Helper: for an $\mathrm{SL}(2, \mathbb{C})$-sequence, uniform exponential growth
`\eqref{eq:ueg}` implies `HasSVGWith` with rate $\lambda^2$. -/
private theorem hasSVGWith_sq_of_ueg {A : ℤ → Mat2ℂ} {c lam : ℝ}
    (hc : 0 < c) (hlam : 1 < lam) (hdet : ∀ j : ℤ, (A j).det = 1)
    (hueg : ∀ (n : ℕ) (j : ℤ), 1 ≤ n → c * lam ^ n ≤ ‖seqProd A n j‖) :
    ∃ C_lam : ℝ, HasSVGWith A C_lam (lam ^ 2) := by
  have hdet_prod : ∀ (n : ℕ) (j : ℤ), (seqProd A n j).det = 1 := fun n j ↦ by
    rw [det_seqProd]; exact Finset.prod_eq_one fun _ _ ↦ hdet _
  have hne : ∀ (n : ℕ) (j : ℤ), seqProd A (n + 1) j ≠ 0 := fun n j ↦
    sigma1_pos_iff.1 (lt_of_lt_of_le zero_lt_one (sl2_norm_ge_one_and_sigma2 (hdet_prod _ _)).1)
  let C₀ : ℝ := max ((c ^ 2 * lam)⁻¹) ((c * lam)⁻¹)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hlam2 : 1 < lam ^ 2 := by nlinarith
  refine ⟨C₀ + 1, ?_⟩
  rw [hasSVGWith_def]
  refine ⟨by linarith, hlam2, hne, fun n ↦ ⟨C₀ * (lam ^ 2) ^ (-(n : ℤ)), ?_, fun j ↦ ?_⟩⟩
  · have hpow : 0 < (lam ^ 2) ^ (-(n : ℤ)) := zpow_pos (by linarith) _
    nlinarith
  · have hbound_side : ∀ (k : ℤ),
        sigma2 (seqProd A n k) / sigma1 (seqProd A (n + 1) j) ≤ C₀ * (lam ^ 2) ^ (-(n : ℤ)) := by
      intro k
      have hs2 := (sl2_norm_ge_one_and_sigma2 (hdet_prod n k)).2
      have hden_ge : c * lam ^ (n + 1) ≤ sigma1 (seqProd A (n + 1) j) := by
        rw [sigma1_def]; exact hueg (n + 1) j (Nat.succ_le_succ (Nat.zero_le n))
      have hden_pos : 0 < c * lam ^ (n + 1) := mul_pos hc (pow_pos (by linarith) _)
      cases n with
      | zero =>
        simp only [seqProd_zero, sigma2_one, Nat.cast_zero, neg_zero, zpow_zero, mul_one,
          zero_add, pow_one] at hden_ge hden_pos ⊢
        calc (1 : ℝ) / sigma1 (seqProd A 1 j)
            ≤ 1 / (c * lam) := one_div_le_one_div_of_le hden_pos hden_ge
          _ = (c * lam)⁻¹ := one_div _
          _ ≤ C₀ := le_max_right _ _
      | succ m =>
        have hnum_ge : c * lam ^ (m + 1) ≤ sigma1 (seqProd A (m + 1) k) := by
          rw [sigma1_def]; exact hueg (m + 1) k (Nat.succ_le_succ (Nat.zero_le m))
        have hnum_pos : 0 < c * lam ^ (m + 1) := mul_pos hc (pow_pos (by linarith) _)
        have hmul_ge : (c * lam ^ (m + 1)) * (c * lam ^ (m + 2)) ≤
            sigma1 (seqProd A (m + 1) k) * sigma1 (seqProd A (m + 2) j) :=
          mul_le_mul hnum_ge hden_ge hden_pos.le (hnum_pos.le.trans hnum_ge)
        rw [hs2, div_eq_mul_inv, ← mul_inv]
        have hprod_eq : (c * lam ^ (m + 1)) * (c * lam ^ (m + 2)) =
            (c ^ 2 * lam) * (lam ^ 2) ^ (m + 1) := by ring
        calc (sigma1 (seqProd A (m + 1) k) * sigma1 (seqProd A (m + 2) j))⁻¹
            ≤ ((c * lam ^ (m + 1)) * (c * lam ^ (m + 2)))⁻¹ :=
              inv_anti₀ (mul_pos hnum_pos hden_pos) hmul_ge
          _ = (c ^ 2 * lam)⁻¹ * (lam ^ 2) ^ (-((m + 1 : ℕ) : ℤ)) := by
              rw [hprod_eq, mul_inv, _root_.zpow_neg, zpow_natCast]
          _ ≤ C₀ * (lam ^ 2) ^ (-((m + 1 : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg (by linarith) _)
    exact max_le (hbound_side j) (hbound_side (j + 1))

/-- Helper: the `(UEG)` / upper-bound termination argument (L868–884) yields a pair `(c, lam)`
satisfying both `(UEG)_{c, lam}` and `\eqref{eq:upbound}`. -/
private theorem exists_ueg_and_upbound {A : ℤ → Mat2ℂ} {M_A c₀ lam₀ : ℝ}
    (hM_A : 1 < M_A) (hc₀ : 0 < c₀) (hlam₀ : 1 < lam₀)
    (hA_norm : ∀ j : ℤ, ‖A j‖ ≤ M_A) (hdet : ∀ j : ℤ, (A j).det = 1)
    (hueg₀ : ∀ (n : ℕ) (j : ℤ), 1 ≤ n → c₀ * lam₀ ^ n ≤ ‖seqProd A n j‖) :
    ∃ c lam : ℝ, 0 < c ∧ 1 < lam ∧
      (∀ (n : ℕ) (j : ℤ), 1 ≤ n → c * lam ^ n ≤ ‖seqProd A n j‖) ∧
      (∀ N : ℕ, 1 ≤ N → ∃ (j₀ : ℤ) (n₀ : ℕ), N ≤ n₀ ∧
        ‖seqProd A n₀ j₀‖ < c * lam ^ ((3 / 2 : ℝ) * (n₀ : ℝ))) := by
  let L : ℕ → ℝ := fun k ↦ lam₀ ^ ((3 / 2 : ℝ) ^ k)
  have hL_gt : ∀ k : ℕ, 1 < L k := fun k ↦
    Real.one_lt_rpow hlam₀ (pow_pos (by norm_num : (0 : ℝ) < 3 / 2) k)
  have hL_succ : ∀ k : ℕ, L (k + 1) = (L k) ^ (3 / 2 : ℝ) := fun k ↦ by
    dsimp [L]
    rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ lam₀), pow_succ]
  let P : ℕ → Prop := fun k ↦
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (j : ℤ), 1 ≤ n → c * (L k) ^ n ≤ ‖seqProd A n j‖
  have hP0 : P 0 := ⟨c₀, hc₀, by simpa [L] using hueg₀⟩
  have hex_notP : ∃ K : ℕ, ¬ P K := by
    have hlog_pos : 0 < Real.log lam₀ := Real.log_pos hlam₀
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (Real.log M_A / Real.log lam₀)
      (by norm_num : (1 : ℝ) < 3 / 2)
    refine ⟨K, fun hPK ↦ ?_⟩
    rcases hPK with ⟨c, hc, hbound⟩
    have hLK_gt : M_A < L K := by
      have hmul : Real.log M_A < ((3 / 2 : ℝ) ^ K) * Real.log lam₀ := (div_lt_iff₀ hlog_pos).1 hK
      have hexp := Real.exp_lt_exp.2 hmul
      rw [Real.exp_log (by linarith : 0 < M_A)] at hexp
      have hrhs : Real.exp (((3 / 2 : ℝ) ^ K) * Real.log lam₀) = L K := by
        dsimp [L]
        rw [Real.rpow_def_of_pos (by linarith : 0 < lam₀), mul_comm]
      rwa [hrhs] at hexp
    have hratio_lt : M_A / L K < 1 := (div_lt_one (by linarith)).2 hLK_gt
    have hlim : Tendsto (fun n : ℕ ↦ (M_A / L K) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hlim c hc
    have hdist := hn (max n 1) (le_max_left n 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by positivity) _)] at hdist
    have hlow := hbound (max n 1) 0 (le_max_right n 1)
    have hup := norm_seqProd_le (by linarith : 0 ≤ M_A) hA_norm (max n 1) 0
    have hle : c * (L K) ^ (max n 1) ≤ M_A ^ (max n 1) := hlow.trans hup
    have hdiv : c ≤ (M_A / L K) ^ (max n 1) := by
      rw [div_pow, le_div_iff₀ (pow_pos (by linarith) _)]
      exact hle
    linarith
  classical
  let K₀ : ℕ := Nat.find hex_notP
  have hnotK₀ : ¬ P K₀ := Nat.find_spec hex_notP
  have hK₀_pos : 1 ≤ K₀ := by
    by_contra h0
    have heq : K₀ = 0 := by omega
    exact hnotK₀ (heq ▸ hP0)
  let k : ℕ := K₀ - 1
  have hk_succ : k + 1 = K₀ := Nat.sub_add_cancel hK₀_pos
  have hPk : P k := by
    by_contra hnot
    exact Nat.find_min hex_notP (by omega : k < K₀) hnot
  rcases hPk with ⟨c, hc, hbound⟩
  refine ⟨c, L k, hc, hL_gt k, hbound, fun N hN ↦ ?_⟩
  by_contra hno
  push Not at hno
  apply hnotK₀
  rw [← hk_succ]
  let c₁ : ℝ := min c ((L (k + 1)) ^ (-(N : ℤ)))
  have hc₁_pos : 0 < c₁ := lt_min hc (zpow_pos (by linarith [hL_gt (k + 1)]) _)
  refine ⟨c₁, hc₁_pos, fun n j hn ↦ ?_⟩
  by_cases hnN : N ≤ n
  · have h1 := hno j n hnN
    have hpow_eq : (L (k + 1)) ^ n = (L k) ^ ((3 / 2 : ℝ) * (n : ℝ)) := by
      rw [hL_succ k, ← Real.rpow_natCast ((L k) ^ (3 / 2 : ℝ)) n,
        ← Real.rpow_mul (by linarith [hL_gt k])]
    calc c₁ * (L (k + 1)) ^ n
        ≤ c * (L (k + 1)) ^ n :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (by linarith [hL_gt (k + 1)]) _)
      _ = c * (L k) ^ ((3 / 2 : ℝ) * (n : ℝ)) := by rw [hpow_eq]
      _ ≤ ‖seqProd A n j‖ := h1
  · have hltN : n ≤ N := by omega
    have hdet_n : (seqProd A n j).det = 1 := by
      rw [det_seqProd]; exact Finset.prod_eq_one fun _ _ ↦ hdet _
    have hge1 : (1 : ℝ) ≤ ‖seqProd A n j‖ := by
      rw [← sigma1_def]; exact (sl2_norm_ge_one_and_sigma2 hdet_n).1
    have hpow_le : (L (k + 1)) ^ n ≤ (L (k + 1)) ^ N :=
      pow_le_pow_right₀ (hL_gt (k + 1)).le hltN
    have hL_pos : 0 < L (k + 1) := by linarith [hL_gt (k + 1)]
    calc c₁ * (L (k + 1)) ^ n
        ≤ (L (k + 1)) ^ (-(N : ℤ)) * (L (k + 1)) ^ n :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hL_pos.le _)
      _ ≤ (L (k + 1)) ^ (-(N : ℤ)) * (L (k + 1)) ^ N :=
          mul_le_mul_of_nonneg_left hpow_le (zpow_nonneg hL_pos.le _)
      _ = 1 := by rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero N hL_pos.ne')]
      _ ≤ ‖seqProd A n j‖ := hge1

/-- Helper: single-step $\mathrm{SL}(2, \mathbb{C})$ contraction bound `< 1` shared by both $s$ and
$u$ directions in Case I (L893–902). -/
private theorem norm_apply_lt_one_of_sl2_bounds {P : Mat2ℂ} {p : CP1}
    {v : EuclideanSpace ℂ (Fin 2)} {c lam K : ℝ} {n : ℕ}
    (hc : 0 < c) (hlam : 1 < lam) (hK : 0 ≤ K)
    (hP_s2 : sigma2 P = (sigma1 P)⁻¹)
    (hP_low : c * lam ^ n ≤ sigma1 P)
    (hP_up : sigma1 P ≤ c * lam ^ ((3 / 2 : ℝ) * (n : ℝ)))
    (hv_norm : ‖v‖ = 1) (hv_mem : v ∈ lineSubmodule p)
    (hdist : cp1Dist (sDir P) p ≤ K * (lam ^ 2) ^ (-(n : ℤ)))
    (hsmall1 : c⁻¹ * (lam⁻¹) ^ n < 1 / 2)
    (hsmall2 : (K / 2) * c * (lam ^ (-(1 / 2 : ℝ))) ^ n < 1 / 2) :
    ‖P.toEuclideanLin v‖ < 1 := by
  obtain ⟨es, hes_norm, hes_mem⟩ := exists_unitVec_mem_lineSubmodule (sDir P)
  obtain ⟨ep, a₁, a₂, hep_norm, hep_mem, _, hv_dec, ha_sq, ha₂_dist, _⟩ :=
    unit_decomp_of_unit_mem_lineSubmodule hes_norm hes_mem hv_norm
  have ha₁_le : ‖a₁‖ ≤ 1 := by nlinarith [sq_nonneg ‖a₁‖, sq_nonneg ‖a₂‖, norm_nonneg a₁]
  have hv_mk : mk 1 ⟨v, mem_sphere_zero_iff_norm.2 hv_norm⟩ = p :=
    (unit_mem_lineSubmodule_iff _ _).1 hv_mem
  have ha₂_le : ‖a₂‖ ≤ (K / 2) * (lam ^ 2) ^ (-(n : ℤ)) := by
    rw [hv_mk, cp1Dist_comm] at ha₂_dist
    linarith
  have hterm1 : sigma2 P < 1 / 2 := by
    rw [hP_s2]
    have hlow_pos : 0 < c * lam ^ n := mul_pos hc (pow_pos (by linarith) _)
    calc (sigma1 P)⁻¹ ≤ (c * lam ^ n)⁻¹ := inv_anti₀ hlow_pos hP_low
      _ = c⁻¹ * (lam⁻¹) ^ n := by rw [mul_inv, inv_pow]
      _ < 1 / 2 := hsmall1
  have hterm2 : ‖a₂‖ * sigma1 P < 1 / 2 := by
    have hlam0 : 0 < lam := by linarith
    have hexp_eq : (lam ^ 2) ^ (-(n : ℤ)) * lam ^ ((3 / 2 : ℝ) * (n : ℝ)) =
        (lam ^ (-(1 / 2 : ℝ))) ^ n := by
      rw [← Real.rpow_intCast (lam ^ 2), ← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam0.le,
        ← Real.rpow_add hlam0, ← Real.rpow_natCast (lam ^ (-(1 / 2 : ℝ))) n,
        ← Real.rpow_mul hlam0.le]
      congr 1; push_cast; ring
    have hup_nn : 0 ≤ (K / 2) * (lam ^ 2) ^ (-(n : ℤ)) :=
      mul_nonneg (by positivity) (zpow_nonneg (by positivity) _)
    calc ‖a₂‖ * sigma1 P
        ≤ ((K / 2) * (lam ^ 2) ^ (-(n : ℤ))) * (c * lam ^ ((3 / 2 : ℝ) * (n : ℝ))) :=
          mul_le_mul ha₂_le hP_up (sigma1_nonneg P) hup_nn
      _ = (K / 2) * c * ((lam ^ 2) ^ (-(n : ℤ)) * lam ^ ((3 / 2 : ℝ) * (n : ℝ))) := by ring
      _ = (K / 2) * c * (lam ^ (-(1 / 2 : ℝ))) ^ n := by rw [hexp_eq]
      _ < 1 / 2 := hsmall2
  have hmap : P.toEuclideanLin v = a₁ • P.toEuclideanLin es + a₂ • P.toEuclideanLin ep := by
    rw [hv_dec, map_add, map_smul, map_smul]
  calc ‖P.toEuclideanLin v‖
      ≤ ‖a₁ • P.toEuclideanLin es‖ + ‖a₂ • P.toEuclideanLin ep‖ := by
        rw [hmap]; exact norm_add_le _ _
    _ = ‖a₁‖ * sigma2 P + ‖a₂‖ * sigma1 P := by
        rw [norm_smul, norm_smul, norm_apply_sDir P hes_norm hes_mem,
          norm_apply_cp1Perp_sDir P hep_norm hep_mem]
    _ ≤ 1 * sigma2 P + ‖a₂‖ * sigma1 P :=
        add_le_add (mul_le_mul_of_nonneg_right ha₁_le (sigma2_nonneg P)) le_rfl
    _ < 1 / 2 + 1 / 2 := by linarith
    _ = 1 := by norm_num

/-- Case I of Lemma `\label{l:EsAwayFromEu}` (L860–907): if $B$ is bounded, satisfies (SVG), and
$\inf_j \lvert\det B(j)\rvert > 0$, then $E^u(j) \neq E^s(j)$ for all $j \in \mathbb{Z}$. -/
private theorem uLim_ne_sLim_of_inf_det_pos {B : ℤ → Mat2ℂ}
    (hB : IsBoundedSeq B) (hsvg : HasSVG B)
    {d₀ : ℝ} (hd₀ : 0 < d₀) (hdet_ge : ∀ j : ℤ, d₀ ≤ ‖(B j).det‖) (j : ℤ) :
    uLim B j ≠ sLim B j := by
  rcases (isBoundedSeq_def B).1 hB with ⟨M, hM, hBM⟩
  rcases (hasSVG_def B).1 hsvg with ⟨C, μ, hsvgW⟩
  obtain ⟨hC, hμ, _⟩ := hsvgW.pos_and_ne
  have hdet_ne : ∀ k : ℤ, (B k).det ≠ 0 := fun k hk ↦ by
    have := hdet_ge k; rw [hk, norm_zero] at this; linarith
  let r : ℤ → ℂ := fun k ↦ Complex.exp (Complex.log (B k).det / 2)
  have hr_sq : ∀ k : ℤ, (r k) ^ 2 = (B k).det := fun k ↦ by
    dsimp [r]
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log (hdet_ne k)]
  have hr_ne : ∀ k : ℤ, r k ≠ 0 := fun k ↦ Complex.exp_ne_zero _
  have hr_norm_sq : ∀ k : ℤ, ‖r k‖ ^ 2 = ‖(B k).det‖ := fun k ↦ by
    rw [← norm_pow, hr_sq]
  have hr_ge : ∀ k : ℤ, Real.sqrt d₀ ≤ ‖r k‖ := fun k ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (r k)), hr_norm_sq]
    exact Real.sqrt_le_sqrt (hdet_ge k)
  have hr_le : ∀ k : ℤ, ‖r k‖ ≤ M := fun k ↦ by
    have hdet_le : ‖(B k).det‖ ≤ M ^ 2 := by
      have hBk : sigma1 (B k) ≤ M := by rw [sigma1_def]; exact (hBM k).le
      calc ‖(B k).det‖ = sigma1 (B k) * sigma2 (B k) := (sigma1_mul_sigma2 _).symm
        _ ≤ sigma1 (B k) * sigma1 (B k) :=
          mul_le_mul_of_nonneg_left (sigma2_le_sigma1 _) (sigma1_nonneg _)
        _ ≤ M * M := mul_le_mul hBk hBk (sigma1_nonneg _) hM.le
        _ = M ^ 2 := by ring
    nlinarith [hr_norm_sq k, norm_nonneg (r k)]
  let A : ℤ → Mat2ℂ := fun k ↦ (r k)⁻¹ • B k
  have hA_det : ∀ k : ℤ, (A k).det = 1 := fun k ↦ by
    dsimp [A]
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hr_sq k, inv_mul_cancel₀ (hdet_ne k)]
  let M_A : ℝ := M / Real.sqrt d₀ + 2
  have hM_A_gt : 1 < M_A := by
    have : 0 ≤ M / Real.sqrt d₀ := by positivity
    linarith
  have hA_norm_lt : ∀ k : ℤ, ‖A k‖ < M_A := fun k ↦ by
    dsimp [A, M_A]
    rw [norm_smul, norm_inv]
    have hsq_pos : 0 < Real.sqrt d₀ := Real.sqrt_pos.2 hd₀
    calc ‖r k‖⁻¹ * ‖B k‖
        ≤ (Real.sqrt d₀)⁻¹ * M :=
          mul_le_mul (inv_anti₀ hsq_pos (hr_ge k)) (hBM k).le (norm_nonneg _) (by positivity)
      _ = M / Real.sqrt d₀ := by ring
      _ < M / Real.sqrt d₀ + 2 := by linarith
  have hA_bdd : IsBoundedSeq A := by
    rw [isBoundedSeq_def]; exact ⟨M_A, by linarith, hA_norm_lt⟩
  have hA_svgW : HasSVGWith A (M * C) μ := by
    have hA_ne : ∀ (n : ℕ) (k : ℤ), seqProd A (n + 1) k ≠ 0 := fun n k ↦ by
      have hd : (seqProd A (n + 1) k).det = 1 := by
        rw [det_seqProd]; exact Finset.prod_eq_one fun _ _ ↦ hA_det _
      exact sigma1_pos_iff.1 (lt_of_lt_of_le zero_lt_one (sl2_norm_ge_one_and_sigma2 hd).1)
    rw [hasSVGWith_def]
    rcases (hasSVGWith_def B C μ).1 hsvgW with ⟨_, _, hB_ne, hbound⟩
    refine ⟨mul_pos hM hC, hμ, hA_ne, fun n ↦ ?_⟩
    rcases hbound n with ⟨M_n, hMn_lt, hMn_le⟩
    refine ⟨M * M_n, by
      calc M * M_n < M * (C * μ ^ (-(n : ℤ))) := mul_lt_mul_of_pos_left hMn_lt hM
        _ = M * C * μ ^ (-(n : ℤ)) := by ring, fun k ↦ ?_⟩
    have hprod_A : ∀ (m : ℕ) (i : ℤ),
        seqProd A m i = (∏ t ∈ Finset.range m, (r (i + t))⁻¹) • seqProd B m i :=
      fun m i ↦ seqProd_smul (fun t ↦ (r t)⁻¹) B m i
    have hsc_ne : ∀ (m : ℕ) (i : ℤ), (∏ t ∈ Finset.range m, (r (i + t))⁻¹) ≠ 0 := fun m i ↦
      Finset.prod_ne_zero_iff.2 fun t _ ↦ inv_ne_zero (hr_ne _)
    have hside1 : sigma2 (seqProd A n k) / sigma1 (seqProd A (n + 1) k) ≤ M * M_n := by
      rw [hprod_A n k, hprod_A (n + 1) k, sigma2_smul, sigma1_smul, Finset.prod_range_succ,
        norm_mul, norm_inv]
      set S : ℝ := ‖∏ t ∈ Finset.range n, (r (k + t))⁻¹‖
      have hS_pos : 0 < S := norm_pos_iff.2 (hsc_ne n k)
      have hr_pos : 0 < ‖r (k + n)‖ := norm_pos_iff.2 (hr_ne _)
      have heq : S * sigma2 (seqProd B n k) /
          (S * ‖r (k + n)‖⁻¹ * sigma1 (seqProd B (n + 1) k)) =
          ‖r (k + n)‖ * (sigma2 (seqProd B n k) / sigma1 (seqProd B (n + 1) k)) := by
        field_simp [hS_pos.ne', hr_pos.ne', (sigma1_pos_iff.2 (hB_ne n k)).ne']
      rw [heq]
      exact mul_le_mul (hr_le _) ((le_max_left _ _).trans (hMn_le k))
        (div_nonneg (sigma2_nonneg _) (sigma1_nonneg _)) hM.le
    have hside2 : sigma2 (seqProd A n (k + 1)) / sigma1 (seqProd A (n + 1) k) ≤ M * M_n := by
      rw [hprod_A n (k + 1), hprod_A (n + 1) k, sigma2_smul, sigma1_smul]
      have hsplit : ∏ t ∈ Finset.range (n + 1), (r (k + t))⁻¹ =
          (r k)⁻¹ * ∏ t ∈ Finset.range n, (r ((k + 1) + t))⁻¹ := by
        rw [Finset.prod_range_succ', mul_comm]
        simp only [Nat.cast_zero, add_zero]
        congr 1
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        congr 2; push_cast; ring
      rw [hsplit, norm_mul, norm_inv]
      set S : ℝ := ‖∏ t ∈ Finset.range n, (r ((k + 1) + t))⁻¹‖
      have hS_pos : 0 < S := norm_pos_iff.2 (hsc_ne n (k + 1))
      have hr_pos : 0 < ‖r k‖ := norm_pos_iff.2 (hr_ne _)
      have heq : S * sigma2 (seqProd B n (k + 1)) /
          (‖r k‖⁻¹ * S * sigma1 (seqProd B (n + 1) k)) =
          ‖r k‖ * (sigma2 (seqProd B n (k + 1)) / sigma1 (seqProd B (n + 1) k)) := by
        field_simp [hS_pos.ne', hr_pos.ne', (sigma1_pos_iff.2 (hB_ne n k)).ne']
      rw [heq]
      exact mul_le_mul (hr_le _) ((le_max_right _ _).trans (hMn_le k))
        (div_nonneg (sigma2_nonneg _) (sigma1_nonneg _)) hM.le
    exact max_le hside1 hside2
  have hueg₀ : ∀ (n : ℕ) (k : ℤ), 1 ≤ n →
      Real.sqrt ((M_A * (M * C))⁻¹) * (Real.sqrt μ) ^ n ≤ ‖seqProd A n k‖ := by
    intro n k _
    have hd : (seqProd A n k).det = 1 := by
      rw [det_seqProd]; exact Finset.prod_eq_one fun _ _ ↦ hA_det _
    have hratio := sigma2_div_sigma1_le_of_hasSVGWith (by linarith : 0 < M_A)
      (fun i ↦ (hA_norm_lt i).le) hA_svgW n k
    have hs2 := (sl2_norm_ge_one_and_sigma2 hd).2
    have hs1_pos : 0 < sigma1 (seqProd A n k) :=
      lt_of_lt_of_le zero_lt_one (sl2_norm_ge_one_and_sigma2 hd).1
    rw [hs2, div_eq_mul_inv, ← mul_inv, ← sq] at hratio
    have hMC_pos : 0 < M_A * (M * C) := by positivity
    have hμ_pos : 0 < μ := by linarith
    have hsq_ge : (M_A * (M * C))⁻¹ * μ ^ n ≤ (sigma1 (seqProd A n k)) ^ 2 := by
      have h1 := inv_anti₀ (inv_pos.2 (pow_pos hs1_pos 2)) hratio
      rw [inv_inv, mul_inv, _root_.zpow_neg, zpow_natCast, inv_inv] at h1
      exact h1
    have hlhs_sq : (Real.sqrt ((M_A * (M * C))⁻¹) * (Real.sqrt μ) ^ n) ^ 2 =
        (M_A * (M * C))⁻¹ * μ ^ n := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul,
        Real.sq_sqrt hμ_pos.le]
    rw [← sigma1_def]
    nlinarith [sigma1_nonneg (seqProd A n k),
      mul_nonneg (Real.sqrt_nonneg ((M_A * (M * C))⁻¹)) (pow_nonneg (Real.sqrt_nonneg μ) n)]
  have hsqrt_μ : 1 < Real.sqrt μ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hμ
  obtain ⟨c, lam, hc, hlam, hueg, hupbound⟩ := exists_ueg_and_upbound hM_A_gt
    (Real.sqrt_pos.2 (by positivity)) hsqrt_μ (fun i ↦ (hA_norm_lt i).le) hA_det hueg₀
  obtain ⟨C_lam, hA_svg_lam⟩ := hasSVGWith_sq_of_ueg hc hlam hA_det hueg
  obtain ⟨N_nd, hN_nd⟩ := eventually_not_isDegenerate_of_hasSVGWith (by linarith : 0 < M_A)
    (fun i ↦ (hA_norm_lt i).le) hA_svg_lam
  let K : ℝ := 4 * M_A * C_lam / (1 - (lam ^ 2)⁻¹)
  have hC_lam : 0 < C_lam := hA_svg_lam.pos_and_ne.1
  have hlam2 : 1 < lam ^ 2 := by nlinarith
  have hK_nn : 0 ≤ K := div_nonneg (by positivity) (by linarith [inv_lt_one_of_one_lt₀ hlam2])
  have hlim1 : Tendsto (fun n : ℕ ↦ c⁻¹ * (lam⁻¹) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith))
      (inv_lt_one_of_one_lt₀ hlam)).const_mul c⁻¹
  have hpow_neg_half : lam ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hlam (by norm_num)
  have hlim2 : Tendsto (fun n : ℕ ↦ (K / 2) * c * (lam ^ (-(1 / 2 : ℝ))) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by linarith) _)
      hpow_neg_half).const_mul ((K / 2) * c)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hlim1 (1 / 2 : ℝ) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hlim2 (1 / 2 : ℝ) (by norm_num)
  let N : ℕ := max (max N₁ N₂) (max N_nd 1)
  obtain ⟨j₀, n₀, hn₀, hQ_lt⟩ := hupbound N ((le_max_right N_nd 1).trans (le_max_right _ _))
  have hsmall1 : c⁻¹ * (lam⁻¹) ^ n₀ < 1 / 2 := by
    have hle : N₁ ≤ n₀ := ((le_max_left N₁ N₂).trans (le_max_left _ _)).trans hn₀
    have h := hN₁ n₀ hle
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (inv_nonneg.2 hc.le) (pow_nonneg (inv_nonneg.2 (by linarith)) _))]
      at h
  have hsmall2 : (K / 2) * c * (lam ^ (-(1 / 2 : ℝ))) ^ n₀ < 1 / 2 := by
    have hle : N₂ ≤ n₀ := ((le_max_right N₁ N₂).trans (le_max_left _ _)).trans hn₀
    have h := hN₂ n₀ hle
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (Real.rpow_nonneg (by linarith) _) _))]
      at h
  let Q : Mat2ℂ := seqProd A n₀ j₀
  have hQ_det : Q.det = 1 := by
    dsimp [Q]; rw [det_seqProd]; exact Finset.prod_eq_one fun _ _ ↦ hA_det _
  have hQ_det_ne : Q.det ≠ 0 := by rw [hQ_det]; exact one_ne_zero
  have hQ_nd : ¬ IsDegenerate Q :=
    hN_nd n₀ j₀ (((le_max_left N_nd 1).trans (le_max_right _ _)).trans hn₀)
  have hQ_low : c * lam ^ n₀ ≤ sigma1 Q := by
    rw [sigma1_def]; exact hueg n₀ j₀ (((le_max_right N_nd 1).trans (le_max_right _ _)).trans hn₀)
  have hQ_up : sigma1 Q ≤ c * lam ^ ((3 / 2 : ℝ) * (n₀ : ℝ)) := by
    rw [sigma1_def]; exact hQ_lt.le
  have hQ_s2 : sigma2 Q = (sigma1 Q)⁻¹ := (sl2_norm_ge_one_and_sigma2 hQ_det).2
  have hQ_inv_s1 : sigma1 Q⁻¹ = sigma1 Q := by rw [sigma1_inv hQ_det_ne, hQ_s2, inv_inv]
  have hQ_inv_s2 : sigma2 Q⁻¹ = (sigma1 Q⁻¹)⁻¹ := by rw [sigma2_inv hQ_det_ne, hQ_inv_s1]
  have hu_ne_s_A : uLim A j₀ ≠ sLim A j₀ := by
    intro heqA
    obtain ⟨u, hu_norm, hu_mem⟩ := exists_unitVec_mem_lineSubmodule (uLim A j₀)
    have hdist_s : cp1Dist (sDir Q) (sLim A j₀) ≤ K * (lam ^ 2) ^ (-(n₀ : ℤ)) := by
      simpa [Q, sSeq_def] using
        cp1Dist_sSeq_sLim_le (by linarith : 0 < M_A) (fun i ↦ (hA_norm_lt i).le) hA_svg_lam n₀ j₀
    have hQu_lt : ‖Q.toEuclideanLin u‖ < 1 :=
      norm_apply_lt_one_of_sl2_bounds hc hlam hK_nn hQ_s2 hQ_low hQ_up hu_norm (heqA ▸ hu_mem)
        hdist_s hsmall1 hsmall2
    have hA_svg : HasSVG A := by rw [hasSVG_def]; exact ⟨C_lam, lam ^ 2, hA_svg_lam⟩
    have hQu_mem : Q.toEuclideanLin u ∈ lineSubmodule (uLim A (j₀ + n₀)) :=
      (lineInvariant_def _ _ _).1 ((isBInvariant_uLim hA_bdd hA_svg).seqProd n₀ j₀)
        (Submodule.mem_map_of_mem hu_mem)
    have hu_ne0 : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
    have hQu_ne0 : Q.toEuclideanLin u ≠ 0 :=
      (notInKernel_iff_of_ne_zero hu_ne0 hu_mem).1 (notInKernel_of_det_ne_zero hQ_det_ne _)
    let u' : EuclideanSpace ℂ (Fin 2) := NormedSpace.normalize (Q.toEuclideanLin u)
    have hu'_norm : ‖u'‖ = 1 := NormedSpace.norm_normalize hQu_ne0
    have hu'_mem : u' ∈ lineSubmodule (uLim A (j₀ + n₀)) := by
      simp only [u', NormedSpace.normalize]
      exact (lineSubmodule _).smul_mem _ hQu_mem
    have hsDir_inv : sDir Q⁻¹ = uSeq A n₀ (j₀ + n₀) := by
      rw [uSeq_def, add_sub_cancel_right]
      exact (uDir_eq_sDir_inv hQ_det_ne hQ_nd).symm
    have hdist_u : cp1Dist (sDir Q⁻¹) (uLim A (j₀ + n₀)) ≤ K * (lam ^ 2) ^ (-(n₀ : ℤ)) := by
      rw [hsDir_inv]
      exact cp1Dist_uSeq_uLim_le (by linarith : 0 < M_A) (fun i ↦ (hA_norm_lt i).le) hA_svg_lam
        n₀ (j₀ + n₀)
    have hQinv_lt : ‖Q⁻¹.toEuclideanLin u'‖ < 1 :=
      norm_apply_lt_one_of_sl2_bounds hc hlam hK_nn hQ_inv_s2 (hQ_inv_s1.symm ▸ hQ_low)
        (hQ_inv_s1.symm ▸ hQ_up) hu'_norm hu'_mem hdist_u hsmall1 hsmall2
    have hQinv_eq : ‖Q⁻¹.toEuclideanLin u'‖ = ‖Q.toEuclideanLin u‖⁻¹ := by
      have hsc : u' = ((‖Q.toEuclideanLin u‖⁻¹ : ℝ) : ℂ) • Q.toEuclideanLin u := by
        simp only [u', NormedSpace.normalize]
        exact algebraMap_smul (R := ℝ) ℂ _ _
      have hcancel : Q⁻¹.toEuclideanLin (Q.toEuclideanLin u) = u := by
        have hlin : Q⁻¹.toEuclideanLin (Q.toEuclideanLin u) = (Q⁻¹ * Q).toEuclideanLin u := by
          ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
        rw [hlin, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hQ_det_ne)]
        ext i; simp [toEuclideanLin]
      rw [hsc, map_smul, hcancel, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), hu_norm, mul_one]
    rw [hQinv_eq, inv_lt_one_iff₀] at hQinv_lt
    rcases hQinv_lt with hle0 | hgt1
    · linarith [norm_pos_iff.2 hQu_ne0]
    · linarith
  have hu_ne_s_j0 : uLim B j₀ ≠ sLim B j₀ := by
    have hs_eq : sLim A j₀ = sLim B j₀ := sLim_smul_eq hB hsvg (fun k ↦ inv_ne_zero (hr_ne k)) j₀
    have hu_eq : uLim A j₀ = uLim B j₀ := uLim_smul_eq hB hsvg (fun k ↦ inv_ne_zero (hr_ne k)) j₀
    rwa [← hu_eq, ← hs_eq]
  intro heq_j
  exact hu_ne_s_j0 (uLim_eq_sLim_forall_of_det_ne_zero hB hsvg hdet_ne heq_j j₀)

/-- First part of Lemma `\label{l:EsAwayFromEu}` (L854–934): if $B$ is bounded, satisfies (SVG)
and (FI), and $\det B(j) \neq 0$ for all $j \in \mathbb{Z}$, then $E^u(j) \neq E^s(j)$ for all
$j \in \mathbb{Z}$. -/
theorem uLim_ne_sLim_of_det_ne_zero {B : ℤ → Mat2ℂ}
    (hB : IsBoundedSeq B) (hsvgfi : HasSVGAndFI B) (hdet : ∀ k : ℤ, (B k).det ≠ 0) (j : ℤ) :
    uLim B j ≠ sLim B j := by
  rcases (hasSVGAndFI_def B).1 hsvgfi with ⟨C, μ, ε, hsvgW, hfiW⟩
  have hsvg : HasSVG B := by rw [hasSVG_def]; exact ⟨C, μ, hsvgW⟩
  by_cases hinf : ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ k : ℤ, d₀ ≤ ‖(B k).det‖
  · rcases hinf with ⟨d₀, hd₀, hdet_ge⟩
    exact uLim_ne_sLim_of_inf_det_pos hB hsvg hd₀ hdet_ge j
  · have hsing_hull : ∃ ω : seqHull B, (ω.1 0).det = 0 := by
      by_contra hno
      push Not at hno
      have hcomp : IsCompact (Set.univ : Set (seqHull B)) :=
        isCompact_univ_iff.2 (isCompact_iff_compactSpace.1 (seqHull_isCompact hB))
      have hne : (Set.univ : Set (seqHull B)).Nonempty := ⟨hullPoint B 0, Set.mem_univ _⟩
      have hf_cont : Continuous (fun ω : seqHull B ↦ ‖(hullEvalOn B ω).det‖) :=
        continuous_norm.comp (continuous_mat2Det.comp (continuous_hullEvalOn B))
      obtain ⟨ω₀, _, hmin⟩ := hcomp.exists_isMinOn hne hf_cont.continuousOn
      apply hinf
      refine ⟨‖(ω₀.1 0).det‖, norm_pos_iff.2 (hno ω₀), fun k ↦ ?_⟩
      simpa [hullEvalOn_def, hullPoint_apply] using hmin (Set.mem_univ (hullPoint B k))
    rcases hsing_hull with ⟨ω_tilde, hdet_tilde⟩
    intro heq_j
    have heq_all : ∀ k : ℤ, uLim B k = sLim B k :=
      fun k ↦ uLim_eq_sLim_forall_of_det_ne_zero hB hsvg hdet heq_j k
    rcases (isBoundedSeq_def B).1 hB with ⟨M, hM, hBM⟩
    have hnorm_hull : ∀ ω : seqHull B, ‖hullEvalOn B ω‖ ≤ M := fun ω ↦ by
      rw [hullEvalOn_def]; exact norm_le_of_mem_seqHull (fun k ↦ (hBM k).le) ω.2 0
    have hsvg_hull := (cocycleHasSVGWith_and_FIWith_hull hsvgW hfiW).1
    have hcont_s : Continuous (cocycleSLim (hullShift B) (hullEvalOn B)) :=
      continuous_cocycleSLim (continuous_hullEvalOn B) hM hnorm_hull hsvg_hull
    have hcont_u : Continuous (cocycleULim (hullShift B) (hullEvalOn B)) :=
      continuous_cocycleULim (continuous_hullEvalOn B) hM hnorm_hull hsvg_hull
    have hagree : ∀ ω ∈ Set.range (hullPoint B),
        cocycleULim (hullShift B) (hullEvalOn B) ω =
          cocycleSLim (hullShift B) (hullEvalOn B) ω := by
      rintro _ ⟨k, rfl⟩
      rw [hullPoint_eq_homeoIter, cocycleULim_homeoIter, cocycleSLim_homeoIter]
      have horb : cocycleOrbit (hullShift B) (hullEvalOn B) (hullPoint B 0) = B := by
        funext i; simp
      rw [horb]
      exact heq_all k
    have heq_hull : cocycleULim (hullShift B) (hullEvalOn B) ω_tilde =
        cocycleSLim (hullShift B) (hullEvalOn B) ω_tilde :=
      congrFun (Continuous.ext_on (dense_range_hullPoint B) hcont_u hcont_s hagree) ω_tilde
    rw [cocycleULim_def, cocycleSLim_def, cocycleOrbit_hullEvalOn] at heq_hull
    obtain ⟨hω_bdd, hω_svgfi⟩ := cocycleOrbit_hasSVGAndFI_of_mem_seqHull hB hsvgfi ω_tilde.2
    exact uLim_ne_sLim_of_exists_det_eq_zero hω_bdd hω_svgfi ⟨0, hdet_tilde⟩ 0 heq_hull

/-- Pointwise separation $E^u(j) \neq E^s(j)$ for every bounded sequence $B$ satisfying (SVG) and
(FI), unifying the singular and nonsingular cases (Section 4.2, L936). -/
theorem uLim_ne_sLim_of_svg_fi {B : ℤ → Mat2ℂ}
    (hB : IsBoundedSeq B) (hsvgfi : HasSVGAndFI B) (j : ℤ) :
    uLim B j ≠ sLim B j := by
  by_cases hsing : ∃ j₀ : ℤ, (B j₀).det = 0
  · exact uLim_ne_sLim_of_exists_det_eq_zero hB hsvgfi hsing j
  · push Not at hsing
    exact uLim_ne_sLim_of_det_ne_zero hB hsvgfi hsing j

/-- Lemma `\label{l:EsAwayFromEu}` (L854–945): every bounded sequence $B$ satisfying (SVG) and
(FI) has uniformly separated invariant directions, $\exists \delta > 0, \forall j,
\delta \le d(E^u(j), E^s(j))$. -/
theorem exists_pos_le_cp1Dist_uLim_sLim {B : ℤ → Mat2ℂ}
    (hB : IsBoundedSeq B) (hsvgfi : HasSVGAndFI B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℤ, δ ≤ cp1Dist (uLim B j) (sLim B j) := by
  rcases (isBoundedSeq_def B).1 hB with ⟨M, hM, hBM⟩
  rcases (hasSVGAndFI_def B).1 hsvgfi with ⟨C, μ, ε, hsvgW, hfiW⟩
  have hnorm_hull : ∀ ω : seqHull B, ‖hullEvalOn B ω‖ ≤ M := fun ω ↦ by
    rw [hullEvalOn_def]; exact norm_le_of_mem_seqHull (fun k ↦ (hBM k).le) ω.2 0
  have hsvg_hull := (cocycleHasSVGWith_and_FIWith_hull hsvgW hfiW).1
  have hcont_s : Continuous (cocycleSLim (hullShift B) (hullEvalOn B)) :=
    continuous_cocycleSLim (continuous_hullEvalOn B) hM hnorm_hull hsvg_hull
  have hcont_u : Continuous (cocycleULim (hullShift B) (hullEvalOn B)) :=
    continuous_cocycleULim (continuous_hullEvalOn B) hM hnorm_hull hsvg_hull
  let f : seqHull B → ℝ := fun ω ↦
    cp1Dist (cocycleULim (hullShift B) (hullEvalOn B) ω)
      (cocycleSLim (hullShift B) (hullEvalOn B) ω)
  have hf_cont : Continuous f := continuous_cp1Dist.comp (hcont_u.prodMk hcont_s)
  have hcomp : IsCompact (Set.univ : Set (seqHull B)) :=
    isCompact_univ_iff.2 (isCompact_iff_compactSpace.1 (seqHull_isCompact hB))
  have hne : (Set.univ : Set (seqHull B)).Nonempty := ⟨hullPoint B 0, Set.mem_univ _⟩
  obtain ⟨ω₀, _, hmin⟩ := hcomp.exists_isMinOn hne hf_cont.continuousOn
  have hf_pos : 0 < f ω₀ := by
    dsimp [f]
    rw [cp1Dist_pos_iff, cocycleULim_def, cocycleSLim_def, cocycleOrbit_hullEvalOn]
    obtain ⟨hω_bdd, hω_svgfi⟩ := cocycleOrbit_hasSVGAndFI_of_mem_seqHull hB hsvgfi ω₀.2
    exact uLim_ne_sLim_of_svg_fi hω_bdd hω_svgfi 0
  refine ⟨f ω₀, hf_pos, fun j ↦ ?_⟩
  have hj : f ω₀ ≤ f (hullPoint B j) := hmin (Set.mem_univ (hullPoint B j))
  have hval : f (hullPoint B j) = cp1Dist (uLim B j) (sLim B j) := by
    dsimp [f]
    rw [hullPoint_eq_homeoIter, cocycleULim_homeoIter, cocycleSLim_homeoIter]
    have horb : cocycleOrbit (hullShift B) (hullEvalOn B) (hullPoint B 0) = B := by
      funext i; simp
    rw [horb]
  rwa [hval] at hj

/-- Infimum formulation of Lemma `\label{l:EsAwayFromEu}`:
$\inf_{j \in \mathbb{Z}} d(E^u(j), E^s(j)) > 0$. -/
theorem inf_cp1Dist_uLim_sLim_pos {B : ℤ → Mat2ℂ}
    (hB : IsBoundedSeq B) (hsvgfi : HasSVGAndFI B) :
    0 < ⨅ j : ℤ, cp1Dist (uLim B j) (sLim B j) :=
  (exists_pos_le_iff_pos_iInf fun j ↦ cp1Dist_nonneg (uLim B j) (sLim B j)).1
    (exists_pos_le_cp1Dist_uLim_sLim hB hsvgfi)

end Separation

/-! ### 5. Domination of $E^u$ over $E^s$ (`\label{l:EuDominatesEs}`, L948–966) -/

section Domination

/-- Uniform domination threshold from uniform norm bound $M$, (SVG) parameters $(C, \mu)$, and
uniform projective separation $\delta > 0$: there exist $N \ge 1$ and $\lambda > 1$ depending only
on $(M, C, \mu, \delta)$ such that every sequence $B$ bounded by $M$, satisfying
`HasSVGWith B C μ`, and having $\delta \le d(E^u(j), E^s(j))$ satisfies
$\lambda \|B_N(j) s\| < \|B_N(j) u\|$ for all $j \in \mathbb{Z}$ and all unit vectors
$u \in E^u(j)$ and $s \in E^s(j)$. -/
theorem exists_domination_of_sep_and_svg {M C μ δ : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hμ : 1 < μ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (lam : ℝ), 1 ≤ N ∧ 1 < lam ∧
      ∀ (B : ℤ → Mat2ℂ), (∀ j : ℤ, ‖B j‖ ≤ M) → HasSVGWith B C μ →
        (∀ j : ℤ, δ ≤ cp1Dist (uLim B j) (sLim B j)) →
        ∀ (j : ℤ) (u s : EuclideanSpace ℂ (Fin 2)),
          ‖u‖ = 1 → u ∈ lineSubmodule (uLim B j) → ‖s‖ = 1 → s ∈ lineSubmodule (sLim B j) →
            lam * ‖(seqProd B N j).toEuclideanLin s‖ < ‖(seqProd B N j).toEuclideanLin u‖ := by
  let K : ℝ := 4 * M * C / (1 - μ⁻¹)
  have hK_nn : 0 ≤ K := div_nonneg (by positivity) (by linarith [inv_lt_one_of_one_lt₀ hμ])
  let K₁ : ℝ := M * C + K / 2
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hinv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
  have hlim : Tendsto (fun n : ℕ ↦ K₁ * (μ⁻¹) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith))
      hinv_lt).const_mul K₁
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hlim (δ / 6) (by positivity)
  let N : ℕ := max N₀ 1
  have hN_ge1 : 1 ≤ N := le_max_right N₀ 1
  have hsmall : K₁ * μ ^ (-(N : ℤ)) < δ / 6 := by
    have hdist := hN₀ N (le_max_left N₀ 1)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hK₁_nn (pow_nonneg (inv_nonneg.2 (by linarith)) _))] at hdist
    simpa [_root_.zpow_neg, zpow_natCast, inv_pow] using hdist
  refine ⟨N, 2, hN_ge1, by norm_num, fun B hB hsvg hsep j u s hu_norm hu_mem hs_norm hs_mem ↦ ?_⟩
  have hne : seqProd B N j ≠ 0 := by
    have h := hsvg.pos_and_ne.2.2 (N - 1) j
    rwa [Nat.sub_add_cancel hN_ge1] at h
  have hs1_pos : 0 < sigma1 (seqProd B N j) := sigma1_pos_iff.2 hne
  have hs2_le : sigma2 (seqProd B N j) ≤ M * C * μ ^ (-(N : ℤ)) * sigma1 (seqProd B N j) :=
    (div_le_iff₀ hs1_pos).1 (sigma2_div_sigma1_le_of_hasSVGWith hM hB hsvg N j)
  have hdist_s : cp1Dist (sSeq B N j) (sLim B j) ≤ K * μ ^ (-(N : ℤ)) :=
    cp1Dist_sSeq_sLim_le hM hB hsvg N j
  have hdist_u : δ - K * μ ^ (-(N : ℤ)) ≤ cp1Dist (uLim B j) (sSeq B N j) := by
    have htri := cp1Dist_triangle (uLim B j) (sSeq B N j) (sLim B j)
    linarith [hsep j]
  obtain ⟨es, hes_norm, hes_mem⟩ := exists_unitVec_mem_lineSubmodule (sSeq B N j)
  obtain ⟨ep_s, d₁, d₂, hep_s_norm, hep_s_mem, _, hs_dec, hd_sq, hd₂_dist, _⟩ :=
    unit_decomp_of_unit_mem_lineSubmodule hes_norm hes_mem hs_norm
  obtain ⟨ep_u, c₁, c₂, hep_u_norm, hep_u_mem, _, hu_dec, hc_sq, hc₂_dist, _⟩ :=
    unit_decomp_of_unit_mem_lineSubmodule hes_norm hes_mem hu_norm
  rw [sSeq_def] at hes_mem hep_s_mem hep_u_mem
  have hd₁_le : ‖d₁‖ ≤ 1 := by nlinarith [sq_nonneg ‖d₁‖, sq_nonneg ‖d₂‖, norm_nonneg d₁]
  have hc₁_le : ‖c₁‖ ≤ 1 := by nlinarith [sq_nonneg ‖c₁‖, sq_nonneg ‖c₂‖, norm_nonneg c₁]
  have hs_mk : mk 1 ⟨s, mem_sphere_zero_iff_norm.2 hs_norm⟩ = sLim B j :=
    (unit_mem_lineSubmodule_iff _ _).1 hs_mem
  have hu_mk : mk 1 ⟨u, mem_sphere_zero_iff_norm.2 hu_norm⟩ = uLim B j :=
    (unit_mem_lineSubmodule_iff _ _).1 hu_mem
  have hd₂_le : ‖d₂‖ ≤ (K / 2) * μ ^ (-(N : ℤ)) := by
    rw [hs_mk, cp1Dist_comm] at hd₂_dist
    linarith
  have hc₂_ge : δ / 2 - (K / 2) * μ ^ (-(N : ℤ)) ≤ ‖c₂‖ := by
    rw [hu_mk] at hc₂_dist
    linarith
  have hs_upper : ‖(seqProd B N j).toEuclideanLin s‖ ≤
      K₁ * μ ^ (-(N : ℤ)) * sigma1 (seqProd B N j) := by
    have hmap : (seqProd B N j).toEuclideanLin s =
        d₁ • (seqProd B N j).toEuclideanLin es + d₂ • (seqProd B N j).toEuclideanLin ep_s := by
      rw [hs_dec, map_add, map_smul, map_smul]
    calc ‖(seqProd B N j).toEuclideanLin s‖
        ≤ ‖d₁ • (seqProd B N j).toEuclideanLin es‖ +
            ‖d₂ • (seqProd B N j).toEuclideanLin ep_s‖ := by rw [hmap]; exact norm_add_le _ _
      _ = ‖d₁‖ * sigma2 (seqProd B N j) + ‖d₂‖ * sigma1 (seqProd B N j) := by
          rw [norm_smul, norm_smul, norm_apply_sDir _ hes_norm hes_mem,
            norm_apply_cp1Perp_sDir _ hep_s_norm hep_s_mem]
      _ ≤ 1 * (M * C * μ ^ (-(N : ℤ)) * sigma1 (seqProd B N j)) +
            ((K / 2) * μ ^ (-(N : ℤ))) * sigma1 (seqProd B N j) :=
          add_le_add ((mul_le_mul_of_nonneg_right hd₁_le (sigma2_nonneg _)).trans
              (by simpa using hs2_le))
            (mul_le_mul_of_nonneg_right hd₂_le (sigma1_nonneg _))
      _ = K₁ * μ ^ (-(N : ℤ)) * sigma1 (seqProd B N j) := by dsimp [K₁]; ring
  have hu_lower : (δ / 2 - K₁ * μ ^ (-(N : ℤ))) * sigma1 (seqProd B N j) ≤
      ‖(seqProd B N j).toEuclideanLin u‖ := by
    have hmap : (seqProd B N j).toEuclideanLin u =
        c₁ • (seqProd B N j).toEuclideanLin es + c₂ • (seqProd B N j).toEuclideanLin ep_u := by
      rw [hu_dec, map_add, map_smul, map_smul]
    have hrev : ‖c₂ • (seqProd B N j).toEuclideanLin ep_u‖ -
        ‖c₁ • (seqProd B N j).toEuclideanLin es‖ ≤ ‖(seqProd B N j).toEuclideanLin u‖ := by
      have hsub : c₂ • (seqProd B N j).toEuclideanLin ep_u =
          (seqProd B N j).toEuclideanLin u - c₁ • (seqProd B N j).toEuclideanLin es :=
        eq_sub_of_add_eq' hmap.symm
      have htri := norm_sub_le ((seqProd B N j).toEuclideanLin u)
        (c₁ • (seqProd B N j).toEuclideanLin es)
      rw [← hsub] at htri
      linarith
    have hterm_ep : (δ / 2 - (K / 2) * μ ^ (-(N : ℤ))) * sigma1 (seqProd B N j) ≤
        ‖c₂ • (seqProd B N j).toEuclideanLin ep_u‖ := by
      rw [norm_smul, norm_apply_cp1Perp_sDir _ hep_u_norm hep_u_mem]
      exact mul_le_mul_of_nonneg_right hc₂_ge (sigma1_nonneg _)
    have hterm_es : ‖c₁ • (seqProd B N j).toEuclideanLin es‖ ≤
        M * C * μ ^ (-(N : ℤ)) * sigma1 (seqProd B N j) := by
      rw [norm_smul, norm_apply_sDir _ hes_norm hes_mem]
      exact (mul_le_mul_of_nonneg_right hc₁_le (sigma2_nonneg _)).trans (by simpa using hs2_le)
    calc (δ / 2 - K₁ * μ ^ (-(N : ℤ))) * sigma1 (seqProd B N j)
        = (δ / 2 - (K / 2) * μ ^ (-(N : ℤ))) * sigma1 (seqProd B N j) -
            M * C * μ ^ (-(N : ℤ)) * sigma1 (seqProd B N j) := by dsimp [K₁]; ring
      _ ≤ ‖c₂ • (seqProd B N j).toEuclideanLin ep_u‖ -
            ‖c₁ • (seqProd B N j).toEuclideanLin es‖ := sub_le_sub hterm_ep hterm_es
      _ ≤ ‖(seqProd B N j).toEuclideanLin u‖ := hrev
  have hcoef_lt : 2 * (K₁ * μ ^ (-(N : ℤ))) < δ / 2 - K₁ * μ ^ (-(N : ℤ)) := by linarith
  calc 2 * ‖(seqProd B N j).toEuclideanLin s‖
      ≤ 2 * (K₁ * μ ^ (-(N : ℤ)) * sigma1 (seqProd B N j)) :=
        mul_le_mul_of_nonneg_left hs_upper two_pos.le
    _ = 2 * (K₁ * μ ^ (-(N : ℤ))) * sigma1 (seqProd B N j) := by ring
    _ < (δ / 2 - K₁ * μ ^ (-(N : ℤ))) * sigma1 (seqProd B N j) :=
        mul_lt_mul_of_pos_right hcoef_lt hs1_pos
    _ ≤ ‖(seqProd B N j).toEuclideanLin u‖ := hu_lower

/-- Lemma `\label{l:EuDominatesEs}` (L948–966): for every bounded sequence $B$ satisfying (SVG)
and (FI), $E^u$ dominates $E^s$ at some step $N \ge 1$ with factor $\lambda > 1$. -/
theorem exists_domination_of_svg_fi {B : ℤ → Mat2ℂ}
    (hB : IsBoundedSeq B) (hsvgfi : HasSVGAndFI B) :
    ∃ (N : ℕ) (lam : ℝ), 1 ≤ N ∧ 1 < lam ∧
      ∀ (j : ℤ) (u s : EuclideanSpace ℂ (Fin 2)),
        ‖u‖ = 1 → u ∈ lineSubmodule (uLim B j) → ‖s‖ = 1 → s ∈ lineSubmodule (sLim B j) →
          lam * ‖(seqProd B N j).toEuclideanLin s‖ < ‖(seqProd B N j).toEuclideanLin u‖ := by
  rcases (isBoundedSeq_def B).1 hB with ⟨M, hM, hBM⟩
  rcases (hasSVGAndFI_def B).1 hsvgfi with ⟨C, μ, _, hsvgW, _⟩
  obtain ⟨hC, hμ, _⟩ := hsvgW.pos_and_ne
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_cp1Dist_uLim_sLim hB hsvgfi
  obtain ⟨N, lam, hN, hlam, hunif⟩ := exists_domination_of_sep_and_svg hM hC hμ hδ
  exact ⟨N, lam, hN, hlam, hunif B (fun j ↦ (hBM j).le) hsvgW hsep⟩

end Domination

/-! ### 6. Main Theorem (`\label{t:main}`, Section 1, L165–167) -/

section MainTheorem

/-- Explicit-witness sufficiency direction of Theorem `\label{t:main}`: a bounded sequence $B$
satisfying (SVG) and (FI) admits a dominated splitting with invariant sections `uLim B` and
`sLim B`. -/
theorem hasDominatedSplittingWith_uLim_sLim_of_svg_fi {B : ℤ → Mat2ℂ}
    (hB : IsBoundedSeq B) (hsvgfi : HasSVGAndFI B) :
    HasDominatedSplittingWith B (uLim B) (sLim B) := by
  rcases (hasSVGAndFI_def B).1 hsvgfi with ⟨C, μ, _, hsvgW, _⟩
  have hsvg : HasSVG B := by rw [hasSVG_def]; exact ⟨C, μ, hsvgW⟩
  obtain ⟨N, lam, hN, hlam, hdom⟩ := exists_domination_of_svg_fi hB hsvgfi
  rw [hasDominatedSplittingWith_def]
  exact ⟨isBInvariant_uLim hB hsvg, isBInvariant_sLim hB hsvg,
    exists_pos_le_cp1Dist_uLim_sLim hB hsvgfi,
    N, hN, ⟨lam, hlam, hdom⟩, (inf_norm_seqProd_pos_of_svg_fi hsvgfi N).1⟩

/-- Sufficiency direction ("if" half) of Theorem `\label{t:main}`: every bounded sequence $B$
satisfying (SVG) and (FI) has dominated splitting. -/
theorem hasDominatedSplitting_of_svg_fi {B : ℤ → Mat2ℂ}
    (hB : IsBoundedSeq B) (hsvgfi : HasSVGAndFI B) : HasDominatedSplitting B := by
  rw [hasDominatedSplitting_def]
  exact ⟨uLim B, sLim B, hasDominatedSplittingWith_uLim_sLim_of_svg_fi hB hsvgfi⟩

/-- Main Theorem `\label{t:main}` (Section 1, L165–167): for every bounded
$\mathrm{M}(2, \mathbb{C})$-sequence $B \in \ell^\infty(\mathbb{Z}, \mathrm{M}(2, \mathbb{C}))$,
$B$ admits a dominated splitting if and only if $B$ satisfies both (SVG) and (FI). -/
theorem hasDominatedSplitting_iff_svg_fi {B : ℤ → Mat2ℂ} (hB : IsBoundedSeq B) :
    HasDominatedSplitting B ↔ HasSVGAndFI B :=
  ⟨hasSVGAndFI_of_dominatedSplitting hB, hasDominatedSplitting_of_svg_fi hB⟩

end MainTheorem

end Papers.arxiv_2501_15940
