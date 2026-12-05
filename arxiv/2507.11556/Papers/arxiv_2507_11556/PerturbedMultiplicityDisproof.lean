module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Mansour, "A Perturbative Multiplicity
   Theorem for the Borsuk-Ulam Setting", arXiv:2507.11556 (v1),
   https://arxiv.org/abs/2507.11556v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_2507_11556.BorsukUlamCoincidence

import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UrysohnsLemma
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Formal Refutation of the Perturbed Borsuk–Ulam Multiplicity Theorem and Proof Outline

This module formally refutes the false mathematical claims of `arXiv:2507.11556v1`
(*A Perturbative Multiplicity Theorem for the Borsuk--Ulam Setting*) under standard Lean axioms,
retaining **all** standing and local hypotheses on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2507_11556.not_exists_pole_eq_neg`: refutes `Step 3` (`document.tex:65`), which
  falsely asserts that $x = -x$ occurs at the north and south poles of $S^2$.
* `Papers.arxiv_2507_11556.not_perturbed_borsuk_ulam_multiplicity_odd`,
  `Papers.arxiv_2507_11556.not_perturbed_borsuk_ulam_multiplicity_odd_nhds`,
  `Papers.arxiv_2507_11556.not_perturbed_borsuk_ulam_multiplicity_residual_odd`, and
  `Papers.arxiv_2507_11556.not_perturbed_borsuk_ulam_multiplicity_smooth_odd`: refutes the main
  result (`Theorem [Perturbed Borsuk--Ulam Multiplicity]`, `document.tex:37-43`) in both one-sided
  ($(0, \delta)$) and two-sided ($|\epsilon| < \delta$) small-parameter readings and across three
  complementary forms: (1) universal failure for **every** 1-parameter family
  $f_\epsilon : S^2 \to \mathbb{R}^2$, (2) failure over **every** $C^0$-residual (comeagre) set
  $G \subseteq C(S^2, \mathbb{R}^2)$ (no residual set consists of finite-coincidence maps, nor of
  odd-finite-coincidence maps), and (3) an explicit genuinely $\epsilon$-varying smooth ($C^\infty$
  and `ContMDiff`) family transverse to $0$ (`Surjective (mfderiv ...)`) whose base map satisfies
  Borsuk–Ulam and whose coincidence sets are finite of cardinality `2` for every $\epsilon$.
* `Papers.arxiv_2507_11556.not_coincidence_card_eq_1_3_5_7` and
  `Papers.arxiv_2507_11556.not_odd_bifurcation_splitting_1_3_5_7`: refutes the claimed odd
  multiplicities $1, 3, 5, 7$ (`document.tex:42`) and `Step 4` odd splitting (`document.tex:71`).
* `Papers.arxiv_2507_11556.baireSpace_continuousMap_S2_R2`,
  `Papers.arxiv_2507_11556.isOpen_brouwerCoincidenceMultiplicitySet`,
  `Papers.arxiv_2507_11556.dense_brouwerCoincidenceMultiplicitySet`,
  `Papers.arxiv_2507_11556.residual_infinite_coincidenceSet`,
  `Papers.arxiv_2507_11556.not_step2_residual_finite_coincidence`, and
  `Papers.arxiv_2507_11556.not_step2_generic_finite_coincidence`: refutes `Step 2`
  (`document.tex:61`) by proving via `TauCeti.brouwerFixedPoint_closedBall` that in the Banach/Baire
  function space $C(S^2, \mathbb{R}^2)$ (compact-open = supremum-norm topology), maps with
  **infinite** antipodal coincidence set contain a residual (dense $G_\delta$) set and hence
  no residual subset can consist of maps with finite coincidence set.

## Source correspondence

* `Theorem [Perturbed Borsuk--Ulam Multiplicity]` (`document.tex:37-43`):
  `not_perturbed_borsuk_ulam_multiplicity_odd`,
  `not_perturbed_borsuk_ulam_multiplicity_odd_nhds`,
  `not_perturbed_borsuk_ulam_multiplicity_residual_odd`,
  `not_perturbed_borsuk_ulam_multiplicity_smooth_odd`, `not_coincidence_card_eq_1_3_5_7`.
* `Step 2` (`document.tex:61`): `baireSpace_continuousMap_S2_R2`,
  `isOpen_brouwerCoincidenceMultiplicitySet`, `dense_brouwerCoincidenceMultiplicitySet`,
  `residual_infinite_coincidenceSet`, `not_step2_residual_finite_coincidence`,
  `not_step2_generic_finite_coincidence`.
* `Step 3` (`document.tex:65-67`): `not_exists_pole_eq_neg`, `not_coincidence_card_odd`.
* `Step 4` (`document.tex:71`): `not_odd_bifurcation_splitting_1_3_5_7`.

## Formalization Notes

* Every claim refuted in this file is irreparably false under all standing assumptions of
  `arXiv:2507.11556v1`; see `README.md#formalization-notes` and `README.md`.
-/

namespace Papers.arxiv_2507_11556

open Metric Set Function TopologicalSpace
open scoped Topology Manifold ContDiff

public section

/-- On the compact sphere $S^2$, the compact-open space $C(S^2, \mathbb{R}^2)$ is completely
metrizable and therefore a Baire space (`BaireSpace`). -/
theorem baireSpace_continuousMap_S2_R2 :
    BaireSpace C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) := by
  let e : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) ≃ᵢ
      BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (EuclideanSpace ℝ (Fin 2)) :=
    ContinuousMap.isometryEquivBoundedOfCompact _ _
  have : CompleteSpace
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    e.completeSpace
  infer_instance

section Step3PoleAndOddCardinalityRefutation

/-- **Refutation of `Step 3` (`document.tex:65`)**: neither the north pole `(0, 0, 1)`, the south
pole `(0, 0, -1)`, nor any point of $S^2$ satisfies $x = -x$. -/
theorem not_exists_pole_eq_neg :
    ¬ ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, x = -x := by
  rintro ⟨x, hx⟩
  exact antipodal_ne_self_sphere 3 x hx

/-- For every map $f : S^2 \to Y$ (whether continuous, smooth, or generic), the coincidence set
$\mathrm{Fix}(f)$ cannot simultaneously be finite and have odd cardinality. -/
theorem not_coincidence_card_odd {Y : Type*}
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y) :
    ¬ ((coincidenceSet f).Finite ∧ Odd (coincidenceSet f).ncard) := by
  rintro ⟨hfin, hodd⟩
  exact (Nat.not_odd_iff_even.mpr (even_ncard_coincidenceSet hfin)) hodd

/-- **Refutation of the claimed odd multiplicities $1, 3, 5, 7$ (`document.tex:42`, `L71`)**: no
map $f : S^2 \to \mathbb{R}^2$ (even if finite) can have coincidence cardinality `1`, `3`, `5`, or
`7`, because those numbers are odd (`ncard = 0` is also impossible for continuous maps by
`two_le_ncard_coincidenceSet_of_finite`). -/
theorem not_coincidence_card_eq_1_3_5_7 {Y : Type*}
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y)
    (hfin : (coincidenceSet f).Finite) :
    (coincidenceSet f).ncard ∉ ({1, 3, 5, 7} : Set ℕ) := by
  intro hmem
  have heven : Even (coincidenceSet f).ncard := even_ncard_coincidenceSet hfin
  rcases hmem with h1 | h3 | h5 | h7
  · exact (by decide : ¬ Even 1) (h1 ▸ heven)
  · exact (by decide : ¬ Even 3) (h3 ▸ heven)
  · exact (by decide : ¬ Even 5) (h5 ▸ heven)
  · exact (by decide : ¬ Even 7) (h7 ▸ heven)

/-- **Universal refutation of the Main Theorem (`Theorem [Perturbed Borsuk--Ulam Multiplicity]`,
`document.tex:37-43`)**: for **every** 1-parameter family of maps
$f_\epsilon : S^2 \to \mathbb{R}^2$ (regardless of smoothness, Borsuk–Ulam at $\epsilon = 0$,
transversality, or any genericity assumption), there is no $\delta > 0$ on which $(0, \delta)$
uniformly produces a finite and **odd** antipodal coincidence set. -/
theorem not_perturbed_borsuk_ulam_multiplicity_odd
    (f : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 2)) :
    ¬ ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      (coincidenceSet (f ε)).Finite ∧ Odd (coincidenceSet (f ε)).ncard := by
  rintro ⟨δ, hδpos, hδ⟩
  exact not_coincidence_card_odd (f (δ / 2)) (hδ (δ / 2) (half_pos hδpos) (half_lt_self hδpos))

/-- **Two-sided small-parameter refutation of the Main Theorem (`document.tex:37-43`)**:
there is no $\delta > 0$ such that all $|\epsilon| < \delta$ yield finite and odd coincidence
sets. -/
theorem not_perturbed_borsuk_ulam_multiplicity_odd_nhds
    (f : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 2)) :
    ¬ ∃ δ > 0, ∀ ε, |ε| < δ →
      (coincidenceSet (f ε)).Finite ∧ Odd (coincidenceSet (f ε)).ncard := by
  rintro ⟨δ, hδpos, hδ⟩
  refine not_perturbed_borsuk_ulam_multiplicity_odd f ⟨δ, hδpos, fun ε hε0 hεδ ↦ hδ ε ?_⟩
  rw [abs_of_pos hε0]
  exact hεδ

/-- **Residual-genericity refutation of the Main Theorem (`document.tex:37-43`)**: there does not
exist **any** $C^0$-residual (comeagre) subset $G \subseteq C(S^2, \mathbb{R}^2)$ such that every
1-parameter family $f : \mathbb{R} \to C(S^2, \mathbb{R}^2)$ satisfying Borsuk–Ulam at
$\epsilon = 0$ and $f_\epsilon \in G$ for $\epsilon > 0$ yields finite odd coincidence sets for
small $\epsilon > 0$ (in fact, every $G \in \mathrm{residual}\, C(S^2, \mathbb{R}^2)$ is nonempty,
and any member $g \in G$ defines a family $f_\epsilon := g$ satisfying Borsuk–Ulam whose coincidence
set cannot be finite and odd). -/
theorem not_perturbed_borsuk_ulam_multiplicity_residual_odd :
    ¬ ∃ G ∈ residual C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)),
        ∀ (f : ℝ → C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2))),
          (coincidenceSet (f 0)).Nonempty →
          (∀ ε > 0, f ε ∈ G) →
          ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
            (coincidenceSet (f ε)).Finite ∧ Odd (coincidenceSet (f ε)).ncard := by
  rintro ⟨G, hG, hclaim⟩
  have : BaireSpace
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    baireSpace_continuousMap_S2_R2
  obtain ⟨g, hg⟩ :=
    (dense_of_mem_residual hG).inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
  exact not_perturbed_borsuk_ulam_multiplicity_odd (fun _ x ↦ g x)
    (hclaim (fun _ ↦ g) (classical_borsuk_ulam_S2 g.continuous) (fun _ _ ↦ hg.2))

/-- **Explicit genuinely $\epsilon$-varying smooth transverse refutation of the Main Theorem
(`document.tex:37-43, 61`)**: there exists a genuinely $\epsilon$-varying $C^\infty$ ambient and
manifold-smooth family $f_\epsilon : S^2 \to \mathbb{R}^2$ such that $f_0$ satisfies classical
Borsuk–Ulam, every odd difference $F_\epsilon(x) = f_\epsilon(x) - f_\epsilon(-x)$ is **transverse
to $0$** (`Surjective (mfderiv ...)`) at every zero, and every $\mathrm{Fix}(f_\epsilon)$ is finite
of cardinality `2`, yet no $\delta > 0$ yields an odd number of coincidences on $(0, \delta)$. -/
theorem not_perturbed_borsuk_ulam_multiplicity_smooth_odd :
    ∃ (f : ℝ → C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2))),
      (∃ f_ext : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        ContDiff ℝ ∞ f_ext ∧ ∀ ε x, f ε x = f_ext (ε, x.1)) ∧
      (∀ ε₁ ε₂ : ℝ, ε₁ ≠ ε₂ → f ε₁ ≠ f ε₂) ∧
      (∀ ε : ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (f ε)) ∧
      (coincidenceSet (f 0)).Nonempty ∧
      (∀ ε : ℝ, ∀ x ∈ coincidenceSet (f ε),
        Function.Surjective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (oddDifference (f ε)) x)) ∧
      ¬ ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
        (coincidenceSet (f ε)).Finite ∧ Odd (coincidenceSet (f ε)).ncard := by
  obtain ⟨f, hf_ext, hneq, hmdiff, hBU, _, htrans⟩ := exists_smooth_family_finite_even_witness
  exact ⟨f, hf_ext, hneq, hmdiff, hBU, htrans,
    not_perturbed_borsuk_ulam_multiplicity_odd (fun ε x ↦ f ε x)⟩

/-- **Refutation of `Step 4` (`document.tex:71`)**: no continuous map $f_0 : S^2 \to \mathbb{R}^2$
with finite coincidence set can have a single degenerate solution (`ncard ≠ 1`), and no unfolding
$f_\epsilon$ with finite coincidence set can ever yield `1`, `3`, `5`, or `7` coincidences. -/
theorem not_odd_bifurcation_splitting_1_3_5_7
    {f₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 2)}
    (hf₀ : Continuous f₀) (hfin₀ : (coincidenceSet f₀).Finite) :
    (coincidenceSet f₀).ncard ≠ 1 ∧
      ∀ (f : ℝ → C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)))
        (ε : ℝ), (coincidenceSet (f ε)).Finite →
          (coincidenceSet (f ε)).ncard ∉ ({1, 3, 5, 7} : Set ℕ) := by
  refine ⟨?_, fun f ε hfin ↦ not_coincidence_card_eq_1_3_5_7 (f ε) hfin⟩
  have h2 := two_le_ncard_coincidenceSet_of_finite hf₀ hfin₀
  omega

end Step3PoleAndOddCardinalityRefutation

section Step2GenericInfiniteCoincidenceRefutation

private lemma antipodal_dist_sphere {n : ℕ}
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    dist x y = dist (-x) (-y) := by
  change dist (x : EuclideanSpace ℝ (Fin (n + 1))) y =
      dist (-(x : EuclideanSpace ℝ (Fin (n + 1)))) (-(y : EuclideanSpace ℝ (Fin (n + 1))))
  rw [dist_neg_neg]

/-- Inverse stereographic chart centered at a point `x₀ ∈ S^2` (using the preferred
chart `chartAt (EuclideanSpace ℝ (Fin 2)) x₀ = stereographic' 2 (-x₀)`). -/
@[expose] noncomputable def stereoInverseAt
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (u : EuclideanSpace ℝ (Fin 2)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).symm u

/-- Definitional unfolding lemma for `stereoInverseAt`. -/
lemma stereoInverseAt_def
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    stereoInverseAt x₀ u = (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).symm u :=
  rfl

private lemma stereoInverseAt_eq_stereographic_symm
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    stereoInverseAt x₀ u =
      (let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact 2
       (stereographic' 2 (-x₀)).symm u) := by
  let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  rw [stereoInverseAt_def, TauCeti.chartAt_sphere]

private lemma continuous_stereoInverseAt (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Continuous (stereoInverseAt x₀) := by
  let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have heq : stereoInverseAt x₀ = fun u ↦ (stereographic' 2 (-x₀)).symm u :=
    funext (stereoInverseAt_eq_stereographic_symm x₀)
  rw [heq]
  exact continuousOn_univ.mp ((stereographic' 2 (-x₀)).symm.continuousOn.mono (by simp))

private lemma injective_stereoInverseAt (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Function.Injective (stereoInverseAt x₀) := by
  intro u v huv
  let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  rw [stereoInverseAt_eq_stereographic_symm, stereoInverseAt_eq_stereographic_symm] at huv
  have hu : u ∈ (stereographic' 2 (-x₀)).target := by simp
  have hv : v ∈ (stereographic' 2 (-x₀)).target := by simp
  have hleft := congrArg (stereographic' 2 (-x₀)) huv
  simpa [(stereographic' 2 (-x₀)).right_inv hu,
    (stereographic' 2 (-x₀)).right_inv hv] using hleft

private lemma stereoInverseAt_zero (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    stereoInverseAt x₀ 0 = x₀ := by
  let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  rw [stereoInverseAt_eq_stereographic_symm]
  have hmem : x₀ ∈ (stereographic' 2 (-x₀)).source := by
    simp [antipodal_ne_self_sphere]
  have happ : stereographic' 2 (-x₀) x₀ = 0 := by
    rw [← neg_neg x₀]
    simpa [neg_neg] using TauCeti.stereographic'_apply_neg (n := 2) (-x₀)
  rw [← happ, (stereographic' 2 (-x₀)).left_inv hmem]

/-- The open subset of $C(S^2, \mathbb{R}^2)$ consisting of continuous maps admitting $N$ disjoint
closed coordinate balls in a stereographic chart on each of which $u \mapsto u - \alpha_k F_f(u)$
strictly contracts into the interior, guaranteeing at least $N$ distinct antipodal coincidences via
`TauCeti.brouwerFixedPoint_closedBall`. -/
@[expose] def brouwerCoincidenceMultiplicitySet (N : ℕ) :
    Set C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
  {f | ∃ (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (c : Fin N → EuclideanSpace ℝ (Fin 2)) (r α : Fin N → ℝ),
    (∀ k, 0 < r k) ∧ (∀ k, 0 < α k) ∧
    (∀ i j, i ≠ j → Disjoint (Metric.closedBall (c i) (r i)) (Metric.closedBall (c j) (r j))) ∧
    (∀ k, ∀ u ∈ Metric.closedBall (c k) (r k),
      ‖(u - c k) - α k • oddDifference f (stereoInverseAt x₀ u)‖ < r k)}

/-- Membership characterization of `brouwerCoincidenceMultiplicitySet`. -/
@[simp]
lemma mem_brouwerCoincidenceMultiplicitySet_iff (N : ℕ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2))) :
    f ∈ brouwerCoincidenceMultiplicitySet N ↔
      ∃ (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (c : Fin N → EuclideanSpace ℝ (Fin 2)) (r α : Fin N → ℝ),
        (∀ k, 0 < r k) ∧ (∀ k, 0 < α k) ∧
        (∀ i j, i ≠ j → Disjoint (Metric.closedBall (c i) (r i)) (Metric.closedBall (c j) (r j))) ∧
        (∀ k, ∀ u ∈ Metric.closedBall (c k) (r k),
          ‖(u - c k) - α k • oddDifference f (stereoInverseAt x₀ u)‖ < r k) :=
  Iff.rfl

/-- Every continuous map in `brouwerCoincidenceMultiplicitySet N` has at least $N$ distinct
points in `coincidenceSet f`. -/
theorem ncard_ge_of_mem_brouwerCoincidenceMultiplicitySet {N : ℕ}
    {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2))}
    (hf : f ∈ brouwerCoincidenceMultiplicitySet N) :
    N ≤ (coincidenceSet f).ncard ∨ (coincidenceSet f).Infinite := by
  rcases hf with ⟨x₀, c, r, α, hr, hα, hdisj, hstrict⟩
  have hpt : ∀ k : Fin N, ∃ u ∈ Metric.closedBall (c k) (r k),
      stereoInverseAt x₀ u ∈ coincidenceSet f := by
    intro k
    let gFun : Metric.closedBall (c k) (r k) → Metric.closedBall (c k) (r k) :=
      fun u ↦ ⟨u.1 - α k • oddDifference f (stereoInverseAt x₀ u.1), by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hlt := hstrict k u.1 u.2
        have hsub : u.1 - α k • oddDifference f (stereoInverseAt x₀ u.1) - c k =
            (u.1 - c k) - α k • oddDifference f (stereoInverseAt x₀ u.1) := by abel
        rw [hsub]
        exact hlt.le⟩
    have hgCont : Continuous gFun := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_subtype_val.sub
        (((continuous_oddDifference f.continuous).comp
          ((continuous_stereoInverseAt x₀).comp continuous_subtype_val)).const_smul (α k))
    obtain ⟨u, hu⟩ := TauCeti.brouwerFixedPoint_closedBall (c k) (hr k).le ⟨gFun, hgCont⟩
    refine ⟨u.1, u.2, ?_⟩
    have hfix : u.1 - α k • oddDifference f (stereoInverseAt x₀ u.1) = u.1 :=
      congrArg Subtype.val hu
    have hsmul : α k • oddDifference f (stereoInverseAt x₀ u.1) = 0 := by
      have h0 : u.1 - (u.1 - α k • oddDifference f (stereoInverseAt x₀ u.1)) = u.1 - u.1 :=
        congrArg (fun v ↦ u.1 - v) hfix
      simpa [sub_self] using h0
    have hodd0 : oddDifference f (stereoInverseAt x₀ u.1) = 0 :=
      (smul_eq_zero.mp hsmul).resolve_left (hα k).ne'
    rw [coincidenceSet_eq_oddDifference_preimage_zero]
    exact hodd0
  choose u hu_ball hu_coin using hpt
  have hinj : Function.Injective (fun k ↦ stereoInverseAt x₀ (u k)) := by
    intro i j hij
    by_contra hne
    have hiu := injective_stereoInverseAt x₀ hij
    have hmem : u i ∈ Metric.closedBall (c j) (r j) := hiu ▸ hu_ball j
    exact (Set.disjoint_left.mp (hdisj i j hne) (hu_ball i) hmem)
  by_cases hfin : (coincidenceSet f).Finite
  · left
    have hsub : Set.range (fun k ↦ stereoInverseAt x₀ (u k)) ⊆ coincidenceSet f := by
      rintro y ⟨k, rfl⟩
      exact hu_coin k
    calc
      N = Fintype.card (Fin N) := (Fintype.card_fin N).symm
      _ = (Set.range (fun k ↦ stereoInverseAt x₀ (u k))).ncard := by
          rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
      _ ≤ (coincidenceSet f).ncard := Set.ncard_le_ncard hsub hfin
  · right
    exact hfin

private lemma exists_margin_brouwerWitness
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)))
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (c : EuclideanSpace ℝ (Fin 2)) {r α : ℝ} (hr : 0 < r)
    (hstrict : ∀ u ∈ Metric.closedBall c r,
      ‖(u - c) - α • oddDifference f (stereoInverseAt x₀ u)‖ < r) :
    ∃ εk > 0, ∀ u ∈ Metric.closedBall c r,
      ‖(u - c) - α • oddDifference f (stereoInverseAt x₀ u)‖ + εk ≤ r := by
  have hcomp : IsCompact (Metric.closedBall c r) := isCompact_closedBall _ _
  have hne : (Metric.closedBall c r).Nonempty := nonempty_closedBall.mpr hr.le
  have hcont_smul : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦
      α • oddDifference f (stereoInverseAt x₀ u) :=
    ((continuous_oddDifference f.continuous).comp (continuous_stereoInverseAt x₀)).const_smul α
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦
      ‖(u - c) - α • oddDifference f (stereoInverseAt x₀ u)‖ :=
    ((continuous_id.sub continuous_const).sub hcont_smul).norm
  obtain ⟨u₀, hu₀, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hlt : ‖(u₀ - c) - α • oddDifference f (stereoInverseAt x₀ u₀)‖ < r :=
    hstrict u₀ hu₀
  refine ⟨r - ‖(u₀ - c) - α • oddDifference f (stereoInverseAt x₀ u₀)‖,
    sub_pos.mpr hlt, fun u hu ↦ ?_⟩
  have hle : ‖(u - c) - α • oddDifference f (stereoInverseAt x₀ u)‖ ≤
      ‖(u₀ - c) - α • oddDifference f (stereoInverseAt x₀ u₀)‖ := hmax hu
  linarith

/-- `brouwerCoincidenceMultiplicitySet N` is **open** in $C(S^2, \mathbb{R}^2)$. -/
theorem isOpen_brouwerCoincidenceMultiplicitySet (N : ℕ) :
    IsOpen (brouwerCoincidenceMultiplicitySet N) := by
  rw [Metric.isOpen_iff]
  rintro f ⟨x₀, c, r, α, hr, hα, hdisj, hstrict⟩
  choose εk hεk_pos hεk_le using
    fun k ↦ exists_margin_brouwerWitness f x₀ (c k) (hr k) (hstrict k)
  rcases eq_or_ne N 0 with rfl | hN
  · refine ⟨1, zero_lt_one, fun g _ ↦ ⟨x₀, c, r, α, hr, hα, hdisj, fun k ↦ Fin.elim0 k⟩⟩
  · have hNpos : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
    let δ : ℝ := Finset.univ.inf' hNpos (fun k : Fin N ↦ εk k / (3 * α k))
    have hδpos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro k _
      exact div_pos (hεk_pos k) (by linarith [hα k])
    refine ⟨δ, hδpos, fun g hg ↦ ?_⟩
    rw [Metric.mem_ball, dist_comm, ContinuousMap.dist_lt_iff hδpos] at hg
    refine ⟨x₀, c, r, α, hr, hα, hdisj, fun k u hu ↦ ?_⟩
    have hδk : δ ≤ εk k / (3 * α k) := Finset.inf'_le _ (Finset.mem_univ k)
    have hfg1 : ‖f (stereoInverseAt x₀ u) - g (stereoInverseAt x₀ u)‖ < δ := by
      simpa [dist_eq_norm] using hg (stereoInverseAt x₀ u)
    have hfg2 : ‖f (-stereoInverseAt x₀ u) - g (-stereoInverseAt x₀ u)‖ < δ := by
      simpa [dist_eq_norm] using hg (-stereoInverseAt x₀ u)
    have hdiff : ‖oddDifference f (stereoInverseAt x₀ u) - oddDifference g (stereoInverseAt x₀ u)‖ <
        2 * δ := by
      have heq : oddDifference f (stereoInverseAt x₀ u) - oddDifference g (stereoInverseAt x₀ u) =
          (f (stereoInverseAt x₀ u) - g (stereoInverseAt x₀ u)) -
          (f (-stereoInverseAt x₀ u) - g (-stereoInverseAt x₀ u)) := by
        simp only [oddDifference_apply]; abel
      calc
        ‖oddDifference f (stereoInverseAt x₀ u) - oddDifference g (stereoInverseAt x₀ u)‖
            = ‖(f (stereoInverseAt x₀ u) - g (stereoInverseAt x₀ u)) -
                (f (-stereoInverseAt x₀ u) - g (-stereoInverseAt x₀ u))‖ := by rw [heq]
        _ ≤ ‖f (stereoInverseAt x₀ u) - g (stereoInverseAt x₀ u)‖ +
              ‖f (-stereoInverseAt x₀ u) - g (-stereoInverseAt x₀ u)‖ := norm_sub_le _ _
        _ < δ + δ := add_lt_add hfg1 hfg2
        _ = 2 * δ := by ring
    have hpert : ‖α k • (oddDifference f (stereoInverseAt x₀ u) -
        oddDifference g (stereoInverseAt x₀ u))‖ < εk k := by
      rw [norm_smul, Real.norm_of_nonneg (hα k).le]
      have h1 : α k * (2 * δ) ≤ α k * (2 * (εk k / (3 * α k))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδk zero_le_two) (hα k).le
      have h2 : α k * (2 * (εk k / (3 * α k))) = (2 / 3) * εk k := by
        field_simp [(hα k).ne']
      calc
        α k * ‖oddDifference f (stereoInverseAt x₀ u) - oddDifference g (stereoInverseAt x₀ u)‖
            < α k * (2 * δ) := mul_lt_mul_of_pos_left hdiff (hα k)
        _ ≤ (2 / 3) * εk k := h1.trans_eq h2
        _ < εk k := by linarith [hεk_pos k]
    have hsplit : (u - c k) - α k • oddDifference g (stereoInverseAt x₀ u) =
        ((u - c k) - α k • oddDifference f (stereoInverseAt x₀ u)) +
          α k • (oddDifference f (stereoInverseAt x₀ u) -
            oddDifference g (stereoInverseAt x₀ u)) := by
      simp only [smul_sub]; abel
    calc
      ‖(u - c k) - α k • oddDifference g (stereoInverseAt x₀ u)‖
          ≤ ‖(u - c k) - α k • oddDifference f (stereoInverseAt x₀ u)‖ +
            ‖α k • (oddDifference f (stereoInverseAt x₀ u) -
              oddDifference g (stereoInverseAt x₀ u))‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ < ‖(u - c k) - α k • oddDifference f (stereoInverseAt x₀ u)‖ + εk k := by gcongr
      _ ≤ r k := hεk_le k u hu

private lemma dist_x₀_neg_x₀ (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    dist x₀ (-x₀) = 2 := by
  change dist (x₀ : EuclideanSpace ℝ (Fin 3)) (-(x₀ : EuclideanSpace ℝ (Fin 3))) = 2
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ (x₀ : EuclideanSpace ℝ (Fin 3)), norm_smul,
    Real.norm_of_nonneg zero_le_two, mem_sphere_zero_iff_norm.mp x₀.2, mul_one]

/-- Given a center $x_0$, small radius $\delta \le 1/2$, and bump scale, the stereographic chart
maps a neighborhood of $x_0$ into $\mathbb{R}^2$, and we can build a globally continuous bump map
$S^2 \to \mathbb{R}^2$ supported inside $B(x_0, \delta/2)$ whose restriction to
$\mathrm{stereoInverseAt}(x_0)(\overline{B}(0, R_0))$ agrees with $x \mapsto u(x) - c_k$. -/
private noncomputable def localizedLinearBump
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (δ : ℝ) (hδpos : 0 < δ) (_hδ_half : δ ≤ 1 / 2)
    (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (hρpos : 0 < ρ)
    (himg_sub : ∀ u ∈ Metric.closedBall c ρ, stereoInverseAt x₀ u ∈ Metric.ball x₀ (δ / 2)) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) := by
  let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  let chart : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ stereographic' 2 (-x₀) x
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ max 0 (1 - ‖u - c‖ / ρ)
  let raw : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ if x = -x₀ then 0 else ψ (chart x) • (chart x - c)
  have hraw_eq_zero_of_notMem :
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        x ∉ Metric.closedBall x₀ (δ / 2) → raw x = 0 := by
    intro x hx
    by_cases hneg : x = -x₀
    · simp [raw, hneg]
    · simp only [raw, hneg, ↓reduceIte]
      have hnot : chart x ∉ Metric.closedBall c ρ := by
        intro hmem
        have himg := himg_sub (chart x) hmem
        have hleft : stereoInverseAt x₀ (chart x) = x := by
          have hs : x ∈ (stereographic' 2 (-x₀)).source := by simp [hneg]
          rw [stereoInverseAt_eq_stereographic_symm]
          exact (stereographic' 2 (-x₀)).left_inv hs
        rw [hleft] at himg
        exact hx (Metric.ball_subset_closedBall himg)
      have hgt : ρ < ‖chart x - c‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hnot
      have hdiv : 1 < ‖chart x - c‖ / ρ := (one_lt_div hρpos).mpr hgt
      have hψ0 : ψ (chart x) = 0 := max_eq_left (by linarith)
      simp [hψ0]
  have hcont_on_ball : ContinuousOn raw (Metric.ball x₀ δ) := by
    have hsub_src : Metric.ball x₀ δ ⊆ (stereographic' 2 (-x₀)).source := by
      intro x hx
      rw [stereographic'_source]
      intro hmem
      have hxe : x = -x₀ := by simpa using hmem
      have hxd : dist x x₀ < δ := Metric.mem_ball.mp hx
      rw [hxe, dist_comm, dist_x₀_neg_x₀] at hxd
      linarith
    have hchart_on : ContinuousOn chart (Metric.ball x₀ δ) :=
      (stereographic' 2 (-x₀)).continuousOn.mono hsub_src
    have hψ_cont : Continuous ψ :=
      continuous_const.max
        (continuous_const.sub ((continuous_id.sub continuous_const).norm.div_const ρ))
    have hfun_on : ContinuousOn (fun x ↦ ψ (chart x) • (chart x - c)) (Metric.ball x₀ δ) :=
      (hψ_cont.comp_continuousOn hchart_on).smul (hchart_on.sub continuousOn_const)
    refine hfun_on.congr fun x hx ↦ ?_
    have hne : x ≠ -x₀ := by
      intro hmem
      have hxd : dist x x₀ < δ := Metric.mem_ball.mp hx
      rw [hmem, dist_comm, dist_x₀_neg_x₀] at hxd
      linarith
    simp [raw, hne]
  have hcont_on_compl : ContinuousOn raw (Metric.closedBall x₀ (δ / 2))ᶜ :=
    (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin 2)))).congr
      fun x hx ↦ hraw_eq_zero_of_notMem x hx
  have hcont : Continuous raw := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Metric.ball x₀ δ
    · exact (hcont_on_ball.continuousAt (Metric.isOpen_ball.mem_nhds hx))
    · have hx2 : x ∈ (Metric.closedBall x₀ (δ / 2))ᶜ := by
        intro hmem
        have hd : dist x x₀ ≤ δ / 2 := Metric.mem_closedBall.mp hmem
        exact hx (Metric.mem_ball.mpr (by linarith))
      exact (hcont_on_compl.continuousAt
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx2))
  exact ⟨raw, hcont⟩

private lemma localizedLinearBump_norm_le
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (δ : ℝ) (hδpos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (hρpos : 0 < ρ)
    (himg_sub : ∀ u ∈ Metric.closedBall c ρ, stereoInverseAt x₀ u ∈ Metric.ball x₀ (δ / 2))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖localizedLinearBump x₀ δ hδpos hδ_half c ρ hρpos himg_sub x‖ ≤ ρ := by
  let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  dsimp only [localizedLinearBump, ContinuousMap.coe_mk]
  by_cases hneg : x = -x₀
  · simp [hneg, hρpos.le]
  · simp only [hneg, ↓reduceIte]
    set u : EuclideanSpace ℝ (Fin 2) := stereographic' 2 (-x₀) x
    set t : ℝ := ‖u - c‖ / ρ
    have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) hρpos.le
    by_cases ht1 : 1 ≤ t
    · have hmax : max 0 (1 - t) = 0 := max_eq_left (by linarith)
      simp [t, hmax, hρpos.le]
    · have ht_lt : t < 1 := lt_of_not_ge ht1
      have hmax : max 0 (1 - t) = 1 - t := max_eq_right (by linarith)
      rw [hmax, norm_smul, Real.norm_of_nonneg (by linarith)]
      have hnorm : ‖u - c‖ = t * ρ := by
        dsimp only [t]
        rw [div_mul_cancel₀ _ hρpos.ne']
      rw [hnorm]
      have h1t : (1 - t) * t ≤ 1 := by nlinarith [ht0, ht_lt]
      calc
        (1 - t) * (t * ρ) = ((1 - t) * t) * ρ := by ring
        _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right h1t hρpos.le
        _ = ρ := one_mul _

private lemma localizedLinearBump_eq_zero_of_not_in_closedBall
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (δ : ℝ) (hδpos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (hρpos : 0 < ρ)
    (himg_sub : ∀ u ∈ Metric.closedBall c ρ, stereoInverseAt x₀ u ∈ Metric.ball x₀ (δ / 2))
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : x ∉ Metric.closedBall x₀ (δ / 2)) :
    localizedLinearBump x₀ δ hδpos hδ_half c ρ hρpos himg_sub x = 0 := by
  let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  dsimp only [localizedLinearBump, ContinuousMap.coe_mk]
  by_cases hneg : x = -x₀
  · simp [hneg]
  · simp only [hneg, ↓reduceIte]
    have hnot : stereographic' 2 (-x₀) x ∉ Metric.closedBall c ρ := by
      intro hmem
      have himg := himg_sub (stereographic' 2 (-x₀) x) hmem
      have hs : x ∈ (stereographic' 2 (-x₀)).source := by simp [hneg]
      have hleft : stereoInverseAt x₀ (stereographic' 2 (-x₀) x) = x := by
        rw [stereoInverseAt_eq_stereographic_symm]
        exact (stereographic' 2 (-x₀)).left_inv hs
      rw [hleft] at himg
      exact hx (Metric.ball_subset_closedBall himg)
    have hgt : ρ < ‖stereographic' 2 (-x₀) x - c‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hnot
    have hdiv : 1 < ‖stereographic' 2 (-x₀) x - c‖ / ρ := (one_lt_div hρpos).mpr hgt
    have hmax : max 0 (1 - ‖stereographic' 2 (-x₀) x - c‖ / ρ) = 0 :=
      max_eq_left (by linarith)
    simp [hmax]

private lemma localizedLinearBump_apply_stereo
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (δ : ℝ) (hδpos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (hρpos : 0 < ρ)
    (himg_sub : ∀ u ∈ Metric.closedBall c ρ, stereoInverseAt x₀ u ∈ Metric.ball x₀ (δ / 2))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.closedBall c (ρ / 2)) :
    localizedLinearBump x₀ δ hδpos hδ_half c ρ hρpos himg_sub (stereoInverseAt x₀ u) =
      (1 - ‖u - c‖ / ρ) • (u - c) := by
  let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  dsimp only [localizedLinearBump, ContinuousMap.coe_mk]
  have himg := himg_sub u (Metric.closedBall_subset_closedBall (by linarith) hu)
  have hne : stereoInverseAt x₀ u ≠ -x₀ := by
    intro hmem
    have hxd : dist (stereoInverseAt x₀ u) x₀ < δ / 2 := Metric.mem_ball.mp himg
    rw [hmem, dist_comm, dist_x₀_neg_x₀] at hxd
    linarith
  simp only [hne, ↓reduceIte]
  have hright : stereographic' 2 (-x₀) (stereoInverseAt x₀ u) = u := by
    rw [stereoInverseAt_eq_stereographic_symm]
    exact (stereographic' 2 (-x₀)).right_inv (by simp)
  rw [hright]
  have hle : ‖u - c‖ ≤ ρ / 2 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hdiv : ‖u - c‖ / ρ ≤ 1 / 2 := (div_le_iff₀ hρpos).mpr (by linarith)
  have hmax : max 0 (1 - ‖u - c‖ / ρ) = 1 - ‖u - c‖ / ρ := max_eq_right (by linarith)
  rw [hmax]

private lemma localizedLinearBump_eq_zero_of_outside_ball
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (δ : ℝ) (hδpos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (hρpos : 0 < ρ)
    (himg_sub : ∀ u ∈ Metric.closedBall c ρ, stereoInverseAt x₀ u ∈ Metric.ball x₀ (δ / 2))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∉ Metric.closedBall c ρ) :
    localizedLinearBump x₀ δ hδpos hδ_half c ρ hρpos himg_sub (stereoInverseAt x₀ u) = 0 := by
  let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  dsimp only [localizedLinearBump, ContinuousMap.coe_mk]
  by_cases hneg : stereoInverseAt x₀ u = -x₀
  · simp [hneg]
  · simp only [hneg, ↓reduceIte]
    have hright : stereographic' 2 (-x₀) (stereoInverseAt x₀ u) = u := by
      rw [stereoInverseAt_eq_stereographic_symm]
      exact (stereographic' 2 (-x₀)).right_inv (by simp)
    rw [hright]
    have hgt : ρ < ‖u - c‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hdiv : 1 < ‖u - c‖ / ρ := (one_lt_div hρpos).mpr hgt
    have hmax : max 0 (1 - ‖u - c‖ / ρ) = 0 := max_eq_left (by linarith)
    simp [hmax]

private lemma disjoint_centers_closedBall (N : ℕ) {ρ : ℝ} (hρpos : 0 < ρ) :
    ∀ i j : Fin N, i ≠ j →
      Disjoint (Metric.closedBall (WithLp.toLp 2 ![((3 * (i : ℝ) + 1) * ρ), 0]) ρ)
        (Metric.closedBall (WithLp.toLp 2 ![((3 * (j : ℝ) + 1) * ρ), 0]) ρ) := by
  intro i j hij
  set ci : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![((3 * (i : ℝ) + 1) * ρ), 0]
  set cj : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![((3 * (j : ℝ) + 1) * ρ), 0]
  rw [Set.disjoint_left]
  intro u hui huj
  have h1 : dist ci u ≤ ρ := by rw [dist_comm]; exact Metric.mem_closedBall.mp hui
  have h2 : dist u cj ≤ ρ := Metric.mem_closedBall.mp huj
  have hd := dist_triangle ci u cj
  have hij_nat : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
  have hij_abs : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    rcases lt_or_gt_of_ne hij_nat with hlt | hgt
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_pos (by linarith)]
      linarith
  have hdist_ge : 3 * ρ ≤ dist ci cj := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : (ci - cj) 0 = 3 * ((i : ℝ) - (j : ℝ)) * ρ := by
      change ci 0 - cj 0 = _
      change (3 * (i : ℝ) + 1) * ρ - (3 * (j : ℝ) + 1) * ρ = _
      ring
    have h1_coord : (ci - cj) 1 = 0 := by
      change ci 1 - cj 1 = 0
      change (0 : ℝ) - 0 = 0
      ring
    rw [h0, h1_coord]
    have hsq_abs : 1 ≤ ((i : ℝ) - (j : ℝ)) ^ 2 := by
      nlinarith [sq_abs ((i : ℝ) - (j : ℝ)), abs_nonneg ((i : ℝ) - (j : ℝ))]
    have hsq : (3 * ρ) ^ 2 ≤ ‖3 * ((i : ℝ) - (j : ℝ)) * ρ‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 := by
      rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
      calc
        (3 * ρ) ^ 2 = (3 * ρ) ^ 2 * 1 := by ring
        _ ≤ (3 * ρ) ^ 2 * ((i : ℝ) - (j : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_abs (sq_nonneg _)
        _ = (3 * ((i : ℝ) - (j : ℝ)) * ρ) ^ 2 := by ring
    calc
      3 * ρ = √((3 * ρ) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ √(‖3 * ((i : ℝ) - (j : ℝ)) * ρ‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) := Real.sqrt_le_sqrt hsq
  linarith

private noncomputable def flattenAtAntipodes
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)))
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (χ_pos χ_neg : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun x ↦ f x + χ_pos x • (f x₀ - f x) + χ_neg x • (f (-x₀) - f x), by
    have hc1 : Continuous (fun x ↦ χ_pos x • (f x₀ - f x)) :=
      χ_pos.continuous.smul (continuous_const.sub f.continuous)
    have hc2 : Continuous (fun x ↦ χ_neg x • (f (-x₀) - f x)) :=
      χ_neg.continuous.smul (continuous_const.sub f.continuous)
    exact (f.continuous.add hc1).add hc2⟩

private lemma flattenAtAntipodes_apply
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)))
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (χ_pos χ_neg : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    flattenAtAntipodes f x₀ χ_pos χ_neg x =
      f x + χ_pos x • (f x₀ - f x) + χ_neg x • (f (-x₀) - f x) :=
  rfl

private lemma flattenAtAntipodes_norm_sub_le
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)))
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (χ_pos χ_neg : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ))
    {δ₁ δ₂ δ ε : ℝ} (hεpos : 0 < ε) (hδ₁le : δ ≤ δ₁) (hδ₂le : δ ≤ δ₂)
    (hδ₁ : ∀ x, dist x x₀ < δ₁ → dist (f x) (f x₀) < ε / 4)
    (hδ₂ : ∀ x, dist x (-x₀) < δ₂ → dist (f x) (f (-x₀)) < ε / 4)
    (hdisj_balls : Disjoint (Metric.closedBall x₀ (δ / 2)) (Metric.closedBall (-x₀) (δ / 2)))
    (hχ_pos_zero : Set.EqOn χ_pos 0 (Metric.ball x₀ (δ / 2))ᶜ)
    (hχ_pos_Icc : ∀ x, χ_pos x ∈ Set.Icc (0 : ℝ) 1)
    (hχ_neg_zero : Set.EqOn χ_neg 0 (Metric.ball (-x₀) (δ / 2))ᶜ)
    (hχ_neg_Icc : ∀ x, χ_neg x ∈ Set.Icc (0 : ℝ) 1)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖f x - flattenAtAntipodes f x₀ χ_pos χ_neg x‖ ≤ ε / 4 := by
  have heq : f x - flattenAtAntipodes f x₀ χ_pos χ_neg x =
      -(χ_pos x • (f x₀ - f x) + χ_neg x • (f (-x₀) - f x)) := by
    rw [flattenAtAntipodes_apply]
    abel
  rw [heq, norm_neg]
  by_cases hx1 : x ∈ Metric.ball x₀ (δ / 2)
  · have hx2 : x ∉ Metric.ball (-x₀) (δ / 2) := by
      intro hx2m
      exact Set.disjoint_left.mp hdisj_balls
        (Metric.ball_subset_closedBall hx1) (Metric.ball_subset_closedBall hx2m)
    have hχn : χ_neg x = 0 := hχ_neg_zero hx2
    rw [hχn, zero_smul, add_zero, norm_smul, Real.norm_of_nonneg (hχ_pos_Icc x).1]
    have hxδ₁ : dist x x₀ < δ₁ := by
      have hxb := Metric.mem_ball.mp hx1
      have hδpos : 0 < δ := by linarith [dist_nonneg (x := x) (y := x₀)]
      linarith
    have hfx' : ‖f x₀ - f x‖ ≤ ε / 4 := by
      simpa [dist_eq_norm, norm_sub_rev] using (hδ₁ x hxδ₁).le
    calc
      χ_pos x * ‖f x₀ - f x‖ ≤ 1 * (ε / 4) :=
          mul_le_mul (hχ_pos_Icc x).2 hfx' (norm_nonneg _) zero_le_one
      _ = ε / 4 := one_mul _
  · have hχp : χ_pos x = 0 := hχ_pos_zero hx1
    rw [hχp, zero_smul, zero_add, norm_smul, Real.norm_of_nonneg (hχ_neg_Icc x).1]
    by_cases hx2 : x ∈ Metric.ball (-x₀) (δ / 2)
    · have hxδ₂ : dist x (-x₀) < δ₂ := by
        have hxb := Metric.mem_ball.mp hx2
        have hδpos : 0 < δ := by linarith [dist_nonneg (x := x) (y := -x₀)]
        linarith
      have hfx' : ‖f (-x₀) - f x‖ ≤ ε / 4 := by
        simpa [dist_eq_norm, norm_sub_rev] using (hδ₂ x hxδ₂).le
      calc
        χ_neg x * ‖f (-x₀) - f x‖ ≤ 1 * (ε / 4) :=
            mul_le_mul (hχ_neg_Icc x).2 hfx' (norm_nonneg _) zero_le_one
        _ = ε / 4 := one_mul _
    · have hχn : χ_neg x = 0 := hχ_neg_zero hx2
      rw [hχn, zero_mul]
      linarith

private lemma sum_localizedLinearBump_norm_le (N : ℕ)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {δ ρ : ℝ} (hδpos : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hρpos : 0 < ρ)
    (c : Fin N → EuclideanSpace ℝ (Fin 2))
    (hc_disj : ∀ i j : Fin N, i ≠ j →
      Disjoint (Metric.closedBall (c i) ρ) (Metric.closedBall (c j) ρ))
    (himg_sub : ∀ k : Fin N, ∀ u ∈ Metric.closedBall (c k) ρ,
      stereoInverseAt x₀ u ∈ Metric.ball x₀ (δ / 2))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖∑ k : Fin N, localizedLinearBump x₀ δ hδpos hδ_half (c k) ρ hρpos (himg_sub k) x‖ ≤ ρ := by
  let bump : Fin N → C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ localizedLinearBump x₀ δ hδpos hδ_half (c k) ρ hρpos (himg_sub k)
  by_cases hx_ball : x ∈ Metric.closedBall x₀ (δ / 2)
  · let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact 2
    by_cases hneg : x = -x₀
    · have hx_d : dist x x₀ ≤ δ / 2 := Metric.mem_closedBall.mp hx_ball
      rw [hneg, dist_comm, dist_x₀_neg_x₀] at hx_d
      linarith
    · set u := stereographic' 2 (-x₀) x
      have hsub_u : x = stereoInverseAt x₀ u := by
        rw [stereoInverseAt_eq_stereographic_symm]
        exact ((stereographic' 2 (-x₀)).left_inv (by simp [hneg])).symm
      by_cases hk_ex : ∃ k : Fin N, u ∈ Metric.closedBall (c k) ρ
      · obtain ⟨k₀, hk₀⟩ := hk_ex
        have hzero : ∀ j : Fin N, j ≠ k₀ → bump j x = 0 := by
          intro j hj
          rw [hsub_u]
          refine localizedLinearBump_eq_zero_of_outside_ball x₀ δ hδpos hδ_half
            (c j) ρ hρpos (himg_sub j) ?_
          intro hjmem
          exact (Set.disjoint_left.mp (hc_disj k₀ j hj.symm)) hk₀ hjmem
        rw [Finset.sum_eq_single k₀ (fun j _ hj ↦ hzero j hj)
          (fun hk0 ↦ absurd (Finset.mem_univ k₀) hk0)]
        exact localizedLinearBump_norm_le x₀ δ hδpos hδ_half (c k₀) ρ hρpos (himg_sub k₀) x
      · have hzero : ∀ j : Fin N, bump j x = 0 := by
          intro j
          rw [hsub_u]
          exact localizedLinearBump_eq_zero_of_outside_ball x₀ δ hδpos hδ_half
            (c j) ρ hρpos (himg_sub j) (fun hjmem ↦ hk_ex ⟨j, hjmem⟩)
        have hsum0 : (∑ j : Fin N, bump j x) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ hzero j
        rw [hsum0, norm_zero]
        exact hρpos.le
  · have hzero : ∀ j : Fin N, bump j x = 0 := fun j ↦
      localizedLinearBump_eq_zero_of_not_in_closedBall x₀ δ hδpos hδ_half
        (c j) ρ hρpos (himg_sub j) hx_ball
    have hsum0 : (∑ j : Fin N, bump j x) = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j
    rw [hsum0, norm_zero]
    exact hρpos.le

private lemma brouwer_witness_contraction_on_bump (N : ℕ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)))
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hx₀_eq : f x₀ = f (-x₀))
    {δ R₀ ρ : ℝ} (hδpos : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hρpos : 0 < ρ)
    (hdisj_balls : Disjoint (Metric.closedBall x₀ (δ / 2)) (Metric.closedBall (-x₀) (δ / 2)))
    (χ_pos χ_neg : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ))
    (hχ_pos_zero : Set.EqOn χ_pos 0 (Metric.ball x₀ (δ / 2))ᶜ)
    (hχ_pos_one : Set.EqOn χ_pos 1 (Metric.closedBall x₀ (δ / 4)))
    (hχ_neg_zero : Set.EqOn χ_neg 0 (Metric.ball (-x₀) (δ / 2))ᶜ)
    (hχ_neg_one : Set.EqOn χ_neg 1 (Metric.closedBall (-x₀) (δ / 4)))
    (hR₀_sub : ∀ u : EuclideanSpace ℝ (Fin 2),
      ‖u‖ ≤ R₀ → stereoInverseAt x₀ u ∈ Metric.closedBall x₀ (δ / 4))
    (c : Fin N → EuclideanSpace ℝ (Fin 2))
    (hc_norm : ∀ k : Fin N, ‖c k‖ + ρ ≤ R₀)
    (hc_disj : ∀ i j : Fin N, i ≠ j →
      Disjoint (Metric.closedBall (c i) ρ) (Metric.closedBall (c j) ρ))
    (himg_sub : ∀ k : Fin N, ∀ u ∈ Metric.closedBall (c k) ρ,
      stereoInverseAt x₀ u ∈ Metric.ball x₀ (δ / 2)) :
    (flattenAtAntipodes f x₀ χ_pos χ_neg +
      ∑ k : Fin N, localizedLinearBump x₀ δ hδpos hδ_half (c k) ρ hρpos (himg_sub k)) ∈
        brouwerCoincidenceMultiplicitySet N := by
  let bump : Fin N → C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ localizedLinearBump x₀ δ hδpos hδ_half (c k) ρ hρpos (himg_sub k)
  let fFlat : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    flattenAtAntipodes f x₀ χ_pos χ_neg
  let g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    fFlat + ∑ k : Fin N, bump k
  refine ⟨x₀, c, fun _ ↦ ρ / 2, fun _ ↦ 1, fun _ ↦ half_pos hρpos, fun _ ↦ zero_lt_one,
    fun i j hij ↦ (hc_disj i j hij).mono
      (Metric.closedBall_subset_closedBall (by linarith))
      (Metric.closedBall_subset_closedBall (by linarith)), fun k u hu ↦ ?_⟩
  have hu_in_rho : u ∈ Metric.closedBall (c k) ρ :=
    Metric.closedBall_subset_closedBall (by linarith) hu
  have hpos_in_ball : stereoInverseAt x₀ u ∈ Metric.ball x₀ (δ / 2) := himg_sub k u hu_in_rho
  have hpos_in_quarter : stereoInverseAt x₀ u ∈ Metric.closedBall x₀ (δ / 4) := by
    have hu_norm : ‖u‖ ≤ R₀ := by
      have hd : ‖u - c k‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_in_rho
      calc
        ‖u‖ = ‖(u - c k) + c k‖ := by abel_nf
        _ ≤ ‖u - c k‖ + ‖c k‖ := norm_add_le _ _
        _ ≤ ρ + ‖c k‖ := by gcongr
        _ ≤ R₀ := by linarith [hc_norm k]
    exact hR₀_sub u hu_norm
  have hneg_in_quarter : -stereoInverseAt x₀ u ∈ Metric.closedBall (-x₀) (δ / 4) := by
    rw [Metric.mem_closedBall, ← antipodal_dist_sphere]
    exact Metric.mem_closedBall.mp hpos_in_quarter
  have hpos_not_neg : stereoInverseAt x₀ u ∉ Metric.ball (-x₀) (δ / 2) := by
    intro hm
    exact Set.disjoint_left.mp hdisj_balls
      (Metric.ball_subset_closedBall hpos_in_ball) (Metric.ball_subset_closedBall hm)
  have hneg_not_pos : -stereoInverseAt x₀ u ∉ Metric.ball x₀ (δ / 2) := by
    intro hm
    exact Set.disjoint_left.mp hdisj_balls (Metric.ball_subset_closedBall hm)
      (Metric.closedBall_subset_closedBall (by linarith) hneg_in_quarter)
  have hneg_not_pos_closed : -stereoInverseAt x₀ u ∉ Metric.closedBall x₀ (δ / 2) := by
    intro hm
    exact Set.disjoint_left.mp hdisj_balls hm
      (Metric.closedBall_subset_closedBall (by linarith) hneg_in_quarter)
  have hflat_pos : fFlat (stereoInverseAt x₀ u) = f x₀ := by
    have h1 : χ_pos (stereoInverseAt x₀ u) = 1 := hχ_pos_one hpos_in_quarter
    have h2 : χ_neg (stereoInverseAt x₀ u) = 0 := hχ_neg_zero hpos_not_neg
    rw [flattenAtAntipodes_apply, h1, h2, one_smul, zero_smul, add_zero]
    abel
  have hflat_neg : fFlat (-stereoInverseAt x₀ u) = f (-x₀) := by
    have h1 : χ_pos (-stereoInverseAt x₀ u) = 0 := hχ_pos_zero hneg_not_pos
    have h2 : χ_neg (-stereoInverseAt x₀ u) = 1 := hχ_neg_one hneg_in_quarter
    rw [flattenAtAntipodes_apply, h1, h2, zero_smul, one_smul, add_zero]
    abel
  have hneg_bumps : ∀ j : Fin N, bump j (-stereoInverseAt x₀ u) = 0 := fun j ↦
    localizedLinearBump_eq_zero_of_not_in_closedBall x₀ δ hδpos hδ_half
      (c j) ρ hρpos (himg_sub j) hneg_not_pos_closed
  have hpos_bumps_other : ∀ j : Fin N, j ≠ k → bump j (stereoInverseAt x₀ u) = 0 := by
    intro j hj
    refine localizedLinearBump_eq_zero_of_outside_ball x₀ δ hδpos hδ_half
      (c j) ρ hρpos (himg_sub j) ?_
    intro hjmem
    exact (Set.disjoint_left.mp (hc_disj k j hj.symm)) hu_in_rho hjmem
  have hpos_bump_k : bump k (stereoInverseAt x₀ u) = (1 - ‖u - c k‖ / ρ) • (u - c k) :=
    localizedLinearBump_apply_stereo x₀ δ hδpos hδ_half (c k) ρ hρpos (himg_sub k) hu
  have hg_odd : oddDifference g (stereoInverseAt x₀ u) = (1 - ‖u - c k‖ / ρ) • (u - c k) := by
    rw [oddDifference_apply]
    have hg1 : g (stereoInverseAt x₀ u) =
        fFlat (stereoInverseAt x₀ u) + ∑ j : Fin N, bump j (stereoInverseAt x₀ u) := by
      simp [g]
    have hg2 : g (-stereoInverseAt x₀ u) =
        fFlat (-stereoInverseAt x₀ u) + ∑ j : Fin N, bump j (-stereoInverseAt x₀ u) := by
      simp [g]
    rw [hg1, hg2, hflat_pos, hflat_neg, hx₀_eq]
    have hsum_neg : (∑ j : Fin N, bump j (-stereoInverseAt x₀ u)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hneg_bumps j
    have hsum_pos : (∑ j : Fin N, bump j (stereoInverseAt x₀ u)) =
        (1 - ‖u - c k‖ / ρ) • (u - c k) := by
      rw [Finset.sum_eq_single k (fun j _ hj ↦ hpos_bumps_other j hj)
        (fun hk ↦ absurd (Finset.mem_univ k) hk), hpos_bump_k]
    rw [hsum_neg, add_zero, hsum_pos]
    abel
  rw [one_smul, hg_odd]
  have hsub_vec : (u - c k) - (1 - ‖u - c k‖ / ρ) • (u - c k) =
      (‖u - c k‖ / ρ) • (u - c k) := by
    rw [sub_smul, one_smul]
    abel
  rw [hsub_vec, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hρpos.le)]
  have hle : ‖u - c k‖ ≤ ρ / 2 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hdiv_le : ‖u - c k‖ / ρ ≤ 1 / 2 := (div_le_iff₀ hρpos).mpr (by linarith)
  calc
    (‖u - c k‖ / ρ) * ‖u - c k‖ ≤ (1 / 2) * (ρ / 2) :=
        mul_le_mul hdiv_le hle (norm_nonneg _) (by norm_num)
    _ = ρ / 4 := by ring
    _ < ρ / 2 := by linarith

private lemma norm_center_add_le {N : ℕ} {R₀ ρ : ℝ} (hρpos : 0 < ρ)
    (hρ_le : ρ ≤ R₀ / (3 * ((N : ℝ) + 1))) (k : Fin N) :
    ‖(WithLp.toLp 2 ![((3 * (k : ℝ) + 1) * ρ), 0] : EuclideanSpace ℝ (Fin 2))‖ + ρ ≤ R₀ := by
  set ck : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![((3 * (k : ℝ) + 1) * ρ), 0]
  have hk_norm : ‖ck‖ = (3 * (k : ℝ) + 1) * ρ := by
    have hn : 0 ≤ (3 * (k : ℝ) + 1) * ρ := by positivity
    rw [EuclideanSpace.norm_eq]
    change √(∑ i : Fin 2, ‖ck i‖ ^ 2) = _
    rw [Fin.sum_univ_two]
    have hc0 : ck 0 = (3 * (k : ℝ) + 1) * ρ := rfl
    have hc1 : ck 1 = 0 := rfl
    rw [hc0, hc1]
    simp only [norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, abs_of_nonneg hn]
    exact Real.sqrt_sq hn
  have hk_lt : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by
    have : ((k : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr k.isLt
    linarith
  rw [hk_norm]
  calc
    (3 * (k : ℝ) + 1) * ρ + ρ = (3 * (k : ℝ) + 2) * ρ := by ring
    _ ≤ (3 * ((N : ℝ) + 1)) * ρ := by
        have : 3 * (k : ℝ) + 2 ≤ 3 * ((N : ℝ) + 1) := by linarith
        exact mul_le_mul_of_nonneg_right this hρpos.le
    _ ≤ (3 * ((N : ℝ) + 1)) * (R₀ / (3 * ((N : ℝ) + 1))) := by gcongr
    _ = R₀ := by field_simp [(by positivity : (3 * ((N : ℝ) + 1)) ≠ 0)]

private lemma exists_urysohn_ball_cutoff
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {δ : ℝ} (hδpos : 0 < δ) :
    ∃ χ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ),
      Set.EqOn χ 0 (Metric.ball p (δ / 2))ᶜ ∧
      Set.EqOn χ 1 (Metric.closedBall p (δ / 4)) ∧
      ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 :=
  exists_continuous_zero_one_of_isClosed
    (Metric.isOpen_ball (x := p) (ε := δ / 2)).isClosed_compl
    (Metric.isClosed_closedBall (x := p) (ε := δ / 4)) (by
      rw [Set.disjoint_compl_left_iff_subset]
      exact Metric.closedBall_subset_ball (by linarith))

private lemma exists_radius_stereo_ball
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {δ : ℝ} (hδpos : 0 < δ) :
    ∃ R > 0, ∀ u : EuclideanSpace ℝ (Fin 2),
      ‖u‖ ≤ R → stereoInverseAt x₀ u ∈ Metric.closedBall x₀ (δ / 4) := by
  have hcont : ContinuousAt (stereoInverseAt x₀) 0 :=
    (continuous_stereoInverseAt x₀).continuousAt
  have hnhds : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      stereoInverseAt x₀ u ∈ Metric.ball (stereoInverseAt x₀ 0) (δ / 4) :=
    hcont.eventually (Metric.ball_mem_nhds _ (by linarith))
  rw [stereoInverseAt_zero, Metric.eventually_nhds_iff_ball] at hnhds
  obtain ⟨R₀, hR₀pos, hR₀⟩ := hnhds
  refine ⟨R₀ / 2, half_pos hR₀pos, fun u hu ↦ Metric.ball_subset_closedBall (hR₀ u ?_)⟩
  rw [Metric.mem_ball, dist_zero_right]
  linarith

private lemma dist_g_flat_bump_lt
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)))
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (χ_pos χ_neg : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ))
    {δ₁ δ₂ δ ε ρ : ℝ} (hεpos : 0 < ε) (hδpos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hρpos : 0 < ρ) (hρ_le : ρ ≤ ε / 4) (hδ₁le : δ ≤ δ₁) (hδ₂le : δ ≤ δ₂)
    (hδ₁ : ∀ x, dist x x₀ < δ₁ → dist (f x) (f x₀) < ε / 4)
    (hδ₂ : ∀ x, dist x (-x₀) < δ₂ → dist (f x) (f (-x₀)) < ε / 4)
    (hdisj_balls : Disjoint (Metric.closedBall x₀ (δ / 2)) (Metric.closedBall (-x₀) (δ / 2)))
    (hχ_pos_zero : Set.EqOn χ_pos 0 (Metric.ball x₀ (δ / 2))ᶜ)
    (hχ_pos_Icc : ∀ x, χ_pos x ∈ Set.Icc (0 : ℝ) 1)
    (hχ_neg_zero : Set.EqOn χ_neg 0 (Metric.ball (-x₀) (δ / 2))ᶜ)
    (hχ_neg_Icc : ∀ x, χ_neg x ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (c : Fin N → EuclideanSpace ℝ (Fin 2))
    (hc_disj : ∀ i j : Fin N, i ≠ j →
      Disjoint (Metric.closedBall (c i) ρ) (Metric.closedBall (c j) ρ))
    (himg_sub : ∀ k : Fin N, ∀ u ∈ Metric.closedBall (c k) ρ,
      stereoInverseAt x₀ u ∈ Metric.ball x₀ (δ / 2)) :
    dist (flattenAtAntipodes f x₀ χ_pos χ_neg +
      ∑ k : Fin N, localizedLinearBump x₀ δ hδpos hδ_half (c k) ρ hρpos (himg_sub k)) f < ε := by
  let bump : Fin N → C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ localizedLinearBump x₀ δ hδpos hδ_half (c k) ρ hρpos (himg_sub k)
  let fFlat : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    flattenAtAntipodes f x₀ χ_pos χ_neg
  let g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    fFlat + ∑ k : Fin N, bump k
  rw [dist_comm, ContinuousMap.dist_lt_iff hεpos]
  intro x
  rw [dist_eq_norm]
  have hflat_bound : ‖f x - fFlat x‖ ≤ ε / 4 :=
    flattenAtAntipodes_norm_sub_le f x₀ χ_pos χ_neg hεpos hδ₁le hδ₂le
      hδ₁ hδ₂ hdisj_balls hχ_pos_zero hχ_pos_Icc hχ_neg_zero hχ_neg_Icc x
  have hsum_bound : ‖∑ k : Fin N, bump k x‖ ≤ ρ :=
    sum_localizedLinearBump_norm_le N x₀ hδpos hδ_half hρpos c hc_disj himg_sub x
  have hsplit : f x - g x = (f x - fFlat x) - ∑ k : Fin N, bump k x := by
    have hg_eval : g x = fFlat x + ∑ k : Fin N, bump k x := by simp [g]
    rw [hg_eval]
    abel
  calc
    ‖f x - g x‖ = ‖(f x - fFlat x) - ∑ k : Fin N, bump k x‖ := by rw [hsplit]
    _ ≤ ‖f x - fFlat x‖ + ‖∑ k : Fin N, bump k x‖ := norm_sub_le _ _
    _ ≤ ε / 4 + ρ := add_le_add hflat_bound hsum_bound
    _ ≤ ε / 4 + ε / 4 := by gcongr
    _ < ε := by linarith

/-- Every continuous map $f \in C(S^2, \mathbb{R}^2)$ can be approximated arbitrarily closely in
supremum norm by a map in `brouwerCoincidenceMultiplicitySet N`: near a Borsuk–Ulam coincidence
$x_0$, flatten $f$ on small antipodal balls around $x_0$ and $-x_0$ so $F_{f_1} \equiv 0$, then add
$N$ disjoint localized degree-1 linear bumps inside the coordinate ball around $x_0$. -/
theorem dense_brouwerCoincidenceMultiplicitySet (N : ℕ) :
    Dense (brouwerCoincidenceMultiplicitySet N) := by
  rw [Metric.dense_iff]
  intro f ε hεpos
  obtain ⟨x₀, hx₀⟩ := classical_borsuk_ulam_S2 f.continuous
  have hx₀_eq : f x₀ = f (-x₀) := hx₀
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt
    (ε / 4) (by linarith)
  obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := -x₀))
    (ε / 4) (by linarith)
  let δ : ℝ := min (min δ₁ δ₂) (1 / 2)
  have hδpos : 0 < δ := lt_min (lt_min hδ₁pos hδ₂pos) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hdisj_balls : Disjoint (Metric.closedBall x₀ (δ / 2)) (Metric.closedBall (-x₀) (δ / 2)) := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hd := dist_triangle x₀ y (-x₀)
    have h1 : dist x₀ y ≤ δ / 2 := by rw [dist_comm]; exact Metric.mem_closedBall.mp hy₁
    have h2 : dist y (-x₀) ≤ δ / 2 := Metric.mem_closedBall.mp hy₂
    have h2eq : dist x₀ (-x₀) = 2 := dist_x₀_neg_x₀ x₀
    linarith
  obtain ⟨χ_pos, hχ_pos_zero, hχ_pos_one, hχ_pos_Icc⟩ := exists_urysohn_ball_cutoff x₀ hδpos
  obtain ⟨χ_neg, hχ_neg_zero, hχ_neg_one, hχ_neg_Icc⟩ := exists_urysohn_ball_cutoff (-x₀) hδpos
  obtain ⟨R₀, hR₀pos, hR₀_sub⟩ := exists_radius_stereo_ball x₀ hδpos
  let ρ : ℝ := min (R₀ / (3 * ((N : ℝ) + 1))) (ε / 4)
  have hρpos : 0 < ρ := lt_min (div_pos hR₀pos (by positivity)) (by linarith)
  let c : Fin N → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 ![((3 * (k : ℝ) + 1) * ρ), 0]
  have hc_norm : ∀ k : Fin N, ‖c k‖ + ρ ≤ R₀ := fun k ↦
    norm_center_add_le hρpos (min_le_left _ _) k
  have hc_disj : ∀ i j : Fin N, i ≠ j →
      Disjoint (Metric.closedBall (c i) ρ) (Metric.closedBall (c j) ρ) :=
    disjoint_centers_closedBall N hρpos
  have himg_sub : ∀ k : Fin N, ∀ u ∈ Metric.closedBall (c k) ρ,
      stereoInverseAt x₀ u ∈ Metric.ball x₀ (δ / 2) := by
    intro k u hu
    have hu_norm : ‖u‖ ≤ R₀ := by
      have hd : ‖u - c k‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      calc
        ‖u‖ = ‖(u - c k) + c k‖ := by abel_nf
        _ ≤ ‖u - c k‖ + ‖c k‖ := norm_add_le _ _
        _ ≤ ρ + ‖c k‖ := by gcongr
        _ ≤ R₀ := by linarith [hc_norm k]
    exact Metric.closedBall_subset_ball (by linarith) (hR₀_sub u hu_norm)
  let bump : Fin N → C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ localizedLinearBump x₀ δ hδpos hδ_le_half (c k) ρ hρpos (himg_sub k)
  let fFlat : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    flattenAtAntipodes f x₀ χ_pos χ_neg
  let g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    fFlat + ∑ k : Fin N, bump k
  have hg_dist : dist g f < ε :=
    dist_g_flat_bump_lt f x₀ χ_pos χ_neg hεpos hδpos hδ_le_half hρpos (min_le_right _ _)
      ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
      hδ₁ hδ₂ hdisj_balls hχ_pos_zero hχ_pos_Icc hχ_neg_zero hχ_neg_Icc c hc_disj himg_sub
  have hg_mem : g ∈ brouwerCoincidenceMultiplicitySet N :=
    brouwer_witness_contraction_on_bump N f x₀ hx₀_eq hδpos hδ_le_half hρpos hdisj_balls
      χ_pos χ_neg hχ_pos_zero hχ_pos_one hχ_neg_zero hχ_neg_one hR₀_sub c hc_norm hc_disj himg_sub
  exact ⟨g, hg_dist, hg_mem⟩

/-- **Refutation of `Step 2` (`document.tex:61`)**: in the Banach/Baire function space
$C(S^2, \mathbb{R}^2)$, the set of maps with **infinite** antipodal coincidence set
$\mathrm{Fix}(f)$ contains a countable intersection of dense open sets and is therefore **residual**
(comeagre / $C^0$-generic) and dense — refuting `Step 2`'s assertion that generic continuous maps
have finite zero set `F_f⁻¹({0})`. -/
theorem residual_infinite_coincidenceSet :
    {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) |
        (coincidenceSet f).Infinite} ∈
      residual C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) := by
  have hsub : (⋂ N : ℕ, brouwerCoincidenceMultiplicitySet N) ⊆
      {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) |
        (coincidenceSet f).Infinite} := by
    intro f hf
    rw [Set.mem_iInter] at hf
    rw [Set.mem_ofPred_eq]
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hlt := ncard_ge_of_mem_brouwerCoincidenceMultiplicitySet
      (hf ((coincidenceSet f).ncard + 1))
    rcases hlt with hle | hinf
    · omega
    · exact hinf hfin
  refine Filter.mem_of_superset ?_ hsub
  exact countable_iInter_mem.mpr fun N ↦
    residual_of_dense_open (isOpen_brouwerCoincidenceMultiplicitySet N)
      (dense_brouwerCoincidenceMultiplicitySet N)

/-- **Negated form of `Step 2` (`document.tex:61`)**: the set of continuous maps with finite
coincidence set is **not** residual in $C(S^2, \mathbb{R}^2)$ (its intersection with any residual
set is nonempty of maps with infinite coincidence set, by `residual_infinite_coincidenceSet` and
`baireSpace_continuousMap_S2_R2`). -/
theorem not_step2_residual_finite_coincidence :
    {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) |
        (coincidenceSet f).Finite} ∉
      residual C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) := by
  intro hfin_res
  have : BaireSpace
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    baireSpace_continuousMap_S2_R2
  have hinter :
      ({f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) |
          (coincidenceSet f).Finite} ∩
        {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) |
          (coincidenceSet f).Infinite}) ∈
        residual C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    Filter.inter_mem hfin_res residual_infinite_coincidenceSet
  have hempty :
      ({f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) |
          (coincidenceSet f).Finite} ∩
        {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) |
          (coincidenceSet f).Infinite}) = ∅ := by
    ext f
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hfin, hinf⟩
    exact hinf hfin
  rw [hempty] at hinter
  have hclosure := (dense_of_mem_residual hinter).closure_eq
  rw [closure_empty] at hclosure
  have hmem : ContinuousMap.const (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ (∅ : Set _) := by
    rw [hclosure]
    exact Set.mem_univ _
  exact hmem

/-- **Stronger negation of `Step 2` (`document.tex:61`)**: no residual subset of
$C(S^2, \mathbb{R}^2)$ can consist solely of maps whose coincidence set is finite. -/
theorem not_step2_generic_finite_coincidence :
    ¬ ∃ G ∈ residual
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)),
        ∀ f ∈ G, (coincidenceSet f).Finite := by
  rintro ⟨G, hG, hfin⟩
  exact not_step2_residual_finite_coincidence (Filter.mem_of_superset hG hfin)

end Step2GenericInfiniteCoincidenceRefutation

end

end Papers.arxiv_2507_11556
