module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Lai, Michael C. H. Choi,
   "Information-theoretic coordinate subset and partition selection of multivariate Markov
   chains via submodular optimization", arXiv:2503.23340, https://arxiv.org/abs/2503.23340, DOI:
   https://doi.org/10.1007/s10878-026-01417-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23340.PartitionLemma

/-!
# Information Distances, Monotonicity, and Submodularity on Multivariate Markov Chains

This module develops the information-theoretic distances on multivariate Markov chains — distance
to independence (`distToIndep`, `subsetDistToIndep`, `leaveOutDistToIndep`), distance to
factorizability (`distToFact`, `disjointPairFact`), and distance to stationarity (`distToStat`,
`leaveOutDistToStat`) — together with canonical kernel support domination, Pythagorean and
variational characterizations, entropy-rate identities, complement submodularity, unconditional
monotonicity and antitonicity via the partition lemma, and submodularity and supermodularity under
product-form stationary distributions, all proved under standard Lean axioms.

## Main declarations

- `isSubmodular_compl_finset`: closure of submodular set functions under complementation
  $S \mapsto f(U \setminus S)$ relative to any finite ground set $U$.
- `keepInCoord`, `distToIndep`, `subsetDistToIndep`, `leaveOutDistToIndep`,
  `coordTensorMatrix_keepInCoord_dom`, `coordTensorMatrix_sub_keepInCoord_dom`,
  `markovKLDiv_coordTensorMatrix_eq`, `isLeast_distToIndep`,
  `isLeast_markovKLDivENNReal_distToIndep`, `distToIndep_eq_sum_keepInEntropyRate_sub`,
  `subsetDistToIndep_eq_sum_keepInEntropyRate_sub`,
  `leaveOutDistToIndep_eq_sum_keepInEntropyRate_sub`: coordinate keep-in kernels and full, subset,
  and leave-$S$-out distances to independence with support domination, Pythagorean, variational,
  and entropy-rate identities.
- `distToFact`, `bipartiteTensorMatrix_keepInMatrix_dom`, `distToFact_eq_entropyRate`,
  `distToFact_compl`, `disjointPairFact`, `disjointTensorMatrix_keepInMatrix_dom`,
  `disjointPairFact_eq_entropyRate`, `keepInEntropyRate_union_le_add`: distances to bipartite and
  disjoint-pair factorizability, complement symmetry, and disjoint subadditivity of projected
  entropy rate.
- `distToStat`, `leaveOutDistToStat`, `stationaryProj_marginalDist_dom`, `distToStat_eq_entropy`,
  `leaveOutDistToStat_eq_entropy`: subset and leave-$S$-out distances to stationarity and their
  entropy characterizations under stationarity.
- `subsetDistToIndep_mono`, `leaveOutDistToIndep_anti`, `distToStat_mono`,
  `leaveOutDistToStat_anti`: unconditional monotonicity and antitonicity theorems deduced from the
  partition lemma.
- `isSubmodular_keepInEntropyRate_of_isProductProbDist`,
  `isSubmodular_distToFact_of_isProductProbDist`,
  `isSubmodular_neg_subsetDistToIndep_of_isProductProbDist`,
  `isSubmodular_neg_leaveOutDistToIndep_of_isProductProbDist`,
  `isSubmodular_neg_distToStat_of_isProductProbDist`,
  `isSubmodular_neg_leaveOutDistToStat_of_isProductProbDist`,
  `disjointPairFact_mono_of_isProductProbDist`: submodularity, supermodularity, and fixed-set
  monotonicity under product-form stationary distributions (`IsProductProbDist π`).

## Source correspondence

Source file: `submodular_untracked.tex` (`arXiv:2503.23340`):

- `\label{subsec:infotheoryMC}`: `keepInCoord`, `distToIndep`, `subsetDistToIndep`,
  `leaveOutDistToIndep`, `markovKLDiv_coordTensorMatrix_eq`, `isLeast_distToIndep`,
  `isLeast_markovKLDivENNReal_distToIndep`, `distToIndep_eq_sum_keepInEntropyRate_sub`,
  `subsetDistToIndep_eq_sum_keepInEntropyRate_sub`,
  `leaveOutDistToIndep_eq_sum_keepInEntropyRate_sub`.
- `\label{lem:complement_submodularity}`: `isSubmodular_compl_finset`.
- `\label{thm:submod_mc}`: `subsetDistToIndep_mono`,
  `isSubmodular_keepInEntropyRate_of_isProductProbDist`,
  `isSubmodular_distToFact_of_isProductProbDist`,
  `isSubmodular_neg_subsetDistToIndep_of_isProductProbDist`.
- `\label{thm:dist2indp_complement}`: `leaveOutDistToIndep_anti`,
  `isSubmodular_neg_leaveOutDistToIndep_of_isProductProbDist`.
- `\label{sec:dist2fact}`, `\label{sec:dist2fact_fixed}`: `distToFact`, `distToFact_empty`,
  `distToFact_univ`, `distToFact_nonneg`, `distToFact_eq_entropyRate`, `distToFact_compl`,
  `disjointPairFact`, `disjointPairFact_empty`, `disjointPairFact_nonneg`,
  `disjointPairFact_eq_entropyRate`, `keepInEntropyRate_union_le_add`,
  `disjointPairFact_mono_of_isProductProbDist`.
- `\label{sec:dist2stat}`,
  `\label{sec:dist2stat_c}`: `distToStat`, `leaveOutDistToStat`, `distToStat_empty`,
  `leaveOutDistToStat_univ`, `distToStat_nonneg`, `distToStat_eq_entropy`, `distToStat_mono`,
  `leaveOutDistToStat_anti`, `isSubmodular_neg_distToStat_of_isProductProbDist`,
  `isSubmodular_neg_leaveOutDistToStat_of_isProductProbDist`.

## Formalization Notes

- **Product-form stationary distribution hypothesis in `\label{thm:submod_mc}` and
  `\label{thm:dist2indp_complement}`**: In $H(P^{(S)}) = H(\pi^{(S)} \boxtimes P^{(S)}) -
  H(\pi^{(S)})$, the projected edge entropy
  $S \mapsto H(\pi^{(S)} \boxtimes P^{(S)})$ is monotone and submodular for every full-support
  $\pi$ (`isPolymatroidRank_keepInEdgeEntropy`), whereas $-H(\pi^{(S)})$ need not be submodular
  unless $\pi$ has product form (as stated explicitly in `\label{lem:dist2stationarity}`).
  Monotonicity of $S \mapsto \mathbb{I}(P^{(S)})$ and antitonicity of
  $S \mapsto \mathbb{I}(P^{(-S)})$ hold unconditionally for arbitrary full-support $\pi$ via
  `\label{thm:part_lem}` (`subsetDistToIndep_mono`, `leaveOutDistToIndep_anti`), while the
  submodularity and supermodularity statements of `\label{thm:submod_mc}` and
  `\label{thm:dist2indp_complement}` include `IsProductProbDist π`.
-/

@[expose] public section

namespace Papers.arxiv_2503_23340

open Finset Matrix ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

/-! ### 1. Complement Submodularity -/

section ComplementSubmodularity

/-- If $f : \mathrm{Finset}\,I \to \mathbb{R}$ is submodular, then $S \mapsto f(U \setminus S)$ is
submodular for every ground set $U \subseteq I$. -/
theorem isSubmodular_compl_finset {I : Type*} [DecidableEq I] {f : Finset I → ℝ}
    (hf : TauCeti.IsSubmodular f) (U : Finset I) :
    TauCeti.IsSubmodular (fun S : Finset I ↦ f (U \ S)) := by
  rw [TauCeti.isSubmodular_def] at hf ⊢
  intro A B
  have h1 : U \ (A ∪ B) = (U \ A) ∩ (U \ B) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
  have h2 : U \ (A ∩ B) = (U \ A) ∪ (U \ B) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]; tauto
  rw [h1, h2, add_comm (f ((U \ A) ∩ (U \ B)))]
  exact hf (U \ A) (U \ B)

end ComplementSubmodularity

/-! ### 2. Coordinate Keep-In Kernels and Distance to Independence -/

noncomputable section DistanceToIndependence

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

private lemma sum_restrict_mul_eq {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (A : Finset I)
    (φ : SubCoordSpace X A → SubCoordSpace X A → ℝ) :
    (∑ x : CoordSpace X, π x * ∑ y : CoordSpace X, P x y * φ (A.restrict x) (A.restrict y)) =
      ∑ xA : SubCoordSpace X A, marginalDist π A xA *
        ∑ yA : SubCoordSpace X A, keepInMatrix π P A xA yA * φ xA yA := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := A.restrict) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun xA _ ↦ ?_
  have hfib : ∀ x ∈ Finset.univ.filter (fun x : CoordSpace X ↦ A.restrict x = xA),
      (∑ y : CoordSpace X, π x * (P x y * φ (A.restrict x) (A.restrict y))) =
        ∑ yA : SubCoordSpace X A,
          (∑ y : CoordSpace X with A.restrict y = yA, π x * P x y) * φ xA yA := fun x hx ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := A.restrict) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun yA _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy ↦ by
      rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, mul_assoc]
  rw [Finset.sum_congr rfl hfib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun yA _ ↦ ?_
  rw [← Finset.sum_mul, keepInMatrix_apply, ← mul_assoc,
    mul_div_cancel₀ _ ((hπ.marginalDist A).ne_zero xA)]

private lemma sum_restrict₂_mul_eq {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) {A B : Finset I} (hAB : A ⊆ B)
    (φ : SubCoordSpace X A → SubCoordSpace X A → ℝ) :
    (∑ xB : SubCoordSpace X B, marginalDist π B xB *
        ∑ yB : SubCoordSpace X B, keepInMatrix π P B xB yB *
          φ (Finset.restrict₂ hAB xB) (Finset.restrict₂ hAB yB)) =
      ∑ xA : SubCoordSpace X A, marginalDist π A xA *
        ∑ yA : SubCoordSpace X A, keepInMatrix π P A xA yA * φ xA yA := by
  rw [← sum_restrict_mul_eq hπ P B
      (fun xB yB ↦ φ (Finset.restrict₂ hAB xB) (Finset.restrict₂ hAB yB)),
    ← sum_restrict_mul_eq hπ P A φ]
  rfl

/-- Single-coordinate keep-in transition matrix $P_\pi^{(i)}$ on $X_i$. -/
def keepInCoord (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (i : I) :
    Matrix (X i) (X i) ℝ :=
  Matrix.reindex (subCoordSingletonEquiv i) (subCoordSingletonEquiv i) (keepInMatrix π P {i})

lemma keepInCoord_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (i : I) :
    keepInCoord π P i =
      Matrix.reindex (subCoordSingletonEquiv i) (subCoordSingletonEquiv i)
        (keepInMatrix π P {i}) := rfl

@[simp, grind =] lemma keepInCoord_apply (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (i : I) (u v : X i) :
    keepInCoord π P i u v = keepInMatrix π P {i}
      ((subCoordSingletonEquiv i).symm u) ((subCoordSingletonEquiv i).symm v) := rfl

private lemma sum_coord_mul_eq {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (i : I) (ψ : X i → X i → ℝ) :
    (∑ x : CoordSpace X, π x * ∑ y : CoordSpace X, P x y * ψ (x i) (y i)) =
      ∑ u : X i, marginalDistCoord π i u * ∑ v : X i, keepInCoord π P i u v * ψ u v := by
  have h1 := sum_restrict_mul_eq hπ P {i}
    (fun xS yS ↦ ψ (subCoordSingletonEquiv i xS) (subCoordSingletonEquiv i yS))
  have h2 : (∑ x : CoordSpace X, π x * ∑ y : CoordSpace X, P x y * ψ (x i) (y i)) =
      ∑ xS : SubCoordSpace X {i}, marginalDist π {i} xS *
        ∑ yS : SubCoordSpace X {i},
          keepInMatrix π P {i} xS yS *
            ψ (subCoordSingletonEquiv i xS) (subCoordSingletonEquiv i yS) := h1
  rw [h2, ← Equiv.sum_comp (subCoordSingletonEquiv i).symm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [marginalDistCoord_apply, ← Equiv.sum_comp (subCoordSingletonEquiv i).symm]
  refine congrArg (marginalDist π {i} ((subCoordSingletonEquiv i).symm u) * ·)
    (Finset.sum_congr rfl fun v _ ↦ ?_)
  rw [keepInCoord_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- For full-support $\pi$ and row-stochastic $P$, each coordinate projection `keepInCoord π P i`
is row-stochastic. -/
theorem isStochasticMatrix_keepInCoord {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hP : IsStochasticMatrix P) (i : I) : IsStochasticMatrix (keepInCoord π P i) :=
  isStochasticMatrix_reindex (subCoordSingletonEquiv i) (isStochasticMatrix_keepInMatrix hπ hP {i})

/-- If $\pi$ has full support and is stationary for $P$, then `marginalDistCoord π i` is stationary
for `keepInCoord π P i`. -/
theorem isStationaryMeasure_keepInCoord {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hstat : IsStationaryMeasure P π) (i : I) :
    IsStationaryMeasure (keepInCoord π P i) (marginalDistCoord π i) :=
  isStationaryMeasure_reindex (subCoordSingletonEquiv i)
    (isStationaryMeasure_keepInMatrix hπ hstat {i})

/-- Strict positivity witness: if $P_\pi^{(S)}(x_S, y_S) > 0$, then some full-space pair $(x, y)$
restricting to $(x_S, y_S)$ satisfies $P(x, y) > 0$. -/
theorem exists_pos_of_keepInMatrix_pos {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (S : Finset I)
    {xS yS : SubCoordSpace X S} (hpos : 0 < keepInMatrix π P S xS yS) :
    ∃ x y : CoordSpace X, S.restrict x = xS ∧ S.restrict y = yS ∧ 0 < P x y := by
  by_contra! h0
  exact hpos.ne' ((keepInMatrix_eq_zero_iff hπ hP S xS yS).mpr fun x y hx hy ↦
    le_antisymm (h0 x y hx hy) (hP.nonneg x y))

/-- Support domination of the canonical coordinate-tensor kernel $\bigotimes_i P_\pi^{(i)}$ over
$P$. -/
theorem coordTensorMatrix_keepInCoord_dom {π : CoordSpace X → ℝ}
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hπ : IsFullSupportProbDist π)
    (hP : IsStochasticMatrix P) (x y : CoordSpace X)
    (h0 : coordTensorMatrix (keepInCoord π P) x y = 0) : P x y = 0 := by
  by_contra hPne
  have hPpos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hPne)
  have hpos : ∀ i : I, 0 < keepInCoord π P i (x i) (y i) := fun i ↦ by
    rw [keepInCoord_apply, subCoordSingletonEquiv_restrict, subCoordSingletonEquiv_restrict]
    exact keepInMatrix_pos_of_pos hπ hP {i} hPpos
  exact (Finset.prod_pos fun i _ ↦ hpos i).ne' h0

/-- Support domination of the subset coordinate-tensor kernel $\bigotimes_{j \in S} P_\pi^{(j)}$
over $P_\pi^{(S)}$. -/
theorem coordTensorMatrix_sub_keepInCoord_dom {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (S : Finset I)
    (xS yS : SubCoordSpace X S)
    (h0 : coordTensorMatrix (fun j : ↥S ↦ keepInCoord π P j.1) xS yS = 0) :
    keepInMatrix π P S xS yS = 0 := by
  by_contra hne
  have hpos : 0 < keepInMatrix π P S xS yS :=
    lt_of_le_of_ne ((isStochasticMatrix_keepInMatrix hπ hP S).nonneg xS yS) (Ne.symm hne)
  obtain ⟨x, y, hx, hy, hPpos⟩ := exists_pos_of_keepInMatrix_pos hπ hP S hpos
  have hprod : 0 < coordTensorMatrix (fun j : ↥S ↦ keepInCoord π P j.1) xS yS := by
    rw [coordTensorMatrix_apply]
    refine Finset.prod_pos fun j _ ↦ ?_
    have hxj : x j.1 = xS j := congr_fun hx j
    have hyj : y j.1 = yS j := congr_fun hy j
    rw [← hxj, ← hyj, keepInCoord_apply, subCoordSingletonEquiv_restrict,
      subCoordSingletonEquiv_restrict]
    exact keepInMatrix_pos_of_pos hπ hP {j.1} hPpos
  exact hprod.ne' h0

/-- Distance to independence $\mathbb{I}^\pi(P) = D_{\mathrm{KL}}^\pi(P \Vert \bigotimes_i
P_\pi^{(i)})$. -/
def distToIndep (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) : ℝ :=
  markovKLDiv π P (coordTensorMatrix (keepInCoord π P))

lemma distToIndep_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) :
    distToIndep π P = markovKLDiv π P (coordTensorMatrix (keepInCoord π P)) := rfl

/-- Nonnegativity of distance to independence $\mathbb{I}^\pi(P) \ge 0$. -/
theorem distToIndep_nonneg {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    0 ≤ distToIndep π P :=
  markovKLDiv_nonneg hπ.isProbDist hP
    (isStochasticMatrix_coordTensorMatrix fun i ↦ isStochasticMatrix_keepInCoord hπ hP i)
    (coordTensorMatrix_keepInCoord_dom hπ hP)

/-- Exact characterization: $\mathbb{I}^\pi(P) = 0$ if and only if $P = \bigotimes_i
P_\pi^{(i)}$. -/
theorem distToIndep_eq_zero_iff {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    distToIndep π P = 0 ↔ P = coordTensorMatrix (keepInCoord π P) :=
  markovKLDiv_eq_zero_iff hπ hP
    (isStochasticMatrix_coordTensorMatrix fun i ↦ isStochasticMatrix_keepInCoord hπ hP i)
    (coordTensorMatrix_keepInCoord_dom hπ hP)

/-- Subset distance to independence $\mathbb{I}^{\pi^{(S)}}(P_\pi^{(S)})$. -/
def subsetDistToIndep (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) : ℝ :=
  distToIndep (marginalDist π S) (keepInMatrix π P S)

lemma subsetDistToIndep_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) :
    subsetDistToIndep π P S = distToIndep (marginalDist π S) (keepInMatrix π P S) := rfl

/-- Leave-$S$-out distance to independence $\mathbb{I}^{\pi^{(-S)}}(P_\pi^{(-S)}) :=
\mathbb{I}^{\pi^{(I \setminus S)}}(P_\pi^{(I \setminus S)})$. -/
def leaveOutDistToIndep (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) : ℝ :=
  subsetDistToIndep π P (Finset.univ \ S)

lemma leaveOutDistToIndep_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) :
    leaveOutDistToIndep π P S = subsetDistToIndep π P (Finset.univ \ S) := rfl

private lemma keepInCoord_marginalDist_eq {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : Finset I) (j : ↥S) :
    keepInCoord (marginalDist π S) (keepInMatrix π P S) j = keepInCoord π P j.1 := by
  have hj : ({j.1} : Finset I) ⊆ S := Finset.singleton_subset_iff.mpr j.2
  have htw := keepInMatrix_tower hπ P hj
  have hset : (Finset.univ.filter fun k : ↥S ↦ k.1 ∈ ({j.1} : Finset I)) = {j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, Subtype.ext_iff]
  ext u v
  rw [keepInCoord_apply, keepInCoord_apply]
  let uS : SubCoordSpace (fun k : ↥S ↦ X k.1)
      (Finset.univ.filter fun k : ↥S ↦ k.1 ∈ ({j.1} : Finset I)) :=
    (subCoordCongr hset).symm ((subCoordSingletonEquiv (X := fun k : ↥S ↦ X k.1) j).symm u)
  let vS : SubCoordSpace (fun k : ↥S ↦ X k.1)
      (Finset.univ.filter fun k : ↥S ↦ k.1 ∈ ({j.1} : Finset I)) :=
    (subCoordCongr hset).symm ((subCoordSingletonEquiv (X := fun k : ↥S ↦ X k.1) j).symm v)
  have h1 : keepInMatrix (marginalDist π S) (keepInMatrix π P S) {j}
      ((subCoordSingletonEquiv (X := fun k : ↥S ↦ X k.1) j).symm u)
      ((subCoordSingletonEquiv (X := fun k : ↥S ↦ X k.1) j).symm v) =
      keepInMatrix (marginalDist π S) (keepInMatrix π P S)
        (Finset.univ.filter fun k : ↥S ↦ k.1 ∈ ({j.1} : Finset I)) uS vS := by
    have hcongr : ∀ (A B : Finset ↥S) (hAB : A = B) (x : SubCoordSpace (fun k : ↥S ↦ X k.1) B)
        (y : SubCoordSpace (fun k : ↥S ↦ X k.1) B),
        keepInMatrix (marginalDist π S) (keepInMatrix π P S) B x y =
          keepInMatrix (marginalDist π S) (keepInMatrix π P S) A
            ((subCoordCongr hAB).symm x) ((subCoordCongr hAB).symm y) := by
      intro A B hAB x y; subst hAB; rfl
    exact hcongr _ _ hset _ _
  rw [h1, htw, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  have hu : subCoordTowerEquiv hj uS = (subCoordSingletonEquiv j.1).symm u := by
    ext ⟨k, hk⟩; obtain rfl := Finset.mem_singleton.mp hk
    rw [subCoordTowerEquiv_apply]; dsimp only [uS]; rw [subCoordCongr_symm_apply]
    exact ((subCoordSingletonEquiv (X := fun k : ↥S ↦ X k.1) j).apply_symm_apply u).trans
      ((subCoordSingletonEquiv j.1).apply_symm_apply u).symm
  have hv : subCoordTowerEquiv hj vS = (subCoordSingletonEquiv j.1).symm v := by
    ext ⟨k, hk⟩; obtain rfl := Finset.mem_singleton.mp hk
    rw [subCoordTowerEquiv_apply]; dsimp only [vS]; rw [subCoordCongr_symm_apply]
    exact ((subCoordSingletonEquiv (X := fun k : ↥S ↦ X k.1) j).apply_symm_apply v).trans
      ((subCoordSingletonEquiv j.1).apply_symm_apply v).symm
  rw [hu, hv]

/-- Tower consistency: `subsetDistToIndep π P S` equals
$D_{\mathrm{KL}}^{\pi^{(S)}}(P_\pi^{(S)} \Vert \bigotimes_{j \in S} P_\pi^{(j)})$. -/
theorem subsetDistToIndep_eq_markovKLDiv {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : Finset I) :
    subsetDistToIndep π P S =
      markovKLDiv (marginalDist π S) (keepInMatrix π P S)
        (coordTensorMatrix fun j : ↥S ↦ keepInCoord π P j.1) := by
  rw [subsetDistToIndep_def, distToIndep_def]
  congr 1; ext xS yS; rw [coordTensorMatrix_apply, coordTensorMatrix_apply]
  exact Finset.prod_congr rfl fun j _ ↦ congr_fun (congr_fun
    (keepInCoord_marginalDist_eq hπ P S j) (xS j)) (yS j)

private lemma sum_prod_keepInCoord_log {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (L : ∀ i : I, Matrix (X i) (X i) ℝ) :
    (∑ x : CoordSpace X, π x * ∑ y : CoordSpace X, P x y *
        ∑ i : I, Real.log (keepInCoord π P i (x i) (y i) / L i (x i) (y i))) =
      ∑ i : I, markovKLDiv (marginalDistCoord π i) (keepInCoord π P i) (L i) := by
  have hswap : ∀ x : CoordSpace X,
      (∑ y : CoordSpace X, P x y *
        ∑ i : I, Real.log (keepInCoord π P i (x i) (y i) / L i (x i) (y i))) =
      ∑ i : I, ∑ y : CoordSpace X, P x y *
        Real.log (keepInCoord π P i (x i) (y i) / L i (x i) (y i)) := fun x ↦ by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  simp_rw [hswap, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  rw [sum_coord_mul_eq hπ P i (fun u v ↦ Real.log (keepInCoord π P i u v / L i u v)),
    markovKLDiv_def]

/-- Pythagorean identity for distance to independence: whenever each `L i` dominates
`keepInCoord π P i`,
$D_{\mathrm{KL}}^\pi(P \Vert \bigotimes_i L_i) = \mathbb{I}^\pi(P) + \sum_{i \in I}
D_{\mathrm{KL}}^{\pi^{(i)}}(P_\pi^{(i)} \Vert L_i)$. -/
theorem markovKLDiv_coordTensorMatrix_eq {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {L : ∀ i : I, Matrix (X i) (X i) ℝ}
    (hdomL : ∀ i u v, L i u v = 0 → keepInCoord π P i u v = 0) :
    markovKLDiv π P (coordTensorMatrix L) =
      distToIndep π P + ∑ i : I, markovKLDiv (marginalDistCoord π i) (keepInCoord π P i) (L i) := by
  have hsplit : ∀ x y : CoordSpace X,
      P x y * Real.log (P x y / coordTensorMatrix L x y) =
        P x y * Real.log (P x y / coordTensorMatrix (keepInCoord π P) x y) +
          P x y * ∑ i : I, Real.log (keepInCoord π P i (x i) (y i) / L i (x i) (y i)) := by
    intro x y
    by_cases hPxy : P x y = 0
    · simp [hPxy]
    · have hPpos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hPxy)
      have hK_ne : ∀ i : I, keepInCoord π P i (x i) (y i) ≠ 0 := fun i ↦ by
        rw [keepInCoord_apply, subCoordSingletonEquiv_restrict, subCoordSingletonEquiv_restrict]
        exact (keepInMatrix_pos_of_pos hπ hP {i} hPpos).ne'
      have hL_ne : ∀ i : I, L i (x i) (y i) ≠ 0 := fun i h0 ↦ hK_ne i (hdomL i (x i) (y i) h0)
      have hprodK : coordTensorMatrix (keepInCoord π P) x y ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ hK_ne i
      have hprodL : coordTensorMatrix L x y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hL_ne i
      have hdiv : P x y / coordTensorMatrix L x y =
          (P x y / coordTensorMatrix (keepInCoord π P) x y) *
            ∏ i : I, (keepInCoord π P i (x i) (y i) / L i (x i) (y i)) := by
        rw [coordTensorMatrix_apply, coordTensorMatrix_apply, Finset.prod_div_distrib]
        have h1 : (∏ i, keepInCoord π P i (x i) (y i)) ≠ 0 := hprodK
        have h2 : (∏ i, L i (x i) (y i)) ≠ 0 := hprodL
        field_simp [h1, h2]
      rw [hdiv, Real.log_mul (div_ne_zero hPxy hprodK) (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        div_ne_zero (hK_ne i) (hL_ne i)), Real.log_prod fun i _ ↦ div_ne_zero (hK_ne i) (hL_ne i),
        mul_add]
  rw [markovKLDiv_def, distToIndep_def, markovKLDiv_def]
  simp_rw [hsplit, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib,
    sum_prod_keepInCoord_log hπ L]

/-- Variational characterization (real-valued): $\mathbb{I}^\pi(P)$ is the least value of
$D_{\mathrm{KL}}^\pi(P \Vert \bigotimes_i L_i)$ over row-stochastic families $(L_i)_i$ dominating
$(P_\pi^{(i)})_i$. -/
theorem isLeast_distToIndep {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    IsLeast {d : ℝ | ∃ L : ∀ i : I, Matrix (X i) (X i) ℝ,
        (∀ i, IsStochasticMatrix (L i)) ∧
        (∀ i u v, L i u v = 0 → keepInCoord π P i u v = 0) ∧
        d = markovKLDiv π P (coordTensorMatrix L)}
      (distToIndep π P) := by
  refine ⟨⟨keepInCoord π P, fun i ↦ isStochasticMatrix_keepInCoord hπ hP i, fun _ _ _ h ↦ h, rfl⟩,
    ?_⟩
  rintro d ⟨L, hL, hdomL, rfl⟩
  rw [markovKLDiv_coordTensorMatrix_eq hπ hP hdomL]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
    markovKLDiv_nonneg (isProbDist_marginalDistCoord hπ.isProbDist i)
      (isStochasticMatrix_keepInCoord hπ hP i) (hL i) (hdomL i))

/-- Variational characterization (extended-real): $\mathbb{I}^\pi(P)$ in $[0, \infty]$ is the least
value of `markovKLDivENNReal π P (coordTensorMatrix L)` over all row-stochastic families
$(L_i)_i$. -/
theorem isLeast_markovKLDivENNReal_distToIndep {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    IsLeast {d : ℝ≥0∞ | ∃ (L : ∀ i : I, Matrix (X i) (X i) ℝ)
        (hL : ∀ i, IsStochasticMatrix (L i)),
        d = markovKLDivENNReal π P (coordTensorMatrix L) hπ.isProbDist hP
          (isStochasticMatrix_coordTensorMatrix hL)}
      (ENNReal.ofReal (distToIndep π P)) := by
  refine ⟨⟨keepInCoord π P, fun i ↦ isStochasticMatrix_keepInCoord hπ hP i,
    (markovKLDivENNReal_eq_ofReal_markovKLDiv hπ.isProbDist hP
      (isStochasticMatrix_coordTensorMatrix fun i ↦ isStochasticMatrix_keepInCoord hπ hP i)
      (coordTensorMatrix_keepInCoord_dom hπ hP)).symm⟩, ?_⟩
  rintro d ⟨L, hL, rfl⟩
  by_cases hdomL : ∀ i u v, L i u v = 0 → keepInCoord π P i u v = 0
  · have hdomP : ∀ x y, coordTensorMatrix L x y = 0 → P x y = 0 := by
      intro x y h0; by_contra hPne
      have hPpos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hPne)
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
      have hKpos : 0 < keepInCoord π P i (x i) (y i) := by
        rw [keepInCoord_apply, subCoordSingletonEquiv_restrict, subCoordSingletonEquiv_restrict]
        exact keepInMatrix_pos_of_pos hπ hP {i} hPpos
      exact hKpos.ne' (hdomL i (x i) (y i) hi)
    rw [markovKLDivENNReal_eq_ofReal_markovKLDiv hπ.isProbDist hP
      (isStochasticMatrix_coordTensorMatrix hL) hdomP]
    exact ENNReal.ofReal_le_ofReal ((isLeast_distToIndep hπ hP).2 ⟨L, hL, hdomL, rfl⟩)
  · push Not at hdomL
    obtain ⟨i, u, v, hL0, hKne⟩ := hdomL
    have hKpos : 0 < keepInMatrix π P {i} ((subCoordSingletonEquiv i).symm u)
        ((subCoordSingletonEquiv i).symm v) :=
      lt_of_le_of_ne ((isStochasticMatrix_keepInCoord hπ hP i).nonneg u v) (Ne.symm hKne)
    obtain ⟨x, y, hx, hy, hPpos⟩ := exists_pos_of_keepInMatrix_pos hπ hP {i} hKpos
    have hxi : x i = u := by simpa using congrArg (subCoordSingletonEquiv i) hx
    have hyi : y i = v := by simpa using congrArg (subCoordSingletonEquiv i) hy
    have hLxy0 : coordTensorMatrix L x y = 0 := by
      rw [coordTensorMatrix_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hxi, hyi, hL0])
    rw [markovKLDivENNReal_eq_top_of_eq_zero hπ.isProbDist hP
      (isStochasticMatrix_coordTensorMatrix hL) (hπ.pos x) hPpos hLxy0]
    exact le_top

/-- Entropy-rate expansion of subset distance to independence:
$\mathbb{I}^{\pi^{(S)}}(P_\pi^{(S)}) = \sum_{i \in S} H_{\pi^{(\{i\})}}(P_\pi^{(\{i\})}) -
H_{\pi^{(S)}}(P_\pi^{(S)})$. -/
theorem subsetDistToIndep_eq_sum_keepInEntropyRate_sub {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (S : Finset I) :
    subsetDistToIndep π P S = (∑ i ∈ S, keepInEntropyRate π P {i}) - keepInEntropyRate π P S := by
  rw [subsetDistToIndep_eq_markovKLDiv hπ P S, markovKLDiv_def, keepInEntropyRate_def,
    markovEntropyRate_def]
  have hlog_split : ∀ xS yS : SubCoordSpace X S,
      keepInMatrix π P S xS yS *
        Real.log (keepInMatrix π P S xS yS /
          coordTensorMatrix (fun j : ↥S ↦ keepInCoord π P j.1) xS yS) =
      keepInMatrix π P S xS yS * Real.log (keepInMatrix π P S xS yS) -
        ∑ j : ↥S, keepInMatrix π P S xS yS * Real.log (keepInCoord π P j.1 (xS j) (yS j)) := by
    intro xS yS
    by_cases h0 : keepInMatrix π P S xS yS = 0
    · rw [h0]; simp
    · have hpos : 0 < keepInMatrix π P S xS yS :=
        lt_of_le_of_ne ((isStochasticMatrix_keepInMatrix hπ hP S).nonneg xS yS) (Ne.symm h0)
      obtain ⟨x, y, hx, hy, hPpos⟩ := exists_pos_of_keepInMatrix_pos hπ hP S hpos
      have hK_ne : ∀ j : ↥S, keepInCoord π P j.1 (xS j) (yS j) ≠ 0 := fun j ↦ by
        have hxj : x j.1 = xS j := congr_fun hx j
        have hyj : y j.1 = yS j := congr_fun hy j
        rw [← hxj, ← hyj, keepInCoord_apply, subCoordSingletonEquiv_restrict,
          subCoordSingletonEquiv_restrict]
        exact (keepInMatrix_pos_of_pos hπ hP {j.1} hPpos).ne'
      have hprod_ne : coordTensorMatrix (fun j : ↥S ↦ keepInCoord π P j.1) xS yS ≠ 0 := by
        rw [coordTensorMatrix_apply]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hK_ne j
      rw [Real.log_div h0 hprod_ne, coordTensorMatrix_apply, Real.log_prod fun j _ ↦ hK_ne j,
        mul_sub, Finset.mul_sum]
  simp_rw [hlog_split, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  have hcross : (∑ xS : SubCoordSpace X S, marginalDist π S xS *
      ∑ yS : SubCoordSpace X S, ∑ j : ↥S,
        keepInMatrix π P S xS yS * Real.log (keepInCoord π P j.1 (xS j) (yS j))) =
      -∑ i ∈ S, keepInEntropyRate π P {i} := by
    have hswap : ∀ xS : SubCoordSpace X S,
        (∑ yS : SubCoordSpace X S, ∑ j : ↥S,
          keepInMatrix π P S xS yS * Real.log (keepInCoord π P j.1 (xS j) (yS j))) =
        ∑ j : ↥S, ∑ yS : SubCoordSpace X S,
          keepInMatrix π P S xS yS * Real.log (keepInCoord π P j.1 (xS j) (yS j)) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_coe_sort S (fun i ↦ keepInEntropyRate π P {i}),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    have hj : ({j.1} : Finset I) ⊆ S := Finset.singleton_subset_iff.mpr j.2
    have h1 := sum_restrict₂_mul_eq hπ P hj
      (fun uS vS ↦ Real.log (keepInMatrix π P {j.1} uS vS))
    have harg : ∀ zS : SubCoordSpace X S,
        (subCoordSingletonEquiv j.1).symm (zS j) = Finset.restrict₂ hj zS := fun zS ↦ by
      ext ⟨k, hk⟩; obtain rfl := Finset.mem_singleton.mp hk; rfl
    simp_rw [keepInCoord_apply, harg]
    rw [h1, keepInEntropyRate_def, markovEntropyRate_def, neg_neg]
    simp_rw [Finset.mul_sum, mul_assoc]
  rw [hcross]
  simp_rw [Finset.mul_sum, mul_assoc]
  ring_nf

/-- On `Finset.univ`, `subsetDistToIndep` coincides with `distToIndep`. -/
@[grind =] theorem subsetDistToIndep_univ {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) :
    subsetDistToIndep π P Finset.univ = distToIndep π P := by
  rw [subsetDistToIndep_eq_markovKLDiv hπ P Finset.univ, distToIndep_def, keepInMatrix_univ hπ P]
  have hπ_eq : marginalDist π Finset.univ = π ∘ subCoordUnivEquiv.symm :=
    funext (marginalDist_univ π)
  have htens : coordTensorMatrix (fun j : ↥(Finset.univ : Finset I) ↦ keepInCoord π P j.1) =
      Matrix.reindex subCoordUnivEquiv subCoordUnivEquiv (coordTensorMatrix (keepInCoord π P)) := by
    ext x y
    rw [coordTensorMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      coordTensorMatrix_apply,
      ← Finset.prod_coe_sort Finset.univ
        (fun i ↦ keepInCoord π P i (subCoordUnivEquiv.symm x i) (subCoordUnivEquiv.symm y i))]
    exact Finset.prod_congr rfl fun ⟨_, _⟩ _ ↦ rfl
  rw [hπ_eq, htens]
  simpa using markovKLDiv_reindex subCoordUnivEquiv.symm π P (coordTensorMatrix (keepInCoord π P))

/-- Entropy-rate expansion of full-space distance to independence:
$\mathbb{I}^\pi(P) = \sum_{i \in I} H_{\pi^{(\{i\})}}(P_\pi^{(\{i\})}) - H_\pi(P)$. -/
theorem distToIndep_eq_sum_keepInEntropyRate_sub {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) :
    distToIndep π P = (∑ i : I, keepInEntropyRate π P {i}) - markovEntropyRate π P := by
  rw [← subsetDistToIndep_univ hπ P,
    subsetDistToIndep_eq_sum_keepInEntropyRate_sub hπ hP Finset.univ,
    keepInEntropyRate_univ hπ P]

/-- Entropy-rate expansion of leave-$S$-out distance to independence:
$\mathbb{I}^{\pi^{(-S)}}(P_\pi^{(-S)}) = \sum_{i \in I \setminus S}
H_{\pi^{(\{i\})}}(P_\pi^{(\{i\})}) - H_{\pi^{(-S)}}(P_\pi^{(-S)})$. -/
theorem leaveOutDistToIndep_eq_sum_keepInEntropyRate_sub {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (S : Finset I) :
    leaveOutDistToIndep π P S =
      (∑ i ∈ Finset.univ \ S, keepInEntropyRate π P {i}) -
        keepInEntropyRate π P (Finset.univ \ S) := by
  rw [leaveOutDistToIndep_def]
  exact subsetDistToIndep_eq_sum_keepInEntropyRate_sub hπ hP (Finset.univ \ S)

/-- Distance to independence of the empty coordinate projection vanishes. -/
@[grind =] theorem subsetDistToIndep_empty {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) : subsetDistToIndep π P ∅ = 0 := by
  rw [subsetDistToIndep_eq_sum_keepInEntropyRate_sub hπ hP ∅, Finset.sum_empty,
    keepInEntropyRate_empty hπ hP, sub_self]

/-- Distance to independence of any singleton coordinate projection vanishes. -/
@[simp, grind =] theorem subsetDistToIndep_singleton (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (i : I) :
    subsetDistToIndep π P {i} = 0 := by
  rw [subsetDistToIndep_def, distToIndep_def, markovKLDiv_def]
  refine Finset.sum_eq_zero fun xS _ ↦ ?_
  by_cases hπx : marginalDist π {i} xS = 0
  · rw [hπx, zero_mul]
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun yS _ ↦ ?_)
    let Y : ↥({i} : Finset I) → Type _ := fun k ↦ X k.1
    let j₀ : ↥({i} : Finset I) := ⟨i, Finset.mem_singleton_self i⟩
    let e := subCoordSingletonEquiv (X := Y) j₀
    have huniq : ∀ z w : SubCoordSpace X {i},
        ({j₀} : Finset ↥({i} : Finset I)).restrict z = e.symm (w j₀) ↔ z = w := fun z w ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · ext ⟨k, hk⟩; obtain rfl := Finset.mem_singleton.mp hk
        exact (congr_fun h ⟨j₀, Finset.mem_singleton_self j₀⟩).trans (e.apply_symm_apply (w j₀))
      · subst h; exact (subCoordSingletonEquiv_restrict (X := Y) j₀ z).symm
    have hmarg : marginalDist (marginalDist π {i}) {j₀} (e.symm (xS j₀)) =
        marginalDist π {i} xS := by
      rw [marginalDist_apply, Finset.sum_eq_single xS]
      · exact fun z hz hne ↦ False.elim (hne ((huniq z xS).mp (Finset.mem_filter.mp hz).2))
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ xS,
          (huniq xS xS).mpr rfl⟩))
    have hnum : (∑ x' : SubCoordSpace X {i} with ({j₀} : Finset _).restrict x' = e.symm (xS j₀),
        ∑ y' : SubCoordSpace X {i} with ({j₀} : Finset _).restrict y' = e.symm (yS j₀),
          marginalDist π {i} x' * keepInMatrix π P {i} x' y') =
        marginalDist π {i} xS * keepInMatrix π P {i} xS yS := by
      have hx_filt : (Finset.univ.filter fun x' : SubCoordSpace X {i} ↦
          ({j₀} : Finset _).restrict x' = e.symm (xS j₀)) = {xS} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
        exact huniq z xS
      have hy_filt : (Finset.univ.filter fun y' : SubCoordSpace X {i} ↦
          ({j₀} : Finset _).restrict y' = e.symm (yS j₀)) = {yS} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
        exact huniq z yS
      rw [hx_filt, hy_filt, Finset.sum_singleton, Finset.sum_singleton]
    have hprod : coordTensorMatrix (keepInCoord (marginalDist π {i}) (keepInMatrix π P {i}))
        xS yS = keepInMatrix π P {i} xS yS := by
      rw [coordTensorMatrix_apply, Finset.prod_eq_single j₀]
      · rw [keepInCoord_apply, keepInMatrix_apply]
        change (∑ x' : SubCoordSpace X {i} with ({j₀} : Finset _).restrict x' = e.symm (xS j₀),
            ∑ y' : SubCoordSpace X {i} with ({j₀} : Finset _).restrict y' = e.symm (yS j₀),
              marginalDist π {i} x' * keepInMatrix π P {i} x' y') /
            marginalDist (marginalDist π {i}) {j₀} (e.symm (xS j₀)) = _
        rw [hnum, hmarg, mul_div_cancel_left₀ _ hπx]
      · exact fun k _ hk ↦ False.elim (hk (Subtype.ext (Finset.mem_singleton.mp k.2)))
      · exact fun hj ↦ False.elim (hj (Finset.mem_univ j₀))
    rw [hprod]
    by_cases hM : keepInMatrix π P {i} xS yS = 0
    · rw [hM, zero_mul]
    · rw [div_self hM, Real.log_one, mul_zero]

/-- Leave-`Finset.univ`-out distance to independence vanishes. -/
@[grind =] theorem leaveOutDistToIndep_univ {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) : leaveOutDistToIndep π P Finset.univ = 0 := by
  rw [leaveOutDistToIndep_def, Finset.sdiff_self, subsetDistToIndep_empty hπ hP]

/-- Leave-`∅`-out distance to independence equals `distToIndep π P`. -/
@[grind =] theorem leaveOutDistToIndep_empty {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) :
    leaveOutDistToIndep π P ∅ = distToIndep π P := by
  rw [leaveOutDistToIndep_def, Finset.sdiff_empty, subsetDistToIndep_univ hπ P]

/-- Leave-$(I \setminus \{i\})$-out distance to independence vanishes. -/
@[simp, grind =] theorem leaveOutDistToIndep_erase_univ (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (i : I) :
    leaveOutDistToIndep π P (Finset.univ.erase i) = 0 := by
  have hsdiff : (Finset.univ : Finset I) \ Finset.univ.erase i = {i} := by
    ext j; simp [eq_comm]
  rw [leaveOutDistToIndep_def, hsdiff, subsetDistToIndep_singleton]

/-- Leave-`Finset.univ \ {i}`-out distance to independence vanishes. -/
@[grind =] theorem leaveOutDistToIndep_sdiff_singleton (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (i : I) :
    leaveOutDistToIndep π P (Finset.univ \ {i}) = 0 := by
  rw [Finset.sdiff_singleton_eq_erase, leaveOutDistToIndep_erase_univ]

/-- Nonnegativity of subset distance to independence $\mathbb{I}^{\pi^{(S)}}(P_\pi^{(S)}) \ge 0$. -/
theorem subsetDistToIndep_nonneg {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (S : Finset I) :
    0 ≤ subsetDistToIndep π P S := by
  rw [subsetDistToIndep_eq_markovKLDiv hπ P S]
  exact markovKLDiv_nonneg (isProbDist_marginalDist hπ.isProbDist S)
    (isStochasticMatrix_keepInMatrix hπ hP S)
    (isStochasticMatrix_coordTensorMatrix fun j ↦ isStochasticMatrix_keepInCoord hπ hP j.1)
    (coordTensorMatrix_sub_keepInCoord_dom hπ hP S)

/-- Nonnegativity of leave-$S$-out distance to independence
$\mathbb{I}^{\pi^{(-S)}}(P_\pi^{(-S)}) \ge 0$. -/
theorem leaveOutDistToIndep_nonneg {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (S : Finset I) :
    0 ≤ leaveOutDistToIndep π P S :=
  subsetDistToIndep_nonneg hπ hP (Finset.univ \ S)

end DistanceToIndependence

/-! ### 3. Distance to Factorizability and Disjoint-Pair Factorizability -/

noncomputable section DistanceToFactorizability

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Distance to $(S, I \setminus S)$-factorizability
$D_{\mathrm{KL}}^\pi(P \Vert P_\pi^{(S)} \otimes P_\pi^{(-S)})$. -/
def distToFact (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) : ℝ :=
  markovKLDiv π P (bipartiteTensorMatrix S (keepInMatrix π P S) (leaveOutMatrix π P S))

lemma distToFact_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) :
    distToFact π P S =
      markovKLDiv π P (bipartiteTensorMatrix S (keepInMatrix π P S) (leaveOutMatrix π P S)) := rfl

/-- Support domination of the canonical bipartite factorized kernel
$P_\pi^{(S)} \otimes P_\pi^{(-S)}$ over $P$. -/
theorem bipartiteTensorMatrix_keepInMatrix_dom {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (S : Finset I) (x y : CoordSpace X)
    (h0 : bipartiteTensorMatrix S (keepInMatrix π P S) (leaveOutMatrix π P S) x y = 0) :
    P x y = 0 := by
  by_contra hPne
  have hPpos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hPne)
  exact (mul_pos (keepInMatrix_pos_of_pos hπ hP S hPpos)
    (keepInMatrix_pos_of_pos hπ hP (Finset.univ \ S) hPpos)).ne'
    (by simpa [bipartiteTensorMatrix_apply, leaveOutMatrix_apply] using h0)

/-- Nonnegativity of distance to $(S, I \setminus S)$-factorizability. -/
theorem distToFact_nonneg {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (S : Finset I) :
    0 ≤ distToFact π P S :=
  markovKLDiv_nonneg hπ.isProbDist hP
    (isStochasticMatrix_bipartiteTensorMatrix S (isStochasticMatrix_keepInMatrix hπ hP S)
      (isStochasticMatrix_leaveOutMatrix hπ hP S))
    (bipartiteTensorMatrix_keepInMatrix_dom hπ hP S)

/-- Exact characterization: `distToFact π P S = 0` iff $P = P_\pi^{(S)} \otimes P_\pi^{(-S)}$. -/
theorem distToFact_eq_zero_iff {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (S : Finset I) :
    distToFact π P S = 0 ↔
      P = bipartiteTensorMatrix S (keepInMatrix π P S) (leaveOutMatrix π P S) :=
  markovKLDiv_eq_zero_iff hπ hP
    (isStochasticMatrix_bipartiteTensorMatrix S (isStochasticMatrix_keepInMatrix hπ hP S)
      (isStochasticMatrix_leaveOutMatrix hπ hP S))
    (bipartiteTensorMatrix_keepInMatrix_dom hπ hP S)

/-- Entropy-rate expansion of distance to $(S, I \setminus S)$-factorizability:
$D_{\mathrm{KL}}^\pi(P \Vert P_\pi^{(S)} \otimes P_\pi^{(-S)}) =
H_{\pi^{(S)}}(P_\pi^{(S)}) + H_{\pi^{(-S)}}(P_\pi^{(-S)}) - H_\pi(P)$. -/
theorem distToFact_eq_entropyRate {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (S : Finset I) :
    distToFact π P S =
      keepInEntropyRate π P S + keepInEntropyRate π P (Finset.univ \ S) -
        markovEntropyRate π P := by
  rw [distToFact_def, markovKLDiv_def, markovEntropyRate_def]
  have hlog : ∀ x y : CoordSpace X,
      P x y * Real.log
        (P x y / bipartiteTensorMatrix S (keepInMatrix π P S) (leaveOutMatrix π P S) x y) =
      P x y * Real.log (P x y) -
        P x y * Real.log (keepInMatrix π P S (S.restrict x) (S.restrict y)) -
        P x y * Real.log (leaveOutMatrix π P S ((Finset.univ \ S).restrict x)
          ((Finset.univ \ S).restrict y)) := fun x y ↦ by
    by_cases hPxy : P x y = 0
    · rw [hPxy]; simp
    · have hPpos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hPxy)
      have h1 : keepInMatrix π P S (S.restrict x) (S.restrict y) ≠ 0 :=
        (keepInMatrix_pos_of_pos hπ hP S hPpos).ne'
      have h2 : leaveOutMatrix π P S ((Finset.univ \ S).restrict x)
          ((Finset.univ \ S).restrict y) ≠ 0 :=
        (keepInMatrix_pos_of_pos hπ hP (Finset.univ \ S) hPpos).ne'
      rw [bipartiteTensorMatrix_apply, Real.log_div hPxy (mul_ne_zero h1 h2), Real.log_mul h1 h2]
      ring
  have hsum_proj : ∀ T : Finset I,
      (∑ x : CoordSpace X, π x * ∑ y : CoordSpace X, P x y *
        Real.log (keepInMatrix π P T (T.restrict x) (T.restrict y))) =
      -keepInEntropyRate π P T := fun T ↦ by
    rw [sum_restrict_mul_eq hπ P T (fun xT yT ↦ Real.log (keepInMatrix π P T xT yT)),
      keepInEntropyRate_def, markovEntropyRate_def, neg_neg]
    simp_rw [Finset.mul_sum, mul_assoc]
  simp_rw [hlog, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  rw [hsum_proj S, show (∑ x : CoordSpace X, π x * ∑ y : CoordSpace X, P x y *
      Real.log (leaveOutMatrix π P S ((Finset.univ \ S).restrict x)
        ((Finset.univ \ S).restrict y))) = -keepInEntropyRate π P (Finset.univ \ S) from
      hsum_proj (Finset.univ \ S)]
  simp_rw [Finset.mul_sum, mul_assoc]
  ring_nf

/-- Complement symmetry: `distToFact π P (Finset.univ \ S) = distToFact π P S`. -/
theorem distToFact_compl {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (S : Finset I) :
    distToFact π P (Finset.univ \ S) = distToFact π P S := by
  have heq : Finset.univ \ (Finset.univ \ S) = S :=
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
  rw [distToFact_eq_entropyRate hπ hP (Finset.univ \ S), distToFact_eq_entropyRate hπ hP S,
    show keepInEntropyRate π P (Finset.univ \ (Finset.univ \ S)) = keepInEntropyRate π P S by
      rw [keepInEntropyRate_def, keepInEntropyRate_def, heq]]
  ring

/-- Distance to `(∅, univ)`-factorizability vanishes. -/
@[grind =] theorem distToFact_empty {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    distToFact π P ∅ = 0 := by
  have huni : (Finset.univ \ ∅ : Finset I) = Finset.univ := Finset.sdiff_empty
  rw [distToFact_eq_entropyRate hπ hP ∅, keepInEntropyRate_empty hπ hP, huni,
    keepInEntropyRate_univ hπ P]
  ring

/-- Distance to `(univ, ∅)`-factorizability vanishes. -/
@[grind =] theorem distToFact_univ {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    distToFact π P Finset.univ = 0 := by
  have hcongr : (Finset.univ \ Finset.univ : Finset I) = ∅ := Finset.sdiff_self Finset.univ
  have heq : keepInEntropyRate π P (Finset.univ \ Finset.univ) = keepInEntropyRate π P ∅ := by
    rw [keepInEntropyRate_def, keepInEntropyRate_def, hcongr]
  rw [distToFact_eq_entropyRate hπ hP Finset.univ, keepInEntropyRate_univ hπ P, heq,
    keepInEntropyRate_empty hπ hP]
  ring

/-- Distance to factorizability over a pair $(W, S \setminus W)$, equal to
$D_{\mathrm{KL}}^{\pi^{(W \cup S)}}(P_\pi^{(W \cup S)} \Vert P_\pi^{(W)} \otimes P_\pi^{(S)})$
whenever `Disjoint W S`. -/
def disjointPairFact (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (W S : Finset I) : ℝ :=
  markovKLDiv (marginalDist π (W ∪ (S \ W))) (keepInMatrix π P (W ∪ (S \ W)))
    (disjointTensorMatrix disjoint_sdiff_self_right (keepInMatrix π P W)
      (keepInMatrix π P (S \ W)))

lemma disjointPairFact_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (W S : Finset I) :
    disjointPairFact π P W S =
      markovKLDiv (marginalDist π (W ∪ (S \ W))) (keepInMatrix π P (W ∪ (S \ W)))
        (disjointTensorMatrix disjoint_sdiff_self_right (keepInMatrix π P W)
          (keepInMatrix π P (S \ W))) := rfl

/-- For `Disjoint W S`, `disjointPairFact π P W S` equals
$D_{\mathrm{KL}}^{\pi^{(W \cup S)}}(P_\pi^{(W \cup S)} \Vert P_\pi^{(W)} \otimes P_\pi^{(S)})$. -/
theorem disjointPairFact_eq_of_disjoint (π : CoordSpace X → ℝ)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) {W S : Finset I} (hWS : Disjoint W S) :
    disjointPairFact π P W S =
      markovKLDiv (marginalDist π (W ∪ S)) (keepInMatrix π P (W ∪ S))
        (disjointTensorMatrix hWS (keepInMatrix π P W) (keepInMatrix π P S)) := by
  rw [disjointPairFact_def]
  have hsdiff : S \ W = S := hWS.sdiff_eq_right
  have hmem : ∀ s : Finset I, ∀ hs : s = S,
      markovKLDiv (marginalDist π (W ∪ s)) (keepInMatrix π P (W ∪ s))
        (disjointTensorMatrix (hs ▸ hWS) (keepInMatrix π P W) (keepInMatrix π P s)) =
      markovKLDiv (marginalDist π (W ∪ S)) (keepInMatrix π P (W ∪ S))
        (disjointTensorMatrix hWS (keepInMatrix π P W) (keepInMatrix π P S)) := by
    intro s hs; subst hs; rfl
  exact hmem (S \ W) hsdiff

/-- Support domination of $P_\pi^{(W)} \otimes P_\pi^{(S)}$ over $P_\pi^{(W \cup S)}$ for disjoint
subsets $W$ and $S$. -/
theorem disjointTensorMatrix_keepInMatrix_dom {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) {W S : Finset I}
    (hWS : Disjoint W S) (x y : SubCoordSpace X (W ∪ S))
    (h0 : disjointTensorMatrix hWS (keepInMatrix π P W) (keepInMatrix π P S) x y = 0) :
    keepInMatrix π P (W ∪ S) x y = 0 := by
  by_contra hne
  have hpos : 0 < keepInMatrix π P (W ∪ S) x y :=
    lt_of_le_of_ne ((isStochasticMatrix_keepInMatrix hπ hP (W ∪ S)).nonneg x y) (Ne.symm hne)
  obtain ⟨x0, y0, hx0, hy0, hPpos⟩ := exists_pos_of_keepInMatrix_pos hπ hP (W ∪ S) hpos
  have h1 : 0 < keepInMatrix π P W (fun i : ↥W ↦ x ⟨i.1, Finset.mem_union_left S i.2⟩)
      (fun i : ↥W ↦ y ⟨i.1, Finset.mem_union_left S i.2⟩) := by
    have hxW : W.restrict x0 = fun i : ↥W ↦ x ⟨i.1, Finset.mem_union_left S i.2⟩ := by
      ext ⟨i, hi⟩; exact congr_fun hx0 ⟨i, Finset.mem_union_left S hi⟩
    have hyW : W.restrict y0 = fun i : ↥W ↦ y ⟨i.1, Finset.mem_union_left S i.2⟩ := by
      ext ⟨i, hi⟩; exact congr_fun hy0 ⟨i, Finset.mem_union_left S hi⟩
    rw [← hxW, ← hyW]; exact keepInMatrix_pos_of_pos hπ hP W hPpos
  have h2 : 0 < keepInMatrix π P S (fun i : ↥S ↦ x ⟨i.1, Finset.mem_union_right W i.2⟩)
      (fun i : ↥S ↦ y ⟨i.1, Finset.mem_union_right W i.2⟩) := by
    have hxS : S.restrict x0 = fun i : ↥S ↦ x ⟨i.1, Finset.mem_union_right W i.2⟩ := by
      ext ⟨i, hi⟩; exact congr_fun hx0 ⟨i, Finset.mem_union_right W hi⟩
    have hyS : S.restrict y0 = fun i : ↥S ↦ y ⟨i.1, Finset.mem_union_right W i.2⟩ := by
      ext ⟨i, hi⟩; exact congr_fun hy0 ⟨i, Finset.mem_union_right W hi⟩
    rw [← hxS, ← hyS]; exact keepInMatrix_pos_of_pos hπ hP S hPpos
  exact (mul_pos h1 h2).ne' (by simpa [disjointTensorMatrix_apply] using h0)

/-- Entropy-rate expansion of disjoint-pair factorizability: for `Disjoint W S`,
$D_{\mathrm{KL}}^{\pi^{(W \cup S)}}(P_\pi^{(W \cup S)} \Vert P_\pi^{(W)} \otimes P_\pi^{(S)}) =
H_{\pi^{(W)}}(P_\pi^{(W)}) + H_{\pi^{(S)}}(P_\pi^{(S)}) - H_{\pi^{(W \cup S)}}(P_\pi^{(W \cup
S)})$. -/
theorem disjointPairFact_eq_entropyRate {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) {W S : Finset I}
    (hWS : Disjoint W S) :
    disjointPairFact π P W S =
      keepInEntropyRate π P W + keepInEntropyRate π P S - keepInEntropyRate π P (W ∪ S) := by
  rw [disjointPairFact_eq_of_disjoint π P hWS, markovKLDiv_def]
  have hlog : ∀ x y : SubCoordSpace X (W ∪ S),
      keepInMatrix π P (W ∪ S) x y *
        Real.log (keepInMatrix π P (W ∪ S) x y /
          disjointTensorMatrix hWS (keepInMatrix π P W) (keepInMatrix π P S) x y) =
      keepInMatrix π P (W ∪ S) x y * Real.log (keepInMatrix π P (W ∪ S) x y) -
        keepInMatrix π P (W ∪ S) x y * Real.log (keepInMatrix π P W
          (Finset.restrict₂ Finset.subset_union_left x)
          (Finset.restrict₂ Finset.subset_union_left y)) -
        keepInMatrix π P (W ∪ S) x y * Real.log (keepInMatrix π P S
          (Finset.restrict₂ Finset.subset_union_right x)
          (Finset.restrict₂ Finset.subset_union_right y)) := fun x y ↦ by
    by_cases h0 : keepInMatrix π P (W ∪ S) x y = 0
    · rw [h0]; simp
    · have hpos : 0 < keepInMatrix π P (W ∪ S) x y :=
        lt_of_le_of_ne ((isStochasticMatrix_keepInMatrix hπ hP (W ∪ S)).nonneg x y) (Ne.symm h0)
      obtain ⟨x0, y0, hx0, hy0, hPpos⟩ := exists_pos_of_keepInMatrix_pos hπ hP (W ∪ S) hpos
      have hW_ne : keepInMatrix π P W (Finset.restrict₂ Finset.subset_union_left x)
          (Finset.restrict₂ Finset.subset_union_left y) ≠ 0 := by
        have hxW : W.restrict x0 = Finset.restrict₂ Finset.subset_union_left x := by
          ext ⟨i, hi⟩; exact congr_fun hx0 ⟨i, Finset.mem_union_left S hi⟩
        have hyW : W.restrict y0 = Finset.restrict₂ Finset.subset_union_left y := by
          ext ⟨i, hi⟩; exact congr_fun hy0 ⟨i, Finset.mem_union_left S hi⟩
        rw [← hxW, ← hyW]; exact (keepInMatrix_pos_of_pos hπ hP W hPpos).ne'
      have hS_ne : keepInMatrix π P S (Finset.restrict₂ Finset.subset_union_right x)
          (Finset.restrict₂ Finset.subset_union_right y) ≠ 0 := by
        have hxS : S.restrict x0 = Finset.restrict₂ Finset.subset_union_right x := by
          ext ⟨i, hi⟩; exact congr_fun hx0 ⟨i, Finset.mem_union_right W hi⟩
        have hyS : S.restrict y0 = Finset.restrict₂ Finset.subset_union_right y := by
          ext ⟨i, hi⟩; exact congr_fun hy0 ⟨i, Finset.mem_union_right W hi⟩
        rw [← hxS, ← hyS]; exact (keepInMatrix_pos_of_pos hπ hP S hPpos).ne'
      rw [disjointTensorMatrix_apply]
      change _ * Real.log (_ / (keepInMatrix π P W (Finset.restrict₂ Finset.subset_union_left x)
          (Finset.restrict₂ Finset.subset_union_left y) *
          keepInMatrix π P S (Finset.restrict₂ Finset.subset_union_right x)
            (Finset.restrict₂ Finset.subset_union_right y))) = _
      rw [Real.log_div h0 (mul_ne_zero hW_ne hS_ne), Real.log_mul hW_ne hS_ne]
      ring
  have hproj : ∀ {A : Finset I} (hA : A ⊆ W ∪ S),
      (∑ x : SubCoordSpace X (W ∪ S), marginalDist π (W ∪ S) x *
        ∑ y : SubCoordSpace X (W ∪ S), keepInMatrix π P (W ∪ S) x y *
          Real.log (keepInMatrix π P A (Finset.restrict₂ hA x) (Finset.restrict₂ hA y))) =
      -keepInEntropyRate π P A := fun {A} hA ↦ by
    rw [sum_restrict₂_mul_eq hπ P hA (fun xA yA ↦ Real.log (keepInMatrix π P A xA yA)),
      keepInEntropyRate_def, markovEntropyRate_def, neg_neg]
    simp_rw [Finset.mul_sum, mul_assoc]
  have hunion : (∑ x : SubCoordSpace X (W ∪ S), marginalDist π (W ∪ S) x *
      ∑ y : SubCoordSpace X (W ∪ S),
        keepInMatrix π P (W ∪ S) x y * Real.log (keepInMatrix π P (W ∪ S) x y)) =
      -keepInEntropyRate π P (W ∪ S) := by
    rw [keepInEntropyRate_def, markovEntropyRate_def, neg_neg]
    simp_rw [Finset.mul_sum, mul_assoc]
  simp_rw [hlog, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  rw [hunion, hproj Finset.subset_union_left, hproj Finset.subset_union_right]
  ring

/-- Distance to factorizability over $(W, \emptyset)$ vanishes. -/
@[grind =] theorem disjointPairFact_empty {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (W : Finset I) :
    disjointPairFact π P W ∅ = 0 := by
  rw [disjointPairFact_eq_entropyRate hπ hP (Finset.disjoint_empty_right W),
    keepInEntropyRate_empty hπ hP, Finset.union_empty]
  ring

/-- Distance to factorizability over $(\emptyset, S)$ vanishes. -/
@[grind =] theorem disjointPairFact_empty_left {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) {P : Matrix (CoordSpace X) (CoordSpace X) ℝ}
    (hP : IsStochasticMatrix P) (S : Finset I) :
    disjointPairFact π P ∅ S = 0 := by
  rw [disjointPairFact_eq_entropyRate hπ hP (Finset.disjoint_empty_left S),
    keepInEntropyRate_empty hπ hP, Finset.empty_union]
  ring

/-- Nonnegativity of `disjointPairFact π P W S` for disjoint subsets `W` and `S`. -/
theorem disjointPairFact_nonneg {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) {W S : Finset I}
    (hWS : Disjoint W S) : 0 ≤ disjointPairFact π P W S := by
  rw [disjointPairFact_eq_of_disjoint π P hWS]
  exact markovKLDiv_nonneg (isProbDist_marginalDist hπ.isProbDist (W ∪ S))
    (isStochasticMatrix_keepInMatrix hπ hP (W ∪ S))
    (isStochasticMatrix_disjointTensorMatrix hWS (isStochasticMatrix_keepInMatrix hπ hP W)
      (isStochasticMatrix_keepInMatrix hπ hP S))
    (disjointTensorMatrix_keepInMatrix_dom hπ hP hWS)

/-- Disjoint subadditivity of projected Markov entropy rate for arbitrary full-support $\pi$:
$H_{\pi^{(W \cup S)}}(P_\pi^{(W \cup S)}) \le H_{\pi^{(W)}}(P_\pi^{(W)}) +
H_{\pi^{(S)}}(P_\pi^{(S)})$ whenever `Disjoint W S`. -/
theorem keepInEntropyRate_union_le_add {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) {W S : Finset I}
    (hWS : Disjoint W S) :
    keepInEntropyRate π P (W ∪ S) ≤ keepInEntropyRate π P W + keepInEntropyRate π P S := by
  have hnn := disjointPairFact_nonneg hπ hP hWS
  rw [disjointPairFact_eq_entropyRate hπ hP hWS] at hnn; linarith

end DistanceToFactorizability

/-! ### 4. Distance to Stationarity -/

noncomputable section DistanceToStationarity

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Distance to stationarity $D_{\mathrm{KL}}^{\pi^{(S)}}(P_\pi^{(S)} \Vert \Pi^{(S)})$ on subset
$S$. -/
def distToStat (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) : ℝ :=
  markovKLDiv (marginalDist π S) (keepInMatrix π P S) (stationaryProj (marginalDist π S))

lemma distToStat_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) :
    distToStat π P S =
      markovKLDiv (marginalDist π S) (keepInMatrix π P S) (stationaryProj (marginalDist π S)) :=
  rfl

/-- Leave-$S$-out distance to stationarity $D_{\mathrm{KL}}^{\pi^{(-S)}}(P_\pi^{(-S)} \Vert
\Pi^{(-S)}) := D_{\mathrm{KL}}^{\pi^{(I \setminus S)}}(P_\pi^{(I \setminus S)} \Vert
\Pi^{(I \setminus S)})$. -/
def leaveOutDistToStat (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) : ℝ :=
  distToStat π P (Finset.univ \ S)

lemma leaveOutDistToStat_def (π : CoordSpace X → ℝ) (P : Matrix (CoordSpace X) (CoordSpace X) ℝ)
    (S : Finset I) :
    leaveOutDistToStat π P S = distToStat π P (Finset.univ \ S) := rfl

/-- Support domination of the stationary projection kernel $\Pi^{(S)}$ over $P_\pi^{(S)}$ for any
full-support distribution $\pi$. -/
theorem stationaryProj_marginalDist_dom {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    (P : Matrix (CoordSpace X) (CoordSpace X) ℝ) (S : Finset I) (xS yS : SubCoordSpace X S)
    (h0 : stationaryProj (marginalDist π S) xS yS = 0) :
    keepInMatrix π P S xS yS = 0 :=
  False.elim ((hπ.marginalDist S).ne_zero yS h0)

/-- Distance to stationarity of the empty coordinate projection vanishes. -/
@[grind =] theorem distToStat_empty {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    distToStat π P ∅ = 0 := by
  rw [distToStat_def, keepInMatrix_empty hπ hP]
  have hst : stationaryProj (marginalDist π ∅) =
      (1 : Matrix (SubCoordSpace X ∅) (SubCoordSpace X ∅) ℝ) := by
    ext x₀ y₀
    rw [stationaryProj_apply, marginalDist_empty_of_isProbDist hπ.isProbDist y₀,
      Subsingleton.elim x₀ y₀, Matrix.one_apply_eq]
  rw [hst, markovKLDiv_self]

/-- Leave-`Finset.univ`-out distance to stationarity vanishes. -/
@[grind =] theorem leaveOutDistToStat_univ {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    leaveOutDistToStat π P Finset.univ = 0 := by
  rw [leaveOutDistToStat_def, Finset.sdiff_self, distToStat_empty hπ hP]

/-- Nonnegativity of distance to stationarity $D_{\mathrm{KL}}^{\pi^{(S)}}(P_\pi^{(S)} \Vert
\Pi^{(S)}) \ge 0$. -/
theorem distToStat_nonneg {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (S : Finset I) :
    0 ≤ distToStat π P S := by
  have hst : IsStochasticMatrix (stationaryProj (marginalDist π S)) := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun _ yS ↦ (isProbDist_marginalDist hπ.isProbDist S).nonneg yS,
      fun _ ↦ (isProbDist_marginalDist hπ.isProbDist S).sum_eq_one⟩
  exact markovKLDiv_nonneg (isProbDist_marginalDist hπ.isProbDist S)
    (isStochasticMatrix_keepInMatrix hπ hP S) hst (stationaryProj_marginalDist_dom hπ P S)

/-- Nonnegativity of leave-$S$-out distance to stationarity. -/
theorem leaveOutDistToStat_nonneg {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (S : Finset I) :
    0 ≤ leaveOutDistToStat π P S :=
  distToStat_nonneg hπ hP (Finset.univ \ S)

/-- Exact characterization: $D_{\mathrm{KL}}^{\pi^{(S)}}(P_\pi^{(S)} \Vert \Pi^{(S)}) = 0$ if
and only if $P_\pi^{(S)} = \Pi^{(S)}$. -/
theorem distToStat_eq_zero_iff {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) (S : Finset I) :
    distToStat π P S = 0 ↔ keepInMatrix π P S = stationaryProj (marginalDist π S) := by
  have hst : IsStochasticMatrix (stationaryProj (marginalDist π S)) := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun _ yS ↦ (isProbDist_marginalDist hπ.isProbDist S).nonneg yS,
      fun _ ↦ (isProbDist_marginalDist hπ.isProbDist S).sum_eq_one⟩
  exact markovKLDiv_eq_zero_iff (hπ.marginalDist S) (isStochasticMatrix_keepInMatrix hπ hP S) hst
    (stationaryProj_marginalDist_dom hπ P S)

/-- Entropy characterization of distance to stationarity when $P$ is $\pi$-stationary:
$D_{\mathrm{KL}}^{\pi^{(S)}}(P_\pi^{(S)} \Vert \Pi^{(S)}) = H(\pi^{(S)}) -
H_{\pi^{(S)}}(P_\pi^{(S)})$. -/
theorem distToStat_eq_entropy {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hstat : IsStationaryMeasure P π)
    (S : Finset I) :
    distToStat π P S =
      finiteShannonEntropy (marginalDist π S) - keepInEntropyRate π P S := by
  rw [distToStat_def, markovKLDiv_def, keepInEntropyRate_def, markovEntropyRate_def,
    finiteShannonEntropy_def]
  have hstatS := isStationaryMeasure_keepInMatrix hπ hstat S
  have hinv : ∀ yS : SubCoordSpace X S,
      ∑ xS : SubCoordSpace X S, marginalDist π S xS * keepInMatrix π P S xS yS =
        marginalDist π S yS := fun yS ↦ by
    simpa [vecMul, dotProduct] using congr_fun ((isStationaryMeasure_iff _ _).mp hstatS) yS
  have hterm : ∀ xS yS : SubCoordSpace X S,
      keepInMatrix π P S xS yS *
        Real.log (keepInMatrix π P S xS yS / stationaryProj (marginalDist π S) xS yS) =
      keepInMatrix π P S xS yS * Real.log (keepInMatrix π P S xS yS) -
        keepInMatrix π P S xS yS * Real.log (marginalDist π S yS) := fun xS yS ↦ by
    by_cases h0 : keepInMatrix π P S xS yS = 0
    · rw [h0]; simp
    · rw [stationaryProj_apply, Real.log_div h0 ((hπ.marginalDist S).ne_zero yS), mul_sub]
  simp_rw [hterm, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  have hcross : (∑ xS : SubCoordSpace X S, ∑ yS : SubCoordSpace X S,
      marginalDist π S xS * (keepInMatrix π P S xS yS * Real.log (marginalDist π S yS))) =
      ∑ yS : SubCoordSpace X S, marginalDist π S yS * Real.log (marginalDist π S yS) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun yS _ ↦ ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, hinv yS]
  simp only [Finset.mul_sum] at hcross ⊢
  rw [hcross]; ring_nf

/-- Entropy characterization of leave-$S$-out distance to stationarity when $P$ is
$\pi$-stationary. -/
theorem leaveOutDistToStat_eq_entropy {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hstat : IsStationaryMeasure P π)
    (S : Finset I) :
    leaveOutDistToStat π P S =
      finiteShannonEntropy (marginalDist π (Finset.univ \ S)) -
        keepInEntropyRate π P (Finset.univ \ S) :=
  distToStat_eq_entropy hπ hstat (Finset.univ \ S)

end DistanceToStationarity

/-! ### 5. Monotonicity, Submodularity, and Supermodularity -/

noncomputable section MonotonicityAndSubmodularity

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

private lemma subsetDistToIndep_le_of_subset {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) {S T : Finset I}
    (hST : S ⊆ T) : subsetDistToIndep π P S ≤ subsetDistToIndep π P T := by
  let S' : Finset ↥T := Finset.univ.filter fun j : ↥T ↦ j.1 ∈ S
  have hpart := markovKLDiv_keepInMatrix_le (hπ.marginalDist T)
    (isStochasticMatrix_keepInMatrix hπ hP T)
    (isStochasticMatrix_coordTensorMatrix fun j : ↥T ↦ isStochasticMatrix_keepInCoord hπ hP j.1)
    (coordTensorMatrix_sub_keepInCoord_dom hπ hP T) S'
  rw [keepInMatrix_coordTensorMatrix (hπ.marginalDist T)
    (fun j : ↥T ↦ isStochasticMatrix_keepInCoord hπ hP j.1) S',
    keepInMatrix_tower hπ P hST] at hpart
  have hreindex := markovKLDiv_reindex (subCoordTowerEquiv hST) (marginalDist π S)
    (keepInMatrix π P S) (coordTensorMatrix fun j : ↥S ↦ keepInCoord π P j.1)
  have hmarg : marginalDist (marginalDist π T) S' = marginalDist π S ∘ subCoordTowerEquiv hST := by
    ext xS'; exact marginalDist_keepIn_tower π hST xS'
  have htens : coordTensorMatrix (fun k : ↥S' ↦ keepInCoord π P k.1.1) =
      Matrix.reindex (subCoordTowerEquiv hST).symm (subCoordTowerEquiv hST).symm
        (coordTensorMatrix fun j : ↥S ↦ keepInCoord π P j.1) := by
    ext xS' yS'
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, coordTensorMatrix_apply,
      coordTensorMatrix_apply]
    refine Finset.prod_bij (fun k _ ↦ ⟨k.1.1, (Finset.mem_filter.mp k.2).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab)))
      (fun j _ ↦ ⟨⟨⟨j.1, hST j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩,
        Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hmarg, htens] at hpart
  have hpart' : markovKLDiv (marginalDist π S ∘ ⇑(subCoordTowerEquiv hST))
      ((reindex (subCoordTowerEquiv hST).symm (subCoordTowerEquiv hST).symm) (keepInMatrix π P S))
      ((reindex (subCoordTowerEquiv hST).symm (subCoordTowerEquiv hST).symm)
        (coordTensorMatrix fun j ↦ keepInCoord π P j.1)) ≤
      markovKLDiv (marginalDist π T) (keepInMatrix π P T)
        (coordTensorMatrix fun j ↦ keepInCoord π P j.1) := hpart
  rw [hreindex] at hpart'
  simpa only [subsetDistToIndep_eq_markovKLDiv hπ P S, subsetDistToIndep_eq_markovKLDiv hπ P T]
    using hpart'

/-- Unconditional monotonicity of subset distance to independence:
$S \mapsto \mathbb{I}^{\pi^{(S)}}(P_\pi^{(S)})$ is monotonically non-decreasing. -/
theorem subsetDistToIndep_mono {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    Monotone (subsetDistToIndep π P) :=
  fun _ _ hST ↦ subsetDistToIndep_le_of_subset hπ hP hST

/-- Unconditional antitonicity of leave-$S$-out distance to independence:
$S \mapsto \mathbb{I}^{\pi^{(-S)}}(P_\pi^{(-S)})$ is monotonically non-increasing. -/
theorem leaveOutDistToIndep_anti {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    Antitone (leaveOutDistToIndep π P) :=
  fun _ _ hST ↦ subsetDistToIndep_mono hπ hP (Finset.sdiff_subset_sdiff Subset.rfl hST)

private lemma distToStat_le_of_subset {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) {S T : Finset I}
    (hST : S ⊆ T) : distToStat π P S ≤ distToStat π P T := by
  let S' : Finset ↥T := Finset.univ.filter fun j : ↥T ↦ j.1 ∈ S
  have hstT : IsStochasticMatrix (stationaryProj (marginalDist π T)) := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun _ yT ↦ (isProbDist_marginalDist hπ.isProbDist T).nonneg yT,
      fun _ ↦ (isProbDist_marginalDist hπ.isProbDist T).sum_eq_one⟩
  have hpart := markovKLDiv_keepInMatrix_le (hπ.marginalDist T)
    (isStochasticMatrix_keepInMatrix hπ hP T) hstT (stationaryProj_marginalDist_dom hπ P T) S'
  rw [keepInMatrix_stationaryProj (hπ.marginalDist T) S', keepInMatrix_tower hπ P hST] at hpart
  have hmarg : marginalDist (marginalDist π T) S' = marginalDist π S ∘ subCoordTowerEquiv hST := by
    ext xS'; exact marginalDist_keepIn_tower π hST xS'
  have hst : stationaryProj (marginalDist π S ∘ subCoordTowerEquiv hST) =
      Matrix.reindex (subCoordTowerEquiv hST).symm (subCoordTowerEquiv hST).symm
        (stationaryProj (marginalDist π S)) := by
    ext xS' yS'; rfl
  rw [hmarg, hst] at hpart
  have hreindex := markovKLDiv_reindex (subCoordTowerEquiv hST) (marginalDist π S)
    (keepInMatrix π P S) (stationaryProj (marginalDist π S))
  rw [show markovKLDiv (marginalDist π S ∘ ⇑(subCoordTowerEquiv hST))
      ((reindex (subCoordTowerEquiv hST).symm (subCoordTowerEquiv hST).symm) (keepInMatrix π P S))
      ((reindex (subCoordTowerEquiv hST).symm (subCoordTowerEquiv hST).symm)
        (stationaryProj (marginalDist π S))) =
      markovKLDiv (marginalDist π S) (keepInMatrix π P S) (stationaryProj (marginalDist π S))
    from hreindex] at hpart
  simpa only [distToStat_def] using hpart

/-- Unconditional monotonicity of distance to stationarity:
$S \mapsto D_{\mathrm{KL}}^{\pi^{(S)}}(P_\pi^{(S)} \Vert \Pi^{(S)})$ is monotonically
non-decreasing. -/
theorem distToStat_mono {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    Monotone (distToStat π P) :=
  fun _ _ hST ↦ distToStat_le_of_subset hπ hP hST

/-- Unconditional antitonicity of leave-$S$-out distance to stationarity:
$S \mapsto D_{\mathrm{KL}}^{\pi^{(-S)}}(P_\pi^{(-S)} \Vert \Pi^{(-S)})$ is monotonically
non-increasing. -/
theorem leaveOutDistToStat_anti {π : CoordSpace X → ℝ} (hπ : IsFullSupportProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    Antitone (leaveOutDistToStat π P) :=
  fun _ _ hST ↦ distToStat_mono hπ hP (Finset.sdiff_subset_sdiff Subset.rfl hST)

/-- Submodularity of projected Markov entropy rate under a product-form full-support distribution
$\pi$: $S \mapsto H_{\pi^{(S)}}(P_\pi^{(S)})$ is submodular. -/
theorem isSubmodular_keepInEntropyRate_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    TauCeti.IsSubmodular (keepInEntropyRate π P) := by
  rw [TauCeti.isSubmodular_def]; intro S T
  have he := fun U ↦ keepInEntropyRate_eq_keepInEdgeEntropy_sub hπ hP U
  have hm := fun U ↦ finiteShannonEntropy_marginalDist_of_isProductProbDist hprod U
  have hsub := (isSubmodular_keepInEdgeEntropy hπ hP).apply S T
  have hmod : (∑ i ∈ S ∪ T, finiteShannonEntropy (marginalDist π {i})) +
      (∑ i ∈ S ∩ T, finiteShannonEntropy (marginalDist π {i})) =
      (∑ i ∈ S, finiteShannonEntropy (marginalDist π {i})) +
      (∑ i ∈ T, finiteShannonEntropy (marginalDist π {i})) :=
    Finset.sum_union_inter
  linarith [he (S ∪ T), he (S ∩ T), he S, he T, hm (S ∪ T), hm (S ∩ T), hm S, hm T]

/-- Submodularity of distance to $(S, I \setminus S)$-factorizability under a product-form
full-support distribution $\pi$. -/
theorem isSubmodular_distToFact_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    TauCeti.IsSubmodular (distToFact π P) := by
  have hf1 := isSubmodular_keepInEntropyRate_of_isProductProbDist hπ hprod hP
  have hf2 := isSubmodular_compl_finset hf1 Finset.univ
  rw [TauCeti.isSubmodular_def] at hf1 hf2 ⊢; intro S T
  have he := fun U ↦ distToFact_eq_entropyRate hπ hP U
  linarith [he (S ∪ T), he (S ∩ T), he S, he T, hf1 S T, hf2 S T]

/-- Supermodularity of subset distance to independence under a product-form full-support
distribution $\pi$: $S \mapsto -\mathbb{I}^{\pi^{(S)}}(P_\pi^{(S)})$ is submodular. -/
theorem isSubmodular_neg_subsetDistToIndep_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    TauCeti.IsSubmodular (fun S ↦ -subsetDistToIndep π P S) := by
  have hf := isSubmodular_keepInEntropyRate_of_isProductProbDist hπ hprod hP
  rw [TauCeti.isSubmodular_def] at hf ⊢; intro S T
  have he := fun U ↦ subsetDistToIndep_eq_sum_keepInEntropyRate_sub hπ hP U
  have hmod : (∑ i ∈ S ∪ T, keepInEntropyRate π P {i}) + (∑ i ∈ S ∩ T, keepInEntropyRate π P {i}) =
      (∑ i ∈ S, keepInEntropyRate π P {i}) + (∑ i ∈ T, keepInEntropyRate π P {i}) :=
    Finset.sum_union_inter
  linarith [he (S ∪ T), he (S ∩ T), he S, he T, hf S T]

/-- Supermodularity of leave-$S$-out distance to independence under a product-form full-support
distribution $\pi$: $S \mapsto -\mathbb{I}^{\pi^{(-S)}}(P_\pi^{(-S)})$ is submodular. -/
theorem isSubmodular_neg_leaveOutDistToIndep_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P) :
    TauCeti.IsSubmodular (fun S ↦ -leaveOutDistToIndep π P S) :=
  isSubmodular_compl_finset
    (isSubmodular_neg_subsetDistToIndep_of_isProductProbDist hπ hprod hP) Finset.univ

/-- Supermodularity of distance to stationarity under a product-form stationary full-support
distribution $\pi$: $S \mapsto -D_{\mathrm{KL}}^{\pi^{(S)}}(P_\pi^{(S)} \Vert \Pi^{(S)})$ is
submodular. -/
theorem isSubmodular_neg_distToStat_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) :
    TauCeti.IsSubmodular (fun S ↦ -distToStat π P S) := by
  have hf := isSubmodular_keepInEntropyRate_of_isProductProbDist hπ hprod hP
  rw [TauCeti.isSubmodular_def] at hf ⊢; intro S T
  have he := fun U ↦ distToStat_eq_entropy hπ hstat U
  have hm := fun U ↦ finiteShannonEntropy_marginalDist_of_isProductProbDist hprod U
  have hmod : (∑ i ∈ S ∪ T, finiteShannonEntropy (marginalDist π {i})) +
      (∑ i ∈ S ∩ T, finiteShannonEntropy (marginalDist π {i})) =
      (∑ i ∈ S, finiteShannonEntropy (marginalDist π {i})) +
      (∑ i ∈ T, finiteShannonEntropy (marginalDist π {i})) :=
    Finset.sum_union_inter
  linarith [he (S ∪ T), he (S ∩ T), he S, he T, hm (S ∪ T), hm (S ∩ T), hm S, hm T, hf S T]

/-- Supermodularity of leave-$S$-out distance to stationarity under a product-form stationary
full-support distribution $\pi$: $S \mapsto -D_{\mathrm{KL}}^{\pi^{(-S)}}(P_\pi^{(-S)} \Vert
\Pi^{(-S)})$ is submodular. -/
theorem isSubmodular_neg_leaveOutDistToStat_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) :
    TauCeti.IsSubmodular (fun S ↦ -leaveOutDistToStat π P S) :=
  isSubmodular_compl_finset
    (isSubmodular_neg_distToStat_of_isProductProbDist hπ hprod hP hstat) Finset.univ

/-- Monotonicity of distance to factorizability over a fixed set $W$ under a product-form
full-support distribution $\pi$: for $S \subseteq T$ disjoint from $W$,
`disjointPairFact π P W S ≤ disjointPairFact π P W T`. -/
theorem disjointPairFact_mono_of_isProductProbDist {π : CoordSpace X → ℝ}
    (hπ : IsFullSupportProbDist π) (hprod : IsProductProbDist π)
    {P : Matrix (CoordSpace X) (CoordSpace X) ℝ} (hP : IsStochasticMatrix P)
    {W S T : Finset I} (hST : S ⊆ T) (hWT : Disjoint W T) :
    disjointPairFact π P W S ≤ disjointPairFact π P W T := by
  have hWS : Disjoint W S := hWT.mono_right hST
  rw [disjointPairFact_eq_entropyRate hπ hP hWS, disjointPairFact_eq_entropyRate hπ hP hWT]
  have hsub := (isSubmodular_keepInEntropyRate_of_isProductProbDist hπ hprod hP).apply (W ∪ S) T
  have hunion : (W ∪ S) ∪ T = W ∪ T := by
    rw [Finset.union_assoc, Finset.union_eq_right.mpr hST]
  have hinter : (W ∪ S) ∩ T = S := by
    ext i; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hi, hiT⟩ ↦ hi.resolve_left fun hiW ↦ Finset.disjoint_left.mp hWT hiW hiT,
      fun hiS ↦ ⟨Or.inr hiS, hST hiS⟩⟩
  rw [hunion, hinter] at hsub; linarith

end MonotonicityAndSubmodularity

end Papers.arxiv_2503_23340
