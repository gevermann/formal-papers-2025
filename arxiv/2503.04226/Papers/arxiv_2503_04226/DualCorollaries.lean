module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Dinh, Miguel A. Goberna, Michel
   Volle, "Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness
   Criteria", arXiv:2503.04226 (v1), https://arxiv.org/abs/2503.04226v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04226.DualFarkas

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dual Closedness Corollaries and Stable Farkas Characterization

This module formalizes the affine, conic, homogeneous, and stable Farkas-type dual closedness
characterizations from the second part of Section 3 of Nguyen Dinh, Miguel A. Goberna, and
Michel Volle, *Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness
Criteria* (`arXiv:2503.04226v1`), stated on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms.

Specializing the general weak$^\star$-closedness-regarding characterization of Farkas' lemma to
continuous affine objectives $f(x) = r - \langle x', x\rangle$, closed convex target cones
$Q \subseteq Y$, and whole-space domains $C = X$ yields dual characterizations in terms of
$K = \Lambda + \mathrm{epi}\,\sigma_C$, $\mathrm{epi}\,\sigma_C + \mathbb{A}^\#(Q^-) \times \{0\}$,
and $\mathbb{A}^\#(Q^+)$. Perturbing $f \in \Gamma(X)$ by arbitrary continuous affine forms
$x \mapsto \langle x', x\rangle + r$ then characterizes the uniform (stable) Farkas equivalence
across all $(x', r) \in X' \times \mathbb{R}$ by weak$^\star$-closedness of
$\mathrm{epi}\,f^\star + K$.

## Main declarations

- `Papers.arxiv_2503_04226.fenchelConjugate_sub_linear_eq_neg_coe`,
  `Papers.arxiv_2503_04226.fenchelConjugate_sub_linear_eq_top_of_ne`,
  `Papers.arxiv_2503_04226.effectiveDomain_fenchelConjugate_sub_linear`,
  `Papers.arxiv_2503_04226.conjugateGraph_sub_linear`,
  `Papers.arxiv_2503_04226.epigraph_fenchelConjugate_sub_linear_add_dualConeK`: Fenchel
  conjugate, effective domain, graph, and Minkowski-sum identities for
  $x \mapsto r - \langle x', x\rangle$.
- `Papers.arxiv_2503_04226.cor4_dual_imp_primal`,
  `Papers.arxiv_2503_04226.affine_farkas_iff_dualConeK_isClosedRegarding`: unconditional weak
  duality and weak$^\star$-closedness-regarding characterization of the affine Farkas equivalence
  on $C \cap \mathbb{A}^{-1}(D)$.
- `Papers.arxiv_2503_04226.dualSetLambda_convexCone_eq`,
  `Papers.arxiv_2503_04226.dualConeK_convexCone_eq`,
  `Papers.arxiv_2503_04226.conic_affine_farkas_iff_dualConeK_isClosedRegarding`,
  `Papers.arxiv_2503_04226.conic_affine_farkas_iff_isClosedRegarding`: representation of $K$ for
  a nonempty convex cone $Q \subseteq Y$ and conic affine Farkas characterization.
- `Papers.arxiv_2503_04226.zero_mem_closed_convexCone`,
  `Papers.arxiv_2503_04226.homogeneous_farkas_iff_weakDualMap_posDualCone_isClosedRegarding`:
  origin membership for nonempty closed convex cones and weak$^\star$-closedness-regarding
  characterization of the homogeneous Farkas lemma via $\mathbb{A}^\#(Q^+)$.
- `Papers.arxiv_2503_04226.fenchelConjugate_sub_affine`,
  `Papers.arxiv_2503_04226.effectiveDomain_fenchelConjugate_sub_affine`,
  `Papers.arxiv_2503_04226.epigraph_fenchelConjugate_sub_affine`: conjugate, effective-domain,
  and epigraph shift formulas for $f - x' - r$.
- `Papers.arxiv_2503_04226.StableFarkasPrimalAt`,
  `Papers.arxiv_2503_04226.StableFarkasDualAt`,
  `Papers.arxiv_2503_04226.stableFarkasDualAt_imp_stableFarkasPrimalAt`,
  `Papers.arxiv_2503_04226.stableFarkas_at_iff_isClosedRegarding`,
  `Papers.arxiv_2503_04226.stableFarkas_iff_isClosed_epigraph_add_dualConeK`,
  `Papers.arxiv_2503_04226.stableFarkas_convexCone_iff_isClosed`: pointwise and uniform (stable)
  Farkas characterizations and their conic specialization.
- `Papers.arxiv_2503_04226.exists_counterexample_prop2_separate_quantifiers`: concrete
  genuine-carrier counterexample in $\mathbb{R}^2$ refuting the literal separately-quantified
  reading of Proposition 2.

## Source correspondence

Anchored to `DGV_25_3_3.tex` (`arXiv:2503.04226v1`, Section 3,
lines 1883–2054):

- Corollary 4 (`\label{Cor4}`, lines 1883–1914): `cor4_dual_imp_primal`,
  `epigraph_fenchelConjugate_sub_linear_add_dualConeK`,
  `affine_farkas_iff_dualConeK_isClosedRegarding`.
- Corollary 5 (`\label{Cor5}`, lines 1916–1940): `dualSetLambda_convexCone_eq`,
  `dualConeK_convexCone_eq`, `conic_affine_farkas_iff_dualConeK_isClosedRegarding`,
  `conic_affine_farkas_iff_isClosedRegarding`.
- Corollary 6 (`\label{Cor6}`, lines 1942–1986): `zero_mem_closed_convexCone`,
  `homogeneous_farkas_iff_weakDualMap_posDualCone_isClosedRegarding`.
- Proposition 2 (`\label{prop2}`, lines 1988–2050): `fenchelConjugate_sub_affine`,
  `effectiveDomain_fenchelConjugate_sub_affine`, `epigraph_fenchelConjugate_sub_affine`,
  `StableFarkasPrimalAt`, `StableFarkasDualAt`, `stableFarkas_at_iff_isClosedRegarding`,
  `stableFarkas_iff_isClosed_epigraph_add_dualConeK`,
  `exists_counterexample_prop2_separate_quantifiers`.
- Conic operator specialization (lines 2051–2053): `stableFarkas_convexCone_iff_isClosed`.

## Formalization notes

- **Proposition 2 (`\label{prop2}`, `DGV_25_3_3.tex:1993–2015` vs. `2042–2049`)**: In the display
  of Proposition 2, the universal quantifier $\forall (x', r) \in X' \times \mathbb{R}$ is placed
  separately inside $(\mathcal{A}_4)$ and inside $(\mathcal{B}_6)$. Under that literal reading,
  both $(\mathcal{A}_4)$ and $(\mathcal{B}_6)$ are false whenever $C \cap \mathbb{A}^{-1}(D) \cap
  \mathrm{dom}\,f \neq \emptyset$ (evaluating at $x' = 0$ and $r > f(x_0)$), making
  $(\mathcal{A}_4) \Longleftrightarrow (\mathcal{B}_6)$ vacuously true regardless of whether
  $\mathrm{epi}\,f^\star + K$ is weak$^\star$-closed. As the authors' proof on lines 2042–2049
  makes explicit, the intended statement quantifies uniformly over all perturbations:
  $\forall (x', r) \in X' \times \mathbb{R},\; [(\mathcal{A}_4^{rx'}) \Longleftrightarrow
  (\mathcal{B}_6^{rx'})]$. We prove this sharp uniform characterization in
  `stableFarkas_iff_isClosed_epigraph_add_dualConeK` and provide a compiling genuine-carrier
  counterexample to the literal separately-quantified reading on $X = Y = \mathbb{R} \times
  \mathbb{R}$ in `exists_counterexample_prop2_separate_quantifiers`.
-/

public section

namespace Papers.arxiv_2503_04226

open Set Topology Filter TauCeti LocallyConvex VariationalAnalysis
open scoped Pointwise

/-! ### Internal helpers on extended-real arithmetic and pointwise set differences -/

section Helpers

private lemma ereal_coe_add_eq_top_iff (r : ℝ) (z : EReal) :
    (r : EReal) + z = ⊤ ↔ z = ⊤ := by
  cases z <;> simp [← EReal.coe_add]

private lemma ereal_coe_add_le_coe_iff (r s : ℝ) (z : EReal) :
    (r : EReal) + z ≤ (s : EReal) ↔ z ≤ ((s - r : ℝ) : EReal) := by
  cases z with
  | bot => simp
  | top =>
    rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot r), top_le_iff, top_le_iff]
    exact ⟨fun h ↦ absurd h (EReal.coe_ne_top s), fun h ↦ absurd h (EReal.coe_ne_top (s - r))⟩
  | coe t =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

private lemma ereal_coe_add_le_zero_iff (r : ℝ) (z : EReal) :
    (r : EReal) + z ≤ 0 ↔ z ≤ ((-r : ℝ) : EReal) := by
  simpa using ereal_coe_add_le_coe_iff r 0 z

private lemma ereal_zero_le_add_coe_iff (a : ℝ) (z : EReal) :
    (0 : EReal) ≤ z + ((-a : ℝ) : EReal) ↔ (a : EReal) ≤ z := by
  cases z with
  | bot => simp
  | top =>
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot (-a))]
    simp
  | coe t =>
    rw [← EReal.coe_zero, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

private lemma ereal_coe_add_assoc (r : ℝ) (a b c : EReal) :
    ((r : EReal) + a) + b + c = (r : EReal) + (a + b + c) := by
  rw [add_assoc (r : EReal) a b, add_assoc (r : EReal) (a + b) c]

private lemma mem_sub_singleton_iff {G : Type*} [AddCommGroup G] {S : Set G} {a b : G} :
    a ∈ S - {b} ↔ a + b ∈ S := by
  rw [Set.mem_sub]
  constructor
  · rintro ⟨s, hs, w, hw, rfl⟩
    rw [Set.mem_singleton_iff] at hw
    subst hw
    simpa [sub_add_cancel] using hs
  · intro h
    exact ⟨a + b, h, b, Set.mem_singleton b, add_sub_cancel_right a b⟩

private lemma exists_apply_ne_zero_of_ne {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {u' v' : WeakDual ℝ X} (hne : u' ≠ v') :
    ∃ x : X, (u' - v') x ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hne
  apply WeakDual.toStrongDual.injective
  ext x
  have hx := hall x
  change u' x - v' x = 0 at hx
  change u' x = v' x
  linarith

end Helpers

/-! ### Conjugate identities for $f(x) = r - \langle x', x\rangle$ and affine Farkas corollary -/

section AffineCorollary

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- At $-x'$, the Legendre–Fenchel conjugate of $x \mapsto r - \langle x', x\rangle$ equals
$-r$. -/
theorem fenchelConjugate_sub_linear_eq_neg_coe (x' : WeakDual ℝ X) (r : ℝ) :
    fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) (fun x : X ↦ ((r -
      x' x : ℝ) : EReal)) (-x') =
      ((-r : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le ((TauCeti.weakDualPairing ℝ X).flip) fun x ↦ ?_
    rw [TauCeti.weakDualPairing_flip_apply, ← EReal.coe_sub]
    have hneg : (-x') x = -(x' x) := rfl
    rw [hneg]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  · have h0 := TauCeti.sub_le_fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip)
      (fun x : X ↦ ((r - x' x : ℝ) : EReal)) (0 : X) (-x')
    simpa [TauCeti.weakDualPairing_flip_apply] using h0

/-- Away from $-x'$, the Legendre–Fenchel conjugate of $x \mapsto r - \langle x', x\rangle$ takes
the value $+\infty$. -/
theorem fenchelConjugate_sub_linear_eq_top_of_ne (x' : WeakDual ℝ X) (r : ℝ)
    {u' : WeakDual ℝ X} (hne : u' ≠ -x') :
    fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) (fun x : X ↦ ((r -
      x' x : ℝ) : EReal)) u' = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero_of_ne (u' := u') (v' := -x') hne
  have hc : (u' + x') x₀ ≠ 0 := by
    simpa [sub_neg_eq_add] using hx₀
  rw [EReal.eq_top_iff_forall_lt]
  intro s
  let t : ℝ := (s + r + 1) / ((u' + x') x₀)
  have hle := TauCeti.sub_le_fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip)
    (fun x : X ↦ ((r - x' x : ℝ) : EReal)) (t • x₀) u'
  rw [TauCeti.weakDualPairing_flip_apply, ← EReal.coe_sub] at hle
  have heval : u' (t • x₀) - (r - x' (t • x₀)) = s + 1 := by
    have hadd : u' (t • x₀) + x' (t • x₀) = t * ((u' + x') x₀) := by
      change u' (t • x₀) + x' (t • x₀) = t * (u' x₀ + x' x₀)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add]
    have hmul : t * ((u' + x') x₀) = s + r + 1 := div_mul_cancel₀ _ hc
    linarith
  rw [heval] at hle
  exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hle

/-- The effective domain of the conjugate of $x \mapsto r - \langle x', x\rangle$ is the singleton
$\{-x'\}$. -/
theorem effectiveDomain_fenchelConjugate_sub_linear (x' : WeakDual ℝ X) (r : ℝ) :
    effectiveDomain
      (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) (fun x : X ↦ ((r -
        x' x : ℝ) : EReal))) =
      {-x'} := by
  ext u'
  rw [mem_effectiveDomain_iff, Set.mem_singleton_iff]
  by_cases hu' : u' = -x'
  · rw [hu', fenchelConjugate_sub_linear_eq_neg_coe]
    simp
  · rw [fenchelConjugate_sub_linear_eq_top_of_ne x' r hu']
    simp [hu']

/-- The conjugate graph of $x \mapsto r - \langle x', x\rangle$ is $\{-(x', r)\}$. -/
theorem conjugateGraph_sub_linear (x' : WeakDual ℝ X) (r : ℝ) :
    conjugateGraph (fun x : X ↦ ((r - x' x : ℝ) : EReal)) = {-(x', r)} := by
  ext ⟨u', s⟩
  rw [mem_conjugateGraph_iff, Set.mem_singleton_iff]
  by_cases hu' : u' = -x'
  · subst hu'
    rw [fenchelConjugate_sub_linear_eq_neg_coe]
    constructor
    · intro hs
      have hsr : -r = s := EReal.coe_eq_coe_iff.mp hs
      ext
      · rfl
      · exact hsr.symm
    · intro hpair
      have hs : s = -r := congr_arg Prod.snd hpair
      simp [hs]
  · rw [fenchelConjugate_sub_linear_eq_top_of_ne x' r hu']
    refine ⟨fun h ↦ absurd h (EReal.top_ne_coe s), fun h ↦ ?_⟩
    exact absurd (congr_arg Prod.fst h) hu'

/-- For $f(x) = r - \langle x', x\rangle$, the Minkowski sum $\mathrm{epi}\,f^\star + K$ reduces to
$-\{(x', r)\} + K$. -/
theorem epigraph_fenchelConjugate_sub_linear_add_dualConeK
    (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (x' : WeakDual ℝ X) (r : ℝ) :
    epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) (fun x : X ↦ ((r -
      x' x : ℝ) : EReal))) +
        dualConeK A C D =
      ({-(x', r)} : Set (WeakDual ℝ X × ℝ)) + dualConeK A C D := by
  have hdom : (effectiveDomain (fun x : X ↦ ((r - x' x : ℝ) : EReal))).Nonempty :=
    ⟨0, by rw [mem_effectiveDomain_iff]; exact EReal.coe_ne_top _⟩
  rw [epigraph_fenchelConjugate_add_dualConeK_eq_conjugateGraph_add hdom,
    conjugateGraph_sub_linear]

private lemma farkasPrimal_sub_linear_iff (A : X →L[ℝ] Y) (C : Set X) (D : Set Y)
    (x' : WeakDual ℝ X) (r : ℝ) :
    FarkasPrimal A C D (fun x : X ↦ ((r - x' x : ℝ) : EReal)) ↔
      ∀ x ∈ C ∩ A ⁻¹' D, x' x ≤ r := by
  rw [farkasPrimal_iff]
  refine forall₂_congr fun x _ ↦ ?_
  change ((0 : ℝ) : EReal) ≤ ((r - x' x : ℝ) : EReal) ↔ x' x ≤ r
  rw [EReal.coe_le_coe_iff]
  constructor <;> intro h <;> linarith

private lemma farkasDual_sub_linear_iff {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    (hDne : D.Nonempty) (x' : WeakDual ℝ X) (r : ℝ) :
    FarkasDual A C D (fun x : X ↦ ((r - x' x : ℝ) : EReal)) ↔
      ∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) D,
        supportFun ((TauCeti.weakDualPairing ℝ X).flip) C (x' - A.weakDualMap y') +
          supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≤ (r : EReal) := by
  rw [farkasDual_def]
  constructor
  · rintro ⟨u', hu', v', _, y', hy', hle, huv⟩
    rw [effectiveDomain_fenchelConjugate_sub_linear, Set.mem_singleton_iff] at hu'
    subst hu'
    rw [fenchelConjugate_sub_linear_eq_neg_coe] at hle
    have hv' : v' = x' - A.weakDualMap y' := by
      have h1 : v' = -A.weakDualMap y' - (-x') := eq_sub_of_add_eq' huv
      rw [h1, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
    subst hv'
    rw [add_assoc] at hle
    exact ⟨y', hy', by simpa using (ereal_coe_add_le_zero_iff (-r) _).mp hle⟩
  · rintro ⟨y', hy', hle⟩
    have hy'_bot : supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≠ ⊥ :=
      supportFun_ne_bot_of_nonempty ((TauCeti.weakDualPairing ℝ Y).flip) hDne y'
    have hv'_barr : x' - A.weakDualMap y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C := by
      rw [mem_barrierCone_iff]
      intro htop
      rw [htop, EReal.top_add_of_ne_bot hy'_bot] at hle
      exact not_le_of_gt (EReal.coe_lt_top r) hle
    have hu'_dom : -x' ∈ effectiveDomain
        (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) (fun x : X ↦ ((r -
          x' x : ℝ) : EReal))) := by
      rw [effectiveDomain_fenchelConjugate_sub_linear]
      exact Set.mem_singleton (-x')
    refine ⟨-x', hu'_dom, x' - A.weakDualMap y', hv'_barr, y', hy', ?_, ?_⟩
    · rw [fenchelConjugate_sub_linear_eq_neg_coe, add_assoc]
      exact (ereal_coe_add_le_zero_iff (-r) _).mpr (by simpa using hle)
    · abel

/-- Unconditional weak Farkas implication for affine objectives: if there exists
$\lambda \in \beta(D)$ with $\sigma_C(x' - \mathbb{A}^\#\lambda) + \sigma_D(\lambda) \le r$, then
$\langle x', x\rangle \le r$ for all $x \in C \cap \mathbb{A}^{-1}(D)$. -/
theorem cor4_dual_imp_primal {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    (x' : WeakDual ℝ X) (r : ℝ)
    (hDual : ∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) D,
      supportFun ((TauCeti.weakDualPairing ℝ X).flip) C (x' - A.weakDualMap y') +
        supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≤ (r : EReal)) :
    ∀ x ∈ C ∩ A ⁻¹' D, x' x ≤ r := by
  rcases hDual with ⟨y', _, hle⟩
  rintro x ⟨hxC, hxD⟩
  have h1 : (((x' - A.weakDualMap y') x : ℝ) : EReal) ≤
      supportFun ((TauCeti.weakDualPairing ℝ X).flip) C (x' - A.weakDualMap y') := by
    rw [← TauCeti.weakDualPairing_flip_apply ℝ X x (x' - A.weakDualMap y')]
    exact le_supportFun ((TauCeti.weakDualPairing ℝ X).flip) hxC (x' - A.weakDualMap y')
  have h2 : ((y' (A x) : ℝ) : EReal) ≤
      supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' := by
    rw [← TauCeti.weakDualPairing_flip_apply ℝ Y (A x) y']
    exact le_supportFun ((TauCeti.weakDualPairing ℝ Y).flip) hxD y'
  have h3 := (add_le_add h1 h2).trans hle
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h3
  change (x' x - A.weakDualMap y' x) + y' (A x) ≤ r at h3
  rw [ContinuousLinearMap.weakDualMap_apply] at h3
  linarith

section LocallyConvex

variable [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

/-- **Dual closedness characterization of the affine Farkas equivalence.** For closed convex sets
$C \subseteq X$ and $D \subseteq Y$ with $C \cap \mathbb{A}^{-1}(D) \neq \emptyset$ and any
$(x', r) \in \mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$, the primal bound
$\forall x \in C \cap \mathbb{A}^{-1}(D),\; \langle x', x\rangle \le r$ is equivalent to the
existence of $\lambda \in \beta(D)$ with $\sigma_C(x' - \mathbb{A}^\#\lambda) + \sigma_D(\lambda)
\le r$ if and only if $K = \Lambda + \mathrm{epi}\,\sigma_C$ is weak$^\star$-closed regarding
$\{(x', r)\}$. -/
theorem affine_farkas_iff_dualConeK_isClosedRegarding
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    (x' : WeakDual ℝ X) (r : ℝ)
    (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hfeas : (C ∩ A ⁻¹' D).Nonempty) :
    ((∀ x ∈ C ∩ A ⁻¹' D, x' x ≤ r) ↔
      (∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) D,
        supportFun ((TauCeti.weakDualPairing ℝ X).flip) C (x' - A.weakDualMap y') +
          supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≤ (r : EReal))) ↔
      (dualConeK A C D).IsClosedRegarding {(x', r)} := by
  obtain ⟨x₀, hx₀C, hx₀D⟩ := hfeas
  have hDne : D.Nonempty := ⟨A x₀, hx₀D⟩
  let f : X → EReal := fun x ↦ ((r - x' x : ℝ) : EReal)
  have hf_eq : f = fun x : X ↦ (((-x') x + r : ℝ) : EReal) := by
    ext x
    dsimp only [f]
    have hneg : (-x') x = -(x' x) := rfl
    rw [hneg]
    congr 1
    ring
  have hf : InGamma f := by
    rw [hf_eq]
    exact inGamma_affine (-x') r
  have hfeas_f : (C ∩ A ⁻¹' D ∩ effectiveDomain f).Nonempty :=
    ⟨x₀, ⟨hx₀C, hx₀D⟩, by rw [mem_effectiveDomain_iff]; exact EReal.coe_ne_top _⟩
  have hth3 :=
    farkasPrimal_iff_farkasDual_iff_dualConeK hf hCconv hCcl hDconv hDcl hfeas_f
  rw [farkasPrimal_sub_linear_iff, farkasDual_sub_linear_iff hDne,
    epigraph_fenchelConjugate_sub_linear_add_dualConeK] at hth3
  exact hth3.trans (Set.isClosedRegarding_neg_singleton_add_zero_iff (a := (x', r))
    (U := dualConeK A C D))

end LocallyConvex

end AffineCorollary

/-! ### Conic and homogeneous Farkas corollaries -/

section ConicAndHomogeneousCorollaries

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- For any nonempty convex cone $Q \subseteq Y$, the dual constraint image $\Lambda$ equals
$\mathbb{A}^\#(Q^-) \times \{0\}$. -/
theorem dualSetLambda_convexCone_eq (A : X →L[ℝ] Y) (Q : ConvexCone ℝ Y)
    (hQne : (Q : Set Y).Nonempty) :
    dualSetLambda A (Q : Set Y) =
      (A.weakDualMap '' negDualCone (Q : Set Y)) ×ˢ {(0 : ℝ)} := by
  ext ⟨w', s⟩
  rw [mem_dualSetLambda_iff, Set.mem_prod, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y', hw', hsup⟩
    rw [supportFun_convexCone_eq_charIndicator_negDualCone Q hQne] at hsup
    by_cases hy' : y' ∈ negDualCone (Q : Set Y)
    · rw [charIndicator_of_mem hy'] at hsup
      exact ⟨⟨y', hy', hw'.symm⟩, (EReal.coe_eq_coe_iff.mp hsup).symm⟩
    · rw [charIndicator_of_notMem hy'] at hsup
      exact absurd hsup (EReal.top_ne_coe s)
  · rintro ⟨⟨y', hy', rfl⟩, rfl⟩
    refine ⟨y', rfl, ?_⟩
    rw [supportFun_convexCone_eq_charIndicator_negDualCone Q hQne, charIndicator_of_mem hy',
      EReal.coe_zero]

/-- For any nonempty convex cone $Q \subseteq Y$, the characteristic dual set $K$ decomposes as
$\mathrm{epi}\,\sigma_C + \mathbb{A}^\#(Q^-) \times \{0\}$. -/
theorem dualConeK_convexCone_eq (A : X →L[ℝ] Y) (C : Set X) (Q : ConvexCone ℝ Y)
    (hQne : (Q : Set Y).Nonempty) :
    dualConeK A C (Q : Set Y) =
      epigraph (supportFun ((TauCeti.weakDualPairing ℝ X).flip) C) +
        (A.weakDualMap '' negDualCone (Q : Set Y)) ×ˢ {(0 : ℝ)} := by
  rw [dualConeK_eq_epigraph_add_dualSetLambda, dualSetLambda_convexCone_eq A Q hQne]

/-- Every nonempty closed convex cone in a real topological vector space contains the origin. -/
theorem zero_mem_closed_convexCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E]
    (Q : ConvexCone ℝ E) (hQne : (Q : Set E).Nonempty) (hQcl : IsClosed (Q : Set E)) :
    (0 : E) ∈ (Q : Set E) := by
  rcases hQne with ⟨q₀, hq₀⟩
  have hu_mem : ∀ᶠ n : ℕ in atTop, (1 / ((n : ℝ) + 1) : ℝ) • q₀ ∈ (Q : Set E) :=
    Filter.Eventually.of_forall fun n ↦ Q.smul_mem (by positivity) hq₀
  have htend : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ) • q₀) atTop (𝓝 (0 : E)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const q₀
  exact hQcl.mem_of_tendsto htend hu_mem

section LocallyConvex

variable [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

/-- Conic affine Farkas characterization expressed via weak$^\star$-closedness of
`dualConeK A C (Q : Set Y)` regarding $\{(x', r)\}$. -/
theorem conic_affine_farkas_iff_dualConeK_isClosedRegarding
    {A : X →L[ℝ] Y} {C : Set X}
    (x' : WeakDual ℝ X) (r : ℝ)
    (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (Q : ConvexCone ℝ Y) (hQcl : IsClosed (Q : Set Y))
    (hfeas : (C ∩ A ⁻¹' (Q : Set Y)).Nonempty) :
    ((∀ x ∈ C ∩ A ⁻¹' (Q : Set Y), x' x ≤ r) ↔
      (∃ y' ∈ negDualCone (Q : Set Y),
        supportFun ((TauCeti.weakDualPairing ℝ X).flip) C (x' - A.weakDualMap y') ≤ (r : EReal))) ↔
      (dualConeK A C (Q : Set Y)).IsClosedRegarding {(x', r)} := by
  obtain ⟨x₀, hx₀C, hx₀Q⟩ := hfeas
  have hQne : (Q : Set Y).Nonempty := ⟨A x₀, hx₀Q⟩
  have hcor4 := affine_farkas_iff_dualConeK_isClosedRegarding
    (A := A) x' r hCconv hCcl Q.convex hQcl ⟨x₀, hx₀C, hx₀Q⟩
  have hdual_iff :
      (∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) (Q : Set Y),
        supportFun ((TauCeti.weakDualPairing ℝ X).flip) C (x' - A.weakDualMap y') +
          supportFun ((TauCeti.weakDualPairing ℝ Y).flip) (Q : Set Y) y' ≤ (r : EReal)) ↔
      (∃ y' ∈ negDualCone (Q : Set Y),
        supportFun ((TauCeti.weakDualPairing ℝ X).flip) C (x' - A.weakDualMap y') ≤
          (r : EReal)) := by
    rw [barrierCone_convexCone_eq_negDualCone Q hQne,
      supportFun_convexCone_eq_charIndicator_negDualCone Q hQne]
    constructor
    · rintro ⟨y', hy', hle⟩
      rw [charIndicator_of_mem hy', add_zero] at hle
      exact ⟨y', hy', hle⟩
    · rintro ⟨y', hy', hle⟩
      exact ⟨y', hy', by rwa [charIndicator_of_mem hy', add_zero]⟩
  rwa [hdual_iff] at hcor4

/-- **Dual closedness characterization of the conic affine Farkas equivalence.** For a closed
convex set $C \subseteq X$ and a closed convex cone $Q \subseteq Y$ satisfying
$C \cap \mathbb{A}^{-1}(Q) \neq \emptyset$, the primal bound
$\forall x \in C \cap \mathbb{A}^{-1}(Q),\; \langle x', x\rangle \le r$ is equivalent to the
existence of $\lambda \in Q^-$ with $\sigma_C(x' - \mathbb{A}^\#\lambda) \le r$ if and only if
$\mathrm{epi}\,\sigma_C + \mathbb{A}^\#(Q^-) \times \{0\}$ is weak$^\star$-closed regarding
$\{(x', r)\}$. -/
theorem conic_affine_farkas_iff_isClosedRegarding
    {A : X →L[ℝ] Y} {C : Set X}
    (x' : WeakDual ℝ X) (r : ℝ)
    (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (Q : ConvexCone ℝ Y) (hQcl : IsClosed (Q : Set Y))
    (hfeas : (C ∩ A ⁻¹' (Q : Set Y)).Nonempty) :
    ((∀ x ∈ C ∩ A ⁻¹' (Q : Set Y), x' x ≤ r) ↔
      (∃ y' ∈ negDualCone (Q : Set Y),
        supportFun ((TauCeti.weakDualPairing ℝ X).flip) C (x' - A.weakDualMap y') ≤ (r : EReal))) ↔
      (epigraph (supportFun ((TauCeti.weakDualPairing ℝ X).flip) C) +
        (A.weakDualMap '' negDualCone (Q : Set Y)) ×ˢ {(0 : ℝ)}).IsClosedRegarding {(x', r)} := by
  obtain ⟨x₀, hx₀C, hx₀Q⟩ := hfeas
  have hQne : (Q : Set Y).Nonempty := ⟨A x₀, hx₀Q⟩
  rw [← dualConeK_convexCone_eq A C Q hQne]
  exact conic_affine_farkas_iff_dualConeK_isClosedRegarding x' r hCconv hCcl Q hQcl
    ⟨x₀, hx₀C, hx₀Q⟩

/-- **Dual closedness characterization of the homogeneous Farkas lemma.** For any continuous linear
operator $\mathbb{A} : X \to Y$, functional $a' \in \mathrm{WeakDual}\,\mathbb{R}\,X$, and nonempty
closed convex cone $Q \subseteq Y$, the implication
$\forall x \in X,\; \mathbb{A}x \in Q \implies 0 \le \langle a', x\rangle$ is equivalent to
$a' \in \mathbb{A}^\#(Q^+)$ if and only if $\mathbb{A}^\#(Q^+)$ is weak$^\star$-closed regarding
$\{a'\}$. -/
theorem homogeneous_farkas_iff_weakDualMap_posDualCone_isClosedRegarding
    {A : X →L[ℝ] Y} (a' : WeakDual ℝ X)
    (Q : ConvexCone ℝ Y) (hQne : (Q : Set Y).Nonempty) (hQcl : IsClosed (Q : Set Y)) :
    ((∀ x : X, A x ∈ Q → 0 ≤ a' x) ↔
      (∃ μ ∈ posDualCone (Q : Set Y), A.weakDualMap μ = a')) ↔
      (A.weakDualMap '' posDualCone (Q : Set Y)).IsClosedRegarding {a'} := by
  have h0Q : (0 : Y) ∈ (Q : Set Y) := zero_mem_closed_convexCone Q hQne hQcl
  have hfeas : ((Set.univ : Set X) ∩ A ⁻¹' (Q : Set Y)).Nonempty :=
    ⟨0, trivial, by simpa using h0Q⟩
  have hcor5 := conic_affine_farkas_iff_isClosedRegarding
    (A := A) (C := (Set.univ : Set X)) (-a') 0 convex_univ isClosed_univ Q hQcl hfeas
  have hprimal :
      (∀ x ∈ (Set.univ : Set X) ∩ A ⁻¹' (Q : Set Y), (-a') x ≤ 0) ↔
        (∀ x : X, A x ∈ Q → 0 ≤ a' x) := by
    constructor
    · intro h x hxQ
      have hx := h x ⟨trivial, hxQ⟩
      change -(a' x) ≤ 0 at hx
      linarith
    · rintro h x ⟨_, hxQ⟩
      change -(a' x) ≤ 0
      linarith [h x hxQ]
  have hdual :
      (∃ y' ∈ negDualCone (Q : Set Y),
        supportFun ((TauCeti.weakDualPairing ℝ X).flip) (Set.univ : Set X) (-a' -
          A.weakDualMap y') ≤
          ((0 : ℝ) : EReal)) ↔
        (∃ μ ∈ posDualCone (Q : Set Y), A.weakDualMap μ = a') := by
    rw [supportFun_univ_eq_charIndicator_zero]
    constructor
    · rintro ⟨y', hy', hle⟩
      have hzero : -a' - A.weakDualMap y' = 0 := by
        by_contra hne
        rw [charIndicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)] at hle
        exact not_le_of_gt (EReal.coe_lt_top (0 : ℝ)) hle
      refine ⟨-y', neg_mem_posDualCone_iff.mpr hy', ?_⟩
      rw [map_neg, (sub_eq_zero.mp hzero).symm, neg_neg]
    · rintro ⟨μ, hμ, hAμ⟩
      refine ⟨-μ, neg_mem_negDualCone_iff.mpr hμ, ?_⟩
      have hzero : -a' - A.weakDualMap (-μ) = 0 := by
        rw [map_neg, hAμ, sub_neg_eq_add, neg_add_cancel]
      rw [hzero, charIndicator_of_mem (Set.mem_singleton 0)]
      exact le_rfl
  have hprod_eq :
      epigraph (supportFun ((TauCeti.weakDualPairing ℝ X).flip) (Set.univ : Set X)) +
        (A.weakDualMap '' negDualCone (Q : Set Y)) ×ˢ {(0 : ℝ)} =
      (A.weakDualMap '' negDualCone (Q : Set Y)) ×ˢ Set.Ici (0 : ℝ) := by
    rw [epigraph_supportFun_univ]
    ext ⟨u', t⟩
    constructor
    · rintro ⟨⟨w₁, s₁⟩, ⟨hw₁, hs₁⟩, ⟨w₂, s₂⟩, ⟨hw₂, hs₂⟩, hsum⟩
      rw [Set.mem_singleton_iff] at hw₁ hs₂
      subst hw₁ hs₂
      have hu' : u' = w₂ := by simpa using (congr_arg Prod.fst hsum).symm
      have ht : t = s₁ := by simpa using (congr_arg Prod.snd hsum).symm
      exact ⟨hu' ▸ hw₂, ht ▸ hs₁⟩
    · rintro ⟨hu', ht⟩
      refine ⟨(0, t), ⟨rfl, ht⟩, (u', 0), ⟨hu', rfl⟩, ?_⟩
      ext <;> simp
  have himg_neg :
      A.weakDualMap '' negDualCone (Q : Set Y) =
        -(A.weakDualMap '' posDualCone (Q : Set Y)) := by
    ext u'
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨y', hy', rfl⟩
      exact ⟨-y', neg_mem_posDualCone_iff.mpr hy', by simp⟩
    · rintro ⟨μ, hμ, hμ_eq⟩
      refine ⟨-μ, neg_mem_negDualCone_iff.mpr hμ, ?_⟩
      rw [map_neg, hμ_eq, neg_neg]
  have hcl_iff :
      (epigraph (supportFun ((TauCeti.weakDualPairing ℝ X).flip) (Set.univ : Set X)) +
        (A.weakDualMap '' negDualCone (Q : Set Y)) ×ˢ {(0 : ℝ)}).IsClosedRegarding
          {(-a', (0 : ℝ))} ↔
        (A.weakDualMap '' posDualCone (Q : Set Y)).IsClosedRegarding {a'} := by
    rw [hprod_eq, Set.isClosedRegarding_prod_Ici_singleton_zero_iff, himg_neg,
      ← Set.neg_singleton]
    exact Set.isClosedRegarding_neg_iff
  rwa [hprimal, hdual, hcl_iff] at hcor5

end LocallyConvex

end ConicAndHomogeneousCorollaries

/-! ### Characterization of the stable Farkas lemma -/

section StableFarkas

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Shift formula for the Legendre–Fenchel conjugate under affine perturbation:
$(f - x' - r)^\star(u') = r + f^\star(u' + x')$. -/
theorem fenchelConjugate_sub_affine (f : X → EReal) (x' : WeakDual ℝ X) (r : ℝ)
    (u' : WeakDual ℝ X) :
    fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip)
      (fun x : X ↦ f x + (((-x' x - r : ℝ)) : EReal)) u' =
      (r : EReal) + fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le ((TauCeti.weakDualPairing ℝ X).flip) fun x ↦ ?_
    have hfy := TauCeti.sub_le_fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f x (u' + x')
    have hterm :
        (((TauCeti.weakDualPairing ℝ X).flip x u' : ℝ) : EReal) - (f x +
          (((-x' x - r : ℝ)) : EReal)) =
          (r : EReal) + ((((TauCeti.weakDualPairing ℝ X).flip x (u' + x') : ℝ) : EReal) - f x) := by
      rw [TauCeti.weakDualPairing_flip_apply, TauCeti.weakDualPairing_flip_apply]
      have hadd : (u' + x') x = u' x + x' x := rfl
      rw [hadd]
      cases f x with
      | bot => simp
      | top =>
        rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        simp
      | coe s =>
        rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
        congr 1
        ring
    rw [hterm]
    exact add_le_add le_rfl hfy
  · have hle :
        fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') ≤
          ((-r : ℝ) : EReal) +
            fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip)
              (fun x : X ↦ f x + (((-x' x - r : ℝ)) : EReal)) u' := by
      refine TauCeti.fenchelConjugate_le ((TauCeti.weakDualPairing ℝ X).flip) fun x ↦ ?_
      have hfy := TauCeti.sub_le_fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip)
        (fun x : X ↦ f x + (((-x' x - r : ℝ)) : EReal)) x u'
      have hterm :
          (((TauCeti.weakDualPairing ℝ X).flip x (u' + x') : ℝ) : EReal) - f x =
            ((-r : ℝ) : EReal) +
              ((((TauCeti.weakDualPairing ℝ X).flip x u' : ℝ) : EReal) -
                (f x + (((-x' x - r : ℝ)) : EReal))) := by
        rw [TauCeti.weakDualPairing_flip_apply, TauCeti.weakDualPairing_flip_apply]
        have hadd : (u' + x') x = u' x + x' x := rfl
        rw [hadd]
        cases f x with
        | bot => simp
        | top =>
          rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
          simp
        | coe s =>
          rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]
          congr 1
          ring
      rw [hterm]
      exact add_le_add le_rfl hfy
    have hle' := add_le_add (le_rfl : (r : EReal) ≤ (r : EReal)) hle
    have hcancel :
        ∀ z : EReal, (r : EReal) + (((-r : ℝ) : EReal) + z) = z := by
      intro z
      cases z with
      | bot => simp
      | top => simp
      | coe t =>
        rw [← EReal.coe_add, ← EReal.coe_add]
        congr 1
        ring
    rwa [hcancel] at hle'

/-- Effective-domain shift formula for the conjugate under affine perturbation:
$\mathrm{dom}(f - x' - r)^\star = \mathrm{dom}\,f^\star - \{x'\}$. -/
theorem effectiveDomain_fenchelConjugate_sub_affine (f : X → EReal)
    (x' : WeakDual ℝ X) (r : ℝ) :
    effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip)
      (fun x : X ↦ f x + (((-x' x - r : ℝ)) : EReal))) =
      effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) - {x'} := by
  ext u'
  rw [mem_effectiveDomain_iff, mem_sub_singleton_iff, mem_effectiveDomain_iff,
    fenchelConjugate_sub_affine, ne_eq, ne_eq, ereal_coe_add_eq_top_iff]

/-- Epigraph shift formula for the conjugate under affine perturbation:
$\mathrm{epi}(f - x' - r)^\star = \mathrm{epi}\,f^\star - \{(x', -r)\}$. -/
theorem epigraph_fenchelConjugate_sub_affine (f : X → EReal)
    (x' : WeakDual ℝ X) (r : ℝ) :
    epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip)
      (fun x : X ↦ f x + (((-x' x - r : ℝ)) : EReal))) =
      epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) - {(x', -r)} := by
  ext ⟨u', s⟩
  rw [mem_epigraph_iff, fenchelConjugate_sub_affine, ereal_coe_add_le_coe_iff,
    mem_sub_singleton_iff]
  change fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') ≤ ((s - r : ℝ) : EReal) ↔
    (u' + x', s + -r) ∈ epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f)
  rw [mem_epigraph_iff, sub_eq_add_neg]

/-- The affine-perturbed primal Farkas statement at
$(x', r) \in \mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$: every feasible
$x \in C \cap \mathbb{A}^{-1}(D)$ satisfies $\langle x', x\rangle + r \le f(x)$. -/
def StableFarkasPrimalAt (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal)
    (x' : WeakDual ℝ X) (r : ℝ) : Prop :=
  ∀ x ∈ C ∩ A ⁻¹' D, ((x' x + r : ℝ) : EReal) ≤ f x

/-- Definitional unfolding of `StableFarkasPrimalAt`. -/
theorem stableFarkasPrimalAt_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal)
    (x' : WeakDual ℝ X) (r : ℝ) :
    StableFarkasPrimalAt A C D f x' r =
      (∀ x ∈ C ∩ A ⁻¹' D, ((x' x + r : ℝ) : EReal) ≤ f x) := by rfl

@[simp, grind =]
theorem stableFarkasPrimalAt_iff {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    {x' : WeakDual ℝ X} {r : ℝ} :
    StableFarkasPrimalAt A C D f x' r ↔
      ∀ x ∈ C ∩ A ⁻¹' D, ((x' x + r : ℝ) : EReal) ≤ f x := by rfl

/-- The affine-perturbed dual Farkas certificate at $(x', r) \in
\mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$: there exist
$u' \in \mathrm{dom}\,f^\star - \{x'\}$, $v' \in \beta(C)$, and $\lambda \in \beta(D)$ satisfying
$u' + v' = -\mathbb{A}^\#\lambda$ and
$f^\star(u' + x') + \sigma_C(v') + \sigma_D(\lambda) \le -r$. -/
def StableFarkasDualAt (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal)
    (x' : WeakDual ℝ X) (r : ℝ) : Prop :=
  ∃ u' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) - {x'},
  ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
  ∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) D,
    u' + v' = -A.weakDualMap y' ∧
    fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') +
      supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
      supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≤ ((-r : ℝ) : EReal)

/-- Definitional unfolding of `StableFarkasDualAt`. -/
theorem stableFarkasDualAt_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal)
    (x' : WeakDual ℝ X) (r : ℝ) :
    StableFarkasDualAt A C D f x' r =
      (∃ u' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) - {x'},
       ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
       ∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) D,
         u' + v' = -A.weakDualMap y' ∧
         fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') +
           supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
           supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≤ ((-r : ℝ) : EReal)) := by rfl

@[simp, grind =]
theorem stableFarkasDualAt_iff {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    {x' : WeakDual ℝ X} {r : ℝ} :
    StableFarkasDualAt A C D f x' r ↔
      ∃ u' : WeakDual ℝ X,
        u' + x' ∈ effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) ∧
        ∃ v' ∈ barrierCone ((TauCeti.weakDualPairing ℝ X).flip) C,
        ∃ y' ∈ barrierCone ((TauCeti.weakDualPairing ℝ Y).flip) D,
          u' + v' = -A.weakDualMap y' ∧
          fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') +
            supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
            supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≤ ((-r : ℝ) : EReal) := by
  rw [stableFarkasDualAt_def]
  refine exists_congr fun u' ↦ ?_
  rw [mem_sub_singleton_iff]

private lemma farkasPrimal_sub_affine_iff (A : X →L[ℝ] Y) (C : Set X) (D : Set Y)
    (f : X → EReal) (x' : WeakDual ℝ X) (r : ℝ) :
    FarkasPrimal A C D (fun x : X ↦ f x + (((-x' x - r : ℝ)) : EReal)) ↔
      StableFarkasPrimalAt A C D f x' r := by
  rw [farkasPrimal_iff, stableFarkasPrimalAt_iff]
  refine forall₂_congr fun x _ ↦ ?_
  have hneg : (-x' x - r : ℝ) = -(x' x + r) := by ring
  rw [hneg]
  exact ereal_zero_le_add_coe_iff (x' x + r) (f x)

private lemma farkasDual_sub_affine_iff (A : X →L[ℝ] Y) (C : Set X) (D : Set Y)
    (f : X → EReal) (x' : WeakDual ℝ X) (r : ℝ) :
    FarkasDual A C D (fun x : X ↦ f x + (((-x' x - r : ℝ)) : EReal)) ↔
      StableFarkasDualAt A C D f x' r := by
  rw [farkasDual_def, stableFarkasDualAt_def, effectiveDomain_fenchelConjugate_sub_affine]
  refine exists_congr fun u' ↦ and_congr_right fun _ ↦
    exists_congr fun v' ↦ and_congr_right fun _ ↦
    exists_congr fun y' ↦ and_congr_right fun _ ↦ ?_
  rw [fenchelConjugate_sub_affine, ereal_coe_add_assoc, ereal_coe_add_le_zero_iff, and_comm]

/-- For any function $f : X \to \overline{\mathbb{R}}$ avoiding $-\infty$, the dual certificate
`StableFarkasDualAt A C D f x' r` unconditionally implies `StableFarkasPrimalAt A C D f x' r`. -/
theorem stableFarkasDualAt_imp_stableFarkasPrimalAt
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) {x' : WeakDual ℝ X} {r : ℝ}
    (hdual : StableFarkasDualAt A C D f x' r) :
    StableFarkasPrimalAt A C D f x' r := by
  rw [stableFarkasDualAt_iff] at hdual
  rcases hdual with ⟨u', hu'_dom, v', hv'_barr, y', hy'_barr, huv_eq, hsum_le⟩
  rw [stableFarkasPrimalAt_iff]
  rintro x ⟨hxC, hxD⟩
  by_cases hfx_top : f x = ⊤
  · rw [hfx_top]
    exact le_top
  · rw [mem_effectiveDomain_iff] at hu'_dom
    rw [mem_barrierCone_iff] at hv'_barr hy'_barr
    have hu'_bot : fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot ((TauCeti.weakDualPairing ℝ X).flip) hfx_top (u' + x')
    have hv'_bot : supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' ≠ ⊥ :=
      supportFun_ne_bot_of_nonempty ((TauCeti.weakDualPairing ℝ X).flip) ⟨x, hxC⟩ v'
    have hy'_bot : supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y' ≠ ⊥ :=
      supportFun_ne_bot_of_nonempty ((TauCeti.weakDualPairing ℝ Y).flip) ⟨A x, hxD⟩ y'
    have hfy : (u' + x') x ≤
        (f x).toReal + (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' +
          x')).toReal := by
      have h := TauCeti.le_toReal_add_toReal_fenchelConjugate
        ((TauCeti.weakDualPairing ℝ X).flip) hfx_top hu'_dom
      rwa [TauCeti.weakDualPairing_flip_apply] at h
    have hvx : v' x ≤ (supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v').toReal := by
      have h := le_supportFun ((TauCeti.weakDualPairing ℝ X).flip) hxC v'
      rw [TauCeti.weakDualPairing_flip_apply, ← EReal.coe_toReal hv'_barr hv'_bot] at h
      exact EReal.coe_le_coe_iff.mp h
    have hyAx : y' (A x) ≤ (supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y').toReal := by
      have h := le_supportFun ((TauCeti.weakDualPairing ℝ Y).flip) hxD y'
      rw [TauCeti.weakDualPairing_flip_apply, ← EReal.coe_toReal hy'_barr hy'_bot] at h
      exact EReal.coe_le_coe_iff.mp h
    have hsum_real :
        (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x')).toReal +
          (supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v').toReal +
          (supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y').toReal ≤ -r := by
      rw [← EReal.coe_toReal hu'_dom hu'_bot, ← EReal.coe_toReal hv'_barr hv'_bot,
        ← EReal.coe_toReal hy'_barr hy'_bot, ← EReal.coe_add, ← EReal.coe_add] at hsum_le
      exact EReal.coe_le_coe_iff.mp hsum_le
    have hcancel : u' x + v' x + y' (A x) = 0 := by
      have happ := congr_arg (fun w' : WeakDual ℝ X ↦ w' x) huv_eq
      have h1 : (u' + v') x = u' x + v' x := rfl
      have h2 : (-A.weakDualMap y') x = -(A.weakDualMap y' x) := rfl
      rw [h1, h2, ContinuousLinearMap.weakDualMap_apply] at happ
      linarith
    have hu'x' : (u' + x') x = u' x + x' x := rfl
    rw [hu'x'] at hfy
    rw [← EReal.coe_toReal hfx_top (hf_bot x)]
    exact EReal.coe_le_coe_iff.mpr (by linarith)

section LocallyConvex

variable [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

/-- Pointwise dual closedness-regarding characterization of the affine-perturbed Farkas equivalence
at a fixed pair $(x', r) \in \mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$. -/
theorem stableFarkas_at_iff_isClosedRegarding
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hfeas : (C ∩ A ⁻¹' D ∩ effectiveDomain f).Nonempty)
    (x' : WeakDual ℝ X) (r : ℝ) :
    (StableFarkasPrimalAt A C D f x' r ↔ StableFarkasDualAt A C D f x' r) ↔
      (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
        dualConeK A C D).IsClosedRegarding
        {(x', -r)} := by
  let g : X → EReal := fun x ↦ f x + (((-x' x - r : ℝ)) : EReal)
  have hg : InGamma g := hf.sub_affine x' r
  have hdom_eq : effectiveDomain g = effectiveDomain f := by
    ext x
    rw [mem_effectiveDomain_iff, mem_effectiveDomain_iff]
    dsimp only [g]
    rw [add_comm, ne_eq, ne_eq, ereal_coe_add_eq_top_iff]
  have hfeas_g : (C ∩ A ⁻¹' D ∩ effectiveDomain g).Nonempty := by
    rwa [hdom_eq]
  have hth3 :=
    farkasPrimal_iff_farkasDual_iff_dualConeK hg hCconv hCcl hDconv hDcl hfeas_g
  rw [farkasPrimal_sub_affine_iff, farkasDual_sub_affine_iff,
    epigraph_fenchelConjugate_sub_affine] at hth3
  have hshift :
      (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) - {(x', -r)}) +
        dualConeK A C D =
        ({-(x', -r)} : Set (WeakDual ℝ X × ℝ)) +
          (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
            dualConeK A C D) := by
    rw [sub_eq_add_neg, Set.neg_singleton, add_comm _ {-(x', -r)}, add_assoc]
  rw [hshift] at hth3
  exact hth3.trans (Set.isClosedRegarding_neg_singleton_add_zero_iff (a := (x', -r))
    (U := epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) + dualConeK A C D))

/-- **Characterization of the stable Farkas lemma.** Let $f \in \Gamma(X)$, and let
$C \subseteq X$ and $D \subseteq Y$ be closed convex sets satisfying
$C \cap \mathbb{A}^{-1}(D) \cap \mathrm{dom}\,f \neq \emptyset$. Then the affine-perturbed primal
and dual Farkas statements are equivalent for every $(x', r) \in
\mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$ if and only if
$\mathrm{epi}\,f^\star + K$ is weak$^\star$-closed. -/
theorem stableFarkas_iff_isClosed_epigraph_add_dualConeK
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hfeas : (C ∩ A ⁻¹' D ∩ effectiveDomain f).Nonempty) :
    (∀ (x' : WeakDual ℝ X) (r : ℝ),
      (StableFarkasPrimalAt A C D f x' r ↔ StableFarkasDualAt A C D f x' r)) ↔
      IsClosed (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
        dualConeK A C D) := by
  let U : Set (WeakDual ℝ X × ℝ) :=
    epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) + dualConeK A C D
  have hpt :
      (∀ (x' : WeakDual ℝ X) (r : ℝ),
        (StableFarkasPrimalAt A C D f x' r ↔ StableFarkasDualAt A C D f x' r)) ↔
      (∀ (x' : WeakDual ℝ X) (r : ℝ), U.IsClosedRegarding {(x', -r)}) :=
    forall₂_congr fun x' r ↦
      stableFarkas_at_iff_isClosedRegarding hf hCconv hCcl hDconv hDcl hfeas x' r
  rw [hpt, Set.isClosed_iff_isClosedRegarding_univ, Set.isClosedRegarding_iff_forall_singleton]
  constructor
  · rintro hall ⟨x', s⟩ _
    simpa [neg_neg] using hall x' (-s)
  · intro hall x' r
    exact hall (x', -r) trivial

/-- **Stable strong Farkas characterization for closed convex cones.** When $C = X$ and
$Q \subseteq Y$ is a closed convex cone with $\mathbb{A}^{-1}(Q) \cap \mathrm{dom}\,f \neq
\emptyset$, the uniform affine-perturbed Farkas equivalence holds across all
$(x', r) \in \mathrm{WeakDual}\,\mathbb{R}\,X \times \mathbb{R}$ if and only if
$\mathrm{epi}\,f^\star + \mathbb{A}^\#(Q^-) \times \{0\}$ is weak$^\star$-closed. -/
theorem stableFarkas_convexCone_iff_isClosed
    {A : X →L[ℝ] Y} {f : X → EReal}
    (hf : InGamma f) (Q : ConvexCone ℝ Y) (hQcl : IsClosed (Q : Set Y))
    (hfeas : (A ⁻¹' (Q : Set Y) ∩ effectiveDomain f).Nonempty) :
    (∀ (x' : WeakDual ℝ X) (r : ℝ),
      ((∀ x : X, A x ∈ Q → ((x' x + r : ℝ) : EReal) ≤ f x) ↔
        (∃ y' ∈ negDualCone (Q : Set Y),
          fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (x' - A.weakDualMap y') ≤
            ((-r : ℝ) : EReal)))) ↔
      IsClosed (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
        (A.weakDualMap '' negDualCone (Q : Set Y)) ×ˢ {(0 : ℝ)}) := by
  obtain ⟨x₀, hx₀Q, hx₀f⟩ := hfeas
  have hQne : (Q : Set Y).Nonempty := ⟨A x₀, hx₀Q⟩
  have hfeas_univ : ((Set.univ : Set X) ∩ A ⁻¹' (Q : Set Y) ∩ effectiveDomain f).Nonempty :=
    ⟨x₀, ⟨trivial, hx₀Q⟩, hx₀f⟩
  have hprop2 := stableFarkas_iff_isClosed_epigraph_add_dualConeK
    (A := A) (C := (Set.univ : Set X)) (D := (Q : Set Y))
    hf convex_univ isClosed_univ Q.convex hQcl hfeas_univ
  have hset_eq :
      epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
        dualConeK A (Set.univ : Set X) (Q : Set Y) =
      epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
        (A.weakDualMap '' negDualCone (Q : Set Y)) ×ˢ {(0 : ℝ)} := by
    rw [dualConeK_convexCone_eq A (Set.univ : Set X) Q hQne, epigraph_supportFun_univ,
      ← add_assoc, epigraph_add_zero_prod_Ici]
  have hpt :
      ∀ (x' : WeakDual ℝ X) (r : ℝ),
        (StableFarkasPrimalAt A (Set.univ : Set X) (Q : Set Y) f x' r ↔
          StableFarkasDualAt A (Set.univ : Set X) (Q : Set Y) f x' r) ↔
        ((∀ x : X, A x ∈ Q → ((x' x + r : ℝ) : EReal) ≤ f x) ↔
          (∃ y' ∈ negDualCone (Q : Set Y),
            fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (x' - A.weakDualMap y') ≤
              ((-r : ℝ) : EReal))) := by
    intro x' r
    have hP : StableFarkasPrimalAt A (Set.univ : Set X) (Q : Set Y) f x' r ↔
        ∀ x : X, A x ∈ Q → ((x' x + r : ℝ) : EReal) ≤ f x := by
      rw [stableFarkasPrimalAt_iff]
      constructor
      · intro h x hxQ
        exact h x ⟨trivial, hxQ⟩
      · rintro h x ⟨_, hxQ⟩
        exact h x hxQ
    have hD : StableFarkasDualAt A (Set.univ : Set X) (Q : Set Y) f x' r ↔
        ∃ y' ∈ negDualCone (Q : Set Y),
          fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (x' - A.weakDualMap y') ≤
            ((-r : ℝ) : EReal) := by
      rw [stableFarkasDualAt_iff, barrierCone_univ_eq_singleton_zero,
        supportFun_univ_eq_charIndicator_zero, barrierCone_convexCone_eq_negDualCone Q hQne,
        supportFun_convexCone_eq_charIndicator_negDualCone Q hQne]
      constructor
      · rintro ⟨u', _, v', hv', y', hy', huv, hle⟩
        rw [Set.mem_singleton_iff] at hv'
        subst hv'
        rw [add_zero] at huv
        subst huv
        rw [charIndicator_of_mem (Set.mem_singleton 0), charIndicator_of_mem hy',
          add_zero, add_zero, neg_add_eq_sub] at hle
        exact ⟨y', hy', hle⟩
      · rintro ⟨y', hy', hle⟩
        have hdom : -A.weakDualMap y' + x' ∈
            effectiveDomain (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) := by
          rw [mem_effectiveDomain_iff, neg_add_eq_sub]
          exact ne_of_lt (hle.trans_lt (EReal.coe_lt_top (-r)))
        refine ⟨-A.weakDualMap y', hdom, 0, Set.mem_singleton 0, y', hy', by simp, ?_⟩
        rw [charIndicator_of_mem (Set.mem_singleton 0), charIndicator_of_mem hy',
          add_zero, add_zero, neg_add_eq_sub]
        exact hle
    rw [hP, hD]
  rw [hset_eq] at hprop2
  exact (forall₂_congr hpt).symm.trans hprop2

end LocallyConvex

end StableFarkas

/-! ### Counterexample to the literal separately-quantified statement of stable Farkas -/

section Counterexample

private lemma convex_parabolaEpigraph :
    Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change (a * p₁.1 + b * p₂.1) ^ 2 ≤ a * p₁.2 + b * p₂.2
  have hp₁' : p₁.1 ^ 2 ≤ p₁.2 := hp₁
  have hp₂' : p₂.1 ^ 2 ≤ p₂.2 := hp₂
  have hid : a * p₁.1 ^ 2 + b * p₂.1 ^ 2 - (a * p₁.1 + b * p₂.1) ^ 2 =
      a * b * (p₁.1 - p₂.1) ^ 2 := by
    linear_combination (a * p₁.1 ^ 2 + b * p₂.1 ^ 2) * hab.symm
  have hsq : 0 ≤ a * b * (p₁.1 - p₂.1) ^ 2 := by positivity
  have ha₁ : a * p₁.1 ^ 2 ≤ a * p₁.2 := mul_le_mul_of_nonneg_left hp₁' ha
  have hb₂ : b * p₂.1 ^ 2 ≤ b * p₂.2 := mul_le_mul_of_nonneg_left hp₂' hb
  linarith

private lemma convex_horizontalAxis :
    Convex ℝ {p : ℝ × ℝ | p.2 = 0} := by
  intro p₁ hp₁ p₂ hp₂ a b _ _ _
  have hp₁' : p₁.2 = 0 := hp₁
  have hp₂' : p₂.2 = 0 := hp₂
  change a * p₁.2 + b * p₂.2 = 0
  rw [hp₁', hp₂']
  ring

private lemma parabolaEpigraph_inter_horizontalAxis :
    {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} ∩
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) ⁻¹' {p : ℝ × ℝ | p.2 = 0} = {((0 : ℝ), (0 : ℝ))} := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ContinuousLinearMap.id_apply, Set.mem_preimage,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hxy, rfl⟩
    refine ⟨?_, rfl⟩
    nlinarith [sq_nonneg x]
  · rintro ⟨rfl, rfl⟩
    simp

/-- **Counterexample to the literal separately-quantified reading of stable Farkas.** On the
locally convex space $X = Y = \mathbb{R} \times \mathbb{R}$ with $\mathbb{A} = \mathrm{id}$, closed
convex parabola epigraph $C = \{(x, y) \mid x^2 \le y\}$, closed subspace
$D = \{(x, y) \mid y = 0\}$, and $f \equiv 0 \in \Gamma(X)$, all standing and local hypotheses of
the stable Farkas characterization hold and the separately-quantified equivalence
$(\forall x'\,r,\; \text{primal}) \iff (\forall x'\,r,\; \text{dual})$ holds, yet
$\mathrm{epi}\,f^\star + K$ is not weak$^\star$-closed. -/
theorem exists_counterexample_prop2_separate_quantifiers :
    ∃ (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (C D : Set (ℝ × ℝ)) (f : (ℝ × ℝ) → EReal),
      InGamma f ∧
      C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧
      D.Nonempty ∧ Convex ℝ D ∧ IsClosed D ∧
      (C ∩ A ⁻¹' D ∩ effectiveDomain f).Nonempty ∧
      ¬ IsClosed (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) f) +
        dualConeK A C D) ∧
      ((∀ (x' : WeakDual ℝ (ℝ × ℝ)) (r : ℝ), StableFarkasPrimalAt A C D f x' r) ↔
        (∀ (x' : WeakDual ℝ (ℝ × ℝ)) (r : ℝ), StableFarkasDualAt A C D f x' r)) := by
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.id ℝ (ℝ × ℝ)
  let C : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2}
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = 0}
  let f : (ℝ × ℝ) → EReal := fun _ ↦ (0 : EReal)
  have hf_eq : f = fun x : ℝ × ℝ ↦ (((0 : WeakDual ℝ (ℝ × ℝ)) x + 0 : ℝ) : EReal) := by
    ext x
    have h0 : (0 : WeakDual ℝ (ℝ × ℝ)) x = 0 := rfl
    rw [h0, add_zero]
    rfl
  have hf : InGamma f := by
    rw [hf_eq]
    exact inGamma_affine 0 0
  have hCne : C.Nonempty := ⟨(0, 0), by simp [C]⟩
  have hCconv : Convex ℝ C := convex_parabolaEpigraph
  have hCcl : IsClosed C := isClosed_le (continuous_fst.pow 2) continuous_snd
  have hDne : D.Nonempty := ⟨(0, 0), rfl⟩
  have hDconv : Convex ℝ D := convex_horizontalAxis
  have hDcl : IsClosed D := isClosed_eq continuous_snd continuous_const
  have hfeas : (C ∩ A ⁻¹' D ∩ effectiveDomain f).Nonempty :=
    ⟨(0, 0), ⟨by simp [C], by simp [A, D]⟩, by simp [f]⟩
  refine ⟨A, C, D, f, hf, hCne, hCconv, hCcl, hDne, hDconv, hDcl, hfeas, ?_, ?_⟩
  · intro hcl
    have hf_char : f = charIndicator (Set.univ : Set (ℝ × ℝ)) := by
      ext p
      simp [f]
    have hepi_f :
        epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) f) +
          dualConeK A C D =
          dualConeK A C D := by
      rw [hf_char, fenchelConjugate_charIndicator, epigraph_supportFun_univ,
        dualConeK_eq_epigraph_add_dualSetLambda, ← add_assoc, zero_prod_Ici_add_epigraph]
    rw [hepi_f] at hcl
    let e₁' : WeakDual ℝ (ℝ × ℝ) := StrongDual.toWeakDual (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have he₁'_cl : (e₁', (0 : ℝ)) ∈ closure (dualConeK A C D) := by
      rw [← epigraph_supportFun_inter_preimage_eq_closure_dualConeK (A := A)
        hCconv hCcl hDconv hDcl ⟨(0, 0), by simp [C], by simp [A, D]⟩]
      rw [parabolaEpigraph_inter_horizontalAxis, mem_epigraph_iff, supportFun_le_iff]
      intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      rw [TauCeti.weakDualPairing_flip_apply]
      have h0 : e₁' (0, 0) = 0 := rfl
      simp [h0]
    have he₁'_mem : (e₁', (0 : ℝ)) ∈ dualConeK A C D := hcl.closure_eq ▸ he₁'_cl
    rw [dualConeK_def] at he₁'_mem
    rcases he₁'_mem with ⟨⟨w', ry⟩, hw'ry, ⟨v', rv⟩, hv'rv, hsum⟩
    rw [mem_dualSetLambda_iff] at hw'ry
    rcases hw'ry with ⟨y', rfl : w' = A.weakDualMap y', hry⟩
    rw [mem_epigraph_iff] at hv'rv
    have hfst : A.weakDualMap y' + v' = e₁' := congr_arg Prod.fst hsum
    have hsnd : ry + rv = 0 := congr_arg Prod.snd hsum
    have hry_nonneg : 0 ≤ ry := by
      have h0D : ((0 : ℝ), (0 : ℝ)) ∈ D := rfl
      have hle := le_supportFun ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) h0D y'
      rw [TauCeti.weakDualPairing_flip_apply, hry] at hle
      have hy0 : y' (0, 0) = 0 := map_zero y'
      rw [hy0] at hle
      exact EReal.coe_le_coe_iff.mp hle
    have hy10 : y' (1, 0) = 0 := by
      by_contra hne
      let t : ℝ := (ry + 1) / y' (1, 0)
      have htD : (t, (0 : ℝ)) ∈ D := rfl
      have hle := le_supportFun ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) htD y'
      rw [TauCeti.weakDualPairing_flip_apply, hry] at hle
      have hsmul : ((t, (0 : ℝ)) : ℝ × ℝ) = t • ((1 : ℝ), (0 : ℝ)) := by
        ext <;> simp
      have heval : y' (t, 0) = ry + 1 := by
        rw [hsmul, map_smul, smul_eq_mul]
        exact div_mul_cancel₀ (ry + 1) hne
      rw [heval] at hle
      linarith [EReal.coe_le_coe_iff.mp hle]
    have hv10 : v' (1, 0) = 1 := by
      have happ := congr_arg (fun u' : WeakDual ℝ (ℝ × ℝ) ↦ u' (1, 0)) hfst
      have hadd : (A.weakDualMap y' + v') (1, 0) = A.weakDualMap y' (1, 0) + v' (1, 0) := rfl
      have he1 : e₁' (1, 0) = 1 := rfl
      rw [hadd, ContinuousLinearMap.weakDualMap_apply, he1] at happ
      change y' (1, 0) + v' (1, 0) = 1 at happ
      linarith
    let b : ℝ := v' (0, 1)
    let d : ℝ := |b| + 2
    have hd_pos : 0 < d := by positivity
    let t : ℝ := d⁻¹
    have htC : (t, t ^ 2) ∈ C := by
      change t ^ 2 ≤ t ^ 2
      exact le_rfl
    have hleC := (le_supportFun ((TauCeti.weakDualPairing ℝ (ℝ × ℝ)).flip) htC v').trans hv'rv
    rw [TauCeti.weakDualPairing_flip_apply] at hleC
    have hdecomp : ((t, t ^ 2) : ℝ × ℝ) =
        t • ((1 : ℝ), (0 : ℝ)) + (t ^ 2) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hv_eval : v' (t, t ^ 2) = t + t ^ 2 * b := by
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hv10, mul_one]
    have hv_le_rv : t + t ^ 2 * b ≤ rv := by
      rw [← hv_eval]
      exact EReal.coe_le_coe_iff.mp hleC
    have hv_nonpos : t + t ^ 2 * b ≤ 0 := by linarith
    have hmul_nonpos : d ^ 2 * (t + t ^ 2 * b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hv_nonpos
    have hmul_eq : d ^ 2 * (t + t ^ 2 * b) = d + b := by
      dsimp only [t]
      field_simp [hd_pos.ne']
    rw [hmul_eq] at hmul_nonpos
    linarith [neg_abs_le b]
  · have hnot_primal : ¬ StableFarkasPrimalAt A C D f 0 1 := by
      rw [stableFarkasPrimalAt_iff]
      intro hall
      have h00 : ((0 : ℝ), (0 : ℝ)) ∈ C ∩ A ⁻¹' D := ⟨by simp [C], rfl⟩
      have hbad := hall (0, 0) h00
      have h0app : (0 : WeakDual ℝ (ℝ × ℝ)) (0, 0) = 0 := rfl
      rw [h0app, zero_add] at hbad
      change ((1 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) at hbad
      linarith [EReal.coe_le_coe_iff.mp hbad]
    constructor
    · intro hall
      exact absurd (hall 0 1) hnot_primal
    · intro hall
      exact absurd (stableFarkasDualAt_imp_stableFarkasPrimalAt hf.ne_bot (hall 0 1)) hnot_primal

end Counterexample

end Papers.arxiv_2503_04226
