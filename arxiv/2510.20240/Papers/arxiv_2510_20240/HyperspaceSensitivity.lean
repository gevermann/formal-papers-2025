module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Álvarez, Antoni López-Martínez,
   "Li-Yorke chaos on fuzzy dynamical systems", arXiv:2510.20240 (v2),
   https://arxiv.org/abs/2510.20240v2, DOI: https://doi.org/10.1016/j.ins.2026.123527. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Perfect
public import Papers.arxiv_2510_20240.Defs
public import Papers.arxiv_2510_20240.Hyperspace

/-!
# Product Proximality and Sensitivity on Base and Compact Hyperspace Systems

This module formalizes the base-space and compact-hyperspace ($\mathcal{K}(X)$) theory of
Section 4 of *Li-Yorke chaos on fuzzy dynamical systems* by
Illych Álvarez and Antoni López-Martínez (`arXiv:2510.20240v2`):
1. **$N$-fold direct product systems and proximality**: `prodIterMap`, `dist_pi_fin_eq_sup'`,
   proximal pairs and dense proximal relations, finite-tuple compact sets and perturbation nets on
   `NonemptyCompacts X`, and transfer of dense proximal relations across $N$-fold direct products
   from $(X, f)$ to $(\mathcal{K}(X), \overline{f})$.
2. **Sensitivity, collective sensitivity, and strong sensitivity**: explicit-modulus and
   existential predicates, infinite-occurrence sensitivity for continuous maps, absence of isolated
   points (`IsSensitive.perfectSpace`), the hierarchy `strong → collective → sensitive`, the
   Wang–Wei–Campbell equivalence between sensitivity of $\overline{f}$ and collective sensitivity of
   $f$, and the Sharma–Nagar transfer theorems.

## Main declarations

- **Product systems and proximality**: `prodIterMap`, `iterate_prodIterMap_apply`,
  `dist_pi_fin_eq_sup'`, `IsProximalPair`, `isProximalPair_iff_frequently`, `proximalRel`,
  `HasDenseProximalRelation`, `hasDenseProximalRelation_iff_forall_pos`,
  `hasDenseProximalRelation_prodIterMap_one_iff`, `finiteTupleCompact`,
  `exists_nat_forall_ge_finite_net_nonemptyCompacts`,
  `hasDenseProximalRelation_prodIterMap_hyperMap`.
- **Sensitivity hierarchy and hyperspace equivalences**: `IsSensitiveWith`, `IsSensitive`,
  `isSensitiveWith_iff_frequently`, `isSensitive_iff_frequently`, `IsSensitive.perfectSpace`,
  `IsCollectivelySensitiveWith`, `IsCollectivelySensitive`, `IsStronglySensitiveWith`,
  `IsStronglySensitive`, `IsStronglySensitive.isCollectivelySensitive`,
  `IsCollectivelySensitive.isSensitive`, `IsSensitive.of_hyperMap`,
  `isSensitive_hyperMap_iff_isCollectivelySensitive`, `isStronglySensitive_hyperMap_iff`.

## Source correspondence

Corresponds to `arXiv:2510.20240v2`
(`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`):
- Section 4 (`\label{Sec_4:sensitivity}`, lines 1081–1090): `prodIterMap`,
  `iterate_prodIterMap_apply`, `dist_pi_fin_eq_sup'`.
- Subsection 4.1 (`\label{SubSec_4.1:proximality}`, `\label{The:proximality}` part (a),
  lines 1091–1143): `IsProximalPair`, `proximalRel`, `HasDenseProximalRelation`,
  `exists_nat_forall_ge_finite_net_nonemptyCompacts`,
  `hasDenseProximalRelation_prodIterMap_hyperMap`.
- Subsection 4.2 (`\label{SubSec_4.2:sensitivity}`, `\label{The:sensitivity}` base-to-hyperspace
  parts (a)(i)↔(ii), (b), (c)(i)↔(ii), lines 1201–1290): `IsSensitive`, `IsCollectivelySensitive`,
  `IsStronglySensitive`, `IsStronglySensitive.isCollectivelySensitive`,
  `IsCollectivelySensitive.isSensitive`, `IsSensitive.of_hyperMap`,
  `isSensitive_hyperMap_iff_isCollectivelySensitive`, `isStronglySensitive_hyperMap_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2510_20240

section ProductAndProximality

section TopologicalProduct

/-- The $N$-fold direct product continuous map $f_{(N)} : X^N \to X^N$ acting coordinatewise by
`x ↦ fun i ↦ f (x i)`. -/
def prodIterMap (N : ℕ) {X : Type*} [TopologicalSpace X] (f : C(X, X)) :
    C(Fin N → X, Fin N → X) :=
  ⟨fun x i ↦ f (x i), by fun_prop⟩
lemma prodIterMap_def (N : ℕ) {X : Type*} [TopologicalSpace X] (f : C(X, X)) :
    prodIterMap N f = ⟨fun x i ↦ f (x i), by fun_prop⟩ := rfl
@[simp, grind =] lemma prodIterMap_apply (N : ℕ) {X : Type*} [TopologicalSpace X] (f : C(X, X))
    (x : Fin N → X) (i : Fin N) : prodIterMap N f x i = f (x i) := rfl
@[simp, grind =] lemma iterate_prodIterMap_apply (N : ℕ) {X : Type*} [TopologicalSpace X]
    (f : C(X, X)) (n : ℕ) (x : Fin N → X) (i : Fin N) :
    (⇑(prodIterMap N f))^[n] x i = (⇑f)^[n] (x i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', prodIterMap_apply, ih, Function.iterate_succ_apply']

variable {X : Type*} [TopologicalSpace X]

/-- The nonempty compact subset $\{x_0, \dots, x_{M-1}\} \in \mathcal{K}(X)$ formed by the range of
an $M$-tuple `x : Fin M → X` with $1 \le M$. -/
def finiteTupleCompact {M : ℕ} (hM : 1 ≤ M) (x : Fin M → X) : NonemptyCompacts X where
  carrier := Set.range x
  isCompact' := isCompact_range continuous_of_discreteTopology
  nonempty' := ⟨x ⟨0, hM⟩, ⟨⟨0, hM⟩, rfl⟩⟩
lemma finiteTupleCompact_def {M : ℕ} (hM : 1 ≤ M) (x : Fin M → X) :
    finiteTupleCompact hM x = ⟨⟨Set.range x, isCompact_range continuous_of_discreteTopology⟩,
      ⟨x ⟨0, hM⟩, ⟨⟨0, hM⟩, rfl⟩⟩⟩ := rfl
@[simp, grind =] lemma coe_finiteTupleCompact {M : ℕ} (hM : 1 ≤ M) (x : Fin M → X) :
    ((finiteTupleCompact hM x : NonemptyCompacts X) : Set X) = Set.range x := rfl
@[simp, grind =] lemma mem_finiteTupleCompact_iff {M : ℕ} {hM : 1 ≤ M} {x : Fin M → X} {z : X} :
    z ∈ finiteTupleCompact hM x ↔ ∃ l : Fin M, x l = z := Iff.rfl
/-- `finiteTupleCompact hM x` equals the finite supremum of `singletonCompact (x l)`. -/
theorem finiteTupleCompact_eq_sup' {M : ℕ} (hM : 1 ≤ M) (x : Fin M → X) :
    finiteTupleCompact hM x =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
        (fun l ↦ singletonCompact (x l)) := by
  have hcoe : ∀ (s : Finset (Fin M)) (hs : s.Nonempty),
      ((s.sup' hs (fun l ↦ singletonCompact (x l)) : NonemptyCompacts X) : Set X) =
        ⋃ l ∈ s, ({x l} : Set X) := by
    intro s hs; classical
    induction hs using Finset.Nonempty.cons_induction with
    | singleton => simp [coe_singletonCompact]
    | cons a t _ hne ih =>
      rw [Finset.sup'_cons hne, NonemptyCompacts.coe_sup, coe_singletonCompact, ih]; ext y; simp
  apply SetLike.ext'
  rw [coe_finiteTupleCompact, hcoe Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)]
  ext z; simp
@[simp, grind =] lemma iterate_hyperMap_finiteTupleCompact (f : C(X, X)) (n : ℕ) {M : ℕ}
    (hM : 1 ≤ M) (x : Fin M → X) :
    (⇑(hyperMap f))^[n] (finiteTupleCompact hM x) =
      finiteTupleCompact hM (fun l ↦ (⇑f)^[n] (x l)) := by
  apply SetLike.ext'
  rw [coe_iterate_hyperMap_apply, coe_finiteTupleCompact, coe_finiteTupleCompact, ← Set.range_comp]
  rfl

end TopologicalProduct

section MetricProximality

variable {X : Type*} [MetricSpace X]

/-- On `Fin N → X` with $1 \le N$, Mathlib's product distance equals
$\max_{l \in \mathrm{Fin}\, N} \mathrm{dist}(x_l, y_l)$. -/
theorem dist_pi_fin_eq_sup' {N : ℕ} (hN : 1 ≤ N) (x y : Fin N → X) :
    dist x y = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
      (fun l ↦ dist (x l) (y l)) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun l _ ↦ dist_le_pi_dist x y l)
  refine (dist_pi_le_iff (dist_nonneg.trans
    (Finset.le_sup' (fun l : Fin N ↦ dist (x l) (y l)) (Finset.mem_univ ⟨0, hN⟩)))).mpr fun l ↦ ?_
  exact Finset.le_sup' (fun i : Fin N ↦ dist (x i) (y i)) (Finset.mem_univ l)

/-- Hausdorff distance between `finiteTupleCompact hM x` and `finiteTupleCompact hM y` is at most
the sup-distance `dist x y` in `Fin M → X`. -/
theorem dist_finiteTupleCompact_le {M : ℕ} (hM : 1 ≤ M) (x y : Fin M → X) :
    dist (finiteTupleCompact hM x) (finiteTupleCompact hM y) ≤ dist x y := by
  rw [finiteTupleCompact_eq_sup' hM x, finiteTupleCompact_eq_sup' hM y]
  refine (dist_finset_sup'_nonemptyCompacts_le Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
    (fun l ↦ singletonCompact (x l)) (fun l ↦ singletonCompact (y l))).trans ?_
  exact Finset.sup'_le _ _ fun l _ ↦ by rw [dist_singletonCompact]; exact dist_le_pi_dist x y l

/-- A pair $(x, y) \in X \times X$ is proximal for $f : X \to X$ if
$\liminf_{n \to \infty} \mathrm{dist}(f^n x, f^n y) = 0$. -/
def IsProximalPair (f : X → X) (x y : X) : Prop := proximalLimInf f x y = 0
lemma isProximalPair_def (f : X → X) (x y : X) :
    IsProximalPair f x y = (proximalLimInf f x y = 0) := rfl
@[simp, grind =] lemma isProximalPair_iff {f : X → X} {x y : X} :
    IsProximalPair f x y ↔ proximalLimInf f x y = 0 := Iff.rfl
/-- Every point forms a proximal pair with itself. -/
theorem IsProximalPair.refl (f : X → X) (x : X) : IsProximalPair f x x := proximalLimInf_self f x
/-- Symmetry of `IsProximalPair`. -/
theorem IsProximalPair.symm {f : X → X} {x y : X} (h : IsProximalPair f x y) :
    IsProximalPair f y x := by rw [isProximalPair_iff, proximalLimInf_comm]; exact h
/-- Metric characterization of `IsProximalPair f x y` via infinitely many close iterates. -/
theorem isProximalPair_iff_frequently {f : X → X} {x y : X} :
    IsProximalPair f x y ↔ ∀ δ > 0, ∃ᶠ n : ℕ in Filter.atTop, dist (f^[n] x) (f^[n] y) < δ :=
  proximalLimInf_eq_zero_iff
/-- The proximal relation $\mathrm{Prox}(f, d) = \{(x, y) \in X \times X \mid
\mathrm{IsProximalPair}\; f\; x\; y\}$. -/
def proximalRel (f : X → X) : Set (X × X) := {p : X × X | IsProximalPair f p.1 p.2}
lemma proximalRel_def (f : X → X) : proximalRel f = {p : X × X | IsProximalPair f p.1 p.2} := rfl
@[simp, grind =] lemma mem_proximalRel_iff {f : X → X} {p : X × X} :
    p ∈ proximalRel f ↔ IsProximalPair f p.1 p.2 := Iff.rfl
/-- A dynamical system $(X, f)$ has a dense proximal relation if `proximalRel f` is dense in
$X \times X$. -/
def HasDenseProximalRelation (f : X → X) : Prop := Dense (proximalRel f)
lemma hasDenseProximalRelation_def (f : X → X) :
    HasDenseProximalRelation f = Dense (proximalRel f) := rfl
@[simp, grind =] lemma hasDenseProximalRelation_iff {f : X → X} :
    HasDenseProximalRelation f ↔ Dense (proximalRel f) := Iff.rfl
/-- Metric characterization of `HasDenseProximalRelation f` on $X \times X$. -/
theorem hasDenseProximalRelation_iff_forall_pos {f : X → X} :
    HasDenseProximalRelation f ↔
      ∀ (x y : X), ∀ ε > 0, ∃ x' y' : X,
        max (dist x x') (dist y y') < ε ∧ IsProximalPair f x' y' := by
  rw [hasDenseProximalRelation_iff, Metric.dense_iff]
  refine ⟨fun h x y ε hε ↦ ?_, fun h ⟨x, y⟩ ε hε ↦ ?_⟩
  · obtain ⟨⟨x', y'⟩, hball, hprox⟩ := h (x, y) ε hε
    rw [Metric.mem_ball, Prod.dist_eq, dist_comm x' x, dist_comm y' y] at hball
    exact ⟨x', y', hball, hprox⟩
  · obtain ⟨x', y', hmax, hprox⟩ := h x y ε hε
    exact ⟨(x', y'), by rwa [Metric.mem_ball, Prod.dist_eq, dist_comm x' x, dist_comm y' y], hprox⟩
/-- `HasDenseProximalRelation (prodIterMap 1 f)` is equivalent to `HasDenseProximalRelation f`. -/
theorem hasDenseProximalRelation_prodIterMap_one_iff (f : C(X, X)) :
    HasDenseProximalRelation (prodIterMap 1 f) ↔ HasDenseProximalRelation f := by
  rw [hasDenseProximalRelation_iff_forall_pos, hasDenseProximalRelation_iff_forall_pos]
  have hdist : ∀ u v : Fin 1 → X, dist u v = dist (u 0) (v 0) := fun u v ↦ by
    rw [dist_pi_fin_eq_sup' le_rfl u v]; simp
  refine ⟨fun h x y ε hε ↦ ?_, fun h x y ε hε ↦ ?_⟩
  · obtain ⟨x', y', hmax, hprox⟩ := h (fun _ ↦ x) (fun _ ↦ y) ε hε
    rw [hdist, hdist] at hmax
    exact ⟨x' 0, y' 0, hmax, isProximalPair_iff_frequently.mpr fun δ hδ ↦
      (isProximalPair_iff_frequently.mp hprox δ hδ).mono fun n hn ↦ by simpa [hdist] using hn⟩
  · obtain ⟨x', y', hmax, hprox⟩ := h (x 0) (y 0) ε hε
    exact ⟨fun _ ↦ x', fun _ ↦ y', by simpa [hdist] using hmax,
      isProximalPair_iff_frequently.mpr fun δ hδ ↦
        (isProximalPair_iff_frequently.mp hprox δ hδ).mono fun n hn ↦ by simpa [hdist] using hn⟩

/-- Finite-net perturbation lemma on `NonemptyCompacts X`: for any $K \in \mathcal{K}(X)$ and
$\varepsilon > 0$, there exists $M_0 \ge 1$ such that for every $M \ge M_0$ (with $1 \le M$) there
is an $M$-tuple `x : Fin M → X` in $K$ whose $\varepsilon / 2$-perturbations approximate $K$ within
Hausdorff distance $< \varepsilon$. -/
theorem exists_nat_forall_ge_finite_net_nonemptyCompacts (K : NonemptyCompacts X) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ (M : ℕ) (hM : 1 ≤ M), M₀ ≤ M →
      ∃ x : Fin M → X, (∀ l, x l ∈ K) ∧
        ∀ x' : Fin M → X, (∀ l, dist (x l) (x' l) < ε / 2) →
          dist K (finiteTupleCompact hM x') < ε := by
  classical
  obtain ⟨T, hTcov⟩ := K.isCompact.elim_finite_subcover
    (fun z : K ↦ Metric.ball (z : X) (ε / 3)) (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (by positivity)⟩)
  have hT_ne : T.Nonempty := by
    rcases K.nonempty with ⟨z₀, hz₀⟩
    rcases Set.mem_iUnion₂.mp (hTcov hz₀) with ⟨z, hzT, -⟩; exact ⟨z, hzT⟩
  have hM₀ : 1 ≤ T.card := Finset.card_pos.mpr hT_ne
  let e : Fin T.card ≃ T := T.equivFin.symm
  refine ⟨T.card, hM₀, fun M hM hle ↦ ?_⟩
  let x : Fin M → X := fun l ↦
    if hl : l.1 < T.card then ((e ⟨l.1, hl⟩ : T) : K) else ((e ⟨0, hM₀⟩ : T) : K)
  have hxK : ∀ l : Fin M, x l ∈ K := fun l ↦ by
    dsimp only [x]; split_ifs with hl <;> exact ((e _ : T) : K).2
  refine ⟨x, hxK, fun x' hx' ↦ ?_⟩
  have hd_le : dist K (finiteTupleCompact hM x') ≤ 5 * ε / 6 := by
    refine (dist_nonemptyCompacts_le_iff K (finiteTupleCompact hM x') (by positivity)).mpr
      ⟨fun z hz ↦ ?_, ?_⟩
    · rcases Set.mem_iUnion₂.mp (hTcov hz) with ⟨w, hwT, hzw⟩
      let i₀ : Fin T.card := e.symm ⟨w, hwT⟩
      let l : Fin M := ⟨i₀.1, lt_of_lt_of_le i₀.2 hle⟩
      have hxl : x l = (w : X) := by
        dsimp only [x, l]; rw [dite_eq_left_of_eq_true (eq_true i₀.2), Equiv.apply_symm_apply]
      refine ⟨x' l, ⟨l, rfl⟩, ?_⟩
      linarith [dist_triangle z (w : X) (x' l), Metric.mem_ball.mp hzw, hxl ▸ hx' l]
    · rintro _ ⟨l, rfl⟩
      exact ⟨x l, hxK l, by linarith [dist_comm (x' l) (x l), hx' l]⟩
  linarith

/-- If every $N$-fold direct product system $(X^N, f_{(N)})$ ($N \ge 1$) has a dense proximal
relation, then every $N$-fold direct product hyperspace system
$(\mathcal{K}(X)^N, \overline{f}_{(N)})$ ($N \ge 1$) also has a dense proximal relation. -/
theorem hasDenseProximalRelation_prodIterMap_hyperMap (f : C(X, X))
    (h : ∀ N : ℕ, 1 ≤ N → HasDenseProximalRelation (prodIterMap N f)) {N : ℕ} (hN : 1 ≤ N) :
    HasDenseProximalRelation (prodIterMap N (hyperMap f)) := by
  rw [hasDenseProximalRelation_iff_forall_pos]; intro K L ε hε
  choose MK hMK₁ hMK using
    fun j : Fin N ↦ exists_nat_forall_ge_finite_net_nonemptyCompacts (K j) hε
  choose ML _ hML using
    fun j : Fin N ↦ exists_nat_forall_ge_finite_net_nonemptyCompacts (L j) hε
  let M : ℕ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
    (fun j ↦ max (MK j) (ML j))
  have hM : 1 ≤ M := (hMK₁ ⟨0, hN⟩).trans ((le_max_left _ _).trans
    (Finset.le_sup' (fun j ↦ max (MK j) (ML j)) (Finset.mem_univ ⟨0, hN⟩)))
  choose x _ hx_approx using fun j : Fin N ↦ hMK j M hM
    ((le_max_left _ _).trans (Finset.le_sup' (fun i ↦ max (MK i) (ML i)) (Finset.mem_univ j)))
  choose y _ hy_approx using fun j : Fin N ↦ hML j M hM
    ((le_max_right _ _).trans (Finset.le_sup' (fun i ↦ max (MK i) (ML i)) (Finset.mem_univ j)))
  let e : Fin N × Fin M ≃ Fin (N * M) := finProdFinEquiv
  let xFlat : Fin (N * M) → X := fun p ↦ x (e.symm p).1 (e.symm p).2
  let yFlat : Fin (N * M) → X := fun p ↦ y (e.symm p).1 (e.symm p).2
  obtain ⟨xFlat', yFlat', hmax, hprox⟩ := hasDenseProximalRelation_iff_forall_pos.mp
    (h (N * M) (Nat.mul_pos hN hM)) xFlat yFlat (ε / 2) (half_pos hε)
  let x' : Fin N → Fin M → X := fun j l ↦ xFlat' (e (j, l))
  let y' : Fin N → Fin M → X := fun j l ↦ yFlat' (e (j, l))
  have hx_lt (j : Fin N) (l : Fin M) : dist (x j l) (x' j l) < ε / 2 := by
    have h1 := dist_le_pi_dist xFlat xFlat' (e (j, l))
    exact ((show xFlat (e (j, l)) = x j l by simp [xFlat]) ▸ h1).trans_lt (max_lt_iff.mp hmax).1
  have hy_lt (j : Fin N) (l : Fin M) : dist (y j l) (y' j l) < ε / 2 := by
    have h1 := dist_le_pi_dist yFlat yFlat' (e (j, l))
    exact ((show yFlat (e (j, l)) = y j l by simp [yFlat]) ▸ h1).trans_lt (max_lt_iff.mp hmax).2
  refine ⟨fun j ↦ finiteTupleCompact hM (x' j), fun j ↦ finiteTupleCompact hM (y' j),
    max_lt ((dist_pi_lt_iff hε).mpr fun j ↦ hx_approx j (x' j) (hx_lt j))
      ((dist_pi_lt_iff hε).mpr fun j ↦ hy_approx j (y' j) (hy_lt j)),
    isProximalPair_iff_frequently.mpr fun δ hδ ↦
      (isProximalPair_iff_frequently.mp hprox δ hδ).mono fun n hn ↦ lt_of_le_of_lt ?_ hn⟩
  refine (dist_pi_le_iff dist_nonneg).mpr fun j ↦ ?_
  rw [iterate_prodIterMap_apply, iterate_prodIterMap_apply,
    iterate_hyperMap_finiteTupleCompact, iterate_hyperMap_finiteTupleCompact]
  refine (dist_finiteTupleCompact_le hM _ _).trans ((dist_pi_le_iff dist_nonneg).mpr fun l ↦ ?_)
  simpa [iterate_prodIterMap_apply, x', y'] using
    dist_le_pi_dist ((⇑(prodIterMap (N * M) f))^[n] xFlat')
      ((⇑(prodIterMap (N * M) f))^[n] yFlat') (e (j, l))

end MetricProximality

end ProductAndProximality

section Sensitivity

variable {X : Type*} [MetricSpace X]

/-- Sensitivity with explicit constant $\varepsilon > 0$: for every $x \in X$ and $\delta > 0$,
there exist $y \in X$ and $n \ge 1$ with $\mathrm{dist}(x, y) < \delta$ and
$\varepsilon < \mathrm{dist}(f^n x, f^n y)$. -/
def IsSensitiveWith (f : X → X) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ x : X, ∀ δ > 0, ∃ y : X, ∃ n : ℕ, 1 ≤ n ∧ dist x y < δ ∧ ε < dist (f^[n] x) (f^[n] y)
lemma isSensitiveWith_def (f : X → X) (ε : ℝ) :
    IsSensitiveWith f ε = (0 < ε ∧ ∀ x : X, ∀ δ > 0, ∃ y : X, ∃ n : ℕ,
      1 ≤ n ∧ dist x y < δ ∧ ε < dist (f^[n] x) (f^[n] y)) := rfl
@[simp, grind =] lemma isSensitiveWith_iff {f : X → X} {ε : ℝ} :
    IsSensitiveWith f ε ↔ 0 < ε ∧ ∀ x : X, ∀ δ > 0, ∃ y : X, ∃ n : ℕ,
      1 ≤ n ∧ dist x y < δ ∧ ε < dist (f^[n] x) (f^[n] y) := Iff.rfl
/-- Monotonicity of `IsSensitiveWith` in the sensitivity constant $\varepsilon > 0$. -/
theorem IsSensitiveWith.mono {f : X → X} {ε₁ ε₂ : ℝ} (h : IsSensitiveWith f ε₂)
    (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) : IsSensitiveWith f ε₁ :=
  ⟨hε₁, fun x δ hδ ↦ let ⟨y, n, hn, hd, hgt⟩ := h.2 x δ hδ; ⟨y, n, hn, hd, lt_of_le_of_lt hle hgt⟩⟩
/-- Sensitivity on initial conditions: `IsSensitiveWith f ε` for some $\varepsilon > 0$. -/
def IsSensitive (f : X → X) : Prop := ∃ ε, IsSensitiveWith f ε
lemma isSensitive_def (f : X → X) : IsSensitive f = ∃ ε, IsSensitiveWith f ε := rfl
@[simp, grind =] lemma isSensitive_iff {f : X → X} :
    IsSensitive f ↔ ∃ ε, IsSensitiveWith f ε := Iff.rfl
/-- For a continuous map $f : C(X, X)$, `IsSensitiveWith f ε` holds if and only if for every
$x \in X$ and $\delta > 0$, infinitely many iterates $n$ admit $y \in B(x, \delta)$ with
$\varepsilon < \mathrm{dist}(f^n x, f^n y)$. -/
theorem isSensitiveWith_iff_frequently (f : C(X, X)) {ε : ℝ} :
    IsSensitiveWith f ε ↔
      0 < ε ∧ ∀ x : X, ∀ δ > 0, ∃ᶠ n : ℕ in Filter.atTop,
        ∃ y : X, dist x y < δ ∧ ε < dist ((⇑f)^[n] x) ((⇑f)^[n] y) := by
  refine ⟨fun ⟨hε, hsens⟩ ↦ ⟨hε, fun x δ hδ ↦ Filter.frequently_atTop.mpr fun k ↦ ?_⟩,
    fun ⟨hε, hfreq⟩ ↦ ⟨hε, fun x δ hδ ↦ ?_⟩⟩
  · have hV : (Metric.ball x δ ∩
        ⋂ j ∈ Finset.range k, {y : X | dist ((⇑f)^[j] x) ((⇑f)^[j] y) < ε}) ∈ 𝓝 x := by
      refine Filter.inter_mem (Metric.ball_mem_nhds x hδ)
        ((Filter.biInter_finset_mem (Finset.range k)).mpr fun j _ ↦ ?_)
      exact (isOpen_lt (continuous_const.dist (f.continuous.iterate j)) continuous_const).mem_nhds
        (by simpa using hε)
    obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨y, n, _, hxy, hgt⟩ := hsens x δ' hδ'
    have hyV := hsub (by rwa [Metric.mem_ball, dist_comm])
    have hkn : k ≤ n := by
      by_contra! hlt
      exact lt_irrefl _ (hgt.trans (Set.mem_iInter₂.mp hyV.2 n (Finset.mem_range.mpr hlt)))
    exact ⟨n, hkn, y, by simpa [Metric.mem_ball, dist_comm] using hyV.1, hgt⟩
  · obtain ⟨n, hn, y, hxy, hgt⟩ := Filter.frequently_atTop.mp (hfreq x δ hδ) 1
    exact ⟨y, n, hn, hxy, hgt⟩
/-- For a continuous map $f : C(X, X)$, `IsSensitive f` holds if and only if there exists
$\varepsilon > 0$ such that for every $x \in X$ and $\delta > 0$, infinitely many iterates $n$
admit $y \in B(x, \delta)$ with $\varepsilon < \mathrm{dist}(f^n x, f^n y)$. -/
theorem isSensitive_iff_frequently (f : C(X, X)) :
    IsSensitive f ↔
      ∃ ε > 0, ∀ x : X, ∀ δ > 0, ∃ᶠ n : ℕ in Filter.atTop,
        ∃ y : X, dist x y < δ ∧ ε < dist ((⇑f)^[n] x) ((⇑f)^[n] y) := by
  simp only [isSensitive_iff, isSensitiveWith_iff_frequently f]
/-- Any metric space admitting a sensitive self-map has no isolated points (`PerfectSpace X`). -/
theorem IsSensitive.perfectSpace {f : X → X} (h : IsSensitive f) : PerfectSpace X := by
  obtain ⟨ε, hε, hsens⟩ := h
  refine ⟨preperfect_iff_nhds.mpr fun x _ U hU ↦ ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨y, n, _, hxy, hgt⟩ := hsens x δ hδ
  refine ⟨y, ⟨hsub (by rwa [Metric.mem_ball, dist_comm]), trivial⟩, fun hyx ↦ ?_⟩
  subst hyx; simp only [dist_self] at hgt; exact lt_irrefl 0 (hε.trans hgt)
/-- Collective sensitivity with explicit constant $\varepsilon > 0$: for every $N \ge 1$, every
injective $N$-tuple `x : Fin N → X`, and every $\delta > 0$, there exist `y : Fin N → X`,
$n \ge 1$, and $j_0 \in \mathrm{Fin}\, N$ with $\mathrm{dist}(x_j, y_j) < \delta$ for all $j$ such
that either $\varepsilon < \mathrm{dist}(f^n(x_{j_0}), f^n(y_j))$ for all $j$ or
$\varepsilon < \mathrm{dist}(f^n(x_j), f^n(y_{j_0}))$ for all $j$. -/
def IsCollectivelySensitiveWith (f : X → X) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ (N : ℕ), 1 ≤ N → ∀ x : Fin N → X, Function.Injective x → ∀ δ > 0,
    ∃ (y : Fin N → X) (n : ℕ), 1 ≤ n ∧ (∀ j, dist (x j) (y j) < δ) ∧
      ∃ j₀ : Fin N, (∀ j, ε < dist (f^[n] (x j₀)) (f^[n] (y j))) ∨
        (∀ j, ε < dist (f^[n] (x j)) (f^[n] (y j₀)))
lemma isCollectivelySensitiveWith_def (f : X → X) (ε : ℝ) :
    IsCollectivelySensitiveWith f ε =
      (0 < ε ∧ ∀ (N : ℕ), 1 ≤ N → ∀ x : Fin N → X, Function.Injective x → ∀ δ > 0,
        ∃ (y : Fin N → X) (n : ℕ), 1 ≤ n ∧ (∀ j, dist (x j) (y j) < δ) ∧
          ∃ j₀ : Fin N, (∀ j, ε < dist (f^[n] (x j₀)) (f^[n] (y j))) ∨
            (∀ j, ε < dist (f^[n] (x j)) (f^[n] (y j₀)))) := rfl
@[simp, grind =] lemma isCollectivelySensitiveWith_iff {f : X → X} {ε : ℝ} :
    IsCollectivelySensitiveWith f ε ↔
      0 < ε ∧ ∀ (N : ℕ), 1 ≤ N → ∀ x : Fin N → X, Function.Injective x → ∀ δ > 0,
        ∃ (y : Fin N → X) (n : ℕ), 1 ≤ n ∧ (∀ j, dist (x j) (y j) < δ) ∧
          ∃ j₀ : Fin N, (∀ j, ε < dist (f^[n] (x j₀)) (f^[n] (y j))) ∨
            (∀ j, ε < dist (f^[n] (x j)) (f^[n] (y j₀))) := Iff.rfl
/-- Monotonicity of `IsCollectivelySensitiveWith` in $\varepsilon > 0$. -/
theorem IsCollectivelySensitiveWith.mono {f : X → X} {ε₁ ε₂ : ℝ}
    (h : IsCollectivelySensitiveWith f ε₂) (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    IsCollectivelySensitiveWith f ε₁ :=
  ⟨hε₁, fun N hN x hx δ hδ ↦ let ⟨y, n, hn, hd, j₀, hsep⟩ := h.2 N hN x hx δ hδ
    ⟨y, n, hn, hd, j₀, hsep.imp (fun h1 j ↦ lt_of_le_of_lt hle (h1 j))
      (fun h2 j ↦ lt_of_le_of_lt hle (h2 j))⟩⟩
/-- Collective sensitivity: `IsCollectivelySensitiveWith f ε` for some $\varepsilon > 0$. -/
def IsCollectivelySensitive (f : X → X) : Prop := ∃ ε, IsCollectivelySensitiveWith f ε
lemma isCollectivelySensitive_def (f : X → X) :
    IsCollectivelySensitive f = ∃ ε, IsCollectivelySensitiveWith f ε := rfl
@[simp, grind =] lemma isCollectivelySensitive_iff {f : X → X} :
    IsCollectivelySensitive f ↔ ∃ ε, IsCollectivelySensitiveWith f ε := Iff.rfl
/-- Strong (cofinite) sensitivity with explicit constant $\varepsilon > 0$: for every $x \in X$ and
$\delta > 0$, there exists $n_0 \ge 1$ such that every $n \ge n_0$ admits $y \in B(x, \delta)$ with
$\varepsilon < \mathrm{dist}(f^n x, f^n y)$. -/
def IsStronglySensitiveWith (f : X → X) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ x : X, ∀ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ n ≥ n₀, ∃ y : X, dist x y < δ ∧ ε < dist (f^[n] x) (f^[n] y)
lemma isStronglySensitiveWith_def (f : X → X) (ε : ℝ) :
    IsStronglySensitiveWith f ε = (0 < ε ∧ ∀ x : X, ∀ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ y : X, dist x y < δ ∧ ε < dist (f^[n] x) (f^[n] y)) := rfl
@[simp, grind =] lemma isStronglySensitiveWith_iff {f : X → X} {ε : ℝ} :
    IsStronglySensitiveWith f ε ↔ 0 < ε ∧ ∀ x : X, ∀ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ y : X, dist x y < δ ∧ ε < dist (f^[n] x) (f^[n] y) := Iff.rfl
/-- Monotonicity of `IsStronglySensitiveWith` in $\varepsilon > 0$. -/
theorem IsStronglySensitiveWith.mono {f : X → X} {ε₁ ε₂ : ℝ} (h : IsStronglySensitiveWith f ε₂)
    (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) : IsStronglySensitiveWith f ε₁ :=
  ⟨hε₁, fun x δ hδ ↦ let ⟨n₀, hn₀, hall⟩ := h.2 x δ hδ
    ⟨n₀, hn₀, fun n hn ↦ let ⟨y, hd, hgt⟩ := hall n hn; ⟨y, hd, lt_of_le_of_lt hle hgt⟩⟩⟩
/-- Strong sensitivity: `IsStronglySensitiveWith f ε` for some $\varepsilon > 0$. -/
def IsStronglySensitive (f : X → X) : Prop := ∃ ε, IsStronglySensitiveWith f ε
lemma isStronglySensitive_def (f : X → X) :
    IsStronglySensitive f = ∃ ε, IsStronglySensitiveWith f ε := rfl
@[simp, grind =] lemma isStronglySensitive_iff {f : X → X} :
    IsStronglySensitive f ↔ ∃ ε, IsStronglySensitiveWith f ε := Iff.rfl

private lemma exists_tuple_lt_and_sep_of_forall_exists {f : X → X} {ε δ : ℝ} (hδ : 0 < δ)
    {N : ℕ} (hN : 1 ≤ N) (x : Fin N → X) {n : ℕ}
    (hz : ∀ j : Fin N, ∃ z : X, dist (x j) z < δ ∧ ε < dist (f^[n] (x j)) (f^[n] z)) :
    ∃ y : Fin N → X, (∀ j, dist (x j) (y j) < δ) ∧
      ∀ j, ε / 2 < dist (f^[n] (x ⟨0, hN⟩)) (f^[n] (y j)) := by
  classical
  choose z hzd hze using hz
  let j₀ : Fin N := ⟨0, hN⟩
  let y : Fin N → X := fun j ↦ if ε / 2 < dist (f^[n] (x j₀)) (f^[n] (x j)) then x j else z j
  refine ⟨y, fun j ↦ ?_, fun j ↦ ?_⟩
  · dsimp only [y]; split_ifs
    · simpa using hδ
    · exact hzd j
  · dsimp only [y]; split_ifs with hgt
    · exact hgt
    · have htri := dist_triangle (f^[n] (x j)) (f^[n] (x j₀)) (f^[n] (z j))
      rw [dist_comm (f^[n] (x j)) (f^[n] (x j₀))] at htri; linarith [hze j]

/-- Strong sensitivity with constant $\varepsilon$ implies collective sensitivity with constant
$\varepsilon / 2$. -/
theorem IsStronglySensitiveWith.isCollectivelySensitiveWith {f : X → X} {ε : ℝ}
    (h : IsStronglySensitiveWith f ε) : IsCollectivelySensitiveWith f (ε / 2) := by
  refine ⟨half_pos h.1, fun N hN x _ δ hδ ↦ ?_⟩
  choose nFn hn₁ hstep using fun j : Fin N ↦ h.2 (x j) δ hδ
  let n : ℕ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) nFn
  obtain ⟨y, hyd, hysep⟩ := exists_tuple_lt_and_sep_of_forall_exists hδ hN x fun j ↦
    hstep j n (Finset.le_sup' nFn (Finset.mem_univ j))
  exact ⟨y, n, (hn₁ ⟨0, hN⟩).trans (Finset.le_sup' nFn (Finset.mem_univ ⟨0, hN⟩)), hyd,
    ⟨0, hN⟩, Or.inl hysep⟩

/-- Every strongly sensitive map is collectively sensitive. -/
theorem IsStronglySensitive.isCollectivelySensitive {f : X → X} (h : IsStronglySensitive f) :
    IsCollectivelySensitive f := let ⟨ε, hε⟩ := h; ⟨ε / 2, hε.isCollectivelySensitiveWith⟩

/-- Collective sensitivity with constant $\varepsilon$ implies sensitivity with constant
$\varepsilon$. -/
theorem IsCollectivelySensitiveWith.isSensitiveWith {f : X → X} {ε : ℝ}
    (h : IsCollectivelySensitiveWith f ε) : IsSensitiveWith f ε := by
  refine ⟨h.1, fun x₀ δ hδ ↦ ?_⟩
  obtain ⟨y, n, hn, hyd, j₀, hsep⟩ :=
    h.2 1 le_rfl (fun _ ↦ x₀) (Function.injective_of_subsingleton _) δ hδ
  have hj₀ : j₀ = 0 := Subsingleton.elim j₀ 0
  subst hj₀; exact ⟨y 0, n, hn, hyd 0, hsep.elim (fun h1 ↦ h1 0) (fun h2 ↦ h2 0)⟩

/-- Every collectively sensitive map is sensitive. -/
theorem IsCollectivelySensitive.isSensitive {f : X → X} (h : IsCollectivelySensitive f) :
    IsSensitive f := let ⟨ε, hε⟩ := h; ⟨ε, hε.isSensitiveWith⟩

/-- Every strongly sensitive map is sensitive. -/
theorem IsStronglySensitive.isSensitive {f : X → X} (h : IsStronglySensitive f) : IsSensitive f :=
  h.isCollectivelySensitive.isSensitive

private lemma exists_mem_lt_and_lt_iterate_of_singletonCompact (f : C(X, X)) {x : X}
    {K : NonemptyCompacts X} {δ ε : ℝ} {n : ℕ} (hd : dist (singletonCompact x) K < δ)
    (hε : ε < dist ((⇑(hyperMap f))^[n] (singletonCompact x)) ((⇑(hyperMap f))^[n] K)) :
    ∃ y ∈ K, dist x y < δ ∧ ε < dist ((⇑f)^[n] x) ((⇑f)^[n] y) := by
  rw [iterate_hyperMap_singletonCompact] at hε
  obtain ⟨z, hzK, hzeq, -⟩ :=
    exists_mem_dist_singletonCompact_eq ((⇑f)^[n] x) ((⇑(hyperMap f))^[n] K)
  change z ∈ (((⇑(hyperMap f))^[n] K : NonemptyCompacts X) : Set X) at hzK
  rw [coe_iterate_hyperMap_apply] at hzK; rcases hzK with ⟨y, hyK, rfl⟩
  obtain ⟨w, -, hweq, hwmax⟩ := exists_mem_dist_singletonCompact_eq x K
  exact ⟨y, hyK, (hwmax y hyK).trans_lt (hweq ▸ hd), hzeq ▸ hε⟩

/-- Sensitivity of `hyperMap f` with constant $\varepsilon$ implies sensitivity of $f$ with
constant $\varepsilon$. -/
theorem IsSensitiveWith.of_hyperMap (f : C(X, X)) {ε : ℝ} (h : IsSensitiveWith (hyperMap f) ε) :
    IsSensitiveWith f ε := by
  refine ⟨h.1, fun x δ hδ ↦ ?_⟩
  obtain ⟨K, n, hn, hd, hgt⟩ := h.2 (singletonCompact x) δ hδ
  obtain ⟨y, -, hxy, hsep⟩ := exists_mem_lt_and_lt_iterate_of_singletonCompact f hd hgt
  exact ⟨y, n, hn, hxy, hsep⟩

/-- If the compact hyperextension $\overline{f}$ is sensitive on $\mathcal{K}(X)$, then $f$ is
sensitive on $X$. -/
theorem IsSensitive.of_hyperMap (f : C(X, X)) (h : IsSensitive (hyperMap f)) : IsSensitive f :=
  let ⟨ε, hε⟩ := h; ⟨ε, hε.of_hyperMap f⟩

private lemma exists_injective_finite_net_nonemptyCompacts (K : NonemptyCompacts X) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (N : ℕ) (hN : 1 ≤ N) (x : Fin N → X),
      Function.Injective x ∧ dist K (finiteTupleCompact hN x) < δ := by
  classical
  obtain ⟨T, hTcov⟩ := K.isCompact.elim_finite_subcover
    (fun z : K ↦ Metric.ball (z : X) (δ / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos hδ)⟩)
  let S : Finset X := T.image Subtype.val
  have hS_ne : S.Nonempty := by
    rcases K.nonempty with ⟨z₀, hz₀⟩
    rcases Set.mem_iUnion₂.mp (hTcov hz₀) with ⟨z, hzT, -⟩
    exact ⟨z.1, Finset.mem_image_of_mem Subtype.val hzT⟩
  have hN : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
  let e : Fin S.card ≃ S := S.equivFin.symm
  let x : Fin S.card → X := fun j ↦ (e j : X)
  have hd_le : dist K (finiteTupleCompact hN x) ≤ δ / 2 := by
    refine (dist_nonemptyCompacts_le_iff K (finiteTupleCompact hN x) (half_pos hδ).le).mpr
      ⟨fun z hz ↦ ?_, ?_⟩
    · rcases Set.mem_iUnion₂.mp (hTcov hz) with ⟨w, hwT, hzw⟩
      let j : Fin S.card := e.symm ⟨w.1, Finset.mem_image_of_mem Subtype.val hwT⟩
      have hxj : x j = w.1 := by dsimp only [x, j]; rw [Equiv.apply_symm_apply]
      exact ⟨x j, ⟨j, rfl⟩, hxj ▸ (Metric.mem_ball.mp hzw).le⟩
    · rintro _ ⟨j, rfl⟩
      rcases Finset.mem_image.mp (e j).2 with ⟨w, -, hw⟩
      have hxe : x j = w.1 := hw.symm
      exact ⟨w.1, w.2, by rw [hxe, dist_self]; exact (half_pos hδ).le⟩
  exact ⟨S.card, hN, x, Subtype.val_injective.comp e.injective, hd_le.trans_lt (half_lt_self hδ)⟩

private lemma exists_nonemptyCompacts_lt_and_sep_of_tuple (f : C(X, X)) {K : NonemptyCompacts X}
    {N : ℕ} (hN : 1 ≤ N) {x y : Fin N → X} {δ η : ℝ} {n : ℕ} {j₀ : Fin N}
    (hδ : 0 < δ) (hη : 0 < η) (hdKF : dist K (finiteTupleCompact hN x) < δ / 2)
    (hyd : ∀ j, dist (x j) (y j) < δ / 2)
    (hsep : (∀ j, η < dist ((⇑f)^[n] (x j₀)) ((⇑f)^[n] (y j))) ∨
      (∀ j, η < dist ((⇑f)^[n] (x j)) ((⇑f)^[n] (y j₀)))) :
    ∃ L : NonemptyCompacts X,
      dist K L < δ ∧ η / 2 < dist ((⇑(hyperMap f))^[n] K) ((⇑(hyperMap f))^[n] L) := by
  let F : NonemptyCompacts X := finiteTupleCompact hN x
  let L₂ : NonemptyCompacts X := finiteTupleCompact hN y
  have hdFL₂ : dist F L₂ < δ / 2 :=
    (dist_finiteTupleCompact_le hN x y).trans_lt ((dist_pi_lt_iff (half_pos hδ)).mpr hyd)
  have hgt : η < dist ((⇑(hyperMap f))^[n] F) ((⇑(hyperMap f))^[n] L₂) := by
    by_contra! hle
    obtain ⟨h₁₂, h₂₁⟩ := (dist_nonemptyCompacts_le_iff _ _ hη.le).mp hle
    rcases hsep with h1 | h2
    · rcases h₁₂ (by rw [iterate_hyperMap_finiteTupleCompact]; exact ⟨j₀, rfl⟩) with ⟨w, hw, hdist⟩
      rw [iterate_hyperMap_finiteTupleCompact] at hw; rcases hw with ⟨j, rfl⟩
      exact not_lt_of_ge hdist (h1 j)
    · rcases h₂₁ (by rw [iterate_hyperMap_finiteTupleCompact]; exact ⟨j₀, rfl⟩) with ⟨w, hw, hdist⟩
      rw [iterate_hyperMap_finiteTupleCompact] at hw; rcases hw with ⟨j, rfl⟩
      rw [dist_comm] at hdist; exact not_lt_of_ge hdist (h2 j)
  have htri := dist_triangle ((⇑(hyperMap f))^[n] F) ((⇑(hyperMap f))^[n] K)
    ((⇑(hyperMap f))^[n] L₂)
  rw [dist_comm ((⇑(hyperMap f))^[n] F) ((⇑(hyperMap f))^[n] K)] at htri
  by_cases hKF_sep : η / 2 < dist ((⇑(hyperMap f))^[n] K) ((⇑(hyperMap f))^[n] F)
  · exact ⟨F, hdKF.trans (half_lt_self hδ), hKF_sep⟩
  · exact ⟨L₂, by linarith [dist_triangle K F L₂], by linarith⟩

/-- Sensitivity of `hyperMap f` with constant $\varepsilon$ implies collective sensitivity of $f$
with constant $\varepsilon$. -/
theorem IsSensitiveWith.isCollectivelySensitiveWith_of_hyperMap (f : C(X, X)) {ε : ℝ}
    (h : IsSensitiveWith (hyperMap f) ε) : IsCollectivelySensitiveWith f ε := by
  classical
  refine ⟨h.1, fun N hN x _ δ hδ ↦ ?_⟩
  let F : NonemptyCompacts X := finiteTupleCompact hN x
  obtain ⟨L, n, hn, hdFL, hgt⟩ := h.2 F δ hδ
  obtain ⟨hFL, hLF⟩ := (dist_nonemptyCompacts_le_iff F L dist_nonneg).mp le_rfl
  have hnot_le : ¬ ((((⇑(hyperMap f))^[n] F : NonemptyCompacts X) : Set X) ⊆
      closedThickening ((⇑(hyperMap f))^[n] L) ε ∧
      (((⇑(hyperMap f))^[n] L : NonemptyCompacts X) : Set X) ⊆
      closedThickening ((⇑(hyperMap f))^[n] F) ε) :=
    fun hsub ↦ not_le_of_gt hgt ((dist_nonemptyCompacts_le_iff _ _ h.1.le).mpr hsub)
  rw [not_and_or] at hnot_le
  rcases hnot_le with hnot₁ | hnot₂
  · rw [Set.not_subset] at hnot₁; rcases hnot₁ with ⟨w, hwF, hwnot⟩
    rw [coe_iterate_hyperMap_apply, coe_finiteTupleCompact] at hwF
    rcases hwF with ⟨_, ⟨j₀, rfl⟩, rfl⟩
    choose y hyL hyd using fun j : Fin N ↦ hFL ⟨j, rfl⟩
    refine ⟨y, n, hn, fun j ↦ (hyd j).trans_lt hdFL, j₀, Or.inl fun j ↦ ?_⟩
    by_contra! hle
    exact hwnot ⟨(⇑f)^[n] (y j), by rw [coe_iterate_hyperMap_apply]; exact ⟨y j, hyL j, rfl⟩, hle⟩
  · rw [Set.not_subset] at hnot₂; rcases hnot₂ with ⟨w, hwL, hwnot⟩
    rw [coe_iterate_hyperMap_apply] at hwL; rcases hwL with ⟨z₀, hz₀L, rfl⟩
    rcases hLF hz₀L with ⟨_, ⟨j₀, rfl⟩, hzj₀⟩
    let y : Fin N → X := Function.update x j₀ z₀
    refine ⟨y, n, hn, fun j ↦ ?_, j₀, Or.inr fun j ↦ ?_⟩
    · by_cases hj : j = j₀
      · subst hj; simpa [y, dist_comm] using hzj₀.trans_lt hdFL
      · simp [y, hj, hδ]
    · simp only [y, Function.update_self]; by_contra! hle
      exact hwnot ⟨(⇑f)^[n] (x j), by
        rw [coe_iterate_hyperMap_apply, coe_finiteTupleCompact]
        exact ⟨x j, ⟨j, rfl⟩, rfl⟩, dist_comm ((⇑f)^[n] z₀) ((⇑f)^[n] (x j)) ▸ hle⟩

/-- Collective sensitivity of $f$ with constant $\varepsilon$ implies sensitivity of `hyperMap f`
with constant $\varepsilon / 2$. -/
theorem IsCollectivelySensitiveWith.isSensitiveWith_hyperMap (f : C(X, X)) {ε : ℝ}
    (h : IsCollectivelySensitiveWith f ε) : IsSensitiveWith (hyperMap f) (ε / 2) := by
  refine ⟨half_pos h.1, fun K δ hδ ↦ ?_⟩
  obtain ⟨N, hN, x, hx_inj, hdKF⟩ := exists_injective_finite_net_nonemptyCompacts K (half_pos hδ)
  obtain ⟨y, n, hn, hyd, j₀, hsep⟩ := h.2 N hN x hx_inj (δ / 2) (half_pos hδ)
  obtain ⟨L, hdKL, hgt⟩ :=
    exists_nonemptyCompacts_lt_and_sep_of_tuple f hN hδ h.1 hdKF hyd hsep
  exact ⟨L, n, hn, hdKL, hgt⟩

/-- For a continuous self-map $f : C(X, X)$ on a metric space, the compact hyperextension
$\overline{f}$ is sensitive on $\mathcal{K}(X)$ if and only if $f$ is collectively sensitive on
$X$. -/
theorem isSensitive_hyperMap_iff_isCollectivelySensitive (f : C(X, X)) :
    IsSensitive (hyperMap f) ↔ IsCollectivelySensitive f :=
  ⟨fun ⟨ε, hε⟩ ↦ ⟨ε, hε.isCollectivelySensitiveWith_of_hyperMap f⟩,
    fun ⟨ε, hε⟩ ↦ ⟨ε / 2, hε.isSensitiveWith_hyperMap f⟩⟩

/-- Strong sensitivity of `hyperMap f` with constant $\varepsilon$ implies strong sensitivity of
$f$ with constant $\varepsilon$. -/
theorem IsStronglySensitiveWith.of_hyperMap (f : C(X, X)) {ε : ℝ}
    (h : IsStronglySensitiveWith (hyperMap f) ε) : IsStronglySensitiveWith f ε := by
  refine ⟨h.1, fun x δ hδ ↦ ?_⟩
  obtain ⟨n₀, hn₀, hall⟩ := h.2 (singletonCompact x) δ hδ
  refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
  obtain ⟨K, hd, hgt⟩ := hall n hn
  obtain ⟨y, -, hxy, hsep⟩ := exists_mem_lt_and_lt_iterate_of_singletonCompact f hd hgt
  exact ⟨y, hxy, hsep⟩

/-- Strong sensitivity of $f$ with constant $\varepsilon$ implies strong sensitivity of
`hyperMap f` with constant $\varepsilon / 4$. -/
theorem IsStronglySensitiveWith.hyperMap (f : C(X, X)) {ε : ℝ} (h : IsStronglySensitiveWith f ε) :
    IsStronglySensitiveWith (Papers.arxiv_2510_20240.hyperMap f) (ε / 4) := by
  refine ⟨by positivity [h.1], fun K δ hδ ↦ ?_⟩
  obtain ⟨N, hN, x, -, hdKF⟩ := exists_injective_finite_net_nonemptyCompacts K (half_pos hδ)
  choose nFn hn₁ hstep using fun j : Fin N ↦ h.2 (x j) (δ / 2) (half_pos hδ)
  let n₀ : ℕ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) nFn
  refine ⟨n₀, (hn₁ ⟨0, hN⟩).trans (Finset.le_sup' nFn (Finset.mem_univ ⟨0, hN⟩)), fun n hn ↦ ?_⟩
  obtain ⟨y, hyd, hysep⟩ := exists_tuple_lt_and_sep_of_forall_exists (half_pos hδ) hN x fun j ↦
    hstep j n ((Finset.le_sup' nFn (Finset.mem_univ j)).trans hn)
  obtain ⟨L, hdKL, hgt⟩ := exists_nonemptyCompacts_lt_and_sep_of_tuple f hN hδ (half_pos h.1)
    hdKF hyd (Or.inl hysep)
  exact ⟨L, hdKL, by linarith⟩

/-- For a continuous self-map $f : C(X, X)$ on a metric space, $\overline{f}$ is strongly sensitive
on $\mathcal{K}(X)$ if and only if $f$ is strongly sensitive on $X$. -/
theorem isStronglySensitive_hyperMap_iff (f : C(X, X)) :
    IsStronglySensitive (hyperMap f) ↔ IsStronglySensitive f :=
  ⟨fun ⟨ε, hε⟩ ↦ ⟨ε, hε.of_hyperMap f⟩, fun ⟨ε, hε⟩ ↦ ⟨ε / 4, hε.hyperMap f⟩⟩

end Sensitivity

end Papers.arxiv_2510_20240
