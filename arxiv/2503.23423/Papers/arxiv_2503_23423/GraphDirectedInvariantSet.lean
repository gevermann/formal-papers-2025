module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Construction of
   graph-directed invariant sets of weak contractions on semi-metric spaces", arXiv:2503.23423,
   https://arxiv.org/abs/2503.23423, DOI: https://doi.org/10.1007/s00010-025-01189-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23423.HyperspaceAndProducts

/-!
# Construction and Uniqueness of Graph-Directed Invariant Compact Sets

This module formalizes the main attractor theorem (`\label{thm:main-construct-inv-GDM}`) and its
five-lemma proof in Section 3 (`\label{sec:proof}`) of Kazuki Okamura, *Construction of
graph-directed invariant
sets of weak contractions on semi-metric spaces* (`arXiv:2503.23423v2`), together with the $q = 1$
Hutchinson self-similar specialization for Matkowski–Rus weak contractions.

Given a nonempty complete regular normal semimetric space $(X, d)$, a finite directed multigraph on
$q \ge 1$ vertices in which every vertex has at least one outgoing edge, and right-continuous
$\varphi_e$-contractions $f_e : X \to X$ on the edges, we establish:

1. existence of a $T$-subinvariant tuple of singletons (`Dynamics.exists_singleton_gdSubinvariant`);
2. boundedness and $T$-invariance of the Picard union $\bigcup_{n \ge 0} T^n(\mathbf{H}_0)$ of any
   nonempty bounded $T$-subinvariant tuple $\mathbf{H}_0$
   (`Dynamics.isBounded_and_gdInvariant_iUnion_iterate_of_subinvariant`,
   `Dynamics.exists_bounded_gdInvariant`);
3. vanishing of the product Kuratowski measure $\chi^\infty(\mathbf{H}) = 0$ on every nonempty
   bounded $T$-invariant tuple (`Dynamics.piMaxKuratowski_eq_zero_of_gdInvariant`);
4. compactness and $T$-invariance of the coordinatewise closure $\overline{\mathbf{H}}$ of any
   nonempty bounded $T$-invariant tuple (`Dynamics.isCompact_and_gdInvariant_semimetricClosure`);
5. uniqueness of nonempty closed bounded $T$-invariant tuples
   (`Dynamics.eq_of_closedBounded_gdInvariant`);
6. existence, uniqueness, and subinvariant-orbit approximation of the graph-directed compact
   attractor (`Dynamics.existsUnique_compact_gdInvariant_and_singleton_approx`,
   `Dynamics.gdAttractor`, `Dynamics.gdAttractor_eq_closure_iUnion_of_subinvariant`) and its
   $q = 1$ self-similar specialization (`Dynamics.existsUnique_compact_selfSimilar_attractor`,
   `Dynamics.hutchinsonSemimetricAttractor`).

## Main declarations

- `Metric.piMaxKuratowski`: product Kuratowski measure of noncompactness $\chi^\infty(\mathbf{A})$.
- `Dynamics.exists_singleton_gdSubinvariant`, `Dynamics.exists_bounded_gdSubinvariant`,
  `Dynamics.isBounded_and_gdInvariant_iUnion_iterate_of_subinvariant`,
  `Dynamics.exists_bounded_gdInvariant`, `Dynamics.piMaxKuratowski_eq_zero_of_gdInvariant`,
  `Dynamics.isCompact_and_gdInvariant_semimetricClosure`,
  `Dynamics.eq_of_closedBounded_gdInvariant`: the five structural lemmas of Section 3.
- `Dynamics.existsUnique_compact_gdInvariant`, `Dynamics.existsUnique_fixedPt_gdCompactOp`,
  `Dynamics.existsUnique_compact_gdInvariant_and_singleton_approx`, `Dynamics.gdAttractor`,
  `Dynamics.gdAttractor_eq_closure_iUnion_of_subinvariant`: main existence, uniqueness, and
  discrete-orbit approximation theorem for graph-directed invariant sets.
- `Dynamics.ifsSetOp`, `Dynamics.existsUnique_compact_selfSimilar_attractor`,
  `Dynamics.hutchinsonSemimetricAttractor`,
  `Dynamics.hutchinsonSemimetricAttractor_eq_closure_iUnion_of_subinvariant`: $q = 1$ Hutchinson
  weakly contractive IFS attractor and subinvariant approximation.

## Source correspondence

- Source file: `gdset-arXiv-v2.tex` (`arXiv:2503.23423v2`)
- `\label{thm:main-construct-inv-GDM}` (`lines 174–177, 779–780`):
  `Dynamics.existsUnique_compact_gdInvariant`, `Dynamics.existsUnique_fixedPt_gdCompactOp`,
  `Dynamics.existsUnique_compact_gdInvariant_and_singleton_approx`, `Dynamics.gdAttractor`,
  `Dynamics.gdAttractor_eq_closure_iUnion_of_subinvariant`,
  `Dynamics.existsUnique_compact_selfSimilar_attractor`, `Dynamics.hutchinsonSemimetricAttractor`.
- `\label{sec:proof}` (`lines 625–781`) and `line 708`: `Metric.piMaxKuratowski`.
- `\label{lem:1-subinv-exist}`: `Dynamics.exists_singleton_gdSubinvariant`,
  `Dynamics.exists_bounded_gdSubinvariant`.
- `\label{lem:2-bdd-inv-exist}`:
  `Dynamics.isBounded_and_gdInvariant_iUnion_iterate_of_subinvariant`,
  `Dynamics.exists_bounded_gdInvariant`, `Dynamics.exists_fixedPt_gdBoundedOp`.
- `\label{lem:3-bdd-inv-Kuratowski-0}`: `Dynamics.piMaxKuratowski_eq_zero_of_gdInvariant`.
- `\label{lem:4-exist-inv-cpt}`: `Dynamics.isCompact_and_gdInvariant_semimetricClosure`.
- `\label{lem:5-unique-inv-cpt}`: `Dynamics.eq_of_closedBounded_gdInvariant`,
  `Dynamics.eq_of_semimetricClosedBoundedSet_gdInvariant`.
-/

@[expose] public section

open Filter Set Topology Metric
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_23423

namespace Metric

/-! ### Product Kuratowski measure of noncompactness -/

section ProductKuratowski

variable {X : Type*}

/-- Product Kuratowski measure of noncompactness
$\chi^\infty(\mathbf{A}) = \max_{i \in \mathrm{Fin}\;q} \chi(A_i) \in [0, \infty]$. -/
noncomputable def piMaxKuratowski {q : ℕ} [NeZero q] (d : X → X → ℝ) (A : Fin q → Set X) :
    ℝ≥0∞ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ semimetricKuratowski d (A i))
theorem piMaxKuratowski_def {q : ℕ} [NeZero q] (d : X → X → ℝ) (A : Fin q → Set X) :
    piMaxKuratowski d A =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ semimetricKuratowski d (A i)) := rfl

/-- Coordinatewise bound `semimetricKuratowski d (A i) ≤ piMaxKuratowski d A`. -/
theorem le_piMaxKuratowski {q : ℕ} [NeZero q] (d : X → X → ℝ) (A : Fin q → Set X) (i : Fin q) :
    semimetricKuratowski d (A i) ≤ piMaxKuratowski d A :=
  Finset.le_sup' (fun j ↦ semimetricKuratowski d (A j)) (Finset.mem_univ i)

@[simp, grind =] theorem piMaxKuratowski_le_iff {q : ℕ} [NeZero q] {d : X → X → ℝ}
    {A : Fin q → Set X} {r : ℝ≥0∞} :
    piMaxKuratowski d A ≤ r ↔ ∀ i : Fin q, semimetricKuratowski d (A i) ≤ r := by
  simp [piMaxKuratowski_def]

@[simp, grind =] theorem piMaxKuratowski_eq_zero_iff {q : ℕ} [NeZero q] {d : X → X → ℝ}
    {A : Fin q → Set X} :
    piMaxKuratowski d A = 0 ↔ ∀ i : Fin q, semimetricKuratowski d (A i) = 0 := by
  rw [← nonpos_iff_eq_zero, piMaxKuratowski_le_iff]
  simp

end ProductKuratowski

end Metric

namespace Dynamics

/-! ### Subinvariant singletons, bounded invariant orbits, and Kuratowski vanishing -/

section SubinvariantAndBoundedOrbit

variable {X : Type*} {q : ℕ} {E : Fin q → Fin q → Type*}

/-- Existence of a $T$-subinvariant tuple of singletons $(\{z_1\}, \dots, \{z_q\}) \in
\mathcal{F}(X)^q$ on any nonempty complete regular semimetric space. -/
theorem exists_singleton_gdSubinvariant [Nonempty X] {d : X → X → ℝ}
    (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d)
    [NeZero q] [∀ i j, Finite (E i j)] (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e)) :
    ∃ z : Fin q → X,
      (∀ i, ({z i} : Set X).Nonempty ∧ Metric.IsSemimetricBounded d ({z i} : Set X)) ∧
        IsGDSubinvariant f (fun i ↦ ({z i} : Set X)) := by
  let _ : ∀ a b, Fintype (E a b) := fun a b ↦ Fintype.ofFinite (E a b)
  choose J hJ using fun i ↦ hE i
  let eSel : ∀ i : Fin q, E i (J i) := fun i ↦ (hJ i).some
  let F : (Fin q → X) → (Fin q → X) := fun x i ↦ f i (J i) (eSel i) (x (J i))
  have hφ_max : IsComparisonFunction (gdMaxComparison hE φ) :=
    (isRightContComparison_gdMaxComparison hE hφ).isComparisonFunction
  have hnn := hd_reg.isSemimetric.nonneg
  have hF : Metric.IsSemimetricPhiContraction (Metric.piMaxSemimetric d)
      (gdMaxComparison hE φ) F := fun x y ↦
    Metric.piMaxSemimetric_le_iff.mpr fun i ↦
      ((hf i (J i) (eSel i) (x (J i)) (y (J i))).trans
        ((hφ i (J i) (eSel i)).isComparisonFunction.monotoneOn (hnn _ _)
          ((hnn (x 0) (y 0)).trans (Metric.le_piMaxSemimetric d x y 0))
          (Metric.le_piMaxSemimetric d x y (J i)))).trans
        (le_gdMaxComparison hE φ i (J i) (eSel i) _)
  obtain ⟨z, hz, _⟩ := Metric.existsUnique_fixedPt_of_isSemimetricPhiContraction
    (Metric.IsRegularSemimetric.piMax hd_reg)
    (Metric.IsSemimetricComplete.piMax hd_reg.isSemimetric hd_comp) hφ_max hF
  refine ⟨z, fun i ↦ ⟨Set.singleton_nonempty (z i),
    Metric.isSemimetricBounded_singleton (hd_reg.isSemimetric.self (z i))⟩, ?_⟩
  rw [isGDSubinvariant_iff]
  intro i w hw
  rw [Set.mem_singleton_iff.mp hw]
  exact mem_gdSetOp_iff.mpr ⟨J i, eSel i, z (J i), Set.mem_singleton _, congrFun hz.eq i⟩

/-- Existence of a $T$-subinvariant element $\mathbf{H}_0 \in \mathcal{F}(X)^q$. -/
theorem exists_bounded_gdSubinvariant [Nonempty X] {d : X → X → ℝ}
    (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d)
    [NeZero q] [∀ i j, Finite (E i j)] (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e)) :
    ∃ H₀ : Fin q → Metric.SemimetricBoundedSet d,
      IsGDSubinvariant f (fun i ↦ (H₀ i : Set X)) := by
  obtain ⟨z, hz_bdd, hz_sub⟩ :=
    exists_singleton_gdSubinvariant hd_reg hd_comp hE hφ hf
  exact ⟨fun i ↦ ⟨{z i}, (hz_bdd i).1, (hz_bdd i).2⟩, hz_sub⟩

/-- For any nonempty bounded $T$-subinvariant tuple $\mathbf{H}_0$, the ascending union
$\mathbf{H} = \bigcup_{n \ge 0} T^n(\mathbf{H}_0)$ is coordinatewise nonempty, $d$-bounded, and
$T$-invariant. -/
theorem isBounded_and_gdInvariant_iUnion_iterate_of_subinvariant {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    [NeZero q] [∀ i j, Finite (E i j)] (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    {H₀ : Fin q → Set X} (hH₀ : ∀ i, (H₀ i).Nonempty ∧ Metric.IsSemimetricBounded d (H₀ i))
    (hsub : IsGDSubinvariant f H₀) :
    let H : Fin q → Set X := fun i ↦ ⋃ n : ℕ, ((gdSetOp f)^[n] H₀) i
    (∀ i, (H i).Nonempty ∧ Metric.IsSemimetricBounded d (H i)) ∧ IsGDInvariant f H := by
  intro H
  let _ : ∀ a b, Fintype (E a b) := fun a b ↦ Fintype.ofFinite (E a b)
  let B₀ : Fin q → Metric.SemimetricBoundedSet d := fun i ↦ ⟨H₀ i, (hH₀ i).1, (hH₀ i).2⟩
  let T_bdd := gdBoundedOp hd_norm hE hφ hf
  have hbdd_orbit : Metric.IsSemimetricBounded (Metric.piMaxHausdorffDist d)
      (Set.range fun n ↦ (T_bdd^[n]) B₀) :=
    (Metric.isSemimetricCauchy_and_bounded_iterate
      (Metric.isRegularPremetric_piMaxHausdorffDist hd_norm hd_reg)
      (Metric.isNormalPremetric_piMaxHausdorffDist hd_norm)
      (isRightContComparison_gdMaxComparison hE hφ).isComparisonFunction
      (isSemimetricPhiContraction_gdBoundedOp hd_norm hE hφ hf) B₀).2
  obtain ⟨C₀, r₀, hr₀, hball⟩ := hbdd_orbit
  refine ⟨fun i ↦ ⟨(hH₀ i).1.mono (Set.subset_iUnion (fun n : ℕ ↦ ((gdSetOp f)^[n] H₀) i) 0), ?_⟩,
    ?_⟩
  · have hthick_bdd : Metric.IsSemimetricBounded d
        (Metric.semimetricThickening d (C₀ i : Set X) r₀) :=
      Metric.isSemimetricBounded_semimetricThickening hd_norm (C₀ i).isBounded hr₀
    refine hthick_bdd.mono (Set.iUnion_subset fun n ↦ ?_)
    have hlt_pi : Metric.piMaxHausdorffDist d C₀ ((T_bdd^[n]) B₀) < r₀ := hball ⟨n, rfl⟩
    have hlt_i : Metric.semimetricHausdorffDist d (C₀ i) ((T_bdd^[n]) B₀ i) < r₀ :=
      (Metric.le_piMaxHausdorffDist d C₀ ((T_bdd^[n]) B₀) i).trans_lt hlt_pi
    have hfin_i : Metric.semimetricHausdorffEDist d (C₀ i) ((T_bdd^[n]) B₀ i) ≠ ⊤ :=
      (Metric.semimetricHausdorffEDist_lt_top hd_norm (C₀ i).nonempty (C₀ i).isBounded
        ((T_bdd^[n]) B₀ i).nonempty ((T_bdd^[n]) B₀ i).isBounded).ne
    have hinc := (Metric.subset_semimetricThickening_of_semimetricHausdorffDist_lt hfin_i hlt_i).2.2
    rwa [coe_iterate_gdBoundedOp] at hinc
  · rw [isGDInvariant_iff]
    ext i x
    rw [gdSetOp_iUnion]
    simp only [H, Set.mem_iUnion]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, by rwa [Function.iterate_succ_apply']⟩, fun ⟨m, hm⟩ ↦ ?_⟩
    rcases m with _ | k
    · exact ⟨0, hsub i hm⟩
    · exact ⟨k, by rwa [Function.iterate_succ_apply'] at hm⟩

/-- Existence of a nonempty bounded $T$-invariant tuple $\mathbf{H} \in \mathcal{F}(X)^q$ on a
nonempty complete regular normal semimetric space. -/
theorem exists_bounded_gdInvariant [Nonempty X] {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d) [NeZero q] [∀ i j, Finite (E i j)]
    (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e)) :
    ∃ H : Fin q → Set X,
      (∀ i, (H i).Nonempty ∧ Metric.IsSemimetricBounded d (H i)) ∧ IsGDInvariant f H := by
  obtain ⟨z, hz_bdd, hz_sub⟩ := exists_singleton_gdSubinvariant hd_reg hd_comp hE hφ hf
  exact ⟨_, isBounded_and_gdInvariant_iUnion_iterate_of_subinvariant
    hd_norm hd_reg hE hφ hf hz_bdd hz_sub⟩

/-- Bundled fixed-point formulation of `Dynamics.exists_bounded_gdInvariant` on
`Fin q → Metric.SemimetricBoundedSet d`. -/
theorem exists_fixedPt_gdBoundedOp [Nonempty X] {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d) [NeZero q] [∀ i j, Finite (E i j)]
    (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e)) :
    ∃ H : Fin q → Metric.SemimetricBoundedSet d,
      Function.IsFixedPt (gdBoundedOp hd_norm hE hφ hf) H := by
  obtain ⟨H, hH, hinv⟩ := exists_bounded_gdInvariant hd_norm hd_reg hd_comp hE hφ hf
  let B : Fin q → Metric.SemimetricBoundedSet d := fun i ↦ ⟨H i, (hH i).1, (hH i).2⟩
  exact ⟨B, funext fun i ↦ Metric.SemimetricBoundedSet.ext (congrFun hinv i)⟩

/-- Every bounded $T$-invariant tuple $\mathbf{H}$ satisfies $\chi^\infty(\mathbf{H}) = 0$. -/
theorem piMaxKuratowski_eq_zero_of_gdInvariant {d : X → X → ℝ}
    (hd : _root_.Metric.IsSemimetric d)
    [NeZero q] [∀ i j, Finite (E i j)] (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    {H : Fin q → Set X} (hH : ∀ i, Metric.IsSemimetricBounded d (H i))
    (hinv : IsGDInvariant f H) :
    Metric.piMaxKuratowski d H = 0 := by
  classical
  let _ : ∀ a b, Fintype (E a b) := fun a b ↦ Fintype.ofFinite (E a b)
  by_contra hne
  have hpos : 0 < Metric.piMaxKuratowski d H := pos_iff_ne_zero.mpr hne
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin q ↦ Metric.semimetricKuratowski d (H i))
  set M := Metric.piMaxKuratowski d H
  have hM_eq : Metric.semimetricKuratowski d (H i₀) = M := hi₀.symm
  let s : Finset (Σ j : Fin q, E i₀ j) := Finset.univ
  have hs : s.Nonempty := let ⟨j, ⟨e⟩⟩ := hE i₀; ⟨⟨j, e⟩, Finset.mem_univ _⟩
  have hH_union : H i₀ = ⋃ p ∈ s, f i₀ p.1 p.2 '' H p.1 := by
    rw [← congrFun hinv i₀]; ext x; simp [mem_gdSetOp_iff, s, Sigma.exists]
  have hle_sup : M ≤ s.sup' hs (fun p ↦ Metric.semimetricKuratowski d (f i₀ p.1 p.2 '' H p.1)) := by
    rw [← hM_eq, hH_union]
    exact Metric.semimetricKuratowski_biUnion_finset_le d hs _
  obtain ⟨p, _, hp_eq⟩ := Finset.exists_mem_eq_sup' hs
    (fun p ↦ Metric.semimetricKuratowski d (f i₀ p.1 p.2 '' H p.1))
  have hM_le : M ≤ Metric.semimetricKuratowski d (f i₀ p.1 p.2 '' H p.1) := hp_eq ▸ hle_sup
  rcases eq_or_lt_of_le (zero_le : 0 ≤ Metric.semimetricKuratowski d (H p.1)) with h0 | hp_pos
  · have himg0 := Metric.semimetricKuratowski_image_eq_zero_of_eq_zero hd
      (hφ i₀ p.1 p.2).isComparisonFunction (hf i₀ p.1 p.2) h0.symm
    exact hpos.not_ge (himg0 ▸ hM_le)
  · have hp_lt_top := Metric.semimetricKuratowski_lt_top_of_bounded (hH p.1)
    have himg_lt := Metric.semimetricKuratowski_image_lt hd (hφ i₀ p.1 p.2) (hf i₀ p.1 p.2)
      hp_pos hp_lt_top
    exact lt_irrefl M ((hM_le.trans_lt himg_lt).trans_le (Metric.le_piMaxKuratowski d H p.1))

end SubinvariantAndBoundedOrbit

/-! ### Closure compactness, uniqueness, and graph-directed compact attractor -/

section CompactAttractorAndUniqueness

variable {X : Type*} {q : ℕ} {E : Fin q → Fin q → Type*}

/-- If $\mathbf{H}$ is coordinatewise nonempty, $d$-bounded, and $T$-invariant on a nonempty
complete regular semimetric space, then its coordinatewise closure $\overline{\mathbf{H}}$ is
coordinatewise nonempty, $d$-compact, and $T$-invariant. -/
theorem isCompact_and_gdInvariant_semimetricClosure [Nonempty X] {d : X → X → ℝ}
    (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d)
    [NeZero q] [∀ i j, Finite (E i j)] (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    {H : Fin q → Set X} (hH : ∀ i, (H i).Nonempty ∧ Metric.IsSemimetricBounded d (H i))
    (hinv : IsGDInvariant f H) :
    let H_bar : Fin q → Set X := fun i ↦ Metric.semimetricClosure d (H i)
    (∀ i, (H_bar i).Nonempty ∧ Metric.IsSemimetricCompact d (H_bar i)) ∧
      IsGDInvariant f H_bar := by
  intro H_bar
  have hχ0 : ∀ i, Metric.semimetricKuratowski d (H i) = 0 :=
    Metric.piMaxKuratowski_eq_zero_iff.mp
      (piMaxKuratowski_eq_zero_of_gdInvariant hd_reg.isSemimetric hE hφ hf (fun i ↦ (hH i).2) hinv)
  have hK : ∀ i, (H_bar i).Nonempty ∧ Metric.IsSemimetricCompact d (H_bar i) := fun i ↦
    ⟨Metric.semimetricClosure_nonempty_iff.mpr (hH i).1,
      Metric.isSemimetricRelCompact_iff.mp
        ((Metric.semimetricKuratowski_eq_zero_iff_isSemimetricRelCompact hd_reg hd_comp).mp
          (hχ0 i))⟩
  refine ⟨hK, isGDInvariant_iff.mpr (le_antisymm ?_ ?_)⟩
  · intro i y hy
    obtain ⟨j, e, x, hx, rfl⟩ := mem_gdSetOp_iff.mp hy
    have hcont := (hf i j e).continuous hd_reg.isSemimetric.nonneg (hφ i j e).isComparisonFunction
    have hcl_pre : Metric.IsSemimetricClosed d (f i j e ⁻¹' H_bar i) :=
      @IsClosed.preimage X X (Metric.semimetricTopology d) (Metric.semimetricTopology d) _ hcont _
        (Metric.isSemimetricClosed_semimetricClosure d (H i))
    have hsub_pre : H j ⊆ f i j e ⁻¹' H_bar i := fun z hz ↦
      Metric.subset_semimetricClosure d (H i)
        (congrFun hinv i ▸ mem_gdSetOp_iff.mpr ⟨j, e, z, hz, rfl⟩)
    exact Metric.semimetricClosure_minimal hsub_pre hcl_pre hx
  · intro i
    have hcpt_T := (gdSetOp_preserves_compact hd_reg.isSemimetric hE
      (fun a b e ↦ (hφ a b e).isComparisonFunction) hf hK i).2
    have hsub_H : H i ⊆ gdSetOp f H_bar i := by
      rw [← congrFun hinv i]
      exact gdSetOp_mono f (fun j ↦ Metric.subset_semimetricClosure d (H j)) i
    exact Metric.semimetricClosure_minimal hsub_H (hcpt_T.isSemimetricClosed hd_reg)

/-- Uniqueness of nonempty bounded closed $T$-invariant tuples in $\overline{\mathcal{F}}(X)^q$. -/
theorem eq_of_closedBounded_gdInvariant {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    [NeZero q] [∀ i j, Finite (E i j)] (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    {H₁ H₂ : Fin q → Set X}
    (h₁ : ∀ i, (H₁ i).Nonempty ∧ Metric.IsSemimetricBounded d (H₁ i) ∧
      Metric.IsSemimetricClosed d (H₁ i))
    (h₂ : ∀ i, (H₂ i).Nonempty ∧ Metric.IsSemimetricBounded d (H₂ i) ∧
      Metric.IsSemimetricClosed d (H₂ i))
    (hinv₁ : IsGDInvariant f H₁) (hinv₂ : IsGDInvariant f H₂) :
    H₁ = H₂ := by
  let _ : ∀ a b, Fintype (E a b) := fun a b ↦ Fintype.ofFinite (E a b)
  let B₁ : Fin q → Metric.SemimetricBoundedSet d := fun i ↦ ⟨H₁ i, (h₁ i).1, (h₁ i).2.1⟩
  let B₂ : Fin q → Metric.SemimetricBoundedSet d := fun i ↦ ⟨H₂ i, (h₂ i).1, (h₂ i).2.1⟩
  have hfix₁ : gdBoundedOp hd_norm hE hφ hf B₁ = B₁ :=
    funext fun i ↦ Metric.SemimetricBoundedSet.ext (congrFun hinv₁ i)
  have hfix₂ : gdBoundedOp hd_norm hE hφ hf B₂ = B₂ :=
    funext fun i ↦ Metric.SemimetricBoundedSet.ext (congrFun hinv₂ i)
  have hle : Metric.piMaxHausdorffDist d B₁ B₂ ≤
      gdMaxComparison hE φ (Metric.piMaxHausdorffDist d B₁ B₂) := by
    calc Metric.piMaxHausdorffDist d B₁ B₂
        = Metric.piMaxHausdorffDist d (gdBoundedOp hd_norm hE hφ hf B₁)
            (gdBoundedOp hd_norm hE hφ hf B₂) := by rw [hfix₁, hfix₂]
      _ ≤ gdMaxComparison hE φ (Metric.piMaxHausdorffDist d B₁ B₂) :=
          isSemimetricPhiContraction_gdBoundedOp hd_norm hE hφ hf B₁ B₂
  have hnn : 0 ≤ Metric.piMaxHausdorffDist d B₁ B₂ :=
    (Metric.semimetricHausdorffDist_nonneg d (B₁ 0) (B₂ 0)).trans
      (Metric.le_piMaxHausdorffDist d B₁ B₂ 0)
  have hd0 : Metric.piMaxHausdorffDist d B₁ B₂ = 0 := by
    by_contra hne
    have hpos : 0 < Metric.piMaxHausdorffDist d B₁ B₂ := lt_of_le_of_ne hnn (Ne.symm hne)
    exact lt_irrefl _ (hle.trans_lt
      ((isRightContComparison_gdMaxComparison hE hφ).isComparisonFunction.apply_lt_self hpos))
  funext i
  have hi0 : Metric.semimetricHausdorffDist d (H₁ i) (H₂ i) = 0 :=
    le_antisymm ((Metric.le_piMaxHausdorffDist d B₁ B₂ i).trans_eq hd0)
      (Metric.semimetricHausdorffDist_nonneg d (H₁ i) (H₂ i))
  exact (Metric.semimetricHausdorffDist_eq_zero_iff_eq hd_norm hd_reg
    (h₁ i).1 (h₁ i).2.1 (h₁ i).2.2 (h₂ i).1 (h₂ i).2.1 (h₂ i).2.2).mp hi0

/-- Bundled uniqueness of $T$-invariant elements in `Fin q → Metric.SemimetricClosedBoundedSet d`.
-/
theorem eq_of_semimetricClosedBoundedSet_gdInvariant {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    [NeZero q] [∀ i j, Finite (E i j)] (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    {H₁ H₂ : Fin q → Metric.SemimetricClosedBoundedSet d}
    (hinv₁ : IsGDInvariant f (fun i ↦ (H₁ i : Set X)))
    (hinv₂ : IsGDInvariant f (fun i ↦ (H₂ i : Set X))) :
    H₁ = H₂ := by
  have heq := eq_of_closedBounded_gdInvariant hd_norm hd_reg hE hφ hf
    (fun i ↦ ⟨(H₁ i).nonempty, (H₁ i).isBounded, (H₁ i).isClosed⟩)
    (fun i ↦ ⟨(H₂ i).nonempty, (H₂ i).isBounded, (H₂ i).isClosed⟩) hinv₁ hinv₂
  exact funext fun i ↦ Metric.SemimetricClosedBoundedSet.ext (congrFun heq i)

/-- At most one element of $\overline{\mathcal{F}}(X)^q$ is $T$-invariant. -/
theorem subsingleton_closedBounded_gdInvariant {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    [NeZero q] [∀ i j, Finite (E i j)] (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e)) :
    Subsingleton {H : Fin q → Metric.SemimetricClosedBoundedSet d //
      IsGDInvariant f (fun i ↦ (H i : Set X))} :=
  ⟨fun a b ↦ Subtype.ext
    (eq_of_semimetricClosedBoundedSet_gdInvariant hd_norm hd_reg hE hφ hf a.2 b.2)⟩

/-- Existence and uniqueness of a tuple of nonempty $d$-compact subsets that is $T$-invariant. -/
theorem existsUnique_compact_gdInvariant [Nonempty X] {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d) [NeZero q] [∀ i j, Finite (E i j)]
    (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e)) :
    ∃! H : Fin q → Set X,
      (∀ i, (H i).Nonempty ∧ Metric.IsSemimetricCompact d (H i)) ∧ IsGDInvariant f H := by
  obtain ⟨B, hB, hB_inv⟩ := exists_bounded_gdInvariant hd_norm hd_reg hd_comp hE hφ hf
  have hcl := isCompact_and_gdInvariant_semimetricClosure hd_reg hd_comp hE hφ hf hB hB_inv
  refine ⟨fun i ↦ Metric.semimetricClosure d (B i), hcl, fun K ⟨hK, hK_inv⟩ ↦ ?_⟩
  exact eq_of_closedBounded_gdInvariant hd_norm hd_reg hE hφ hf
    (fun i ↦ ⟨(hK i).1, (hK i).2.isSemimetricBounded hd_norm hd_reg,
      (hK i).2.isSemimetricClosed hd_reg⟩)
    (fun i ↦ ⟨(hcl.1 i).1, (hcl.1 i).2.isSemimetricBounded hd_norm hd_reg,
      (hcl.1 i).2.isSemimetricClosed hd_reg⟩)
    hK_inv hcl.2

/-- Bundled existence and uniqueness of a fixed point of `Dynamics.gdCompactOp` on
`Fin q → Metric.SemimetricCompactSet d`. -/
theorem existsUnique_fixedPt_gdCompactOp [Nonempty X] {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d) [NeZero q] [∀ i j, Finite (E i j)]
    (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e)) :
    ∃! K : Fin q → Metric.SemimetricCompactSet d,
      Function.IsFixedPt
        (gdCompactOp hd_reg.isSemimetric hE (fun a b e ↦ (hφ a b e).isComparisonFunction) hf)
        K := by
  obtain ⟨H, ⟨hH, hH_inv⟩, huniq⟩ :=
    existsUnique_compact_gdInvariant hd_norm hd_reg hd_comp hE hφ hf
  let K₀ : Fin q → Metric.SemimetricCompactSet d := fun i ↦ ⟨H i, (hH i).1, (hH i).2⟩
  refine ⟨K₀, funext fun i ↦ Metric.SemimetricCompactSet.ext (congrFun hH_inv i), fun K hK ↦ ?_⟩
  have hK_inv : IsGDInvariant f (fun i ↦ (K i : Set X)) :=
    funext fun i ↦ by simpa only [coe_gdCompactOp] using congrArg Subtype.val (congrFun hK.eq i)
  have heq := huniq (fun i ↦ (K i : Set X)) ⟨fun i ↦ ⟨(K i).nonempty, (K i).isCompact⟩, hK_inv⟩
  exact funext fun i ↦ Metric.SemimetricCompactSet.ext (congrFun heq i)

/-- Distinguished compact invariant set vector (graph-directed attractor) $\mathbf{H} \in
\mathcal{K}(X)^q$ of a weakly contractive graph-directed system. -/
noncomputable def gdAttractor [Nonempty X] {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d) [NeZero q] [∀ i j, Finite (E i j)]
    (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e)) :
    Fin q → Set X :=
  (existsUnique_compact_gdInvariant hd_norm hd_reg hd_comp hE hφ hf).choose

theorem gdAttractor_def [Nonempty X] {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d) [NeZero q] [∀ i j, Finite (E i j)]
    (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e)) :
    gdAttractor hd_norm hd_reg hd_comp hE hφ hf =
      (existsUnique_compact_gdInvariant hd_norm hd_reg hd_comp hE hφ hf).choose := rfl

/-- Each component of `Dynamics.gdAttractor` is nonempty. -/
theorem gdAttractor_nonempty [Nonempty X] {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d) [NeZero q] [∀ i j, Finite (E i j)]
    (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    (i : Fin q) :
    (gdAttractor hd_norm hd_reg hd_comp hE hφ hf i).Nonempty :=
  ((existsUnique_compact_gdInvariant hd_norm hd_reg hd_comp hE hφ hf).choose_spec.1.1 i).1

/-- Each component of `Dynamics.gdAttractor` is $d$-compact. -/
theorem gdAttractor_isSemimetricCompact [Nonempty X] {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d) [NeZero q] [∀ i j, Finite (E i j)]
    (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    (i : Fin q) :
    Metric.IsSemimetricCompact d (gdAttractor hd_norm hd_reg hd_comp hE hφ hf i) :=
  ((existsUnique_compact_gdInvariant hd_norm hd_reg hd_comp hE hφ hf).choose_spec.1.1 i).2

/-- `Dynamics.gdAttractor` is $T$-invariant. -/
theorem isGDInvariant_gdAttractor [Nonempty X] {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d) [NeZero q] [∀ i j, Finite (E i j)]
    (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e)) :
    IsGDInvariant f (gdAttractor hd_norm hd_reg hd_comp hE hφ hf) :=
  (existsUnique_compact_gdInvariant hd_norm hd_reg hd_comp hE hφ hf).choose_spec.1.2

@[simp] theorem gdSetOp_gdAttractor [Nonempty X] {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d) [NeZero q] [∀ i j, Finite (E i j)]
    (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e)) :
    gdSetOp f (gdAttractor hd_norm hd_reg hd_comp hE hφ hf) =
      gdAttractor hd_norm hd_reg hd_comp hE hφ hf :=
  isGDInvariant_gdAttractor hd_norm hd_reg hd_comp hE hφ hf

/-- Uniqueness characterization of `Dynamics.gdAttractor`: any $T$-invariant tuple of nonempty
$d$-compact subsets equals `gdAttractor`. -/
theorem eq_gdAttractor_of_compact_gdInvariant [Nonempty X] {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d) [NeZero q] [∀ i j, Finite (E i j)]
    (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    {H : Fin q → Set X} (hH : ∀ i, (H i).Nonempty ∧ Metric.IsSemimetricCompact d (H i))
    (hinv : IsGDInvariant f H) :
    H = gdAttractor hd_norm hd_reg hd_comp hE hφ hf :=
  (existsUnique_compact_gdInvariant hd_norm hd_reg hd_comp hE hφ hf).choose_spec.2 H ⟨hH, hinv⟩

/-- For *every* coordinatewise nonempty bounded $T$-subinvariant tuple $\mathbf{H}_0$, the
graph-directed attractor equals the coordinatewise closure $\overline{\bigcup_n T^n(\mathbf{H}_0)}$.
-/
theorem gdAttractor_eq_closure_iUnion_of_subinvariant [Nonempty X] {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d) [NeZero q] [∀ i j, Finite (E i j)]
    (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e))
    {H₀ : Fin q → Set X} (hH₀ : ∀ i, (H₀ i).Nonempty ∧ Metric.IsSemimetricBounded d (H₀ i))
    (hsub : IsGDSubinvariant f H₀) :
    gdAttractor hd_norm hd_reg hd_comp hE hφ hf =
      fun i ↦ Metric.semimetricClosure d (⋃ n : ℕ, ((gdSetOp f)^[n] H₀) i) := by
  have horb := isBounded_and_gdInvariant_iUnion_iterate_of_subinvariant
    hd_norm hd_reg hE hφ hf hH₀ hsub
  have hcl := isCompact_and_gdInvariant_semimetricClosure
    hd_reg hd_comp hE hφ hf horb.1 horb.2
  exact (eq_gdAttractor_of_compact_gdInvariant hd_norm hd_reg hd_comp hE hφ hf hcl.1 hcl.2).symm

/-- **Main Theorem** (`arXiv:2503.23423v2`, `\label{thm:main-construct-inv-GDM}`): there exists a
unique $T$-invariant tuple $\mathbf{H} \in \mathcal{K}(X)^q$, and there exists a $T$-subinvariant
product of singletons $\mathbf{H}_0 = (\{z_1\}, \dots, \{z_q\})$ whose iterated union closure
$\overline{\bigcup_n T^n(\mathbf{H}_0)}$ equals $\mathbf{H}$. -/
theorem existsUnique_compact_gdInvariant_and_singleton_approx [Nonempty X] {d : X → X → ℝ}
    (hd_norm : Metric.IsNormalSemimetric d) (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d) [NeZero q] [∀ i j, Finite (E i j)]
    (hE : ∀ i : Fin q, ∃ j : Fin q, Nonempty (E i j))
    {φ : ∀ i j, E i j → ℝ → ℝ} (hφ : ∀ i j (e : E i j), IsRightContComparison (φ i j e))
    {f : ∀ i j, E i j → X → X}
    (hf : ∀ i j (e : E i j), Metric.IsSemimetricPhiContraction d (φ i j e) (f i j e)) :
    (∃! H : Fin q → Set X,
      (∀ i, (H i).Nonempty ∧ Metric.IsSemimetricCompact d (H i)) ∧ IsGDInvariant f H) ∧
      ∃ z : Fin q → X,
        IsGDSubinvariant f (fun i ↦ ({z i} : Set X)) ∧
        gdAttractor hd_norm hd_reg hd_comp hE hφ hf =
          fun i ↦ Metric.semimetricClosure d
            (⋃ n : ℕ, ((gdSetOp f)^[n] (fun j ↦ ({z j} : Set X))) i) := by
  refine ⟨existsUnique_compact_gdInvariant hd_norm hd_reg hd_comp hE hφ hf, ?_⟩
  obtain ⟨z, hz_bdd, hz_sub⟩ := exists_singleton_gdSubinvariant hd_reg hd_comp hE hφ hf
  exact ⟨z, hz_sub,
    gdAttractor_eq_closure_iUnion_of_subinvariant hd_norm hd_reg hd_comp hE hφ hf hz_bdd hz_sub⟩

end CompactAttractorAndUniqueness

/-! ### Single-vertex ($q = 1$) Hutchinson self-similar attractor specialization -/

section HutchinsonSelfSimilar

variable {X ι : Type*}

/-- Classical iterated-function-system union operator $S(H) = \bigcup_{e \in \iota} g_e(H)$. -/
def ifsSetOp (g : ι → X → X) (H : Set X) : Set X := ⋃ e : ι, g e '' H
theorem ifsSetOp_def (g : ι → X → X) (H : Set X) : ifsSetOp g H = ⋃ e : ι, g e '' H := rfl

@[simp, grind =] theorem mem_ifsSetOp_iff {g : ι → X → X} {H : Set X} {x : X} :
    x ∈ ifsSetOp g H ↔ ∃ e : ι, ∃ y ∈ H, g e y = x := by
  simp [ifsSetOp_def]

/-- Monotonicity of `Dynamics.ifsSetOp` with respect to subset inclusion. -/
theorem ifsSetOp_mono (g : ι → X → X) {H₁ H₂ : Set X} (h : H₁ ⊆ H₂) :
    ifsSetOp g H₁ ⊆ ifsSetOp g H₂ := fun _ hx ↦
  let ⟨e, y, hy, hEq⟩ := mem_ifsSetOp_iff.mp hx
  mem_ifsSetOp_iff.mpr ⟨e, y, h hy, hEq⟩

private lemma gdSetOp_finOne_eq (g : ι → X → X) (H : Fin 1 → Set X) :
    gdSetOp (E := fun _ _ : Fin 1 ↦ ι) (fun _ _ ↦ g) H = fun _ ↦ ifsSetOp g (H 0) := by
  funext i; rw [Fin.eq_zero i]; ext x; simp [mem_gdSetOp_iff, mem_ifsSetOp_iff]

private lemma iterate_gdSetOp_finOne (g : ι → X → X) (n : ℕ) (H₀ : Set X) :
    ((gdSetOp (E := fun _ _ : Fin 1 ↦ ι) (fun _ _ ↦ g))^[n] (fun _ ↦ H₀)) =
      fun _ ↦ (ifsSetOp g)^[n] H₀ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, gdSetOp_finOne_eq]

/-- Existence and uniqueness of a nonempty $d$-compact invariant subset $K = S(K)$ for a finite
nonempty family of right-continuous $\varphi_e$-contractions ($q = 1$ specialization). -/
theorem existsUnique_compact_selfSimilar_attractor [Nonempty X] [Finite ι] [Nonempty ι]
    {d : X → X → ℝ} (hd_norm : Metric.IsNormalSemimetric d)
    (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d)
    {φ : ι → ℝ → ℝ} (hφ : ∀ e, IsRightContComparison (φ e))
    {g : ι → X → X} (hg : ∀ e, Metric.IsSemimetricPhiContraction d (φ e) (g e)) :
    ∃! K : Set X, (K.Nonempty ∧ Metric.IsSemimetricCompact d K) ∧ ifsSetOp g K = K := by
  have hE1 : ∀ _ : Fin 1, ∃ _ : Fin 1, Nonempty ι := fun _ ↦ ⟨0, inferInstance⟩
  obtain ⟨H, ⟨hH, hH_inv⟩, huniq⟩ := existsUnique_compact_gdInvariant
    (E := fun _ _ : Fin 1 ↦ ι) hd_norm hd_reg hd_comp hE1 (fun _ _ ↦ hφ) (fun _ _ ↦ hg)
  refine ⟨H 0, ⟨hH 0, ?_⟩, fun K ⟨hK, hK_inv⟩ ↦ ?_⟩
  · have h0 := congrFun hH_inv 0
    rwa [gdSetOp_finOne_eq] at h0
  · have hK_gd : IsGDInvariant (E := fun _ _ : Fin 1 ↦ ι) (fun _ _ ↦ g) (fun _ ↦ K) := by
      rw [isGDInvariant_iff, gdSetOp_finOne_eq]; funext _; exact hK_inv
    exact congrFun (huniq (fun _ ↦ K) ⟨fun _ ↦ hK, hK_gd⟩) 0

/-- Distinguished nonempty $d$-compact invariant subset (Hutchinson self-similar attractor) of a
finite nonempty weakly contractive IFS on $(X, d)$. -/
noncomputable def hutchinsonSemimetricAttractor [Nonempty X] [Finite ι] [Nonempty ι]
    {d : X → X → ℝ} (hd_norm : Metric.IsNormalSemimetric d)
    (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d)
    {φ : ι → ℝ → ℝ} (hφ : ∀ e, IsRightContComparison (φ e))
    {g : ι → X → X} (hg : ∀ e, Metric.IsSemimetricPhiContraction d (φ e) (g e)) : Set X :=
  (existsUnique_compact_selfSimilar_attractor hd_norm hd_reg hd_comp hφ hg).choose

theorem hutchinsonSemimetricAttractor_def [Nonempty X] [Finite ι] [Nonempty ι]
    {d : X → X → ℝ} (hd_norm : Metric.IsNormalSemimetric d)
    (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d)
    {φ : ι → ℝ → ℝ} (hφ : ∀ e, IsRightContComparison (φ e))
    {g : ι → X → X} (hg : ∀ e, Metric.IsSemimetricPhiContraction d (φ e) (g e)) :
    hutchinsonSemimetricAttractor hd_norm hd_reg hd_comp hφ hg =
      (existsUnique_compact_selfSimilar_attractor hd_norm hd_reg hd_comp hφ hg).choose := rfl

/-- `Dynamics.hutchinsonSemimetricAttractor` is nonempty and $d$-compact. -/
theorem hutchinsonSemimetricAttractor_nonempty_and_compact [Nonempty X] [Finite ι] [Nonempty ι]
    {d : X → X → ℝ} (hd_norm : Metric.IsNormalSemimetric d)
    (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d)
    {φ : ι → ℝ → ℝ} (hφ : ∀ e, IsRightContComparison (φ e))
    {g : ι → X → X} (hg : ∀ e, Metric.IsSemimetricPhiContraction d (φ e) (g e)) :
    (hutchinsonSemimetricAttractor hd_norm hd_reg hd_comp hφ hg).Nonempty ∧
      Metric.IsSemimetricCompact d (hutchinsonSemimetricAttractor hd_norm hd_reg hd_comp hφ hg) :=
  (existsUnique_compact_selfSimilar_attractor hd_norm hd_reg hd_comp hφ hg).choose_spec.1.1

@[simp] theorem ifsSetOp_hutchinsonSemimetricAttractor [Nonempty X] [Finite ι] [Nonempty ι]
    {d : X → X → ℝ} (hd_norm : Metric.IsNormalSemimetric d)
    (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d)
    {φ : ι → ℝ → ℝ} (hφ : ∀ e, IsRightContComparison (φ e))
    {g : ι → X → X} (hg : ∀ e, Metric.IsSemimetricPhiContraction d (φ e) (g e)) :
    ifsSetOp g (hutchinsonSemimetricAttractor hd_norm hd_reg hd_comp hφ hg) =
      hutchinsonSemimetricAttractor hd_norm hd_reg hd_comp hφ hg :=
  (existsUnique_compact_selfSimilar_attractor hd_norm hd_reg hd_comp hφ hg).choose_spec.1.2

/-- Uniqueness characterization of `Dynamics.hutchinsonSemimetricAttractor`. -/
theorem eq_hutchinsonSemimetricAttractor_of_compact_invariant [Nonempty X] [Finite ι] [Nonempty ι]
    {d : X → X → ℝ} (hd_norm : Metric.IsNormalSemimetric d)
    (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d)
    {φ : ι → ℝ → ℝ} (hφ : ∀ e, IsRightContComparison (φ e))
    {g : ι → X → X} (hg : ∀ e, Metric.IsSemimetricPhiContraction d (φ e) (g e))
    {K : Set X} (hK : K.Nonempty ∧ Metric.IsSemimetricCompact d K) (hinv : ifsSetOp g K = K) :
    K = hutchinsonSemimetricAttractor hd_norm hd_reg hd_comp hφ hg :=
  (existsUnique_compact_selfSimilar_attractor hd_norm hd_reg hd_comp hφ hg).choose_spec.2 K
    ⟨hK, hinv⟩

/-- For any nonempty $d$-bounded subinvariant subset $H_0 \subseteq S(H_0)$, the self-similar
attractor equals $\overline{\bigcup_{n \ge 0} S^n(H_0)}$. -/
theorem hutchinsonSemimetricAttractor_eq_closure_iUnion_of_subinvariant [Nonempty X] [Finite ι]
    [Nonempty ι] {d : X → X → ℝ} (hd_norm : Metric.IsNormalSemimetric d)
    (hd_reg : _root_.Metric.IsRegularSemimetric d)
    (hd_comp : _root_.Metric.IsSemimetricComplete d)
    {φ : ι → ℝ → ℝ} (hφ : ∀ e, IsRightContComparison (φ e))
    {g : ι → X → X} (hg : ∀ e, Metric.IsSemimetricPhiContraction d (φ e) (g e))
    {H₀ : Set X} (hH₀ : H₀.Nonempty ∧ Metric.IsSemimetricBounded d H₀)
    (hsub : H₀ ⊆ ifsSetOp g H₀) :
    hutchinsonSemimetricAttractor hd_norm hd_reg hd_comp hφ hg =
      Metric.semimetricClosure d (⋃ n : ℕ, (ifsSetOp g)^[n] H₀) := by
  have hE1 : ∀ _ : Fin 1, ∃ _ : Fin 1, Nonempty ι := fun _ ↦ ⟨0, inferInstance⟩
  have hsub1 : IsGDSubinvariant (E := fun _ _ : Fin 1 ↦ ι) (fun _ _ ↦ g) (fun _ ↦ H₀) := by
    rw [isGDSubinvariant_iff, gdSetOp_finOne_eq]; exact fun _ ↦ hsub
  have horb := isBounded_and_gdInvariant_iUnion_iterate_of_subinvariant
    (E := fun _ _ : Fin 1 ↦ ι) hd_norm hd_reg hE1 (fun _ _ ↦ hφ) (fun _ _ ↦ hg)
    (fun _ ↦ hH₀) hsub1
  have hcl := isCompact_and_gdInvariant_semimetricClosure
    (E := fun _ _ : Fin 1 ↦ ι) hd_reg hd_comp hE1 (fun _ _ ↦ hφ) (fun _ _ ↦ hg) horb.1 horb.2
  have hcl0_inv : ifsSetOp g (Metric.semimetricClosure d
      (⋃ n : ℕ, ((gdSetOp (E := fun _ _ : Fin 1 ↦ ι) (fun _ _ ↦ g))^[n] (fun _ ↦ H₀)) 0)) =
      Metric.semimetricClosure d
        (⋃ n : ℕ, ((gdSetOp (E := fun _ _ : Fin 1 ↦ ι) (fun _ _ ↦ g))^[n] (fun _ ↦ H₀)) 0) := by
    have h0 := congrFun hcl.2 0
    rwa [gdSetOp_finOne_eq] at h0
  have heq := (eq_hutchinsonSemimetricAttractor_of_compact_invariant
    hd_norm hd_reg hd_comp hφ hg (hcl.1 0) hcl0_inv).symm
  simpa only [iterate_gdSetOp_finOne] using heq

end HutchinsonSelfSimilar

end Dynamics

end Papers.arxiv_2503_23423
