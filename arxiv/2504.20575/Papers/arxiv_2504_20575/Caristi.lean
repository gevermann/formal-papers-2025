module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natthaya Boonyam, Parin Chaipunya, Poom Kumam, "Variational principles using a non-symmetric
non-triangular distance", arXiv:2504.20575 (v1), https://arxiv.org/abs/2504.20575v1. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_20575/README.md. -/

public import Papers.arxiv_2504_20575.Ekeland

/-!
# Caristi Fixed Point Theorem for Set-Valued Maps on Non-Symmetric Distances

Formalization of Section 5 of *Variational principles using a non-symmetric non-triangular
distance* (`arXiv:2504.20575v1`), establishing the swapped product distance $\rho((x, y), (x', y'))
= d(x', x) + d(y', y)$, fixed point and endpoint sets $\mathrm{fix}(T)$ and $\mathrm{end}(T)$,
the repaired set-valued Caristi fixed point theorem, counterexamples showing the necessity of
left completeness, local triangularity, nonempty values/properness, and the distinction between
$\mathrm{fix}(T)$ and $\mathrm{end}(T)$, plus an intended-domain non-vacuity witness on
$(\mathbb{R}, d_{\mathrm{loc}})$.

## Main declarations

- `Papers.arxiv_2504_20575.swapProdDist`: swapped product distance
  $\rho((x, y), (x', y')) := d(x', x) + d(y', y)$ on $X \times X$, together with directional
  convergence, completeness, Hausdorffness, continuity, and local-triangularity transfer lemmas.
- `Papers.arxiv_2504_20575.IsJointlyLeftSeqContinuous`: joint left sequential $d$-continuity of
  a distance function $d$.
- `Papers.arxiv_2504_20575.fixedPoints` and `Papers.arxiv_2504_20575.endPoints`: fixed point
  set $\mathrm{fix}(T) = \{x \in X \mid x \in T(x)\}$ and endpoint set
  $\mathrm{end}(T) = \{x \in X \mid T(x) = \{x\}\}$ of a set-valued map
  $T \colon X \to \mathcal{P}(X)$.
- `Papers.arxiv_2504_20575.caristi_fixed_point`: repaired set-valued Caristi fixed point theorem
  (`main.tex` lines 627–664), deducing $\mathrm{end}(T) \ne \emptyset$ and
  $\mathrm{fix}(T) \ne \emptyset$ via the weak Ekeland variational principle on
  $(X \times X, \rho)$.
- `Papers.arxiv_2504_20575.not_caristi_realQuarticBregman`,
  `Papers.arxiv_2504_20575.not_caristi_of_not_leftComplete`, and
  `Papers.arxiv_2504_20575.not_fix_eq_end_caristi`: genuine counterexamples to the unguarded
  statements in Theorem 5.1.
- `Papers.arxiv_2504_20575.caristi_asymLocalDist_witness`: intended-domain non-vacuity witness on
  $(\mathbb{R}, d_{\mathrm{loc}})$ with a non-singleton set-valued contraction.

## Source correspondence

Read against `main.tex` (`arXiv:2504.20575v1`):

- Section 5, Theorem 5.1 (`main.tex` lines 627–664):
  `Papers.arxiv_2504_20575.swapProdDist`, `Papers.arxiv_2504_20575.fixedPoints`,
  `Papers.arxiv_2504_20575.endPoints`, `Papers.arxiv_2504_20575.caristi_fixed_point`,
  `Papers.arxiv_2504_20575.not_caristi_realQuarticBregman`,
  `Papers.arxiv_2504_20575.not_caristi_of_not_leftComplete`,
  `Papers.arxiv_2504_20575.not_fix_eq_end_caristi`.

## Formalization Notes

- In Section 5, Theorem 5.1 (`main.tex` lines 627–664), four refinements are required for soundness:
  (1) Because $\rho((x, y), (x', y')) := d(x', x) + d(y', y)$ (`main.tex` line 636) swaps the
  arguments of $d$, right $\rho$-convergence and right $\rho$-Cauchyness on $X \times X$
  correspond to *left* $d$-convergence and *left* $d$-Cauchyness on $X$; on $\mathbb{N}$ with
  $d(m, n) = 0$ ($m = n$), $2^{-m}$ ($m < n$), $1$ ($m > n$), $d$ is right complete, right
  Hausdorff, and jointly right sequentially continuous, $\varphi(n) = 2^{1 - n}$, and
  $T(n) = \{n + 1\}$ satisfies $\varphi(n + 1) = \varphi(n) - d(n, n + 1)$ with closed graph, yet
  $\mathrm{fix}(T) = \emptyset$ (`not_caristi_of_not_leftComplete`).
  (2) As in Section 4, applying the weak Ekeland variational principle to $\rho$ requires a local
  triangle threshold `IsLocallyTriangular d r` ($r > 0$); on $(\mathbb{R}, D_4)$ with
  $\varphi(x) = e^{-x}$ and $T(x) = \{x + e^{-x}/(5(x^2 + 1))\}$, all original hypotheses hold
  yet $\mathrm{fix}(T) = \emptyset$ (`not_caristi_realQuarticBregman`).
  (3) Nonempty-valuedness $\forall x,\, T(x) \ne \emptyset$ and properness
  $\exists x_0,\, \varphi(x_0) < +\infty$ are required so that $f$ is proper on $\mathrm{gr}\, T$
  and $T(\bar{y}) \ne \emptyset$.
  (4) The variational argument yields an endpoint $\bar{y} \in \mathrm{end}(T) \subseteq
  \mathrm{fix}(T)$ ($\mathrm{end}(T) \ne \emptyset$), whereas $\mathrm{fix}(T) = \mathrm{end}(T)$
  fails even on a two-point discrete metric space with $\varphi(0) = 1, \varphi(1) = 0$,
  $T(0) = \{0, 1\}$, and $T(1) = \{1\}$ (`not_fix_eq_end_caristi`).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_20575

section SwappedProductDistance

variable {X : Type*}

/-- Joint left sequential $d$-continuity of a distance function $d \colon X \times X \to
\mathbb{R}$: whenever $(x_i)$ is left $d$-convergent to $x$ and $(y_i)$ is left $d$-convergent
to $y$, $\lim_{i \to \infty} d(x_i, y_i) = d(x, y)$. -/
def IsJointlyLeftSeqContinuous (d : X → X → ℝ) : Prop :=
  ∀ ⦃u v : ℕ → X⦄ ⦃x y : X⦄,
    LeftConvergesTo d u x → LeftConvergesTo d v y →
      Tendsto (fun i ↦ d (u i) (v i)) atTop (𝓝 (d x y))

theorem isJointlyLeftSeqContinuous_def (d : X → X → ℝ) :
    IsJointlyLeftSeqContinuous d =
      (∀ ⦃u v : ℕ → X⦄ ⦃x y : X⦄,
        LeftConvergesTo d u x → LeftConvergesTo d v y →
          Tendsto (fun i ↦ d (u i) (v i)) atTop (𝓝 (d x y))) := rfl

@[grind =]
theorem isJointlyLeftSeqContinuous_iff {d : X → X → ℝ} :
    IsJointlyLeftSeqContinuous d ↔
      ∀ ⦃u v : ℕ → X⦄ ⦃x y : X⦄,
        LeftConvergesTo d u x → LeftConvergesTo d v y →
          Tendsto (fun i ↦ d (u i) (v i)) atTop (𝓝 (d x y)) := Iff.rfl

/-- Swapped product distance $\rho((x, y), (x', y')) := d(x', x) + d(y', y)$ on $X \times X$
(`\eqref{eqn: rho swaps d}`, `main.tex` line 636). -/
def swapProdDist (d : X → X → ℝ) (p q : X × X) : ℝ :=
  d q.1 p.1 + d q.2 p.2

theorem swapProdDist_def (d : X → X → ℝ) (p q : X × X) :
    swapProdDist d p q = d q.1 p.1 + d q.2 p.2 := rfl

@[simp, grind =]
theorem swapProdDist_apply (d : X → X → ℝ) (p q : X × X) :
    swapProdDist d p q = d q.1 p.1 + d q.2 p.2 := rfl

theorem isDistanceFunction_swapProdDist {d : X → X → ℝ} (hd : IsDistanceFunction d) :
    IsDistanceFunction (swapProdDist d) := by
  refine ⟨fun p q ↦ add_nonneg (hd.nonneg q.1 p.1) (hd.nonneg q.2 p.2), fun p q ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · rw [swapProdDist_apply] at h
    have h1 : d q.1 p.1 = 0 :=
      le_antisymm (by linarith [hd.nonneg q.2 p.2]) (hd.nonneg q.1 p.1)
    have h2 : d q.2 p.2 = 0 :=
      le_antisymm (by linarith [hd.nonneg q.1 p.1]) (hd.nonneg q.2 p.2)
    exact Prod.ext (hd.eq_of_eq_zero h1).symm (hd.eq_of_eq_zero h2).symm
  · rintro rfl
    simp [hd.self]

/-- Right $\rho$-convergence in $X \times X$ coincides with componentwise *left* $d$-convergence in
$X$. -/
@[grind =]
theorem rightConvergesTo_swapProdDist_iff {d : X → X → ℝ} (hd : IsDistanceFunction d)
    {w : ℕ → X × X} {p : X × X} :
    RightConvergesTo (swapProdDist d) w p ↔
      LeftConvergesTo d (fun i ↦ (w i).1) p.1 ∧ LeftConvergesTo d (fun i ↦ (w i).2) p.2 := by
  constructor
  · intro h
    exact ⟨squeeze_zero (fun i ↦ hd.nonneg (w i).1 p.1)
        (fun i ↦ le_add_of_nonneg_right (hd.nonneg (w i).2 p.2)) h,
      squeeze_zero (fun i ↦ hd.nonneg (w i).2 p.2)
        (fun i ↦ le_add_of_nonneg_left (hd.nonneg (w i).1 p.1)) h⟩
  · rintro ⟨h1, h2⟩
    rw [rightConvergesTo_iff]
    simpa [swapProdDist] using (leftConvergesTo_iff.mp h1).add (leftConvergesTo_iff.mp h2)

theorem isRightHausdorff_swapProdDist {d : X → X → ℝ} (hd : IsDistanceFunction d)
    (hhaus : IsLeftHausdorff d) : IsRightHausdorff (swapProdDist d) := by
  intro w p q hp hq
  have hp' := (rightConvergesTo_swapProdDist_iff hd).mp hp
  have hq' := (rightConvergesTo_swapProdDist_iff hd).mp hq
  exact Prod.ext (hhaus hp'.1 hq'.1) (hhaus hp'.2 hq'.2)

theorem isRightComplete_swapProdDist {d : X → X → ℝ} (hd : IsDistanceFunction d)
    (hcomp : IsLeftComplete d) : IsRightComplete (swapProdDist d) := by
  intro w hw
  have h1 : IsLeftCauchySeq d (fun i ↦ (w i).1) := by
    rw [isLeftCauchySeq_iff_eps]
    intro ε hε
    obtain ⟨N, hN⟩ := isRightCauchySeq_iff_eps.mp hw ε hε
    refine ⟨N, fun i hi j hji ↦ ?_⟩
    have hlt := hN i hi j hji
    rw [swapProdDist_apply] at hlt
    linarith [hd.nonneg (w i).2 (w j).2]
  have h2 : IsLeftCauchySeq d (fun i ↦ (w i).2) := by
    rw [isLeftCauchySeq_iff_eps]
    intro ε hε
    obtain ⟨N, hN⟩ := isRightCauchySeq_iff_eps.mp hw ε hε
    refine ⟨N, fun i hi j hji ↦ ?_⟩
    have hlt := hN i hi j hji
    rw [swapProdDist_apply] at hlt
    linarith [hd.nonneg (w i).1 (w j).1]
  obtain ⟨x, hx⟩ := hcomp _ h1
  obtain ⟨y, hy⟩ := hcomp _ h2
  exact ⟨(x, y), (rightConvergesTo_swapProdDist_iff hd).mpr ⟨hx, hy⟩⟩

theorem isJointlyRightSeqContinuous_swapProdDist {d : X → X → ℝ} (hd : IsDistanceFunction d)
    (hjoint : IsJointlyLeftSeqContinuous d) :
    IsJointlyRightSeqContinuous (swapProdDist d) := by
  intro u v p q hu hv
  have hu' := (rightConvergesTo_swapProdDist_iff hd).mp hu
  have hv' := (rightConvergesTo_swapProdDist_iff hd).mp hv
  exact (hjoint hv'.1 hu'.1).add (hjoint hv'.2 hu'.2)

theorem isLocallyTriangular_swapProdDist {d : X → X → ℝ} (hd : IsDistanceFunction d)
    {r : ℝ} (htri : IsLocallyTriangular d r) :
    IsLocallyTriangular (swapProdDist d) r := by
  intro p q s hlt
  simp only [swapProdDist_apply] at hlt ⊢
  have h1 : d s.1 q.1 + d q.1 p.1 < r := by
    linarith [hd.nonneg q.2 p.2, hd.nonneg s.2 q.2]
  have h2 : d s.2 q.2 + d q.2 p.2 < r := by
    linarith [hd.nonneg q.1 p.1, hd.nonneg s.1 q.1]
  linarith [htri h1, htri h2]

end SwappedProductDistance

/-! ### Fixed Points, Endpoints, and Repaired Set-Valued Caristi Theorem -/

section CaristiTheorem

variable {X : Type*}

/-- Fixed point set $\mathrm{fix}(T) := \{x \in X \mid x \in T(x)\}$ of a set-valued map
$T \colon X \to \mathcal{P}(X)$ (`main.tex` line 638). -/
def fixedPoints (T : X → Set X) : Set X :=
  {x : X | x ∈ T x}

theorem fixedPoints_def (T : X → Set X) : fixedPoints T = {x : X | x ∈ T x} := rfl

@[simp, grind =]
theorem mem_fixedPoints_iff {T : X → Set X} {x : X} : x ∈ fixedPoints T ↔ x ∈ T x := Iff.rfl

/-- Endpoint set $\mathrm{end}(T) := \{x \in X \mid T(x) = \{x\}\}$ of a set-valued map
$T \colon X \to \mathcal{P}(X)$ (`main.tex` line 639). -/
def endPoints (T : X → Set X) : Set X :=
  {x : X | T x = {x}}

theorem endPoints_def (T : X → Set X) : endPoints T = {x : X | T x = {x}} := rfl

@[simp, grind =]
theorem mem_endPoints_iff {T : X → Set X} {x : X} : x ∈ endPoints T ↔ T x = {x} := Iff.rfl

/-- Every endpoint of $T$ is a fixed point of $T$. -/
theorem endPoints_subset_fixedPoints (T : X → Set X) : endPoints T ⊆ fixedPoints T := by
  intro x hx
  rw [mem_endPoints_iff] at hx
  rw [mem_fixedPoints_iff, hx]
  exact mem_singleton x

/-- Indicator formulation of Caristi's dissipative inequality
$\varphi(y) \le \varphi(x) - d(x, y) + \iota_{\mathrm{gr}\, T}(x, y)$ (`main.tex` line 631) is
equivalent to $\varphi(y) + d(x, y) \le \varphi(x)$ for all $(x, y) \in \mathrm{gr}\, T$. -/
theorem caristi_indicator_ineq_iff {d : X → X → ℝ} {φ : X → WithTop ℝ} {T : X → Set X} :
    (∀ x y : X, φ y ≤ φ x + ((-d x y : ℝ) : WithTop ℝ) +
      charIndicator {p : X × X | p.2 ∈ T p.1} (x, y)) ↔
    (∀ x y : X, y ∈ T x → φ y + (d x y : WithTop ℝ) ≤ φ x) := by
  let grT : Set (X × X) := {p : X × X | p.2 ∈ T p.1}
  constructor
  · intro h x y hyT
    have hxy := h x y
    change φ y ≤ φ x + ((-d x y : ℝ) : WithTop ℝ) + charIndicator grT (x, y) at hxy
    rw [charIndicator_of_mem (C := grT) hyT, add_zero] at hxy
    cases hφx : φ x using WithTop.recTopCoe with
    | top => exact le_top
    | coe rx =>
      rw [hφx] at hxy
      cases hφy : φ y using WithTop.recTopCoe with
      | top =>
        rw [hφy, ← WithTop.coe_add] at hxy
        exact False.elim ((WithTop.coe_lt_top _).not_ge hxy)
      | coe ry =>
        rw [hφy] at hxy
        rw [← WithTop.coe_add, WithTop.coe_le_coe] at hxy ⊢
        linarith
  · intro h x y
    change φ y ≤ φ x + ((-d x y : ℝ) : WithTop ℝ) + charIndicator grT (x, y)
    by_cases hyT : y ∈ T x
    · rw [charIndicator_of_mem (C := grT) hyT, add_zero]
      have hxy := h x y hyT
      cases hφx : φ x using WithTop.recTopCoe with
      | top => simp
      | coe rx =>
        rw [hφx] at hxy
        cases hφy : φ y using WithTop.recTopCoe with
        | top =>
          rw [hφy, top_add] at hxy
          exact False.elim ((WithTop.coe_lt_top _).not_ge hxy)
        | coe ry =>
          rw [hφy] at hxy
          rw [← WithTop.coe_add, WithTop.coe_le_coe] at hxy ⊢
          linarith
    · rw [charIndicator_of_notMem (C := grT) hyT, add_top]
      exact le_top

/-- **Set-valued Caristi fixed point theorem** (`main.tex` lines 627–664, repaired): let $d$ be a
left complete, left Hausdorff, jointly left sequentially $d$-continuous distance function on $X$
satisfying `IsLocallyTriangular d r` for some $r > 0$. Let $\varphi \colon X \to \mathbb{R} \cup
\{+\infty\}$ be left sequentially $d$-lower semicontinuous, bounded below, and finite at some
$x_0 \in X$, and let $T \colon X \to \mathcal{P}(X)$ have nonempty values, right sequentially
$\rho$-closed graph in $(X \times X, \rho)$, and satisfy
$\varphi(y) \le \varphi(x) - d(x, y) + \iota_{\mathrm{gr}\, T}(x, y)$ for all $x, y \in X$.
Then $T$ admits an endpoint $\bar{y} \in \mathrm{end}(T) \subseteq \mathrm{fix}(T)$; in
particular, both $\mathrm{end}(T)$ and $\mathrm{fix}(T)$ are nonempty. -/
theorem caristi_fixed_point {d : X → X → ℝ} (hd : IsDistanceFunction d)
    (hcomp : IsLeftComplete d) (hhaus : IsLeftHausdorff d)
    {r : ℝ} (hr : 0 < r) (htri : IsLocallyTriangular d r)
    (hd_joint : IsJointlyLeftSeqContinuous d)
    {φ : X → WithTop ℝ} (hφ : IsLeftSeqLSC d φ) (hbdd : BddBelow (range φ))
    (hproper : ∃ x₀ : X, φ x₀ ≠ ⊤)
    {T : X → Set X} (hT_ne : ∀ x : X, (T x).Nonempty)
    (hcaristi : ∀ x y : X, φ y ≤ φ x + ((-d x y : ℝ) : WithTop ℝ) +
      charIndicator {p : X × X | p.2 ∈ T p.1} (x, y))
    (hgr_closed : IsRightSeqClosed (swapProdDist d) {p : X × X | p.2 ∈ T p.1}) :
    (endPoints T).Nonempty ∧ (fixedPoints T).Nonempty := by
  have hcaristi' : ∀ x y : X, y ∈ T x → φ y + (d x y : WithTop ℝ) ≤ φ x :=
    caristi_indicator_ineq_iff.mp hcaristi
  let ρ : X × X → X × X → ℝ := swapProdDist d
  have hρ_dist : IsDistanceFunction ρ := isDistanceFunction_swapProdDist hd
  have hρ_comp : IsRightComplete ρ := isRightComplete_swapProdDist hd hcomp
  have hρ_haus : IsRightHausdorff ρ := isRightHausdorff_swapProdDist hd hhaus
  have hρ_tri : IsLocallyTriangular ρ r := isLocallyTriangular_swapProdDist hd htri
  have hρ_joint : IsJointlyRightSeqContinuous ρ :=
    isJointlyRightSeqContinuous_swapProdDist hd hd_joint
  have hρ_fst_lsc : ∀ p : X × X, IsRightSeqLSC ρ (fun q ↦ (ρ q p : WithTop ℝ)) :=
    (hρ_joint.isSeparatelyRightSeqContinuous hρ_dist).isSeparatelyRightSeqLSC.2
  let grT : Set (X × X) := {p : X × X | p.2 ∈ T p.1}
  let ε : ℝ := 1 / 4
  have hε : 0 < ε := by norm_num
  let f : X × X → WithTop ℝ := fun p ↦
    φ p.1 + ((-(1 - ε) * d p.1 p.2 : ℝ) : WithTop ℝ) + charIndicator grT p
  have hf_lsc : IsRightSeqLSC ρ f := by
    have h1 : IsRightSeqLSC ρ (fun p : X × X ↦ φ p.1) := by
      intro p u hu
      exact hφ p.1 ((rightConvergesTo_swapProdDist_iff hd).mp hu).1
    have h2 : IsRightSeqLSC ρ (fun p : X × X ↦ ((-(1 - ε) * d p.1 p.2 : ℝ) : WithTop ℝ)) := by
      refine IsRightSeqContinuous.isRightSeqLSC fun p ↦ isRightSeqContinuousAt_coe_iff.mpr ?_
      intro u hu
      have hu' := (rightConvergesTo_swapProdDist_iff hd).mp hu
      exact tendsto_const_nhds.mul (hd_joint hu'.1 hu'.2)
    have h3 : IsRightSeqLSC ρ (charIndicator grT) :=
      isRightSeqLSC_charIndicator_iff.mpr hgr_closed
    exact (h1.add h2).add h3
  obtain ⟨m, hm⟩ := bddBelow_range_withTop_iff.mp hbdd
  have hf_bdd : BddBelow (range f) := by
    refine bddBelow_range_withTop_iff.mpr ⟨m, fun p ↦ ?_⟩
    by_cases hp : p ∈ grT
    · dsimp only [f]
      rw [charIndicator_of_mem (C := grT) hp, add_zero]
      cases hφ1 : φ p.1 using WithTop.recTopCoe with
      | top => simp
      | coe r₁ =>
        have hstep := hcaristi' p.1 p.2 hp
        rw [hφ1] at hstep
        have hφ2_fin : φ p.2 ≠ ⊤ :=
          (lt_of_le_of_lt ((le_add_of_nonneg_right
            (WithTop.coe_le_coe.mpr (hd.nonneg p.1 p.2))).trans hstep)
            (WithTop.coe_lt_top r₁)).ne
        obtain ⟨r₂, hr₂⟩ := WithTop.ne_top_iff_exists.mp hφ2_fin
        rw [← hr₂, ← WithTop.coe_add, WithTop.coe_le_coe] at hstep
        have hm2 : m ≤ r₂ := WithTop.coe_le_coe.mp (hr₂ ▸ hm p.2)
        rw [← WithTop.coe_add, WithTop.coe_le_coe]
        nlinarith [hd.nonneg p.1 p.2]
    · simp [f, hp]
  obtain ⟨x₀, hx₀⟩ := hproper
  obtain ⟨y₀, hy₀⟩ := hT_ne x₀
  let _ : Nonempty (X × X) := ⟨(x₀, y₀)⟩
  obtain ⟨⟨x_bar, y_bar⟩, hmin⟩ :=
    ekeland_weak hρ_dist hρ_comp hρ_haus hr hρ_tri hρ_fst_lsc hf_lsc hf_bdd hε
  -- Show `(x_bar, y_bar) ∈ grT` and `φ x_bar ≠ ⊤` by comparing against `(x₀, y₀)`.
  have hf_x0y0_fin : f (x₀, y₀) ≠ ⊤ := by
    dsimp only [f]
    rw [charIndicator_of_mem (C := grT) hy₀, add_zero]
    exact WithTop.add_ne_top.mpr ⟨hx₀, WithTop.coe_ne_top⟩
  have hf_bar_fin : f (x_bar, y_bar) ≠ ⊤ := by
    have h0 := hmin (x₀, y₀)
    have hrhs_fin : f (x₀, y₀) + ((ε * ρ (x₀, y₀) (x_bar, y_bar) : ℝ) : WithTop ℝ) ≠ ⊤ :=
      WithTop.add_ne_top.mpr ⟨hf_x0y0_fin, WithTop.coe_ne_top⟩
    exact (lt_of_le_of_lt h0 (lt_top_iff_ne_top.mpr hrhs_fin)).ne
  have hbar_gr : (x_bar, y_bar) ∈ grT := by
    by_contra hnot
    simp [f, hnot] at hf_bar_fin
  have hφ_xbar_fin : φ x_bar ≠ ⊤ := by
    intro htop
    simp [f, htop] at hf_bar_fin
  obtain ⟨rx, hrx⟩ := WithTop.ne_top_iff_exists.mp hφ_xbar_fin
  have hcar_bar := hcaristi' x_bar y_bar hbar_gr
  rw [← hrx] at hcar_bar
  have hφ_ybar_fin : φ y_bar ≠ ⊤ :=
    (lt_of_le_of_lt ((le_add_of_nonneg_right
      (WithTop.coe_le_coe.mpr (hd.nonneg x_bar y_bar))).trans hcar_bar)
      (WithTop.coe_lt_top rx)).ne
  obtain ⟨ry, hry⟩ := WithTop.ne_top_iff_exists.mp hφ_ybar_fin
  rw [← hry, ← WithTop.coe_add, WithTop.coe_le_coe] at hcar_bar
  -- Every `z_bar ∈ T y_bar` must equal `y_bar`.
  have hT_sub : ∀ z_bar ∈ T y_bar, z_bar = y_bar := by
    intro z_bar hz_bar
    have hmin_step := hmin (y_bar, z_bar)
    have hcar_step := hcaristi' y_bar z_bar hz_bar
    rw [← hry] at hcar_step
    have hφ_zbar_fin : φ z_bar ≠ ⊤ :=
      (lt_of_le_of_lt ((le_add_of_nonneg_right
        (WithTop.coe_le_coe.mpr (hd.nonneg y_bar z_bar))).trans hcar_step)
        (WithTop.coe_lt_top ry)).ne
    obtain ⟨rz, hrz⟩ := WithTop.ne_top_iff_exists.mp hφ_zbar_fin
    rw [← hrz, ← WithTop.coe_add, WithTop.coe_le_coe] at hcar_step
    dsimp only [f, ρ] at hmin_step
    rw [charIndicator_of_mem (C := grT) hbar_gr, charIndicator_of_mem (C := grT) hz_bar,
      add_zero, add_zero, ← hrx, ← hry, swapProdDist_apply, ← WithTop.coe_add,
      ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hmin_step
    dsimp only [ε] at hmin_step
    have hdyz_zero : d y_bar z_bar = 0 :=
      le_antisymm (by nlinarith [hd.nonneg x_bar y_bar, hd.nonneg y_bar z_bar])
        (hd.nonneg y_bar z_bar)
    exact (hd.eq_of_eq_zero hdyz_zero).symm
  obtain ⟨z₀, hz₀⟩ := hT_ne y_bar
  have hz₀_eq : z₀ = y_bar := hT_sub z₀ hz₀
  have hybar_mem : y_bar ∈ T y_bar := hz₀_eq ▸ hz₀
  have hybar_end : y_bar ∈ endPoints T := by
    rw [mem_endPoints_iff]
    exact Subset.antisymm (fun z hz ↦ mem_singleton_iff.mpr (hT_sub z hz))
      (singleton_subset_iff.mpr hybar_mem)
  exact ⟨⟨y_bar, hybar_end⟩, ⟨y_bar, endPoints_subset_fixedPoints T hybar_end⟩⟩

end CaristiTheorem

/-! ### Counterexamples to Unguarded Theorem 5.1 and Intended-Domain Witness -/

section CaristiCounterexamplesAndWitness

/-- **Counterexample 1 (necessity of local triangularity)**: on $(\mathbb{R}, D_4)$ with the
smooth convex potential $\varphi(x) = e^{-x}$ and the continuous single-valued map
$T(x) = \{x + e^{-x} / (5(x^2 + 1))\}$, every original hypothesis of Theorem 5.1 holds (including
bilateral completeness, Hausdorffness, joint continuity, nonempty values, closed graph, and the
Caristi inequality), yet $\mathrm{fix}(T) = \emptyset$. -/
theorem not_caristi_realQuarticBregman :
    let d := realQuarticBregman
    let φ : ℝ → WithTop ℝ := fun x ↦ ((Real.exp (-x) : ℝ) : WithTop ℝ)
    let T : ℝ → Set ℝ := fun x ↦ {x + min 1 (Real.exp (-x) / (5 * (x ^ 2 + 1)))}
    IsDistanceFunction d ∧ IsLeftComplete d ∧ IsLeftHausdorff d ∧
      IsJointlyLeftSeqContinuous d ∧ IsLeftSeqLSC d φ ∧ BddBelow (range φ) ∧
      (∀ x : ℝ, (T x).Nonempty) ∧
      (∀ x y : ℝ, φ y ≤ φ x + ((-d x y : ℝ) : WithTop ℝ) +
        charIndicator {p : ℝ × ℝ | p.2 ∈ T p.1} (x, y)) ∧
      IsRightSeqClosed (swapProdDist d) {p : ℝ × ℝ | p.2 ∈ T p.1} ∧
      fixedPoints T = ∅ := by
  let d := realQuarticBregman
  let φ : ℝ → WithTop ℝ := fun x ↦ ((Real.exp (-x) : ℝ) : WithTop ℝ)
  let g : ℝ → ℝ := fun x ↦ x + min 1 (Real.exp (-x) / (5 * (x ^ 2 + 1)))
  let T : ℝ → Set ℝ := fun x ↦ {g x}
  have hd_symm_conv : ∀ {u : ℕ → ℝ} {x : ℝ},
      LeftConvergesTo d u x ↔ Tendsto u atTop (𝓝 x) := by
    intro u x
    constructor
    · intro hu
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (ε ^ 4 / 16) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt : d (u n) x < ε ^ 4 / 16 := by
        have hdn := hN n hn
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (isDistanceFunction_realQuarticBregman.nonneg (u n) x)] at hdn
      have hpow : |u n - x| ^ 4 < ε ^ 4 := by
        have hle := quarter_fourth_le_realQuarticBregman (u n) x
        have habs : |u n - x| ^ 4 = (u n - x) ^ 4 := Even.pow_abs (by decide) _
        linarith
      rw [Real.dist_eq]
      by_contra hge
      push Not at hge
      linarith [pow_le_pow_left₀ hε.le hge 4]
    · intro hu
      have hcont : Continuous (fun y : ℝ ↦ realQuarticBregman y x) := by
        have hfun : (fun y : ℝ ↦ realQuarticBregman y x) =
            fun y : ℝ ↦ y ^ 4 / 4 - x ^ 4 / 4 - x ^ 3 * (y - x) :=
          funext fun y ↦ realQuarticBregman_eq y x
        rw [hfun]; fun_prop
      have hlim := (hcont.tendsto x).comp hu
      rwa [isDistanceFunction_realQuarticBregman.self x] at hlim
  have hleft_haus : IsLeftHausdorff d :=
    fun _ _ _ hx hy ↦ tendsto_nhds_unique (hd_symm_conv.mp hx) (hd_symm_conv.mp hy)
  have hleft_comp : IsLeftComplete d := by
    intro u hu
    have hcauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := isLeftCauchySeq_iff_eps.mp hu ((ε / 2) ^ 4 / 16) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have bound_step : ∀ k ≥ N, dist (u k) (u N) < ε / 2 := by
        intro k hk
        have hlt := hN N le_rfl k hk
        have hle := quarter_fourth_le_realQuarticBregman (u N) (u k)
        have habs : |u k - u N| ^ 4 = (u N - u k) ^ 4 := by
          rw [abs_sub_comm]; exact Even.pow_abs (by decide) _
        rw [Real.dist_eq]
        by_contra hge
        push Not at hge
        linarith [pow_le_pow_left₀ (by positivity) hge 4]
      calc dist (u m) (u n)
          ≤ dist (u m) (u N) + dist (u n) (u N) := dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (bound_step m hm) (bound_step n hn)
        _ = ε := add_halves ε
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact ⟨x, hd_symm_conv.mpr hx⟩
  have hleft_joint : IsJointlyLeftSeqContinuous d := by
    intro u v x y hu hv
    have hu' := hd_symm_conv.mp hu
    have hv' := hd_symm_conv.mp hv
    have hcont : Continuous (fun p : ℝ × ℝ ↦ realQuarticBregman p.1 p.2) := by
      have hfun : (fun p : ℝ × ℝ ↦ realQuarticBregman p.1 p.2) =
          fun p : ℝ × ℝ ↦ p.1 ^ 4 / 4 - p.2 ^ 4 / 4 - p.2 ^ 3 * (p.1 - p.2) :=
        funext fun p ↦ realQuarticBregman_eq p.1 p.2
      rw [hfun]; fun_prop
    exact (hcont.tendsto (x, y)).comp (hu'.prodMk_nhds hv')
  have hφ_lsc : IsLeftSeqLSC d φ := by
    intro x u hu
    dsimp only [φ]
    simp_rw [toEReal_coe]
    have hcont : Continuous (fun y : ℝ ↦ ((Real.exp (-y) : ℝ) : EReal)) :=
      continuous_toEReal.comp
        (WithTop.continuous_coe.comp (Real.continuous_exp.comp continuous_neg))
    exact ((hcont.tendsto x).comp (hd_symm_conv.mp hu)).liminf_eq.ge
  have hφ_bdd : BddBelow (range φ) :=
    bddBelow_range_withTop_iff.mpr ⟨0, fun x ↦ WithTop.coe_le_coe.mpr (Real.exp_pos (-x)).le⟩
  have hcar : ∀ x y : ℝ, y ∈ T x → φ y + (d x y : WithTop ℝ) ≤ φ x := by
    intro x y hy
    rw [mem_singleton_iff] at hy
    subst hy
    dsimp only [φ, d, g]
    rw [← WithTop.coe_add, WithTop.coe_le_coe, realQuarticBregman_eq]
    set h : ℝ := min 1 (Real.exp (-x) / (5 * (x ^ 2 + 1)))
    have hh_pos : 0 < h := lt_min zero_lt_one (div_pos (Real.exp_pos (-x)) (by positivity))
    have hh_le_one : h ≤ 1 := min_le_left 1 _
    have hh_le_quot : h ≤ Real.exp (-x) / (5 * (x ^ 2 + 1)) := min_le_right 1 _
    have hexp_h_bound : Real.exp (-h) ≤ 1 - h / 2 := by
      have h1 : h + 1 ≤ Real.exp h := Real.add_one_le_exp h
      have h2 : (h + 1) * Real.exp (-h) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-h)).le
        rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos h).ne'] at hmul
        rwa [Real.exp_neg]
      nlinarith [Real.exp_pos (-h)]
    have hexp_split : Real.exp (-(x + h)) = Real.exp (-x) * Real.exp (-h) := by
      rw [neg_add, Real.exp_add]
    have hbreg_bound :
        x ^ 4 / 4 - (x + h) ^ 4 / 4 - (x + h) ^ 3 * (x - (x + h)) ≤
          (5 / 2 : ℝ) * (x ^ 2 + 1) * h ^ 2 := by
      have hid :
          x ^ 4 / 4 - (x + h) ^ 4 / 4 - (x + h) ^ 3 * (x - (x + h)) =
            h ^ 2 * (6 * x ^ 2 + 8 * x * h + 3 * h ^ 2) / 4 := by ring
      rw [hid]
      have hquad : 6 * x ^ 2 + 8 * x * h + 3 * h ^ 2 ≤ 10 * (x ^ 2 + 1) := by
        nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1), sq_nonneg h]
      nlinarith [sq_nonneg h]
    have hstep_quad : (5 / 2 : ℝ) * (x ^ 2 + 1) * h ^ 2 ≤ Real.exp (-x) * (h / 2) := by
      have hmul : 5 * (x ^ 2 + 1) * h ≤ Real.exp (-x) :=
        (le_div_iff₀' (by positivity)).mp hh_le_quot
      nlinarith [hh_pos]
    have hexp_prod : Real.exp (-x) * Real.exp (-h) ≤ Real.exp (-x) * (1 - h / 2) :=
      mul_le_mul_of_nonneg_left hexp_h_bound (Real.exp_pos (-x)).le
    have hlin_exp : Real.exp (-x) * (1 - h / 2) + Real.exp (-x) * (h / 2) = Real.exp (-x) := by
      ring
    rw [hexp_split]
    linarith
  have hg_cont : Continuous g := by
    refine continuous_id.add (continuous_const.min ?_)
    exact (Real.continuous_exp.comp continuous_neg).div
      (continuous_const.mul ((continuous_pow 2).add continuous_const))
      fun x ↦ by positivity
  have hgr_closed : IsRightSeqClosed (swapProdDist d) {p : ℝ × ℝ | p.2 ∈ T p.1} := by
    intro w p hw hconv
    have hw' := (rightConvergesTo_swapProdDist_iff isDistanceFunction_realQuarticBregman).mp hconv
    have h1 := hd_symm_conv.mp hw'.1
    have h2 := hd_symm_conv.mp hw'.2
    have hlim : Tendsto (fun i ↦ g (w i).1) atTop (𝓝 (g p.1)) := (hg_cont.tendsto p.1).comp h1
    have heq : (fun i ↦ (w i).2) = (fun i ↦ g (w i).1) := funext fun i ↦ hw i
    rw [heq] at h2
    exact tendsto_nhds_unique h2 hlim
  have hfix_empty : fixedPoints T = ∅ := by
    ext x
    simp only [mem_fixedPoints_iff, T, g, mem_singleton_iff, mem_empty_iff_false, iff_false]
    have hpos : 0 < min 1 (Real.exp (-x) / (5 * (x ^ 2 + 1))) :=
      lt_min zero_lt_one (div_pos (Real.exp_pos (-x)) (by positivity))
    linarith
  exact ⟨isDistanceFunction_realQuarticBregman, hleft_comp, hleft_haus, hleft_joint,
    hφ_lsc, hφ_bdd, fun x ↦ ⟨g x, mem_singleton _⟩, caristi_indicator_ineq_iff.mpr hcar,
    hgr_closed, hfix_empty⟩

/-- Asymmetric distance on $\mathbb{N}$ defined by $d_{\mathbb{N}}(m, n) = 0$ if $m = n$,
$(1/2)^m$ if $m < n$, and $1$ if $m > n$, which is right complete, right Hausdorff, and jointly
right sequentially continuous, yet fails to be left complete. -/
noncomputable def natAsymDist (m n : ℕ) : ℝ :=
  if m = n then 0 else if m < n then (1 / 2 : ℝ) ^ m else 1

private lemma natAsymDist_nonneg (m n : ℕ) : 0 ≤ natAsymDist m n := by
  dsimp only [natAsymDist]
  split_ifs <;> positivity

private lemma isDistanceFunction_natAsymDist : IsDistanceFunction natAsymDist := by
  refine ⟨natAsymDist_nonneg, fun m n ↦ ⟨fun h ↦ ?_, fun h ↦ by simp [natAsymDist, h]⟩⟩
  by_contra hne
  dsimp only [natAsymDist] at h
  rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)] at h
  split_ifs at h with hlt
  · exact absurd h (by positivity)
  · norm_num at h

private lemma rightConvergesTo_natAsymDist_iff {u : ℕ → ℕ} {m : ℕ} :
    RightConvergesTo natAsymDist u m ↔ ∀ᶠ i in atTop, u i = m := by
  constructor
  · intro hu
    have hpos : 0 < (1 / 2 : ℝ) ^ m := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ((1 / 2 : ℝ) ^ m) hpos
    refine eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
    have hlt := hN i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (natAsymDist_nonneg m (u i))] at hlt
    by_contra hne
    dsimp only [natAsymDist] at hlt
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq (Ne.symm hne))] at hlt
    split_ifs at hlt with hmn
    · exact lt_irrefl _ hlt
    · have hle : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
  · intro hev
    rw [rightConvergesTo_iff, tendsto_atTop']
    intro s hs
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun i hi ↦ ?_⟩
    rw [hN i hi, isDistanceFunction_natAsymDist.self]
    exact mem_of_mem_nhds hs

/-- **Counterexample 2 (necessity of *left* rather than *right* completeness)**: on $\mathbb{N}$
with $d_{\mathbb{N}}(m, n) = 0$ ($m = n$), $(1/2)^m$ ($m < n$), $1$ ($m > n$), $d_{\mathbb{N}}$ is
right complete, right Hausdorff, and jointly right sequentially continuous, $\varphi(n) = 2 \cdot
(1/2)^n$ is right sequentially continuous and bounded below, and $T(n) = \{n + 1\}$ has closed
graph in $(X \times X, \rho)$ and satisfies
$\varphi(n + 1) = \varphi(n) - d_{\mathbb{N}}(n, n + 1)$, yet $\mathrm{fix}(T) = \emptyset$. -/
theorem not_caristi_of_not_leftComplete :
    let d := natAsymDist
    let φ : ℕ → WithTop ℝ := fun n ↦ ((2 * (1 / 2 : ℝ) ^ n : ℝ) : WithTop ℝ)
    let T : ℕ → Set ℕ := fun n ↦ {n + 1}
    IsDistanceFunction d ∧ IsRightComplete d ∧ IsRightHausdorff d ∧
      IsJointlyRightSeqContinuous d ∧ IsRightSeqContinuous d φ ∧ BddBelow (range φ) ∧
      (∀ n : ℕ, (T n).Nonempty) ∧
      (∀ m n : ℕ, φ n ≤ φ m + ((-d m n : ℝ) : WithTop ℝ) +
        charIndicator {p : ℕ × ℕ | p.2 ∈ T p.1} (m, n)) ∧
      IsRightSeqClosed (swapProdDist d) {p : ℕ × ℕ | p.2 ∈ T p.1} ∧
      fixedPoints T = ∅ := by
  let d := natAsymDist
  let φ : ℕ → WithTop ℝ := fun n ↦ ((2 * (1 / 2 : ℝ) ^ n : ℝ) : WithTop ℝ)
  let T : ℕ → Set ℕ := fun n ↦ {n + 1}
  have hright_haus : IsRightHausdorff d := by
    intro u m n hm hn
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (rightConvergesTo_natAsymDist_iff.mp hm)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (rightConvergesTo_natAsymDist_iff.mp hn)
    exact (hN₁ (max N₁ N₂) (le_max_left _ _)).symm.trans (hN₂ (max N₁ N₂) (le_max_right _ _))
  have hright_comp : IsRightComplete d := by
    intro u hu
    obtain ⟨M, hM⟩ := isRightCauchySeq_iff_eps.mp hu 1 zero_lt_one
    obtain ⟨K, hK⟩ := isRightCauchySeq_iff_eps.mp hu ((1 / 2 : ℝ) ^ (u M)) (by positivity)
    let N := max M K
    have huN_le : u N ≤ u M := by
      have hlt := hM M le_rfl N (le_max_left M K)
      by_contra hgt
      push Not at hgt
      dsimp only [d, natAsymDist] at hlt
      rw [ite_eq_right_iff.mpr (fun heq ↦ by omega),
        ite_eq_right_iff.mpr (fun hlt' ↦ by omega)] at hlt
      norm_num at hlt
    refine ⟨u N, rightConvergesTo_natAsymDist_iff.mpr (eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩)⟩
    have hlt := hK N (le_max_right M K) j hj
    by_contra hne
    dsimp only [d, natAsymDist] at hlt
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)] at hlt
    split_ifs at hlt with hju
    · have hpow1 : (1 / 2 : ℝ) ^ (u M) ≤ (1 / 2 : ℝ) ^ (u N) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) huN_le
      have hpow2 : (1 / 2 : ℝ) ^ (u N) ≤ (1 / 2 : ℝ) ^ (u j) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hju.le
      linarith
    · have hle : (1 / 2 : ℝ) ^ (u M) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
  have hright_joint : IsJointlyRightSeqContinuous d := by
    intro u v m n hu hv
    rw [tendsto_atTop']
    intro s hs
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (rightConvergesTo_natAsymDist_iff.mp hu)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (rightConvergesTo_natAsymDist_iff.mp hv)
    refine ⟨max N₁ N₂, fun i hi ↦ ?_⟩
    rw [hN₁ i ((le_max_left _ _).trans hi), hN₂ i ((le_max_right _ _).trans hi)]
    exact mem_of_mem_nhds hs
  have hφ_cont : IsRightSeqContinuous d φ := by
    intro m u hu
    rw [tendsto_atTop']
    intro s hs
    obtain ⟨N, hN⟩ := eventually_atTop.mp (rightConvergesTo_natAsymDist_iff.mp hu)
    refine ⟨N, fun i hi ↦ ?_⟩
    rw [hN i hi]
    exact mem_of_mem_nhds hs
  have hφ_bdd : BddBelow (range φ) :=
    bddBelow_range_withTop_iff.mpr ⟨0, fun n ↦ WithTop.coe_le_coe.mpr (by positivity)⟩
  have hcar : ∀ m n : ℕ, n ∈ T m → φ n + (d m n : WithTop ℝ) ≤ φ m := by
    intro m n hn
    rw [mem_singleton_iff] at hn
    subst hn
    dsimp only [φ, d, natAsymDist]
    rw [ite_eq_right_iff.mpr (fun heq ↦ by omega),
      ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.lt_succ_self m) hnot),
      ← WithTop.coe_add, WithTop.coe_le_coe, pow_succ]
    linarith
  have hgr_closed : IsRightSeqClosed (swapProdDist d) {p : ℕ × ℕ | p.2 ∈ T p.1} := by
    intro w p hw hconv
    have hw' := (rightConvergesTo_swapProdDist_iff isDistanceFunction_natAsymDist).mp hconv
    have h1 : ∀ᶠ i in atTop, (w i).1 = p.1 := by
      have hpos : 0 < (1 / 2 : ℝ) ^ p.1 := by positivity
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw'.1 ((1 / 2 : ℝ) ^ p.1) hpos
      refine eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
      have hlt := hN i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (natAsymDist_nonneg (w i).1 p.1)] at hlt
      by_contra hne
      dsimp only [d, natAsymDist] at hlt
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)] at hlt
      split_ifs at hlt with hlt_p
      · have hpow : (1 / 2 : ℝ) ^ p.1 ≤ (1 / 2 : ℝ) ^ (w i).1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt_p.le
        linarith
      · have hle : (1 / 2 : ℝ) ^ p.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
    have h2 : ∀ᶠ i in atTop, (w i).2 = p.2 := by
      have hpos : 0 < (1 / 2 : ℝ) ^ p.2 := by positivity
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw'.2 ((1 / 2 : ℝ) ^ p.2) hpos
      refine eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
      have hlt := hN i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (natAsymDist_nonneg (w i).2 p.2)] at hlt
      by_contra hne
      dsimp only [d, natAsymDist] at hlt
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)] at hlt
      split_ifs at hlt with hlt_p
      · have hpow : (1 / 2 : ℝ) ^ p.2 ≤ (1 / 2 : ℝ) ^ (w i).2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt_p.le
        linarith
      · have hle : (1 / 2 : ℝ) ^ p.2 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h1
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp h2
    let k := max N₁ N₂
    have hk := hw k
    rw [mem_ofPred_eq, hN₁ k (le_max_left _ _), hN₂ k (le_max_right _ _)] at hk
    exact hk
  have hfix_empty : fixedPoints T = ∅ := by
    ext n
    simp [T]
  exact ⟨isDistanceFunction_natAsymDist, hright_comp, hright_haus, hright_joint,
    hφ_cont, hφ_bdd, fun n ↦ ⟨n + 1, mem_singleton _⟩, caristi_indicator_ineq_iff.mpr hcar,
    hgr_closed, hfix_empty⟩

/-- Discrete metric on `Bool`. -/
def boolDiscDist (a b : Bool) : ℝ :=
  if a = b then 0 else 1

private lemma isDistanceFunction_boolDiscDist : IsDistanceFunction boolDiscDist := by
  refine ⟨fun a b ↦ by dsimp only [boolDiscDist]; split_ifs <;> norm_num, fun a b ↦ ?_⟩
  dsimp only [boolDiscDist]
  split_ifs with h <;> simp [h]

/-- **Counterexample 3 ($\mathrm{fix}(T) \ne \mathrm{end}(T)$)**: on `Bool` equipped with the
discrete metric, $\varphi(\mathrm{false}) = 1$, $\varphi(\mathrm{true}) = 0$,
$T(\mathrm{false}) = \{\mathrm{false}, \mathrm{true}\}$, and $T(\mathrm{true}) = \{\mathrm{true}\}$,
every hypothesis of `caristi_fixed_point` holds, yet $\mathrm{false} \in \mathrm{fix}(T) \setminus
\mathrm{end}(T)$, so $\mathrm{fix}(T) \ne \mathrm{end}(T)$. -/
theorem not_fix_eq_end_caristi :
    let d := boolDiscDist
    let φ : Bool → WithTop ℝ := fun b ↦ if b then 0 else 1
    let T : Bool → Set Bool := fun b ↦ if b then {true} else {false, true}
    IsDistanceFunction d ∧ IsLeftComplete d ∧ IsLeftHausdorff d ∧
      IsLocallyTriangular d 1 ∧ IsJointlyLeftSeqContinuous d ∧
      IsLeftSeqLSC d φ ∧ BddBelow (range φ) ∧
      (∀ b : Bool, (T b).Nonempty) ∧
      (∀ a b : Bool, φ b ≤ φ a + ((-d a b : ℝ) : WithTop ℝ) +
        charIndicator {p : Bool × Bool | p.2 ∈ T p.1} (a, b)) ∧
      IsRightSeqClosed (swapProdDist d) {p : Bool × Bool | p.2 ∈ T p.1} ∧
      fixedPoints T ≠ endPoints T := by
  let d := boolDiscDist
  let φ : Bool → WithTop ℝ := fun b ↦ if b then 0 else 1
  let T : Bool → Set Bool := fun b ↦ if b then {true} else {false, true}
  have hconv_iff : ∀ {u : ℕ → Bool} {a : Bool},
      LeftConvergesTo d u a ↔ ∀ᶠ i in atTop, u i = a := by
    intro u a
    constructor
    · intro hu
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
      refine eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
      have hlt := hN i hi
      by_contra hne
      dsimp only [d, boolDiscDist] at hlt
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne),
        Real.dist_eq, sub_zero, abs_of_nonneg zero_le_one] at hlt
      exact lt_irrefl _ hlt
    · intro hev
      rw [leftConvergesTo_iff, tendsto_atTop']
      intro s hs
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      refine ⟨N, fun i hi ↦ ?_⟩
      rw [hN i hi]
      change boolDiscDist a a ∈ s
      rw [isDistanceFunction_boolDiscDist.self]
      exact mem_of_mem_nhds hs
  have hleft_haus : IsLeftHausdorff d := by
    intro u a b ha hb
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hconv_iff.mp ha)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hconv_iff.mp hb)
    exact (hN₁ (max N₁ N₂) (le_max_left _ _)).symm.trans (hN₂ (max N₁ N₂) (le_max_right _ _))
  have hleft_comp : IsLeftComplete d := by
    intro u hu
    obtain ⟨N, hN⟩ := isLeftCauchySeq_iff_eps.mp hu 1 zero_lt_one
    refine ⟨u N, hconv_iff.mpr (eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩)⟩
    have hlt := hN N le_rfl j hj
    by_contra hne
    dsimp only [d, boolDiscDist] at hlt
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq (Ne.symm hne))] at hlt
    exact lt_irrefl _ hlt
  have htri : IsLocallyTriangular d 1 := by
    intro a b c hlt
    by_cases hab : a = b
    · subst hab; simp [d, boolDiscDist]
    · by_cases hbc : b = c
      · subst hbc; simp [d, boolDiscDist]
      · dsimp only [d, boolDiscDist] at hlt
        rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hab),
          ite_eq_right_iff.mpr (fun heq ↦ absurd heq hbc)] at hlt
        norm_num at hlt
  have hjoint : IsJointlyLeftSeqContinuous d := by
    intro u v a b hu hv
    rw [tendsto_atTop']
    intro s hs
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hconv_iff.mp hu)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hconv_iff.mp hv)
    refine ⟨max N₁ N₂, fun i hi ↦ ?_⟩
    rw [hN₁ i ((le_max_left _ _).trans hi), hN₂ i ((le_max_right _ _).trans hi)]
    exact mem_of_mem_nhds hs
  have hφ_lsc : IsLeftSeqLSC d φ := by
    intro a u hu
    have hlim : Tendsto (fun i ↦ toEReal (φ (u i))) atTop (𝓝 (toEReal (φ a))) := by
      rw [tendsto_atTop']
      intro s hs
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hconv_iff.mp hu)
      refine ⟨N, fun i hi ↦ ?_⟩
      rw [hN i hi]
      exact mem_of_mem_nhds hs
    exact hlim.liminf_eq.ge
  have hφ_bdd : BddBelow (range φ) := by
    refine bddBelow_range_withTop_iff.mpr ⟨0, fun b ↦ ?_⟩
    cases b <;> simp [φ]
  have hcar : ∀ a b : Bool, b ∈ T a → φ b + (d a b : WithTop ℝ) ≤ φ a := by
    intro a b hb
    cases a <;> cases b <;> simp [T, φ, d, boolDiscDist] at hb ⊢
  have hgr_closed : IsRightSeqClosed (swapProdDist d) {p : Bool × Bool | p.2 ∈ T p.1} := by
    intro w p hw hconv
    have hw' := (rightConvergesTo_swapProdDist_iff isDistanceFunction_boolDiscDist).mp hconv
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hconv_iff.mp hw'.1)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hconv_iff.mp hw'.2)
    let k := max N₁ N₂
    have hk := hw k
    rw [mem_ofPred_eq, hN₁ k (le_max_left _ _), hN₂ k (le_max_right _ _)] at hk
    exact hk
  have hne_sets : fixedPoints T ≠ endPoints T := by
    intro heq
    have hfalse_fix : false ∈ fixedPoints T := by simp [T]
    rw [heq, mem_endPoints_iff] at hfalse_fix
    have htrue_mem : true ∈ ({false} : Set Bool) := by
      rw [← hfalse_fix]
      simp [T]
    simp at htrue_mem
  exact ⟨isDistanceFunction_boolDiscDist, hleft_comp, hleft_haus, htri, hjoint,
    hφ_lsc, hφ_bdd, fun b ↦ by cases b <;> simp,
    caristi_indicator_ineq_iff.mpr hcar, hgr_closed, hne_sets⟩

/-- **Counterexample 4 (necessity of nonempty values and properness)**: on `Bool` equipped with
the discrete metric, both `(φ ≡ 0, T ≡ ∅)` and `(φ ≡ ⊤, T(b) = {¬b})` satisfy the Caristi
indicator inequality identically while `fixedPoints T = ∅`. -/
theorem not_caristi_empty_or_top :
    (let d := boolDiscDist
     let φ : Bool → WithTop ℝ := fun _ ↦ 0
     let T : Bool → Set Bool := fun _ ↦ ∅
     (∀ a b : Bool, φ b ≤ φ a + ((-d a b : ℝ) : WithTop ℝ) +
       charIndicator {p : Bool × Bool | p.2 ∈ T p.1} (a, b)) ∧
     fixedPoints T = ∅) ∧
    (let d := boolDiscDist
     let φ : Bool → WithTop ℝ := fun _ ↦ ⊤
     let T : Bool → Set Bool := fun b ↦ {!b}
     (∀ b : Bool, (T b).Nonempty) ∧
     (∀ a b : Bool, φ b ≤ φ a + ((-d a b : ℝ) : WithTop ℝ) +
       charIndicator {p : Bool × Bool | p.2 ∈ T p.1} (a, b)) ∧
     fixedPoints T = ∅) := by
  refine ⟨⟨fun a b ↦ ?_, by ext b; simp⟩, ⟨fun b ↦ ⟨!b, mem_singleton _⟩, fun a b ↦ ?_, ?_⟩⟩
  · have hnot : (a, b) ∉ {p : Bool × Bool | p.2 ∈ (∅ : Set Bool)} := by simp
    rw [charIndicator_of_notMem hnot, add_top]
    exact le_top
  · simp
  · ext b
    cases b <;> simp

/-- Intended-domain non-vacuity witness for `caristi_fixed_point` on
$(\mathbb{R}, d_{\mathrm{loc}})$ (a genuinely non-symmetric, globally non-triangular distance space)
with $\varphi(x) = 4 |x|$ and the non-singleton interval contraction $T(x) = [0, x/2]$ ($x \ge 0$),
$T(x) = [x/2, 0]$ ($x < 0$). -/
theorem caristi_asymLocalDist_witness :
    let d := asymLocalDist
    let T : ℝ → Set ℝ := fun x ↦ if 0 ≤ x then Icc 0 (x / 2) else Icc (x / 2) 0
    (¬ ∀ x y : ℝ, d x y = d y x) ∧
    (¬ ∀ x y z : ℝ, d x z ≤ d x y + d y z) ∧
    (endPoints T).Nonempty ∧ (fixedPoints T).Nonempty := by
  refine ⟨not_symm_asymLocalDist, not_triangle_asymLocalDist, ?_⟩
  let d := asymLocalDist
  let φ : ℝ → WithTop ℝ := fun x ↦ ((4 * |x| : ℝ) : WithTop ℝ)
  let T : ℝ → Set ℝ := fun x ↦ if 0 ≤ x then Icc 0 (x / 2) else Icc (x / 2) 0
  have hleft_conv : ∀ {u : ℕ → ℝ} {x : ℝ},
      LeftConvergesTo d u x ↔ Tendsto u atTop (𝓝 x) := by
    intro u x
    constructor
    · intro hu
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) hu)
      rw [Real.dist_eq]
      exact le_add_of_nonneg_right (le_max_left 0 _)
    · intro hu
      have hcont : Continuous (fun y : ℝ ↦ asymLocalDist y x) := by
        have hfun : (fun y : ℝ ↦ asymLocalDist y x) =
            fun y : ℝ ↦ |y - x| + max 0 (y - x - 1) :=
          funext fun y ↦ asymLocalDist_apply y x
        rw [hfun]; fun_prop
      have hlim := (hcont.tendsto x).comp hu
      rwa [isDistanceFunction_asymLocalDist.self x] at hlim
  have hleft_haus : IsLeftHausdorff d :=
    fun _ _ _ hx hy ↦ tendsto_nhds_unique (hleft_conv.mp hx) (hleft_conv.mp hy)
  have hleft_comp : IsLeftComplete d := by
    intro u hu
    have hcauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := isLeftCauchySeq_iff_eps.mp hu (ε / 2) (half_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmN : dist (u N) (u m) < ε / 2 :=
        (le_add_of_nonneg_right (le_max_left 0 _)).trans_lt (hN N le_rfl m hm)
      have hnN : dist (u N) (u n) < ε / 2 :=
        (le_add_of_nonneg_right (le_max_left 0 _)).trans_lt (hN N le_rfl n hn)
      calc dist (u m) (u n)
          ≤ dist (u N) (u m) + dist (u N) (u n) := dist_triangle_left _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hmN hnN
        _ = ε := add_halves ε
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact ⟨x, hleft_conv.mpr hx⟩
  have hleft_joint : IsJointlyLeftSeqContinuous d := by
    intro u v x y hu hv
    have hcont : Continuous (fun p : ℝ × ℝ ↦ asymLocalDist p.1 p.2) := by
      have hfun : (fun p : ℝ × ℝ ↦ asymLocalDist p.1 p.2) =
          fun p : ℝ × ℝ ↦ |p.1 - p.2| + max 0 (p.1 - p.2 - 1) :=
        funext fun p ↦ asymLocalDist_apply p.1 p.2
      rw [hfun]; fun_prop
    exact (hcont.tendsto (x, y)).comp ((hleft_conv.mp hu).prodMk_nhds (hleft_conv.mp hv))
  have hφ_lsc : IsLeftSeqLSC d φ := by
    intro x u hu
    dsimp only [φ]
    simp_rw [toEReal_coe]
    have hcont : Continuous (fun y : ℝ ↦ ((4 * |y| : ℝ) : EReal)) :=
      continuous_toEReal.comp (WithTop.continuous_coe.comp (continuous_const.mul continuous_abs))
    exact ((hcont.tendsto x).comp (hleft_conv.mp hu)).liminf_eq.ge
  have hφ_bdd : BddBelow (range φ) :=
    bddBelow_range_withTop_iff.mpr ⟨0, fun x ↦ WithTop.coe_le_coe.mpr (by positivity)⟩
  have hT_ne : ∀ x : ℝ, (T x).Nonempty := by
    intro x
    dsimp only [T]
    split_ifs with hx
    · exact ⟨0, left_mem_Icc.mpr (by linarith)⟩
    · exact ⟨0, right_mem_Icc.mpr (by linarith)⟩
  have hcar : ∀ x y : ℝ, y ∈ T x → φ y + (d x y : WithTop ℝ) ≤ φ x := by
    intro x y hy
    dsimp only [φ, d, T] at hy ⊢
    rw [asymLocalDist_apply, ← WithTop.coe_add, WithTop.coe_le_coe]
    split_ifs at hy with hx
    · obtain ⟨hy0, hyx⟩ := hy
      have habs_y : |y| = y := abs_of_nonneg hy0
      have habs_x : |x| = x := abs_of_nonneg hx
      have habs_xy : |x - y| = x - y := abs_of_nonneg (by linarith)
      have hmax_le : max 0 (x - y - 1) ≤ x - y := max_le (by linarith) (by linarith)
      linarith
    · push Not at hx
      obtain ⟨hyx, hy0⟩ := hy
      have habs_y : |y| = -y := abs_of_nonpos hy0
      have habs_x : |x| = -x := abs_of_nonpos hx.le
      have habs_xy : |x - y| = -(x - y) := abs_of_nonpos (by linarith)
      have hmax : max 0 (x - y - 1) = 0 := max_eq_left (by linarith)
      linarith
  have hgr_closed : IsRightSeqClosed (swapProdDist d) {p : ℝ × ℝ | p.2 ∈ T p.1} := by
    intro w p hw hconv
    have hw' := (rightConvergesTo_swapProdDist_iff isDistanceFunction_asymLocalDist).mp hconv
    have h1 := hleft_conv.mp hw'.1
    have h2 := hleft_conv.mp hw'.2
    have hbound_abs : ∀ i : ℕ, |(w i).2| ≤ |(w i).1| / 2 := by
      intro i
      have hi := hw i
      rw [mem_ofPred_eq] at hi
      dsimp only [T] at hi
      split_ifs at hi with hxi
      · rw [abs_of_nonneg hi.1, abs_of_nonneg hxi]; exact hi.2
      · push Not at hxi
        rw [abs_of_nonpos hi.2, abs_of_nonpos hxi.le]
        linarith [hi.1]
    rcases lt_trichotomy p.1 0 with hlt | heq0 | hgt
    · have hev : ∀ᶠ i in atTop, (w i).1 < 0 := (tendsto_order.mp h1).2 0 hlt
      have hlow : ∀ᶠ i in atTop, (w i).1 / 2 ≤ (w i).2 := by
        refine hev.mono fun i hi ↦ ?_
        have hmem := hw i
        rw [mem_ofPred_eq] at hmem
        dsimp only [T] at hmem
        rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hi))] at hmem
        exact hmem.1
      have hhigh : ∀ᶠ i in atTop, (w i).2 ≤ 0 := by
        refine hev.mono fun i hi ↦ ?_
        have hmem := hw i
        rw [mem_ofPred_eq] at hmem
        dsimp only [T] at hmem
        rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hi))] at hmem
        exact hmem.2
      have hp_low : p.1 / 2 ≤ p.2 :=
        le_of_tendsto_of_tendsto (h1.div_const 2) h2 hlow
      have hp_high : p.2 ≤ 0 := le_of_tendsto h2 hhigh
      rw [mem_ofPred_eq]
      dsimp only [T]
      rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hlt))]
      exact ⟨hp_low, hp_high⟩
    · rw [heq0] at h1
      have hlim_abs : Tendsto (fun i ↦ |(w i).2|) atTop (𝓝 |p.2|) := h2.abs
      have hlim_half : Tendsto (fun i ↦ |(w i).1| / 2) atTop (𝓝 (|(0 : ℝ)| / 2)) :=
        (h1.abs).div_const 2
      have hp2_zero : p.2 = 0 := by
        have hle := le_of_tendsto_of_tendsto hlim_abs hlim_half (Eventually.of_forall hbound_abs)
        simp only [abs_zero, zero_div] at hle
        exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg p.2))
      rw [mem_ofPred_eq]
      dsimp only [T]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd (le_of_eq heq0.symm) hnot), hp2_zero, heq0]
      simp
    · have hev : ∀ᶠ i in atTop, 0 < (w i).1 := (tendsto_order.mp h1).1 0 hgt
      have hlow : ∀ᶠ i in atTop, 0 ≤ (w i).2 := by
        refine hev.mono fun i hi ↦ ?_
        have hmem := hw i
        rw [mem_ofPred_eq] at hmem
        dsimp only [T] at hmem
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hi.le hnot)] at hmem
        exact hmem.1
      have hhigh : ∀ᶠ i in atTop, (w i).2 ≤ (w i).1 / 2 := by
        refine hev.mono fun i hi ↦ ?_
        have hmem := hw i
        rw [mem_ofPred_eq] at hmem
        dsimp only [T] at hmem
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hi.le hnot)] at hmem
        exact hmem.2
      have hp_low : 0 ≤ p.2 := ge_of_tendsto h2 hlow
      have hp_high : p.2 ≤ p.1 / 2 :=
        le_of_tendsto_of_tendsto h2 (h1.div_const 2) hhigh
      rw [mem_ofPred_eq]
      dsimp only [T]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hgt.le hnot)]
      exact ⟨hp_low, hp_high⟩
  exact caristi_fixed_point isDistanceFunction_asymLocalDist hleft_comp hleft_haus
    zero_lt_one isLocallyTriangular_asymLocalDist hleft_joint hφ_lsc hφ_bdd
    ⟨0, WithTop.coe_ne_top⟩ hT_ne (caristi_indicator_ineq_iff.mpr hcar) hgr_closed

end CaristiCounterexamplesAndWitness

end Papers.arxiv_2504_20575
