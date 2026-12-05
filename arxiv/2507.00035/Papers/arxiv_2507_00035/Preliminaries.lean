module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemayehu Negash, Meaza Bogale, "Weakly
   Compatible Mappings and Common Fixed Points Under Generalized Contractive Conditions",
   arXiv:2507.00035 (v1), https://arxiv.org/abs/2507.00035v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00035.Defs
public import Papers.arxiv_2507_00035.ControlLemmas

/-!
# Section 2 Preliminary Common Fixed Point Theorems and Remark 2.7

This module formalizes the preliminary common fixed-point theorems and contractive-inequality
remarks from Section 2 (pp. 3–4, ll. 172–237) of Alemayehu Negash and Meaza Bogale,
*"Weakly Compatible Mappings and Common Fixed Points Under Generalized Contractive Conditions"*
(`arXiv:2507.00035v1`):

* **Theorem 2.3** (`theorem_2_3_al_thagafi`, Al-Thagafi & Shahzad 2006, Theorem 2.1): a weakly
  compatible $f$-contraction pair $(T, f)$ on a nonempty subset $K$ with $T(K) \subseteq f(K)$
  and complete $T(K)$ has a unique common fixed point in $K$.
* **Theorem 2.4** (`errata_theorem_2_4_counterexample_at_zero`,
  `theorem_2_4_zhang_et_al_coincidence`, `theorem_2_4_zhang_et_al`, Zhang et al. 2008,
  Theorem 2.1): a boundary counterexample showing that the literal statement fails without
  $\varphi(0) = 0$ (even when $\overline{T(K)}$, $f(K)$, and $g(K)$ are all complete and both
  $(T, f)$ and $(T, g)$ are weakly compatible), together with the repaired coincidence-point
  statement (i) and unique common fixed-point statement (ii) under $\varphi(0) = 0$.
* **Theorem 2.6** (`theorem_2_6_song_coincidence`, `theorem_2_6_song`, Song 2007): coincidence
  points in $C(T, f)$ and $C(T, g)$ and unique common fixed point for a generalized
  $(f, g)$-contraction when $\overline{T(K)} \subseteq f(K) \cap g(K)$ and $\overline{T(K)}$ is
  complete.
* **Remark 2.7** (`remark_2_7_eq_2_7_4_implies_2_2_1`,
  `remark_2_7_eq_2_7_4_both_substitutions`, `remark_2_7_eq_2_7_5_implies_2_5_1`,
  `remark_2_7_eq_2_7_5_monotone_decay`): the symmetric contractive inequalities Equations (2.7.4)
  and (2.7.5) imply Equations (2.2.1) and (2.5.1) together with their swapped counterparts, and
  yield monotone step decay along both direct and swapped substitutions in sequence $(A)$.

All results are proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2507_00035

open Filter Topology Set Function

variable {X : Type*}

/-! ## Theorem 2.3 (Al-Thagafi & Shahzad 2006) -/

/-- Theorem 2.3 (Al-Thagafi & Shahzad 2006, Theorem 2.1; Section 2, p. 3, l. 172):
let $K$ be a nonempty subset of a metric space $(X, d)$ and $f, T : K \to K$ self-maps with
$T(K) \subseteq f(K)$. Suppose that $f$ and $T$ are weakly compatible on $K$, $T$ is an
$f$-contraction on $K$ with constant $\beta \in [0, 1)$, and $T(K)$ is complete. Then
$F(T) \cap F(f)$ is a singleton $\{z\}$ with $z \in K$. -/
theorem theorem_2_3_al_thagafi [MetricSpace X] {K : Set X} {f T : X → X} {β : ℝ}
    (hK : K.Nonempty) (hTK : MapsTo T K K) (hfK : MapsTo f K K)
    (hsub : T '' K ⊆ f '' K) (hwc : WeaklyCompatibleOn K f T)
    (hcontr : IsFContractionOn K β T f) (hcomp : IsComplete (T '' K)) :
    ∃! z : X, z ∈ K ∧ fixedPointsOn K T ∩ fixedPointsOn K f = {z} := by
  rcases isFContractionOn_iff.mp hcontr with ⟨hβ0, hβ1, hdist⟩
  have hψ : IsControlFunction (fun t ↦ β * t) := isControlFunction_const_mul hβ0 hβ1
  have hpair : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ β * pairMax T f x y := by
    intro x hx y hy
    calc dist (T x) (T y)
        ≤ β * dist (f x) (f y) := hdist x hx y hy
      _ ≤ β * pairMax T f x y := by
          rw [pairMax_def]
          exact mul_le_mul_of_nonneg_left (dist_fg_le_hybridMax T f f x y) hβ0
  exact unique_commonFixedPt_of_pairMax_control_image_subset
    hK hTK hfK hsub hψ hpair (Or.inl hcomp) hwc.symm

/-! ## Theorem 2.4 (Zhang et al. 2008) and Boundary Counterexample at $t = 0$ -/

/-- Counterexample at $t = 0$ for the literal statement of Theorem 2.4 (Zhang et al. 2008,
Theorem 2.1; Section 2, p. 3, ll. 178–187): without the boundary hypothesis $\varphi(0) = 0$,
taking $K = \{0, 1\} \subseteq \mathbb{R}$, $Tx = 1$ if $x = 0$ and $0$ otherwise,
$f = \mathrm{id}$, $g = T$, and $\varphi = \mathbf{1}_{\{0\}}$ satisfies all stated hypotheses of
Theorem 2.4 — including completeness of $\overline{T(K)}$, $f(K)$, and $g(K)$ and weak
compatibility of both $(T, f)$ and $(T, g)$ — yet neither conclusion (i) nor conclusion (ii)
holds: there are no $z, u, v \in K$ with $fu = Tu = z = Tv = gv$, and
$F(T) \cap F(f) \cap F(g) = \emptyset$. -/
theorem errata_theorem_2_4_counterexample_at_zero :
    ∃ (K : Set ℝ) (T f g : ℝ → ℝ) (φ : ℝ → ℝ),
      K.Nonempty ∧
      MapsTo T K K ∧ MapsTo f K K ∧ MapsTo g K K ∧
      closure (T '' K) ⊆ f '' K ∩ g '' K ∧
      IsFGBoydWongContractionOn K φ T f g ∧
      IsComplete (closure (T '' K)) ∧ IsComplete (f '' K) ∧ IsComplete (g '' K) ∧
      WeaklyCompatibleOn K T f ∧ WeaklyCompatibleOn K T g ∧
      (¬ ∃ z u v : ℝ, z ∈ K ∧ u ∈ K ∧ v ∈ K ∧
        f u = z ∧ T u = z ∧ T v = z ∧ g v = z) ∧
      fixedPointsOn K T ∩ fixedPointsOn K f ∩ fixedPointsOn K g = ∅ := by
  let K : Set ℝ := {0, 1}
  let T : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  let f : ℝ → ℝ := id
  let g : ℝ → ℝ := T
  let φ : ℝ → ℝ := Set.indicator {0} (fun _ ↦ (1 : ℝ))
  have hT0 : T 0 = 1 := by simp [T]
  have hT1 : T 1 = 0 := by simp [T]
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hφ_pos : ∀ {t : ℝ}, 0 < t → φ t = 0 := fun {t} ht ↦
    indicator_of_notMem (mem_singleton_iff.not.mpr (ne_of_gt ht)) _
  have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
  have hTK : MapsTo T K K := by
    intro x hx
    rcases hx with rfl | rfl
    · simp [K, hT0]
    · simp [K, hT1]
  have hfK : MapsTo f K K := mapsTo_id K
  have hgK : MapsTo g K K := hTK
  have hTK_eq : T '' K = K := by
    ext y
    simp only [mem_image, K, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · exact Or.inr hT0
      · exact Or.inl hT1
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inr rfl, hT1⟩
      · exact ⟨0, Or.inl rfl, hT0⟩
  have hfK_eq : f '' K = K := image_id K
  have hgK_eq : g '' K = K := hTK_eq
  have hK_fin : K.Finite := (Set.finite_singleton (1 : ℝ)).insert 0
  have hK_closed : IsClosed K := hK_fin.isClosed
  have hK_comp : IsComplete K := hK_fin.isCompact.isComplete
  have hcl_eq : closure (T '' K) = K := by
    rw [hTK_eq, hK_closed.closure_eq]
  have hsub : closure (T '' K) ⊆ f '' K ∩ g '' K := by
    rw [hcl_eq, hfK_eq, hgK_eq, inter_self]
  have hφ_usc : IsUSCControlFunction φ := by
    refine isUSCControlFunction_iff.mpr ⟨?_, ?_, ?_⟩
    · intro t (ht : 0 ≤ t)
      rcases eq_or_lt_of_le ht with rfl | hpos
      · simp [hφ0]
      · simp [hφ_pos hpos]
    · intro t (ht : 0 ≤ t) y hy
      rcases eq_or_lt_of_le ht with rfl | hpos
      · rw [hφ0] at hy
        refine Filter.Eventually.of_forall fun t' ↦ ?_
        by_cases ht'0 : t' = 0
        · subst ht'0
          rwa [hφ0]
        · have h0 : φ t' = 0 := indicator_of_notMem (mem_singleton_iff.not.mpr ht'0) _
          linarith
      · rw [hφ_pos hpos] at hy
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (isOpen_Ioi.mem_nhds hpos)] with t' (ht' : 0 < t')
        rwa [hφ_pos ht']
    · intro t ht
      rwa [hφ_pos ht]
  have hcontr : IsFGBoydWongContractionOn K φ T f g := by
    refine isFGBoydWongContractionOn_iff.mpr ⟨hφ_usc, ?_⟩
    intro x hx y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp [f, g, hT0, hφ_pos zero_lt_one]
    · simp [f, g, hT0, hT1, hφ0]
    · simp [f, g, hT0, hT1, hφ0]
    · simp [f, g, hT1, hφ_pos zero_lt_one]
  have hcomp_cl : IsComplete (closure (T '' K)) := by rwa [hcl_eq]
  have hcomp_f : IsComplete (f '' K) := by rwa [hfK_eq]
  have hcomp_g : IsComplete (g '' K) := by rwa [hgK_eq]
  have hwf : WeaklyCompatibleOn K T f := by
    refine weaklyCompatibleOn_iff.mpr fun x hx hEq ↦ ?_
    rcases hx with rfl | rfl
    · simp [f, hT0] at hEq
    · simp [f, hT1] at hEq
  have hwg : WeaklyCompatibleOn K T g :=
    weaklyCompatibleOn_iff.mpr fun _ _ _ ↦ rfl
  have hno_coinc : ¬ ∃ z u v : ℝ, z ∈ K ∧ u ∈ K ∧ v ∈ K ∧
      f u = z ∧ T u = z ∧ T v = z ∧ g v = z := by
    rintro ⟨z, u, _, _, huK, _, hfu, hTu, _, _⟩
    have hEq : T u = f u := hTu.trans hfu.symm
    rcases huK with rfl | rfl
    · simp [f, hT0] at hEq
    · simp [f, hT1] at hEq
  have hno_fix : fixedPointsOn K T ∩ fixedPointsOn K f ∩ fixedPointsOn K g = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_fixedPointsOn_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨⟨hxK, hTx⟩, _⟩, _⟩
    rcases hxK with rfl | rfl
    · simp [hT0] at hTx
    · simp [hT1] at hTx
  exact ⟨K, T, f, g, φ, hK_ne, hTK, hfK, hgK, hsub, hcontr,
    hcomp_cl, hcomp_f, hcomp_g, hwf, hwg, hno_coinc, hno_fix⟩

private lemma exists_hybridMax_control_of_fgBoydWong [PseudoMetricSpace X] {K : Set X}
    {T f g : X → X} {φ : ℝ → ℝ}
    (hcontr : IsFGBoydWongContractionOn K φ T f g) (hφ0 : φ 0 = 0) :
    ∃ ψ : ℝ → ℝ, IsControlFunction ψ ∧
      ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ ψ (hybridMax T f g x y) := by
  rcases isFGBoydWongContractionOn_iff.mp hcontr with ⟨hφ_usc, hdist⟩
  obtain ⟨ψ, hψ, hφψ⟩ := lemma_2_10_usc_control hφ_usc hφ0
  refine ⟨ψ, hψ, fun x hx y hy ↦ ?_⟩
  calc dist (T x) (T y)
      ≤ φ (dist (f x) (g y)) := hdist x hx y hy
    _ ≤ ψ (dist (f x) (g y)) := hφψ (dist (f x) (g y)) dist_nonneg
    _ ≤ ψ (hybridMax T f g x y) :=
        hψ.monotoneOn dist_nonneg (hybridMax_nonneg T f g x y)
          (dist_fg_le_hybridMax T f g x y)

/-- Theorem 2.4(i) (Zhang et al. 2008, Theorem 2.1; Section 2, p. 3, ll. 178–182), repaired with
the necessary boundary condition $\varphi(0) = 0$ (and correcting the typographical $f(X)$ in the
source to $f(K)$): if $K \subseteq X$ is nonempty, $T, f, g : K \to K$ satisfy
$\overline{T(K)} \subseteq f(K) \cap g(K)$, $T$ is an $(f, g)$-Boyd–Wong contraction on $K$ with
$\varphi(0) = 0$, and at least one of $\overline{T(K)}$, $f(K)$, or $g(K)$ is complete, then
there exist $z, u, v \in K$ such that $fu = Tu = z = Tv = gv$. -/
theorem theorem_2_4_zhang_et_al_coincidence [MetricSpace X] {K : Set X} {T f g : X → X}
    {φ : ℝ → ℝ}
    (hK : K.Nonempty) (hTK : MapsTo T K K) (hfK : MapsTo f K K) (hgK : MapsTo g K K)
    (hsub : closure (T '' K) ⊆ f '' K ∩ g '' K)
    (hcontr : IsFGBoydWongContractionOn K φ T f g)
    (hφ0 : φ 0 = 0)
    (hcomp : IsComplete (closure (T '' K)) ∨ IsComplete (f '' K) ∨ IsComplete (g '' K)) :
    ∃ z u v : X, z ∈ K ∧ u ∈ K ∧ v ∈ K ∧ f u = z ∧ T u = z ∧ T v = z ∧ g v = z := by
  obtain ⟨ψ, hψ, hhyb⟩ := exists_hybridMax_control_of_fgBoydWong hcontr hφ0
  obtain ⟨z, u, v, hzK, _, huK, hvK, hfu, hTu, hTv, hgv⟩ :=
    exists_coincidence_of_hybridMax_control hK hTK hfK hgK hsub hψ hhyb hcomp
  exact ⟨z, u, v, hzK, huK, hvK, hfu, hTu, hTv, hgv⟩

/-- Theorem 2.4(ii) (Zhang et al. 2008, Theorem 2.1; Section 2, p. 3, ll. 178–187), repaired with
the necessary boundary condition $\varphi(0) = 0$: under the hypotheses of
`theorem_2_4_zhang_et_al_coincidence`, if in addition $(T, f)$ and $(T, g)$ are weakly compatible
on $K$, then $F(T) \cap F(f) \cap F(g)$ is a singleton $\{z\}$ with $z \in K$. -/
theorem theorem_2_4_zhang_et_al [MetricSpace X] {K : Set X} {T f g : X → X} {φ : ℝ → ℝ}
    (hK : K.Nonempty) (hTK : MapsTo T K K) (hfK : MapsTo f K K) (hgK : MapsTo g K K)
    (hsub : closure (T '' K) ⊆ f '' K ∩ g '' K)
    (hcontr : IsFGBoydWongContractionOn K φ T f g)
    (hφ0 : φ 0 = 0)
    (hcomp : IsComplete (closure (T '' K)) ∨ IsComplete (f '' K) ∨ IsComplete (g '' K))
    (hwf : WeaklyCompatibleOn K T f) (hwg : WeaklyCompatibleOn K T g) :
    ∃! z : X, z ∈ K ∧ fixedPointsOn K T ∩ fixedPointsOn K f ∩ fixedPointsOn K g = {z} := by
  obtain ⟨ψ, hψ, hhyb⟩ := exists_hybridMax_control_of_fgBoydWong hcontr hφ0
  exact unique_commonFixedPt_of_hybridMax_control hK hTK hfK hgK hsub hψ hhyb hcomp hwf hwg

/-! ## Theorem 2.6 (Song 2007) -/

/-- First part of Theorem 2.6 (Song 2007; Section 2, p. 4, ll. 198–200):
if $K \subseteq X$ is nonempty, $T, f, g : K \to K$ satisfy
$\overline{T(K)} \subseteq f(K) \cap g(K)$, $\overline{T(K)}$ is complete, and $T$ is a
generalized $(f, g)$-contraction on $K$ with constant $r \in [0, 1)$, then both coincidence-point
sets $C(T, f)$ and $C(T, g)$ in $K$ are nonempty. -/
theorem theorem_2_6_song_coincidence [MetricSpace X] {K : Set X} {T f g : X → X} {r : ℝ}
    (hK : K.Nonempty) (hTK : MapsTo T K K) (hfK : MapsTo f K K) (hgK : MapsTo g K K)
    (hsub : closure (T '' K) ⊆ f '' K ∩ g '' K)
    (hcomp : IsComplete (closure (T '' K)))
    (hcontr : IsGeneralizedFGContractionOn K r T f g) :
    (coincidencePointsOn K T f).Nonempty ∧ (coincidencePointsOn K T g).Nonempty := by
  rcases isGeneralizedFGContractionOn_iff.mp hcontr with ⟨hr0, hr1, hdist⟩
  have hψ : IsControlFunction (fun t ↦ r * t) := isControlFunction_const_mul hr0 hr1
  obtain ⟨z, u, v, _, _, huK, hvK, hfu, hTu, hTv, hgv⟩ :=
    exists_coincidence_of_hybridMax_control hK hTK hfK hgK hsub hψ hdist (Or.inl hcomp)
  refine ⟨⟨u, ?_⟩, ⟨v, ?_⟩⟩
  · exact mem_coincidencePointsOn_iff.mpr ⟨huK, hTu.trans hfu.symm⟩
  · exact mem_coincidencePointsOn_iff.mpr ⟨hvK, hTv.trans hgv.symm⟩

/-- Second part of Theorem 2.6 (Song 2007; Section 2, p. 4, ll. 198–202):
under the hypotheses of `theorem_2_6_song_coincidence`, if in addition both $(T, f)$ and $(T, g)$
are weakly compatible on $K$, then $F(T) \cap F(f) \cap F(g)$ is a singleton $\{z\}$ with
$z \in K$. -/
theorem theorem_2_6_song [MetricSpace X] {K : Set X} {T f g : X → X} {r : ℝ}
    (hK : K.Nonempty) (hTK : MapsTo T K K) (hfK : MapsTo f K K) (hgK : MapsTo g K K)
    (hsub : closure (T '' K) ⊆ f '' K ∩ g '' K)
    (hcomp : IsComplete (closure (T '' K)))
    (hcontr : IsGeneralizedFGContractionOn K r T f g)
    (hwf : WeaklyCompatibleOn K T f) (hwg : WeaklyCompatibleOn K T g) :
    ∃! z : X, z ∈ K ∧ fixedPointsOn K T ∩ fixedPointsOn K f ∩ fixedPointsOn K g = {z} := by
  rcases isGeneralizedFGContractionOn_iff.mp hcontr with ⟨hr0, hr1, hdist⟩
  have hψ : IsControlFunction (fun t ↦ r * t) := isControlFunction_const_mul hr0 hr1
  exact unique_commonFixedPt_of_hybridMax_control hK hTK hfK hgK hsub hψ hdist (Or.inl hcomp)
    hwf hwg

/-! ## Remark 2.7: Symmetric Contractive Inequalities (Equations (2.7.4) and (2.7.5)) -/

/-- Remark 2.7, Equation (2.7.4) (Section 2, p. 4, ll. 209–230):
if $d(Tx, Ty) \le \varphi(\min\{d(fx, gy), d(fy, gx)\})$ for all $x, y \in K$ where $\varphi$ is a
control function (`IsControlFunction φ`), then:
1. $T$ satisfies Equation (2.2.1) (`IsFGBoydWongContractionOn K φ T f g`),
2. $T$ also satisfies the swapped inequality $d(Tx, Ty) \le \varphi(d(fy, gx))$ for all
   $x, y \in K$, and
3. on any alternating sequence $(A)$ ($y_n = Tx_n$, $y_{2n} = fx_{2n+1}$, $y_{2n+1} = gx_{2n+2}$),
   consecutive distances decrease monotonically: $d(y_{n+1}, y_{n+2}) \le d(y_n, y_{n+1})$ for
   all $n \in \mathbb{N}$ (Equation (2.7.3)). -/
theorem remark_2_7_eq_2_7_4_implies_2_2_1 [PseudoMetricSpace X] {K : Set X}
    {T f g : X → X} {φ : ℝ → ℝ}
    (hφ : IsControlFunction φ)
    (h274 : ∀ x ∈ K, ∀ y ∈ K,
      dist (T x) (T y) ≤ φ (min (dist (f x) (g y)) (dist (f y) (g x)))) :
    IsFGBoydWongContractionOn K φ T f g ∧
      (∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ φ (dist (f y) (g x))) ∧
      (∀ x y : ℕ → X,
        (∀ n, x n ∈ K) → (∀ n, y n = T (x n)) →
        (∀ n, y (2 * n) = f (x (2 * n + 1))) →
        (∀ n, y (2 * n + 1) = g (x (2 * n + 2))) →
        ∀ n, dist (y (n + 1)) (y (n + 2)) ≤ dist (y n) (y (n + 1))) := by
  have hmin_nn : ∀ a b : X, 0 ≤ min (dist (f a) (g b)) (dist (f b) (g a)) :=
    fun _ _ ↦ le_min dist_nonneg dist_nonneg
  have hleft : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ φ (dist (f x) (g y)) := by
    intro x hx y hy
    exact le_trans (h274 x hx y hy)
      (hφ.monotoneOn (hmin_nn x y) dist_nonneg (min_le_left _ _))
  have hright : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ φ (dist (f y) (g x)) := by
    intro x hx y hy
    exact le_trans (h274 x hx y hy)
      (hφ.monotoneOn (hmin_nn x y) dist_nonneg (min_le_right _ _))
  refine ⟨isFGBoydWongContractionOn_iff.mpr ⟨hφ.isUSCControlFunction, hleft⟩, hright, ?_⟩
  intro x y hx hy heven hodd n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hstep := hleft (x (2 * k + 1)) (hx (2 * k + 1)) (x (2 * k + 2)) (hx (2 * k + 2))
    rw [← hy (2 * k + 1), ← hy (2 * k + 2), ← heven k, ← hodd k] at hstep
    exact le_trans hstep (hφ.le_self dist_nonneg)
  · have hstep := hright (x (2 * k + 2)) (hx (2 * k + 2)) (x (2 * k + 3)) (hx (2 * k + 3))
    have heven_succ : y (2 * k + 2) = f (x (2 * k + 3)) := heven (k + 1)
    rw [← hy (2 * k + 2), ← hy (2 * k + 3), ← heven_succ, ← hodd k,
      dist_comm (y (2 * k + 2)) (y (2 * k + 1))] at hstep
    exact le_trans hstep (hφ.le_self dist_nonneg)

/-- Remark 2.7 explicit direct-vs-swapped substitution verification for Equation (2.7.4):
on any alternating sequence $(A)$ in $K$, the symmetric inequality Equation (2.7.4) yields the
contractive step $d(y_{n+1}, y_{n+2}) \le \varphi(d(y_n, y_{n+1}))$ regardless of whether one
substitutes $(x_{2k+1}, x_{2k+2})$ or $(x_{2k+2}, x_{2k+1})$ at even indices (and likewise
$(x_{2k+3}, x_{2k+2})$ or $(x_{2k+2}, x_{2k+3})$ at odd indices). -/
theorem remark_2_7_eq_2_7_4_both_substitutions [PseudoMetricSpace X] {K : Set X}
    {T f g : X → X} {φ : ℝ → ℝ}
    (hφ : IsControlFunction φ)
    (h274 : ∀ x ∈ K, ∀ y ∈ K,
      dist (T x) (T y) ≤ φ (min (dist (f x) (g y)) (dist (f y) (g x))))
    {x y : ℕ → X} (hx : ∀ n, x n ∈ K)
    (heven : ∀ n, y (2 * n) = f (x (2 * n + 1)))
    (hodd : ∀ n, y (2 * n + 1) = g (x (2 * n + 2))) (k : ℕ) :
    (dist (T (x (2 * k + 1))) (T (x (2 * k + 2))) ≤ φ (dist (y (2 * k)) (y (2 * k + 1))) ∧
      dist (T (x (2 * k + 2))) (T (x (2 * k + 1))) ≤ φ (dist (y (2 * k)) (y (2 * k + 1)))) ∧
    (dist (T (x (2 * k + 3))) (T (x (2 * k + 2))) ≤ φ (dist (y (2 * k + 1)) (y (2 * k + 2))) ∧
      dist (T (x (2 * k + 2))) (T (x (2 * k + 3))) ≤ φ (dist (y (2 * k + 1)) (y (2 * k + 2)))) := by
  have ⟨h221, hswap, _⟩ := remark_2_7_eq_2_7_4_implies_2_2_1 hφ h274
  have hleft := (isFGBoydWongContractionOn_iff.mp h221).2
  have heven_succ : y (2 * k + 2) = f (x (2 * k + 3)) := heven (k + 1)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h := hleft (x (2 * k + 1)) (hx (2 * k + 1)) (x (2 * k + 2)) (hx (2 * k + 2))
    rwa [← heven k, ← hodd k] at h
  · have h := hswap (x (2 * k + 2)) (hx (2 * k + 2)) (x (2 * k + 1)) (hx (2 * k + 1))
    rwa [← heven k, ← hodd k] at h
  · have h := hleft (x (2 * k + 3)) (hx (2 * k + 3)) (x (2 * k + 2)) (hx (2 * k + 2))
    rwa [← heven_succ, ← hodd k, dist_comm (y (2 * k + 2)) (y (2 * k + 1))] at h
  · have h := hswap (x (2 * k + 2)) (hx (2 * k + 2)) (x (2 * k + 3)) (hx (2 * k + 3))
    rwa [← heven_succ, ← hodd k, dist_comm (y (2 * k + 2)) (y (2 * k + 1))] at h

/-- Remark 2.7, Equation (2.7.5) (Section 2, p. 4, ll. 231–237):
if $d(Tx, Ty) \le r \, \mathrm{negashBogaleMinMax}(T, f, g, x, y)$ for all $x, y \in K$ with
$r \in [0, 1)$, then $T$ is a generalized $(f, g)$-contraction on $K$ (Equation (2.5.1)) and also
satisfies the swapped generalized contraction inequality
$d(Tx, Ty) \le r \, \mathrm{hybridMaxSwap}(T, f, g, x, y)$ for all $x, y \in K$. -/
theorem remark_2_7_eq_2_7_5_implies_2_5_1 [PseudoMetricSpace X] {K : Set X}
    {T f g : X → X} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h275 : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ r * negashBogaleMinMax T f g x y) :
    IsGeneralizedFGContractionOn K r T f g ∧
      (∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ r * hybridMaxSwap T f g x y) := by
  refine ⟨isGeneralizedFGContractionOn_iff.mpr ⟨hr0, hr1, fun x hx y hy ↦ ?_⟩,
    fun x hx y hy ↦ ?_⟩
  · exact le_trans (h275 x hx y hy)
      (mul_le_mul_of_nonneg_left (negashBogaleMinMax_le_left T f g x y) hr0)
  · exact le_trans (h275 x hx y hy)
      (mul_le_mul_of_nonneg_left (negashBogaleMinMax_le_right T f g x y) hr0)

/-- Consequence of Remark 2.7 Equation (2.7.5) for sequence $(A)$:
any mapping satisfying Equation (2.7.5) with $r \in [0, 1)$ gives geometric step decay
$d(y_{n+1}, y_{n+2}) \le r \, d(y_n, y_{n+1})$ and hence monotone decay
$d(y_{n+1}, y_{n+2}) \le d(y_n, y_{n+1})$ along any alternating sequence $(A)$ in $K$. -/
theorem remark_2_7_eq_2_7_5_monotone_decay [MetricSpace X] {K : Set X}
    {T f g : X → X} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h275 : ∀ x ∈ K, ∀ y ∈ K, dist (T x) (T y) ≤ r * negashBogaleMinMax T f g x y)
    {x y : ℕ → X} (hx : ∀ n, x n ∈ K) (hy : ∀ n, y n = T (x n))
    (heven : ∀ n, y (2 * n) = f (x (2 * n + 1)))
    (hodd : ∀ n, y (2 * n + 1) = g (x (2 * n + 2))) (n : ℕ) :
    dist (y (n + 1)) (y (n + 2)) ≤ r * dist (y n) (y (n + 1)) ∧
      dist (y (n + 1)) (y (n + 2)) ≤ dist (y n) (y (n + 1)) := by
  have h251 := (remark_2_7_eq_2_7_5_implies_2_5_1 hr0 hr1 h275).1
  have hψ : IsControlFunction (fun t ↦ r * t) := isControlFunction_const_mul hr0 hr1
  have hstep : dist (y (n + 1)) (y (n + 2)) ≤ r * dist (y n) (y (n + 1)) :=
    dist_succ_le_of_hybridMax_control hψ (isGeneralizedFGContractionOn_iff.mp h251).2.2
      hx hy heven hodd n
  exact ⟨hstep, le_trans hstep (hψ.le_self dist_nonneg)⟩

end Papers.arxiv_2507_00035
