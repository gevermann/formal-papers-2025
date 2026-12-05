module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergence of
   Birkhoff ergodic averages", arXiv:2507.16740, https://arxiv.org/abs/2507.16740v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.CubeRokhlinTower
public import Mathlib.Dynamics.BirkhoffSum.Average

/-!
# Definitions and Orbit-Boundary Dichotomy for Slow Birkhoff Ergodic Averages

This module formalizes the foundational definitions and orbit-boundary dichotomy for
Valery V. Ryzhikov, *"Slow convergence of Birkhoff ergodic averages"* (`arXiv:2507.16740v1`):

- 1-indexed $\mathbb{Z}$-Birkhoff ergodic averages
  $A(x, N, f) = N^{-1} \sum_{i=1}^N f(T^i x)$ (`zBirkhoffAverage`) and their equivalence with
  shifted Mathlib `birkhoffAverage` and 1-dimensional `MeasureTheory.cubeErgodicAverage 1`.
- The `Fin 1 → ℤ` action (`equivFinOneVAdd`) induced by a permutation or measurable equivalence
  $T : X \simeq_m X$.
- The $Q_N$-orbit boundary $\partial_{Q_N} E$ (`cubeOrbitBoundary`) of a subset $E \subseteq X$,
  together with single-step and multi-step trajectory dichotomies showing that outside
  $\bigcup_{i \ge k} \partial_{Q_{N_i}} E_i$, the cubic average of $f = f_0 \mathbf{1}_C$ at scale
  $N_k$ either vanishes or agrees with the cubic average of the $k$-th stage approximation
  $f_{k-1} = f_0 \mathbf{1}_{C_{k-1}}$.

## Main declarations

- `Papers.arxiv_2507_16740.zBirkhoffAverage` (`_def`, `_apply`, `_zero`, `_add`, `_sub`,
  `_smul`, `_const`, `_nonneg`, `abs_zBirkhoffAverage_le`): 1-indexed Birkhoff average
  $N^{-1} \sum_{i=1}^N f(T^i x)$.
- `Papers.arxiv_2507_16740.zBirkhoffAverage_eq_birkhoffAverage_apply`,
  `Papers.arxiv_2507_16740.zBirkhoffAverage_eq_birkhoffAverage_comp`,
  `Papers.arxiv_2507_16740.zBirkhoffAverage_eq_cubeErgodicAverage_one`: comparison lemmas with
  `birkhoffAverage` and `MeasureTheory.cubeErgodicAverage 1`.
- `Papers.arxiv_2507_16740.equivFinOneVAdd`: action of `Fin 1 → ℤ` via integer powers of an
  equivalence.
- `Papers.arxiv_2507_16740.cubeOrbitBoundary` (`_def`, `mem_cubeOrbitBoundary_iff`,
  `measurableSet_cubeOrbitBoundary`, `cubeOrbitBoundary_mono`): set of points whose $Q_N$-orbit
  meets both $E$ and $X \setminus E$.
- `Papers.arxiv_2507_16740.cubeErgodicAverage_indicator_compl_eq_of_notMem_cubeOrbitBoundary`,
  `Papers.arxiv_2507_16740.cubeErgodicAverage_indicator_iInter_compl_dichotomy`: single-step and
  multi-step trajectory dichotomies outside the orbit boundary.

## Source correspondence

- `e00slow.tex` (lines 30–31, 100–101): `zBirkhoffAverage`,
  `zBirkhoffAverage_def`, `zBirkhoffAverage_apply`,
  `zBirkhoffAverage_eq_birkhoffAverage_apply`,
  `zBirkhoffAverage_eq_birkhoffAverage_comp`,
  `zBirkhoffAverage_eq_cubeErgodicAverage_one`.
- `e00slow.tex` (lines 54–57, 68–74, 86–96, 127–130, 141–147,
  159–169): `cubeOrbitBoundary`,
  `cubeErgodicAverage_indicator_compl_eq_of_notMem_cubeOrbitBoundary`,
  `cubeErgodicAverage_indicator_iInter_compl_dichotomy`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2507_16740

/-! ### 1. One-Indexed $\mathbb{Z}$-Birkhoff Averages -/

section ZBirkhoffAverage

variable {X : Type*}

/-- The 1-indexed Birkhoff ergodic average $A(x, N, f) = N^{-1} \sum_{i=1}^N f(T^i x)$ along a
self-map `T : X → X`. -/
noncomputable def zBirkhoffAverage (T : X → X) (N : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, f (T^[i] x)

/-- Definitional formula for `zBirkhoffAverage`. -/
theorem zBirkhoffAverage_def (T : X → X) (N : ℕ) (f : X → ℝ) (x : X) :
    zBirkhoffAverage T N f x = (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, f (T^[i] x) := by rfl

/-- Evaluation formula for `zBirkhoffAverage`. -/
theorem zBirkhoffAverage_apply (T : X → X) (N : ℕ) (f : X → ℝ) (x : X) :
    zBirkhoffAverage T N f x = (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, f (T^[i] x) := by rfl

/-- At scale `N = 0`, `zBirkhoffAverage` vanishes. -/
@[simp]
theorem zBirkhoffAverage_zero_left (T : X → X) (f : X → ℝ) (x : X) :
    zBirkhoffAverage T 0 f x = 0 := by
  simp [zBirkhoffAverage_apply]

/-- The 1-indexed Birkhoff average of the zero function is zero. -/
@[simp]
theorem zBirkhoffAverage_zero (T : X → X) (N : ℕ) (x : X) :
    zBirkhoffAverage T N 0 x = 0 := by
  simp [zBirkhoffAverage_apply]

/-- Additivity of `zBirkhoffAverage` in the observable. -/
theorem zBirkhoffAverage_add (T : X → X) (N : ℕ) (f g : X → ℝ) (x : X) :
    zBirkhoffAverage T N (f + g) x = zBirkhoffAverage T N f x + zBirkhoffAverage T N g x := by
  simp only [zBirkhoffAverage_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of `zBirkhoffAverage` in the observable. -/
theorem zBirkhoffAverage_sub (T : X → X) (N : ℕ) (f g : X → ℝ) (x : X) :
    zBirkhoffAverage T N (f - g) x = zBirkhoffAverage T N f x - zBirkhoffAverage T N g x := by
  simp only [zBirkhoffAverage_apply, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `zBirkhoffAverage` in the observable. -/
theorem zBirkhoffAverage_smul (T : X → X) (N : ℕ) (c : ℝ) (f : X → ℝ) (x : X) :
    zBirkhoffAverage T N (fun y ↦ c * f y) x = c * zBirkhoffAverage T N f x := by
  simp only [zBirkhoffAverage_apply, ← Finset.mul_sum]
  ring

/-- The 1-indexed Birkhoff average of a constant `c` at scale `1 ≤ N` equals `c`. -/
theorem zBirkhoffAverage_const (T : X → X) {N : ℕ} (hN : 1 ≤ N) (c : ℝ) (x : X) :
    zBirkhoffAverage T N (fun _ ↦ c) x = c := by
  rw [zBirkhoffAverage_apply, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hpos : (N : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

/-- Nonnegativity of `zBirkhoffAverage` for a nonnegative observable. -/
theorem zBirkhoffAverage_nonneg (T : X → X) (N : ℕ) {f : X → ℝ} (hf : ∀ y, 0 ≤ f y) (x : X) :
    0 ≤ zBirkhoffAverage T N f x := by
  rw [zBirkhoffAverage_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hf (T^[i] x))

/-- Triangle inequality for `zBirkhoffAverage`. -/
theorem abs_zBirkhoffAverage_le (T : X → X) (N : ℕ) (f : X → ℝ) (x : X) :
    |zBirkhoffAverage T N f x| ≤ zBirkhoffAverage T N (fun y ↦ |f y|) x := by
  rw [zBirkhoffAverage_apply, zBirkhoffAverage_apply, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- The 1-indexed average `zBirkhoffAverage T N f x` equals the 0-indexed `birkhoffAverage`
evaluated at `T x`. -/
theorem zBirkhoffAverage_eq_birkhoffAverage_apply (T : X → X) (N : ℕ) (f : X → ℝ) (x : X) :
    zBirkhoffAverage T N f x = birkhoffAverage ℝ T f N (T x) := by
  rw [zBirkhoffAverage_apply, birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1
  symm
  refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    rw [Function.iterate_succ_apply]

/-- The 1-indexed average `zBirkhoffAverage T N f x` equals the 0-indexed `birkhoffAverage` of the
shifted observable `f ∘ T` at `x`. -/
theorem zBirkhoffAverage_eq_birkhoffAverage_comp (T : X → X) (N : ℕ) (f : X → ℝ) (x : X) :
    zBirkhoffAverage T N f x = birkhoffAverage ℝ T (f ∘ T) N x := by
  rw [zBirkhoffAverage_eq_birkhoffAverage_apply, birkhoffAverage, birkhoffAverage, birkhoffSum,
    birkhoffSum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply, ← Function.iterate_succ_apply' T i x, Function.iterate_succ_apply]

/-- The additive action `(z, x) ↦ (T ^ z₀) x` of `Fin 1 → ℤ` induced by a permutation `T : X ≃ X`.
-/
def equivFinOneVAdd (T : X ≃ X) (z : Fin 1 → ℤ) (x : X) : X :=
  ((T ^ (z 0) : Equiv.Perm X) : X → X) x

/-- Definitional formula for `equivFinOneVAdd`. -/
theorem equivFinOneVAdd_def (T : X ≃ X) (z : Fin 1 → ℤ) (x : X) :
    equivFinOneVAdd T z x = ((T ^ (z 0) : Equiv.Perm X) : X → X) x := by rfl

/-- Evaluation formula for `equivFinOneVAdd` at a natural number shift `(i : ℤ)`. -/
@[simp]
theorem equivFinOneVAdd_natCast (T : X ≃ X) (i : ℕ) (x : X) :
    equivFinOneVAdd T (fun _ ↦ (i : ℤ)) x = (T : X → X)^[i] x := by
  rw [equivFinOneVAdd_def, zpow_natCast, Equiv.Perm.coe_pow]

/-- The 1-indexed Birkhoff average along an equivalence `T : X ≃ X` coincides with the
1-dimensional cubic ergodic average `MeasureTheory.cubeErgodicAverage 1 (equivFinOneVAdd T)`. -/
theorem zBirkhoffAverage_eq_cubeErgodicAverage_one (T : X ≃ X) (N : ℕ) (f : X → ℝ) (x : X) :
    zBirkhoffAverage T N f x = cubeErgodicAverage 1 (equivFinOneVAdd T) N f x := by
  rw [zBirkhoffAverage_apply, cubeErgodicAverage_apply, pow_one]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ fun _ : Fin 1 ↦ (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [mem_cubeBox_iff]
    intro _
    exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
  · intro i₁ _ i₂ _ h
    exact Int.ofNat.inj (congrFun h 0)
  · intro z hz
    have hz0 := (mem_cubeBox_iff 1 N z).mp hz 0
    refine ⟨(z 0).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    ext j
    rw [Subsingleton.elim j 0]
    omega
  · intro i _
    rw [equivFinOneVAdd_natCast]

end ZBirkhoffAverage

/-! ### 2. $Q_N$-Orbit Boundaries and Multi-Step Trajectory Dichotomy -/

section OrbitBoundary

variable {X : Type*}

/-- The $Q_N$-orbit boundary $\partial_{Q_N} E$ of a subset $E \subseteq X$ under a
$\mathbb{Z}^n$-family of maps `T : (Fin n → ℤ) → X → X`: the set of points `x : X` whose
$Q_N$-orbit `{T z x : z ∈ cubeBox n N}` meets both `E` and `X \ E`. -/
def cubeOrbitBoundary (n : ℕ) (T : (Fin n → ℤ) → X → X) (N : ℕ) (E : Set X) : Set X :=
  (⋃ z ∈ cubeBox n N, T z ⁻¹' E) ∩ (⋃ z ∈ cubeBox n N, T z ⁻¹' Eᶜ)

/-- Definitional formula for `cubeOrbitBoundary`. -/
theorem cubeOrbitBoundary_def (n : ℕ) (T : (Fin n → ℤ) → X → X) (N : ℕ) (E : Set X) :
    cubeOrbitBoundary n T N E =
      (⋃ z ∈ cubeBox n N, T z ⁻¹' E) ∩ (⋃ z ∈ cubeBox n N, T z ⁻¹' Eᶜ) := by rfl

/-- Membership characterization for `cubeOrbitBoundary`. -/
@[simp, grind =]
theorem mem_cubeOrbitBoundary_iff (n : ℕ) (T : (Fin n → ℤ) → X → X) (N : ℕ) (E : Set X) (x : X) :
    x ∈ cubeOrbitBoundary n T N E ↔
      (∃ z₁ ∈ cubeBox n N, T z₁ x ∈ E) ∧ (∃ z₂ ∈ cubeBox n N, T z₂ x ∉ E) := by
  simp [cubeOrbitBoundary_def]

/-- Measurability of `cubeOrbitBoundary` when each `T z` is measurable and `E` is measurable. -/
theorem measurableSet_cubeOrbitBoundary [MeasurableSpace X] (n : ℕ)
    {T : (Fin n → ℤ) → X → X} (hT : ∀ z, Measurable (T z)) (N : ℕ) {E : Set X}
    (hE : MeasurableSet E) :
    MeasurableSet (cubeOrbitBoundary n T N E) := by
  rw [cubeOrbitBoundary_def]
  exact (MeasurableSet.biUnion (cubeBox n N).countable_toSet fun z _ ↦ hT z hE).inter
    (MeasurableSet.biUnion (cubeBox n N).countable_toSet fun z _ ↦ hT z hE.compl)

/-- Monotonicity of `cubeOrbitBoundary` in the scale `N`. -/
theorem cubeOrbitBoundary_mono (n : ℕ) (T : (Fin n → ℤ) → X → X) {N M : ℕ} (hNM : N ≤ M)
    (E : Set X) :
    cubeOrbitBoundary n T N E ⊆ cubeOrbitBoundary n T M E := by
  intro x hx
  rw [mem_cubeOrbitBoundary_iff] at hx ⊢
  rcases hx with ⟨⟨z₁, hz₁, h₁⟩, ⟨z₂, hz₂, h₂⟩⟩
  exact ⟨⟨z₁, cubeBox_mono n hNM hz₁, h₁⟩, ⟨z₂, cubeBox_mono n hNM hz₂, h₂⟩⟩

/-- Outside `cubeOrbitBoundary n T N E`, the entire $Q_N$-orbit of `x` is either contained in `E`
or disjoint from `E`. -/
theorem forall_mem_or_forall_notMem_of_notMem_cubeOrbitBoundary (n : ℕ)
    (T : (Fin n → ℤ) → X → X) {N : ℕ} (hN : 1 ≤ N) (E : Set X) {x : X}
    (hx : x ∉ cubeOrbitBoundary n T N E) :
    (∀ z ∈ cubeBox n N, T z x ∈ E) ∨ (∀ z ∈ cubeBox n N, T z x ∉ E) := by
  obtain ⟨z₀, hz₀⟩ := cubeBox_nonempty n hN
  rw [mem_cubeOrbitBoundary_iff] at hx
  by_cases hz₀E : T z₀ x ∈ E
  · left
    intro z hz
    by_contra hzE
    exact hx ⟨⟨z₀, hz₀, hz₀E⟩, ⟨z, hz, hzE⟩⟩
  · right
    intro z hz hzE
    exact hx ⟨⟨z, hz, hzE⟩, ⟨z₀, hz₀, hz₀E⟩⟩

/-- Single-step slowdown trajectory dichotomy (corresponding to lines 54–57 of `e00slow.tex`):
for `x ∉ cubeOrbitBoundary n T N E` and `1 ≤ N`,
- if `T z₀ x ∈ E` for some `z₀ ∈ cubeBox n N`, then
  `cubeErgodicAverage n T N (Eᶜ.indicator f) x = 0`;
- if `T z₀ x ∉ E` for some `z₀ ∈ cubeBox n N`, then
  `cubeErgodicAverage n T N (Eᶜ.indicator f) x = cubeErgodicAverage n T N f x`. -/
theorem cubeErgodicAverage_indicator_compl_eq_of_notMem_cubeOrbitBoundary (n : ℕ)
    (T : (Fin n → ℤ) → X → X) {N : ℕ} (hN : 1 ≤ N) (E : Set X) (f : X → ℝ) {x : X}
    (hx : x ∉ cubeOrbitBoundary n T N E) :
    (cubeErgodicAverage n T N (Eᶜ.indicator f) x = 0 ∧ ∀ z ∈ cubeBox n N, T z x ∈ E) ∨
      (cubeErgodicAverage n T N (Eᶜ.indicator f) x = cubeErgodicAverage n T N f x ∧
        ∀ z ∈ cubeBox n N, T z x ∉ E) := by
  rcases forall_mem_or_forall_notMem_of_notMem_cubeOrbitBoundary n T hN E hx with hallE | hallNotE
  · left
    refine ⟨?_, hallE⟩
    rw [cubeErgodicAverage_apply]
    have hsum : ∑ z ∈ cubeBox n N, Eᶜ.indicator f (T z x) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ indicator_of_notMem (fun h : T z x ∈ Eᶜ ↦ h (hallE z hz)) f
    rw [hsum, mul_zero]
  · right
    refine ⟨?_, hallNotE⟩
    rw [cubeErgodicAverage_apply, cubeErgodicAverage_apply]
    congr 1
    exact Finset.sum_congr rfl fun z hz ↦ indicator_of_mem (hallNotE z hz) f

/-- Multi-step trajectory dichotomy (corresponding to lines 68–74 of `e00slow.tex`): let
`E : ℕ → Set X` be a sequence of tower sets, `D k = ⋂ i < k, (E i)ᶜ` be the stage-`k` surviving
set, and `C = ⋂ i : ℕ, (E i)ᶜ` be the final surviving set. If `1 ≤ N k`, `N k ≤ N i` for all
`i ≥ k`, and `x ∉ ⋃ i ≥ k, cubeOrbitBoundary n T (N i) (E i)`, then at time `N k` either
`cubeErgodicAverage n T (N k) (C.indicator f₀) x = 0` or
`cubeErgodicAverage n T (N k) (C.indicator f₀) x =
  cubeErgodicAverage n T (N k) ((D k).indicator f₀) x`. -/
theorem cubeErgodicAverage_indicator_iInter_compl_dichotomy (n : ℕ)
    (T : (Fin n → ℤ) → X → X) {N : ℕ → ℕ} (E : ℕ → Set X) (f₀ : X → ℝ) (k : ℕ)
    (hNk : 1 ≤ N k) (hmono : ∀ i, k ≤ i → N k ≤ N i) {x : X}
    (hx : x ∉ ⋃ i ≥ k, cubeOrbitBoundary n T (N i) (E i)) :
    cubeErgodicAverage n T (N k) ((⋂ i : ℕ, (E i)ᶜ).indicator f₀) x = 0 ∨
      cubeErgodicAverage n T (N k) ((⋂ i : ℕ, (E i)ᶜ).indicator f₀) x =
        cubeErgodicAverage n T (N k) ((⋂ i < k, (E i)ᶜ).indicator f₀) x := by
  have hx_not_bd : ∀ i ≥ k, x ∉ cubeOrbitBoundary n T (N k) (E i) := by
    intro i hik hmem
    apply hx
    refine mem_iUnion₂.mpr ⟨i, hik, ?_⟩
    exact cubeOrbitBoundary_mono n T (hmono i hik) (E i) hmem
  by_cases hex : ∃ i ≥ k, ∃ z ∈ cubeBox n (N k), T z x ∈ E i
  · left
    rcases hex with ⟨i, hik, z₀, hz₀, hz₀E⟩
    have hall : ∀ z ∈ cubeBox n (N k), T z x ∈ E i := by
      rcases forall_mem_or_forall_notMem_of_notMem_cubeOrbitBoundary n T hNk (E i)
        (hx_not_bd i hik) with h1 | h2
      · exact h1
      · exact False.elim (h2 z₀ hz₀ hz₀E)
    rw [cubeErgodicAverage_apply]
    have hsum : ∑ z ∈ cubeBox n (N k), (⋂ j : ℕ, (E j)ᶜ).indicator f₀ (T z x) = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ indicator_of_notMem ?_ f₀
      intro hmem
      exact mem_iInter.mp hmem i (hall z hz)
    rw [hsum, mul_zero]
  · right
    push Not at hex
    rw [cubeErgodicAverage_apply, cubeErgodicAverage_apply]
    congr 1
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hiff : T z x ∈ (⋂ j : ℕ, (E j)ᶜ) ↔ T z x ∈ (⋂ j < k, (E j)ᶜ) := by
      simp only [mem_iInter, mem_compl_iff]
      constructor
      · intro h j _
        exact h j
      · intro h j
        by_cases hjk : j < k
        · exact h j hjk
        · exact hex j (le_of_not_gt hjk) z hz
    by_cases hmem : T z x ∈ (⋂ j < k, (E j)ᶜ)
    · rw [indicator_of_mem (hiff.mpr hmem), indicator_of_mem hmem]
    · rw [indicator_of_notMem (mt hiff.mp hmem), indicator_of_notMem hmem]

end OrbitBoundary

end Papers.arxiv_2507_16740
