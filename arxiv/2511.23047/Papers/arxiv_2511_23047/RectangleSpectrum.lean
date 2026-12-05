module

/- Source paper attribution (adapted work):
   Adapted from: Eldar Sultanow and Andreas Hatziiliou,
   "Hearing the Sides: Recovering a Planar Rectangle from Eigenvalues",
   arXiv:2511.23047 (v2, 2025-12-19), https://arxiv.org/abs/2511.23047.
   Copyright (c) 2025 Eldar Sultanow, Andreas Hatziiliou. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Counting

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Dirichlet Laplacian Spectrum and Counting Decomposition on Planar Rectangles

Formalizes the direct Dirichlet spectral geometry of planar rectangles
$\Omega_{a,b} = (0, a) \times (0, b) \subset \mathbb{R}^2$, the smooth-plus-oscillatory Weyl
decomposition of the eigenvalue counting function $N(\lambda) = N_{\mathrm{smooth}}(\lambda) +
F(\lambda)$ with explicit non-asymptotic Pólya and Gauss quarter-ellipse bounds, and the
three-dimensional rectangular box analogue $\Omega_{a,b,c} = (0, a) \times (0, b) \times (0, c)
\subset \mathbb{R}^3$ from Eldar Sultanow and Andreas Hatziiliou, *Hearing the Sides: Recovering a
Planar Rectangle from Eigenvalues* (`arXiv:2511.23047v2`).

## Main declarations

* `Papers.«arxiv-2511.23047».rectDomain`, `Papers.«arxiv-2511.23047».isBounded_rectDomain`,
  `Papers.«arxiv-2511.23047».nonempty_rectDomain_iff`,
  `Papers.«arxiv-2511.23047».volume_rectDomain`,
  `Papers.«arxiv-2511.23047».volume_real_rectDomain`,
  `Papers.«arxiv-2511.23047».volume_frontier_rectDomain`: the open planar rectangle
  $(0, a) \times (0, b)$ in `EuclideanSpace ℝ (Fin 2)`, its boundedness, nonemptiness, area $ab$,
  and null boundary measure.
* `Papers.«arxiv-2511.23047».rectSineMode`, `Papers.«arxiv-2511.23047».rectModalEigenvalue`,
  `Papers.«arxiv-2511.23047».contDiff_rectSineMode`,
  `Papers.«arxiv-2511.23047».rectSineMode_eq_zero_on_frontier`,
  `Papers.«arxiv-2511.23047».laplacian_rectSineMode`,
  `Papers.«arxiv-2511.23047».isDirichletEigenvalue_rectDomain_iff_sum_intervalDomain`,
  `Papers.«arxiv-2511.23047».isDirichletEigenvalue_rectDomain_iff`: separation-of-variables
  Dirichlet sine modes $\sin(m \pi x_0 / a) \sin(n \pi x_1 / b)$, modal eigenvalues
  $\lambda_{m,n}(a, b) = (m\pi/a)^2 + (n\pi/b)^2$, and complete characterization of the weak
  Dirichlet spectrum on $\Omega_{a,b}$ (both via 1D interval sums and via positive mode pairs).
* `Papers.«arxiv-2511.23047».dirichletVariationalEigenvalue_rectDomain_one`,
  `Papers.«arxiv-2511.23047».dirichletVariationalEigenvalue_rectDomain_pos`,
  `Papers.«arxiv-2511.23047».dirichletVariationalEigenvalue_rectDomain_mono`,
  `Papers.«arxiv-2511.23047».tendsto_dirichletVariationalEigenvalue_rectDomain_atTop`,
  `Papers.«arxiv-2511.23047».ncard_dirichletVariationalEigenvalue_rectDomain_eq`: the nondecreasing
  variational eigenvalue sequence $0 < \lambda_1 \le \lambda_2 \le \cdots \to \infty$ and exact
  modal multiplicity identity on $\Omega_{a,b}$.
* `Papers.«arxiv-2511.23047».dirichletCountingLe_rectDomain_eq_ncard`,
  `Papers.«arxiv-2511.23047».rectSmoothWeyl`,
  `Papers.«arxiv-2511.23047».rectSpectralFluctuation`,
  `Papers.«arxiv-2511.23047».rectSmoothWeyl_add_rectSpectralFluctuation`,
  `Papers.«arxiv-2511.23047».volume_real_unitBall_two`,
  `Papers.«arxiv-2511.23047».rectSpectralFluctuation_nonpos`,
  `Papers.«arxiv-2511.23047».neg_sqrt_le_rectSpectralFluctuation`,
  `Papers.«arxiv-2511.23047».abs_rectSpectralFluctuation_le`,
  `Papers.«arxiv-2511.23047».isBigO_rectSpectralFluctuation_sqrt`,
  `Papers.«arxiv-2511.23047».isLittleO_rectSpectralFluctuation_id`: lattice-point formula for
  $N(\lambda)$, smooth Weyl term $\frac{ab}{4\pi}\lambda$, spectral fluctuation $F(\lambda)$,
  unit-disk area $\omega_2 = \pi$, non-asymptotic enclosure
  $-\frac{a+b}{\pi}\sqrt{\lambda} \le F(\lambda) \le 0$, and asymptotic bounds
  $F(\lambda) = O(\sqrt{\lambda})$ and $F(\lambda) = o(\lambda)$.
* `Papers.«arxiv-2511.23047».box3DDomain`, `Papers.«arxiv-2511.23047».box3DModalEigenvalue`,
  `Papers.«arxiv-2511.23047».volume_real_box3DDomain`,
  `Papers.«arxiv-2511.23047».volume_frontier_box3DDomain`,
  `Papers.«arxiv-2511.23047».isDirichletEigenvalue_box3DDomain_iff`,
  `Papers.«arxiv-2511.23047».dirichletVariationalEigenvalue_box3DDomain_one`,
  `Papers.«arxiv-2511.23047».dirichletCountingLe_box3DDomain_eq_ncard`: three-dimensional
  rectangular box $\Omega_{a,b,c} = (0, a) \times (0, b) \times (0, c)$ and its exact Dirichlet
  spectrum.

## Source correspondence

- `main.tex`, Section 1 (lines 89–106, `\label{eq:rect-spectrum}`,
  `\label{eq:enumerated-eigenvalues}`) and Section 2 (line 109): `rectDomain`, `rectSineMode`,
  `rectModalEigenvalue`, `isDirichletEigenvalue_rectDomain_iff_sum_intervalDomain`,
  `isDirichletEigenvalue_rectDomain_iff`, `dirichletVariationalEigenvalue_rectDomain_one`,
  `dirichletVariationalEigenvalue_rectDomain_pos`, `dirichletVariationalEigenvalue_rectDomain_mono`,
  `tendsto_dirichletVariationalEigenvalue_rectDomain_atTop`,
  `ncard_dirichletVariationalEigenvalue_rectDomain_eq`.
- `main.tex`, Section 2 (lines 112–125,
  `\label{eq:eigenvalue-counting-function}`, `\label{eq:decomposition-smooth-osc}`) and Appendix A
  (lines 286–313, `\label{appx:weyls-law}`, `\label{eq:weyl-chavel}`):
  `dirichletCountingLe_rectDomain_eq_ncard`, `rectSmoothWeyl`, `rectSmoothWeyl_eq_volume_div`,
  `rectSpectralFluctuation`, `rectSmoothWeyl_add_rectSpectralFluctuation`,
  `volume_real_unitBall_two`, `rectSpectralFluctuation_nonpos`,
  `neg_sqrt_le_rectSpectralFluctuation`, `abs_rectSpectralFluctuation_le`,
  `isBigO_rectSpectralFluctuation_sqrt`, `isLittleO_rectSpectralFluctuation_id`.
- `main.tex`, Section 6 (lines 243–251): `box3DDomain`,
  `box3DModalEigenvalue`, `volume_real_box3DDomain`, `volume_frontier_box3DDomain`,
  `isDirichletEigenvalue_box3DDomain_iff`, `dirichletVariationalEigenvalue_box3DDomain_one`,
  `dirichletCountingLe_box3DDomain_eq_ncard`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_23047

open TauCeti.PDE
open Asymptotics Bornology Filter Laplacian _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Real Topology

/-! ### Coordinate Hyperplane Nullity and Open-Box Frontier Measure -/

section OpenBoxFrontier

private lemma volume_coord_hyperplane_eq_zero {d : ℕ} (i : Fin d) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x i = c} = 0 := by
  have hzero : volume {y : EuclideanSpace ℝ (Fin d) | y i = 0} = 0 :=
    Measure.addHaar_submodule volume
      (LinearMap.ker (EuclideanSpace.proj i).toLinearMap) fun htop ↦ by
        have hmem : EuclideanSpace.single i (1 : ℝ) ∈
            LinearMap.ker (EuclideanSpace.proj i).toLinearMap := htop ▸ trivial
        simp [LinearMap.mem_ker] at hmem
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ -c
  have hpre : (· + v) ⁻¹' {y : EuclideanSpace ℝ (Fin d) | y i = 0} =
      {x : EuclideanSpace ℝ (Fin d) | x i = c} := by
    ext x
    change x i + -c = 0 ↔ x i = c
    constructor <;> intro h <;> linarith
  rw [← hpre, measure_preimage_add_right]
  exact hzero

private lemma volume_frontier_openBox {d : ℕ} (a b : Fin d → ℝ) :
    volume (frontier (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  refine measure_mono_null (s := frontier (openBox a b : Set (EuclideanSpace ℝ (Fin d))))
    (t := ⋃ i : Fin d, ({x | x i = a i} ∪ {x | x i = b i})) (fun x hx ↦ ?_) ?_
  · obtain ⟨i, hxa | hxb⟩ := mem_frontier_openBox_exists_eq a b hx
    · exact mem_iUnion.mpr ⟨i, Or.inl hxa⟩
    · exact mem_iUnion.mpr ⟨i, Or.inr hxb⟩
  · exact measure_iUnion_null fun i ↦
      measure_union_null (volume_coord_hyperplane_eq_zero i (a i))
        (volume_coord_hyperplane_eq_zero i (b i))

end OpenBoxFrontier

/-! ### Planar Rectangular Domain & Separation-of-Variables Spectrum -/

section PlanarRectangle

/-- The open planar rectangular domain $\Omega_{a,b} = (0, a) \times (0, b)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def rectDomain (a b : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  openBox ![0, 0] ![a, b]

/-- Definitional expansion of `Papers.«arxiv-2511.23047».rectDomain`. -/
theorem rectDomain_def (a b : ℝ) :
    rectDomain a b = openBox ![0, 0] ![a, b] := by rfl

/-- Carrier set description of `Papers.«arxiv-2511.23047».rectDomain`. -/
@[simp, grind =]
theorem coe_rectDomain (a b : ℝ) :
    (rectDomain a b : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | 0 < x 0 ∧ x 0 < a ∧ 0 < x 1 ∧ x 1 < b} := by
  ext x
  rw [SetLike.mem_coe, rectDomain_def, mem_openBox_iff, Fin.forall_fin_two]
  simp [and_assoc]

/-- Pointwise membership characterization for `Papers.«arxiv-2511.23047».rectDomain`. -/
@[simp, grind =]
theorem mem_rectDomain_iff (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rectDomain a b ↔ 0 < x 0 ∧ x 0 < a ∧ 0 < x 1 ∧ x 1 < b := by
  rw [rectDomain_def, mem_openBox_iff, Fin.forall_fin_two]
  simp [and_assoc]

/-- Every open planar rectangle `rectDomain a b` is metrically bounded. -/
theorem isBounded_rectDomain (a b : ℝ) :
    IsBounded (rectDomain a b : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [rectDomain_def]
  exact isBounded_openBox ![0, 0] ![a, b]

/-- The planar rectangle `rectDomain a b` is nonempty if and only if $0 < a$ and $0 < b$. -/
theorem nonempty_rectDomain_iff {a b : ℝ} :
    (rectDomain a b : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ↔ 0 < a ∧ 0 < b := by
  rw [rectDomain_def, nonempty_openBox_iff, Fin.forall_fin_two]
  simp

/-- Lebesgue measure of `rectDomain a b` in `ℝ≥0∞` for $0 \le a$ and $0 \le b$. -/
theorem volume_rectDomain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume (rectDomain a b : Set (EuclideanSpace ℝ (Fin 2))) = ENNReal.ofReal (a * b) := by
  have hab : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i ≤ (![a, b] : Fin 2 → ℝ) i := by
    rw [Fin.forall_fin_two]
    exact ⟨ha, hb⟩
  rw [rectDomain_def, volume_openBox hab, Fin.prod_univ_two]
  simp

/-- Real-valued Lebesgue area of `rectDomain a b` for $0 \le a$ and $0 \le b$. -/
theorem volume_real_rectDomain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (volume (rectDomain a b : Set (EuclideanSpace ℝ (Fin 2)))).toReal = a * b := by
  rw [volume_rectDomain ha hb, ENNReal.toReal_ofReal (mul_nonneg ha hb)]

/-- The topological frontier of `rectDomain a b` has Lebesgue measure zero. -/
theorem volume_frontier_rectDomain (a b : ℝ) :
    volume (frontier (rectDomain a b : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  rw [rectDomain_def]
  exact volume_frontier_openBox ![0, 0] ![a, b]

/-- Separation-of-variables Dirichlet sine mode
$\varphi_{m,n}(x) = \sin(m \pi x_0 / a) \sin(n \pi x_1 / b)$ on $\Omega_{a,b}$. -/
def rectSineMode (a b : ℝ) (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin ((m : ℝ) * Real.pi * x 0 / a) * Real.sin ((n : ℝ) * Real.pi * x 1 / b)

/-- Definitional expansion of `Papers.«arxiv-2511.23047».rectSineMode`. -/
theorem rectSineMode_def (a b : ℝ) (m n : ℕ) :
    rectSineMode a b m n = fun x ↦
      Real.sin ((m : ℝ) * Real.pi * x 0 / a) * Real.sin ((n : ℝ) * Real.pi * x 1 / b) := by rfl

/-- Pointwise evaluation of `Papers.«arxiv-2511.23047».rectSineMode`. -/
@[simp, grind =]
theorem rectSineMode_apply (a b : ℝ) (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    rectSineMode a b m n x =
      Real.sin ((m : ℝ) * Real.pi * x 0 / a) * Real.sin ((n : ℝ) * Real.pi * x 1 / b) := by rfl

/-- `rectSineMode a b m n` coincides with `boxSineMode ![0, 0] ![a, b] ![m, n]`. -/
theorem rectSineMode_eq_boxSineMode (a b : ℝ) (m n : ℕ) :
    rectSineMode a b m n = boxSineMode ![0, 0] ![a, b] ![m, n] := by
  ext x
  rw [rectSineMode_apply, boxSineMode_apply, Fin.prod_univ_two]
  simp

/-- Every rectangular sine mode `rectSineMode a b m n` is globally $C^\infty$. -/
theorem contDiff_rectSineMode (a b : ℝ) (m n : ℕ) :
    ContDiff ℝ ⊤ (rectSineMode a b m n) := by
  rw [rectSineMode_eq_boxSineMode]
  exact contDiff_boxSineMode ![0, 0] ![a, b] ![m, n]

/-- Every rectangular sine mode vanishes on the boundary of `rectDomain a b` when $0 < a$ and
$0 < b$. -/
theorem rectSineMode_eq_zero_on_frontier {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m n : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (rectDomain a b : Set (EuclideanSpace ℝ (Fin 2)))) :
    rectSineMode a b m n x = 0 := by
  have hab : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![a, b] : Fin 2 → ℝ) i := by
    rw [Fin.forall_fin_two]
    exact ⟨ha, hb⟩
  rw [rectDomain_def] at hx
  rw [rectSineMode_eq_boxSineMode]
  exact boxSineMode_eq_zero_on_frontier hab ![m, n] hx

/-- Separation-of-variables modal Dirichlet eigenvalue
$\lambda_{m,n}(a, b) = (m\pi/a)^2 + (n\pi/b)^2$ on $\Omega_{a,b}$. -/
def rectModalEigenvalue (a b : ℝ) (m n : ℕ) : ℝ :=
  ((m : ℝ) * Real.pi / a) ^ 2 + ((n : ℝ) * Real.pi / b) ^ 2

/-- Definitional expansion of `Papers.«arxiv-2511.23047».rectModalEigenvalue`. -/
theorem rectModalEigenvalue_def (a b : ℝ) (m n : ℕ) :
    rectModalEigenvalue a b m n =
      ((m : ℝ) * Real.pi / a) ^ 2 + ((n : ℝ) * Real.pi / b) ^ 2 := by rfl

/-- Exact pointwise Laplacian eigenvalue identity
$\Delta \varphi_{m,n}(x) = -\lambda_{m,n}(a, b)\,\varphi_{m,n}(x)$ for `rectSineMode`. -/
theorem laplacian_rectSineMode (a b : ℝ) (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (rectSineMode a b m n) x = -rectModalEigenvalue a b m n * rectSineMode a b m n x := by
  rw [rectSineMode_eq_boxSineMode, laplacian_boxSineMode, Fin.sum_univ_two,
    rectModalEigenvalue_def]
  simp

/-- Every modal eigenvalue $\lambda_{m,n}(a, b)$ with $0 < a$, $0 < b$, $1 \le m$, and $1 \le n$
is strictly positive. -/
theorem rectModalEigenvalue_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < rectModalEigenvalue a b m n := by
  rw [rectModalEigenvalue_def]
  exact add_pos
    (sq_pos_of_pos (div_pos (mul_pos (Nat.cast_pos.mpr hm) Real.pi_pos) ha))
    (sq_pos_of_pos (div_pos (mul_pos (Nat.cast_pos.mpr hn) Real.pi_pos) hb))

/-- Symmetry of `rectModalEigenvalue` under simultaneous exchange of side lengths and mode
indices. -/
theorem rectModalEigenvalue_swap (a b : ℝ) (m n : ℕ) :
    rectModalEigenvalue b a n m = rectModalEigenvalue a b m n := by
  rw [rectModalEigenvalue_def, rectModalEigenvalue_def, add_comm]

/-- Complete characterization of the weak Dirichlet spectrum of $-\Delta$ on `rectDomain a b` in
terms of positive mode pairs $(m, n) \in \mathbb{N}_{\ge 1}^2$. -/
theorem isDirichletEigenvalue_rectDomain_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {lam : ℝ} :
    IsDirichletEigenvalue volume (rectDomain a b) (fun _ ↦ 1) 0 0 lam ↔
      ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ lam = rectModalEigenvalue a b m n := by
  have hab : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![a, b] : Fin 2 → ℝ) i := by
    rw [Fin.forall_fin_two]
    exact ⟨ha, hb⟩
  rw [rectDomain_def, isDirichletEigenvalue_laplacian_openBox_iff hab]
  refine ⟨fun ⟨k, hk, hlam⟩ ↦ ⟨k 0, k 1, hk 0, hk 1, ?_⟩,
    fun ⟨m, n, hm, hn, hlam⟩ ↦ ⟨![m, n], by rw [Fin.forall_fin_two]; exact ⟨hm, hn⟩, ?_⟩⟩
  · rw [hlam, Fin.sum_univ_two, rectModalEigenvalue_def]
    simp
  · rw [hlam, Fin.sum_univ_two, rectModalEigenvalue_def]
    simp

/-- Separation-of-variables decomposition of the Dirichlet spectrum on `rectDomain a b`: the
eigenvalues on $(0, a) \times (0, b)$ are precisely the pairwise sums of the one-dimensional
Dirichlet eigenvalues on $(0, a)$ and $(0, b)$. -/
theorem isDirichletEigenvalue_rectDomain_iff_sum_intervalDomain {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {lam : ℝ} :
    IsDirichletEigenvalue volume (rectDomain a b) (fun _ ↦ 1) 0 0 lam ↔
      ∃ lam₁ lam₂ : ℝ,
        IsDirichletEigenvalue volume (intervalDomain 0 a) (fun _ ↦ 1) 0 0 lam₁ ∧
        IsDirichletEigenvalue volume (intervalDomain 0 b) (fun _ ↦ 1) 0 0 lam₂ ∧
        lam = lam₁ + lam₂ := by
  rw [isDirichletEigenvalue_rectDomain_iff ha hb]
  refine ⟨fun ⟨m, n, hm, hn, hlam⟩ ↦ ⟨((m : ℝ) * Real.pi / a) ^ 2, ((n : ℝ) * Real.pi / b) ^ 2,
    ?_, ?_, by rwa [rectModalEigenvalue_def] at hlam⟩,
    fun ⟨lam₁, lam₂, h₁, h₂, hlam⟩ ↦ ?_⟩
  · rw [isDirichletEigenvalue_laplacian_intervalDomain_iff ha]
    exact ⟨m, hm, by simp⟩
  · rw [isDirichletEigenvalue_laplacian_intervalDomain_iff hb]
    exact ⟨n, hn, by simp⟩
  · obtain ⟨m, hm, rfl⟩ := (isDirichletEigenvalue_laplacian_intervalDomain_iff ha).mp h₁
    obtain ⟨n, hn, rfl⟩ := (isDirichletEigenvalue_laplacian_intervalDomain_iff hb).mp h₂
    refine ⟨m, n, hm, hn, ?_⟩
    rw [hlam, rectModalEigenvalue_def]
    simp

/-! ### Ordered Variational Enumeration on Planar Rectangles -/

private lemma ncard_finTwo_modal_pred_eq (a b : ℝ) (P : ℝ → Prop) :
    {k : Fin 2 → ℕ | (∀ i, 0 < k i) ∧
      P (∑ i : Fin 2, ((k i : ℝ) * Real.pi / (![a, b] i - ![0, 0] i)) ^ 2)}.ncard =
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ P (rectModalEigenvalue a b p.1 p.2)}.ncard := by
  let Φ : (Fin 2 → ℕ) → ℕ × ℕ := fun k ↦ (k 0, k 1)
  have hΦ_inj : Function.Injective Φ := fun k₁ k₂ h ↦ by
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have himg : Φ '' {k : Fin 2 → ℕ | (∀ i, 0 < k i) ∧
      P (∑ i : Fin 2, ((k i : ℝ) * Real.pi / (![a, b] i - ![0, 0] i)) ^ 2)} =
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ P (rectModalEigenvalue a b p.1 p.2)} := by
    ext ⟨m, n⟩
    simp only [mem_image, mem_ofPred_eq, Φ, Prod.mk.injEq]
    refine ⟨fun ⟨k, ⟨hk, hkP⟩, hk0, hk1⟩ ↦ ?_, fun ⟨hm, hn, hP⟩ ↦ ⟨![m, n], ?_, rfl, rfl⟩⟩
    · subst hk0 hk1
      refine ⟨hk 0, hk 1, ?_⟩
      rw [Fin.sum_univ_two] at hkP
      simpa [rectModalEigenvalue_def] using hkP
    · refine ⟨by rw [Fin.forall_fin_two]; exact ⟨hm, hn⟩, ?_⟩
      rw [Fin.sum_univ_two]
      simpa [rectModalEigenvalue_def] using hP
  rw [← himg, Set.ncard_image_of_injective _ hΦ_inj]

/-- Principal variational Dirichlet eigenvalue on `rectDomain a b` for $0 < a$ and $0 < b$:
$\lambda_1(\Omega_{a,b}) = (\pi/a)^2 + (\pi/b)^2$. -/
theorem dirichletVariationalEigenvalue_rectDomain_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dirichletVariationalEigenvalue (rectDomain a b) 1 =
      (Real.pi / a) ^ 2 + (Real.pi / b) ^ 2 := by
  have hab : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![a, b] : Fin 2 → ℝ) i := by
    rw [Fin.forall_fin_two]
    exact ⟨ha, hb⟩
  rw [rectDomain_def, ← boxDomain_eq_openBox, dirichletVariationalEigenvalue_box_one hab,
    Fin.sum_univ_two]
  simp

/-- Strict positivity $0 < \lambda_k(\Omega_{a,b})$ of every variational Dirichlet eigenvalue
($k \ge 1$) when $0 < a$ and $0 < b$. -/
theorem dirichletVariationalEigenvalue_rectDomain_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {k : ℕ} (hk : 1 ≤ k) :
    0 < dirichletVariationalEigenvalue (rectDomain a b) k :=
  dirichletVariationalEigenvalue_pos_of_isBounded (isBounded_rectDomain a b)
    (nonempty_rectDomain_iff.mpr ⟨ha, hb⟩) hk

/-- Monotonicity $\lambda_{k_1}(\Omega_{a,b}) \le \lambda_{k_2}(\Omega_{a,b})$ for $k_1 \le k_2$
when $0 < a$ and $0 < b$. -/
theorem dirichletVariationalEigenvalue_rectDomain_mono {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    dirichletVariationalEigenvalue (rectDomain a b) k₁ ≤
      dirichletVariationalEigenvalue (rectDomain a b) k₂ :=
  dirichletVariationalEigenvalue_mono (nonempty_rectDomain_iff.mpr ⟨ha, hb⟩) h

/-- Unbounded growth $\lambda_k(\Omega_{a,b}) \to \infty$ as $k \to \infty$ when $0 < a$ and
$0 < b$. -/
theorem tendsto_dirichletVariationalEigenvalue_rectDomain_atTop {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (dirichletVariationalEigenvalue (rectDomain a b)) atTop atTop :=
  tendsto_dirichletVariationalEigenvalue_atTop_of_isBounded (isBounded_rectDomain a b)
    (nonempty_rectDomain_iff.mpr ⟨ha, hb⟩)

/-- Exact multiplicity identity between the ordered variational spectrum
$\{\lambda_k(\Omega_{a,b})\}_{k \ge 1}$ and the separation-of-variables modal family
$\{\lambda_{m,n}(a, b)\}_{m, n \ge 1}$. -/
theorem ncard_dirichletVariationalEigenvalue_rectDomain_eq {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (lam : ℝ) :
    {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue (rectDomain a b) k = lam}.ncard =
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ rectModalEigenvalue a b p.1 p.2 = lam}.ncard := by
  have hab : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![a, b] : Fin 2 → ℝ) i := by
    rw [Fin.forall_fin_two]
    exact ⟨ha, hb⟩
  rw [rectDomain_def, ncard_dirichletVariationalEigenvalue_openBox_eq hab lam,
    ncard_finTwo_modal_pred_eq a b (· = lam)]

end PlanarRectangle

/-! ### Counting Function & Smooth/Oscillatory Weyl Decomposition -/

section CountingAndFluctuations

/-- Exact lattice-point counting formula for `dirichletCountingLe (rectDomain a b) lam` when
$0 < a$ and $0 < b$. -/
theorem dirichletCountingLe_rectDomain_eq_ncard {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (lam : ℝ) :
    dirichletCountingLe (rectDomain a b) lam =
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ rectModalEigenvalue a b p.1 p.2 ≤ lam}.ncard := by
  have hab : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![a, b] : Fin 2 → ℝ) i := by
    rw [Fin.forall_fin_two]
    exact ⟨ha, hb⟩
  rw [rectDomain_def, dirichletCountingLe_openBox_eq_ncard hab lam,
    ncard_finTwo_modal_pred_eq a b (· ≤ lam)]

/-- Smooth leading Weyl term $N_{\mathrm{smooth}}(\lambda) = \frac{ab}{4\pi}\lambda$ for the
rectangle $\Omega_{a,b}$. -/
def rectSmoothWeyl (a b lam : ℝ) : ℝ :=
  (a * b) / (4 * Real.pi) * lam

/-- Definitional expansion of `Papers.«arxiv-2511.23047».rectSmoothWeyl`. -/
theorem rectSmoothWeyl_def (a b lam : ℝ) :
    rectSmoothWeyl a b lam = (a * b) / (4 * Real.pi) * lam := by rfl

/-- Geometric area representation $N_{\mathrm{smooth}}(\lambda) =
\frac{\mathrm{Area}(\Omega_{a,b})}{4\pi}\lambda$ for $0 \le a$ and $0 \le b$. -/
theorem rectSmoothWeyl_eq_volume_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (lam : ℝ) :
    rectSmoothWeyl a b lam =
      (volume (rectDomain a b : Set (EuclideanSpace ℝ (Fin 2)))).toReal / (4 * Real.pi) * lam := by
  rw [rectSmoothWeyl_def, volume_real_rectDomain ha hb]

/-- Oscillatory spectral fluctuation remainder
$F(\lambda) = N(\lambda) - N_{\mathrm{smooth}}(\lambda)$ on $\Omega_{a,b}$. -/
def rectSpectralFluctuation (a b lam : ℝ) : ℝ :=
  (dirichletCountingLe (rectDomain a b) lam : ℝ) - rectSmoothWeyl a b lam

/-- Definitional expansion of `Papers.«arxiv-2511.23047».rectSpectralFluctuation`. -/
theorem rectSpectralFluctuation_def (a b lam : ℝ) :
    rectSpectralFluctuation a b lam =
      (dirichletCountingLe (rectDomain a b) lam : ℝ) - rectSmoothWeyl a b lam := by rfl

/-- Smooth-plus-oscillatory decomposition $N_{\mathrm{smooth}}(\lambda) + F(\lambda) = N(\lambda)$
of the rectangular Dirichlet eigenvalue counting function. -/
@[simp, grind =]
theorem rectSmoothWeyl_add_rectSpectralFluctuation (a b lam : ℝ) :
    rectSmoothWeyl a b lam + rectSpectralFluctuation a b lam =
      (dirichletCountingLe (rectDomain a b) lam : ℝ) := by
  rw [rectSpectralFluctuation_def]
  ring

/-- Real Lebesgue area $\omega_2 = \pi$ of the open Euclidean unit disk in $\mathbb{R}^2$. -/
theorem volume_real_unitBall_two :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal = Real.pi := by
  have hGamma2 : Real.Gamma ((2 : ℕ) / 2 + 1 : ℝ) = 1 := by
    rw [show ((2 : ℕ) / 2 + 1 : ℝ) = 1 + 1 by norm_num,
      Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    hGamma2, div_one, Real.sq_sqrt Real.pi_pos.le, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Nonpositivity $F(\lambda) \le 0$ of the rectangular spectral fluctuation for $0 < a$, $0 < b$,
and $0 \le \lambda$ (from Pólya's tiling upper bound $N(\lambda) \le \frac{ab}{4\pi}\lambda$). -/
theorem rectSpectralFluctuation_nonpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    rectSpectralFluctuation a b lam ≤ 0 := by
  have hab : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![a, b] : Fin 2 → ℝ) i := by
    rw [Fin.forall_fin_two]
    exact ⟨ha, hb⟩
  have hpolya := dirichletCountingLe_openBox_le_weyl hab hlam
  rw [← rectDomain_def, volume_real_unitBall_two, volume_real_rectDomain ha.le hb.le,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at hpolya
  have hrhs : Real.pi * (a * b) / (2 * Real.pi) ^ 2 * lam = rectSmoothWeyl a b lam := by
    rw [rectSmoothWeyl_def]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  rw [rectSpectralFluctuation_def, sub_nonpos, ← hrhs]
  exact hpolya

/-- Gauss quarter-ellipse lower bound $-\frac{a + b}{\pi}\sqrt{\lambda} \le F(\lambda)$ for $0 < a$,
$0 < b$, and $0 \le \lambda$. -/
theorem neg_sqrt_le_rectSpectralFluctuation {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    -((a + b) / Real.pi) * Real.sqrt lam ≤ rectSpectralFluctuation a b lam := by
  have hab : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![a, b] : Fin 2 → ℝ) i := by
    rw [Fin.forall_fin_two]
    exact ⟨ha, hb⟩
  have hlow := sub_sqrt_le_dirichletCountingLe_openBox_two hab hlam
  rw [← rectDomain_def] at hlow
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hlow
  rw [rectSpectralFluctuation_def, rectSmoothWeyl_def]
  linarith

/-- Non-asymptotic magnitude bound $|F(\lambda)| \le \frac{a + b}{\pi}\sqrt{\lambda}$ on the
rectangular spectral fluctuation for $0 < a$, $0 < b$, and $0 \le \lambda$. -/
theorem abs_rectSpectralFluctuation_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    |rectSpectralFluctuation a b lam| ≤ ((a + b) / Real.pi) * Real.sqrt lam := by
  refine abs_le.mpr ⟨?_, (rectSpectralFluctuation_nonpos ha hb hlam).trans (by positivity)⟩
  simpa only [neg_mul] using neg_sqrt_le_rectSpectralFluctuation ha hb hlam

/-- Asymptotic $O(\sqrt{\lambda})$ growth bound on `rectSpectralFluctuation a b` as
$\lambda \to \infty$ for $0 < a$ and $0 < b$. -/
theorem isBigO_rectSpectralFluctuation_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectSpectralFluctuation a b =O[atTop] Real.sqrt := by
  refine IsBigO.of_bound ((a + b) / Real.pi) (eventually_atTop.mpr ⟨0, fun lam hlam ↦ ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg lam)]
  exact abs_rectSpectralFluctuation_le ha hb hlam

/-- Sublinear asymptotic remainder bound $F(\lambda) = o(\lambda)$ as $\lambda \to \infty$ for
$0 < a$ and $0 < b$. -/
theorem isLittleO_rectSpectralFluctuation_id {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectSpectralFluctuation a b =o[atTop] (fun lam : ℝ ↦ lam) := by
  refine (isBigO_rectSpectralFluctuation_sqrt ha hb).trans_isLittleO (isLittleO_iff.mpr ?_)
  intro c hc
  refine eventually_atTop.mpr ⟨max 1 ((1 / c) ^ 2), fun lam hlam ↦ ?_⟩
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam1
  have hsq : (1 / c) ^ 2 ≤ lam := (le_max_right _ _).trans hlam
  have hdiv_le : 1 / c ≤ Real.sqrt lam := Real.le_sqrt_of_sq_le hsq
  have h1_le : 1 ≤ c * Real.sqrt lam := by
    have hmul := mul_le_mul_of_nonneg_left hdiv_le hc.le
    rwa [mul_one_div_cancel hc.ne'] at hmul
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg lam), Real.norm_of_nonneg hlam_pos.le]
  calc Real.sqrt lam = 1 * Real.sqrt lam := (one_mul _).symm
    _ ≤ (c * Real.sqrt lam) * Real.sqrt lam :=
        mul_le_mul_of_nonneg_right h1_le (Real.sqrt_nonneg lam)
    _ = c * (Real.sqrt lam * Real.sqrt lam) := by ring
    _ = c * lam := by rw [Real.mul_self_sqrt hlam_pos.le]

end CountingAndFluctuations

/-! ### Three-Dimensional Rectangular Box Spectrum -/

section Box3DSpectrum

/-- The open three-dimensional rectangular box $\Omega_{a,b,c} = (0, a) \times (0, b) \times (0, c)$
in `EuclideanSpace ℝ (Fin 3)`. -/
def box3DDomain (a b c : ℝ) : Opens (EuclideanSpace ℝ (Fin 3)) :=
  openBox ![0, 0, 0] ![a, b, c]

/-- Definitional expansion of `Papers.«arxiv-2511.23047».box3DDomain`. -/
theorem box3DDomain_def (a b c : ℝ) :
    box3DDomain a b c = openBox ![0, 0, 0] ![a, b, c] := by rfl

/-- Carrier set description of `Papers.«arxiv-2511.23047».box3DDomain`. -/
@[simp, grind =]
theorem coe_box3DDomain (a b c : ℝ) :
    (box3DDomain a b c : Set (EuclideanSpace ℝ (Fin 3))) =
      {x | 0 < x 0 ∧ x 0 < a ∧ 0 < x 1 ∧ x 1 < b ∧ 0 < x 2 ∧ x 2 < c} := by
  ext x
  rw [SetLike.mem_coe, box3DDomain_def, mem_openBox_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp [and_assoc]

/-- Pointwise membership characterization for `Papers.«arxiv-2511.23047».box3DDomain`. -/
@[simp, grind =]
theorem mem_box3DDomain_iff (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ box3DDomain a b c ↔
      0 < x 0 ∧ x 0 < a ∧ 0 < x 1 ∧ x 1 < b ∧ 0 < x 2 ∧ x 2 < c := by
  rw [box3DDomain_def, mem_openBox_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp [and_assoc]

/-- Real-valued Lebesgue volume $abc$ of `box3DDomain a b c` for $0 \le a$, $0 \le b$, and
$0 \le c$. -/
theorem volume_real_box3DDomain {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (volume (box3DDomain a b c : Set (EuclideanSpace ℝ (Fin 3)))).toReal = a * b * c := by
  have habc : ∀ i : Fin 3, (![0, 0, 0] : Fin 3 → ℝ) i ≤ (![a, b, c] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  rw [box3DDomain_def, volume_real_openBox habc, Fin.prod_univ_three]
  simp

/-- The topological frontier of `box3DDomain a b c` has three-dimensional Lebesgue measure zero. -/
theorem volume_frontier_box3DDomain (a b c : ℝ) :
    volume (frontier (box3DDomain a b c : Set (EuclideanSpace ℝ (Fin 3)))) = 0 := by
  rw [box3DDomain_def]
  exact volume_frontier_openBox ![0, 0, 0] ![a, b, c]

/-- Separation-of-variables modal Dirichlet eigenvalue
$\lambda_{l,n,m}(a, b, c) = (l\pi/a)^2 + (n\pi/b)^2 + (m\pi/c)^2$ on $\Omega_{a,b,c}$. -/
def box3DModalEigenvalue (a b c : ℝ) (l n m : ℕ) : ℝ :=
  ((l : ℝ) * Real.pi / a) ^ 2 + ((n : ℝ) * Real.pi / b) ^ 2 + ((m : ℝ) * Real.pi / c) ^ 2

/-- Definitional expansion of `Papers.«arxiv-2511.23047».box3DModalEigenvalue`. -/
theorem box3DModalEigenvalue_def (a b c : ℝ) (l n m : ℕ) :
    box3DModalEigenvalue a b c l n m =
      ((l : ℝ) * Real.pi / a) ^ 2 + ((n : ℝ) * Real.pi / b) ^ 2 +
        ((m : ℝ) * Real.pi / c) ^ 2 := by rfl

/-- Complete characterization of the weak Dirichlet spectrum of $-\Delta$ on `box3DDomain a b c`
for $0 < a$, $0 < b$, and $0 < c$. -/
theorem isDirichletEigenvalue_box3DDomain_iff {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {lam : ℝ} :
    IsDirichletEigenvalue volume (box3DDomain a b c) (fun _ ↦ 1) 0 0 lam ↔
      ∃ l n m : ℕ, 1 ≤ l ∧ 1 ≤ n ∧ 1 ≤ m ∧ lam = box3DModalEigenvalue a b c l n m := by
  have habc : ∀ i : Fin 3, (![0, 0, 0] : Fin 3 → ℝ) i < (![a, b, c] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  rw [box3DDomain_def, isDirichletEigenvalue_laplacian_openBox_iff habc]
  refine ⟨fun ⟨k, hk, hlam⟩ ↦ ⟨k 0, k 1, k 2, hk 0, hk 1, hk 2, ?_⟩,
    fun ⟨l, n, m, hl, hn, hm, hlam⟩ ↦ ⟨![l, n, m], fun i ↦ by fin_cases i <;> assumption, ?_⟩⟩
  · rw [hlam, Fin.sum_univ_three, box3DModalEigenvalue_def]
    simp
  · rw [hlam, Fin.sum_univ_three, box3DModalEigenvalue_def]
    simp

/-- Principal variational Dirichlet eigenvalue on `box3DDomain a b c` for $0 < a$, $0 < b$, and
$0 < c$: $\lambda_1(\Omega_{a,b,c}) = (\pi/a)^2 + (\pi/b)^2 + (\pi/c)^2$. -/
theorem dirichletVariationalEigenvalue_box3DDomain_one {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    dirichletVariationalEigenvalue (box3DDomain a b c) 1 =
      (Real.pi / a) ^ 2 + (Real.pi / b) ^ 2 + (Real.pi / c) ^ 2 := by
  have habc : ∀ i : Fin 3, (![0, 0, 0] : Fin 3 → ℝ) i < (![a, b, c] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  rw [box3DDomain_def, ← boxDomain_eq_openBox, dirichletVariationalEigenvalue_box_one habc,
    Fin.sum_univ_three]
  simp

/-- Exact lattice-ellipsoid counting formula for `dirichletCountingLe (box3DDomain a b c) lam` when
$0 < a$, $0 < b$, and $0 < c$. -/
theorem dirichletCountingLe_box3DDomain_eq_ncard {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (lam : ℝ) :
    dirichletCountingLe (box3DDomain a b c) lam =
      {p : ℕ × ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧
        box3DModalEigenvalue a b c p.1 p.2.1 p.2.2 ≤ lam}.ncard := by
  have habc : ∀ i : Fin 3, (![0, 0, 0] : Fin 3 → ℝ) i < (![a, b, c] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  rw [box3DDomain_def, dirichletCountingLe_openBox_eq_ncard habc lam]
  let Φ : (Fin 3 → ℕ) → ℕ × ℕ × ℕ := fun k ↦ (k 0, k 1, k 2)
  have hΦ_inj : Function.Injective Φ := fun k₁ k₂ h ↦ by
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg (Prod.fst ∘ Prod.snd) h
    · exact congrArg (Prod.snd ∘ Prod.snd) h
  have himg : Φ '' {k : Fin 3 → ℕ | (∀ i, 0 < k i) ∧
      ∑ i : Fin 3, ((k i : ℝ) * Real.pi / (![a, b, c] i - ![0, 0, 0] i)) ^ 2 ≤ lam} =
      {p : ℕ × ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧
        box3DModalEigenvalue a b c p.1 p.2.1 p.2.2 ≤ lam} := by
    ext ⟨l, n, m⟩
    simp only [mem_image, mem_ofPred_eq, Φ, Prod.mk.injEq]
    refine ⟨fun ⟨k, ⟨hk, hkle⟩, hk0, hk1, hk2⟩ ↦ ?_,
      fun ⟨hl, hn, hm, hle⟩ ↦ ⟨![l, n, m], ?_, rfl, rfl, rfl⟩⟩
    · subst hk0 hk1 hk2
      refine ⟨hk 0, hk 1, hk 2, ?_⟩
      rw [Fin.sum_univ_three] at hkle
      simpa [box3DModalEigenvalue_def] using hkle
    · refine ⟨fun i ↦ by fin_cases i <;> assumption, ?_⟩
      rw [Fin.sum_univ_three]
      simpa [box3DModalEigenvalue_def] using hle
  rw [← himg, Set.ncard_image_of_injective _ hΦ_inj]

end Box3DSpectrum

end Papers.arxiv_2511_23047

end
