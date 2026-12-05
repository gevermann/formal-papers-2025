module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mahdi Shavarani, Bela Vizvari, Kovacs
   Gergely, "Open Loop Layout Optimization: Feasible Path Planning and Exact Door-to-Door
   Distance Calculation", arXiv:2504.12792 (v1), https://arxiv.org/abs/2504.12792v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2504_12792.CellGeometry

/-!
# Chromosome Encoding, Evolutionary Optimization Operators, and Layout Efficiency Metrics

This module formalizes the constructive three-section chromosome representation and ray-shift
layout decoder, the four evolutionary metaheuristic operators (Particle Swarm Optimization,
Differential Evolution, Self-Adaptive Differential Evolution, and Simple Genetic Algorithm), and
the planar layout efficiency metrics (occupied area, minimal axis-aligned bounding box, hull
efficiency, and perimeter efficiency) for the Open Loop Layout Problem (OLLP) in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2504_12792.Chromosome`, `Papers.arxiv_2504_12792.insertionPerm`,
  `Papers.arxiv_2504_12792.decodeRotationAngle`,
  `Papers.arxiv_2504_12792.decodeOrientationIdx`, and `Papers.arxiv_2504_12792.shiftDir`:
  three-section real-coded chromosome of length $3n$, monotone insertion-key sorting permutation,
  discrete $90^\circ$ rotation decoding $f(x) = \lfloor 4x \rfloor \cdot 90^\circ$, and unit
  displacement ray $(\cos(2\pi\theta), \sin(2\pi\theta))$.
* `Papers.arxiv_2504_12792.mkCellAt`,
  `Papers.arxiv_2504_12792.exists_rayShift_threshold_disjoint`,
  `Papers.arxiv_2504_12792.exists_nat_rayShift_disjoint`,
  `Papers.arxiv_2504_12792.decodeChromosome`, and
  `Papers.arxiv_2504_12792.isFeasibleLayout_decodeChromosome`: constructive iterative ray-shift
  placement from the origin and feasibility theorem for decoded multi-cell layouts.
* `Papers.arxiv_2504_12792.PSOState`, `Papers.arxiv_2504_12792.psoVelUpdate`,
  `Papers.arxiv_2504_12792.psoPosUpdate`, `Papers.arxiv_2504_12792.psoStep`,
  `Papers.arxiv_2504_12792.psoIter`, `Papers.arxiv_2504_12792.deMutant`,
  `Papers.arxiv_2504_12792.deCrossover`, `Papers.arxiv_2504_12792.deSelect`,
  `Papers.arxiv_2504_12792.sadeTrajectory`, `Papers.arxiv_2504_12792.tournamentSelect`, and
  `Papers.arxiv_2504_12792.sgaElitistTrajectory`: PSO, DE, SADE, and SGA evolutionary operators
  with fitness antitonicity, consensus fixed points, and `[0, 1]^d` hypercube invariance.
* `Papers.arxiv_2504_12792.layoutRegion`, `Papers.arxiv_2504_12792.occupiedArea`,
  `Papers.arxiv_2504_12792.minBoundingBox`, `Papers.arxiv_2504_12792.minBoundingBoxArea`,
  `Papers.arxiv_2504_12792.hullArea`, `Papers.arxiv_2504_12792.hullEfficiency`,
  `Papers.arxiv_2504_12792.perimeterEfficiency`, and
  `Papers.arxiv_2504_12792.cellPerimeterEfficiency`: Lebesgue area additivity, universal
  minimality and area formula of the axis-aligned bounding box, sharp hull efficiency bounds
  $0 < \mathrm{HE} \le 1$, and positive perimeter efficiency with an isoperimetric lower bound.

## Source correspondence

* `main.tex`, `\label{solution_method}` and
  `\label{fig:chromosome}`: three-section chromosome encoding and iterative ray-shift decoding.
* `main.tex`, and `\label{table:tuned_params}`: SGA, PSO, DE, and SADE
  evolutionary search operators.
* `main.tex`, and `\label{fig:hull_efficiency_vs_obj}`: occupied layout
  area, minimal accommodating bounding rectangle, perimeter efficiency, and hull efficiency
  $\mathrm{HE} = A_{\mathrm{hull}} / A_{\mathrm{min\ bounding\ box}}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_12792

/-! ### Three-Section Chromosome Encoding and Rotation/Shift Decoding -/

/-- Three-section real-coded chromosome of length `3n` encoding cell insertion priorities,
discrete rotation genes, and continuous ray-shift direction genes for `n` rectangular cells. -/
@[ext]
structure Chromosome (n : ℕ) where
  /-- Floating-point insertion priority key for each cell; lower values are placed earlier. -/
  insertionKey : Fin n → ℝ
  /-- Continuous gene in `[0, 1)` mapped to one of the four `90°` cell orientations. -/
  rotationGene : Fin n → ℝ
  /-- Continuous gene in `[0, 1]` specifying the displacement direction angle `2π θ`. -/
  shiftGene : Fin n → ℝ

instance (n : ℕ) : Inhabited (Chromosome n) := ⟨⟨0, 0, 0⟩⟩

/-- Equivalence between flat `3n`-dimensional real search vectors and `Chromosome n`. -/
def Chromosome.vecEquiv (n : ℕ) : (Fin (3 * n) → ℝ) ≃ Chromosome n where
  toFun x := ⟨fun i ↦ x ⟨i.1, by omega⟩, fun i ↦ x ⟨n + i.1, by omega⟩,
    fun i ↦ x ⟨2 * n + i.1, by omega⟩⟩
  invFun c k :=
    if h₁ : k.1 < n then c.insertionKey ⟨k.1, h₁⟩
    else if _ : k.1 < 2 * n then c.rotationGene ⟨k.1 - n, by omega⟩
    else c.shiftGene ⟨k.1 - 2 * n, by omega⟩
  left_inv x := by
    ext k; dsimp only; split_ifs with h₁ h₂
    · rfl
    · congr 1; ext; dsimp only; omega
    · congr 1; ext; dsimp only; omega
  right_inv c := by
    ext i <;> dsimp only <;> split_ifs with h₁ h₂
    any_goals omega
    · rfl
    · congr 1; ext; dsimp only; omega
    · congr 1; ext; dsimp only; omega

/-- Insertion permutation sorting cells in nondecreasing order of `c.insertionKey`. -/
noncomputable def insertionPerm {n : ℕ} (c : Chromosome n) : Equiv.Perm (Fin n) :=
  Tuple.sort c.insertionKey

theorem insertionPerm_def {n : ℕ} (c : Chromosome n) :
    insertionPerm c = Tuple.sort c.insertionKey := rfl

/-- Evaluating `c.insertionKey` along `insertionPerm c` yields a monotone sequence. -/
theorem monotone_insertionKey_comp_insertionPerm {n : ℕ} (c : Chromosome n) :
    Monotone (c.insertionKey ∘ insertionPerm c) :=
  Tuple.monotone_sort c.insertionKey

/-- A cell with strictly smaller insertion key is placed strictly earlier in insertion rank. -/
theorem insertionPerm_symm_lt_of_insertionKey_lt {n : ℕ} {c : Chromosome n} {i j : Fin n}
    (h : c.insertionKey i < c.insertionKey j) :
    (insertionPerm c).symm i < (insertionPerm c).symm j := by
  by_contra hle; push Not at hle
  have hmono := monotone_insertionKey_comp_insertionPerm c hle
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmono
  linarith

/-- Discrete rotation angle formula `f(x) = ⌊4x⌋ * 90` in degrees. -/
noncomputable def decodeRotationAngle (x : ℝ) : ℤ := ⌊4 * x⌋ * 90

theorem decodeRotationAngle_def (x : ℝ) : decodeRotationAngle x = ⌊4 * x⌋ * 90 := rfl

/-- Decodes a real rotation gene `x` to one of the four orientations `Fin 4` via `⌊4x⌋ mod 4`. -/
noncomputable def decodeOrientationIdx (x : ℝ) : Fin 4 :=
  ⟨(⌊4 * x⌋ % 4).toNat, by
    have h0 : 0 ≤ ⌊4 * x⌋ % 4 := Int.emod_nonneg _ (by norm_num)
    have h4 : ⌊4 * x⌋ % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
    omega⟩

theorem decodeOrientationIdx_def (x : ℝ) :
    decodeOrientationIdx x = ⟨(⌊4 * x⌋ % 4).toNat, (decodeOrientationIdx x).2⟩ := rfl

private lemma decodeOrientationIdx_of_floor {x : ℝ} {k : ℕ} (hk : k < 4)
    (hfl : ⌊4 * x⌋ = (k : ℤ)) : decodeOrientationIdx x = ⟨k, hk⟩ := by
  ext; change (⌊4 * x⌋ % 4).toNat = k; rw [hfl]; omega

/-- On `[0, 1/4)`, `decodeOrientationIdx` selects `qBottom` (`0°`). -/
theorem decodeOrientationIdx_eq_qBottom {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1 / 4) :
    decodeOrientationIdx x = qBottom :=
  decodeOrientationIdx_of_floor (by decide)
    (Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩)

/-- On `[1/4, 1/2)`, `decodeOrientationIdx` selects `qRight` (`90°`). -/
theorem decodeOrientationIdx_eq_qRight {x : ℝ} (h0 : 1 / 4 ≤ x) (h1 : x < 1 / 2) :
    decodeOrientationIdx x = qRight :=
  decodeOrientationIdx_of_floor (by decide)
    (Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩)

/-- On `[1/2, 3/4)`, `decodeOrientationIdx` selects `qTop` (`180°`). -/
theorem decodeOrientationIdx_eq_qTop {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x < 3 / 4) :
    decodeOrientationIdx x = qTop :=
  decodeOrientationIdx_of_floor (by decide)
    (Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩)

/-- On `[3/4, 1)`, `decodeOrientationIdx` selects `qLeft` (`270°`). -/
theorem decodeOrientationIdx_eq_qLeft {x : ℝ} (h0 : 3 / 4 ≤ x) (h1 : x < 1) :
    decodeOrientationIdx x = qLeft :=
  decodeOrientationIdx_of_floor (by decide)
    (Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩)

/-- For `x ∈ [0, 1)`, `decodeRotationAngle x` takes values in `{0, 90, 180, 270}`. -/
theorem decodeRotationAngle_mem_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    decodeRotationAngle x ∈ ({0, 90, 180, 270} : Set ℤ) := by
  have h0 : (0 : ℤ) ≤ ⌊4 * x⌋ := Int.floor_nonneg.mpr (by linarith [hx.1])
  have h4 : ⌊4 * x⌋ < 4 := Int.floor_lt.mpr (by norm_num; linarith [hx.2])
  rw [decodeRotationAngle_def]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- For `x ∈ [0, 1)`, `decodeRotationAngle x` equals `90` times the decoded orientation index. -/
theorem decodeRotationAngle_eq_idx_mul_ninety {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    decodeRotationAngle x = ((decodeOrientationIdx x : ℕ) : ℤ) * 90 := by
  have h0 : (0 : ℤ) ≤ ⌊4 * x⌋ := Int.floor_nonneg.mpr (by linarith [hx.1])
  have h4 : ⌊4 * x⌋ < 4 := Int.floor_lt.mpr (by norm_num; linarith [hx.2])
  rw [decodeRotationAngle_def]; change ⌊4 * x⌋ * 90 = ↑(⌊4 * x⌋ % 4).toNat * 90; congr 1; omega

/-- At the upper endpoint `x = 1`, `decodeRotationAngle 1 = 360`. -/
@[simp]
theorem decodeRotationAngle_one : decodeRotationAngle 1 = 360 := by
  rw [decodeRotationAngle_def]; norm_num

/-- Every decoded orientation index produces valid binary orientation variables. -/
theorem isCellOrientation_decode (x : ℝ) :
    IsCellOrientation (orientVertFlag (decodeOrientationIdx x))
      (orientVec (decodeOrientationIdx x)) :=
  isCellOrientation_orientVec (decodeOrientationIdx x)

/-! ### Shift Ray and Constructive Non-Overlapping Chromosome Decoder -/

/-- Unit shift direction vector `(cos(2πθ), sin(2πθ))` in `Plane` associated with shift gene `θ`. -/
noncomputable def shiftDir (θ : ℝ) : Plane :=
  pt (Real.cos (2 * Real.pi * θ)) (Real.sin (2 * Real.pi * θ))

theorem shiftDir_def (θ : ℝ) :
    shiftDir θ = pt (Real.cos (2 * Real.pi * θ)) (Real.sin (2 * Real.pi * θ)) := rfl

@[simp, grind =] theorem shiftDir_x (θ : ℝ) : shiftDir θ 0 = Real.cos (2 * Real.pi * θ) := pt_x _ _
@[simp, grind =] theorem shiftDir_y (θ : ℝ) : shiftDir θ 1 = Real.sin (2 * Real.pi * θ) := pt_y _ _

/-- The shift direction vector `shiftDir θ` has unit Euclidean norm. -/
@[simp]
theorem norm_shiftDir (θ : ℝ) : ‖shiftDir θ‖ = 1 := by
  rw [← dist_zero_right, dist_eq_sqrt, shiftDir_x, shiftDir_y]
  have h00 : (0 : Plane) 0 = 0 := rfl
  have h01 : (0 : Plane) 1 = 0 := rfl
  rw [h00, h01, sub_zero, sub_zero, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- The Chebyshev coordinate magnitude of `shiftDir θ` is bounded below by `1 / √2`. -/
theorem inv_sqrt_two_le_max_abs_shiftDir (θ : ℝ) :
    1 / Real.sqrt 2 ≤ max |shiftDir θ 0| |shiftDir θ 1| := by
  let m := max |shiftDir θ 0| |shiftDir θ 1|
  have hx2 : (shiftDir θ 0) ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs (shiftDir θ 0)]; nlinarith [le_max_left |shiftDir θ 0| |shiftDir θ 1|,
      abs_nonneg (shiftDir θ 0)]
  have hy2 : (shiftDir θ 1) ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs (shiftDir θ 1)]; nlinarith [le_max_right |shiftDir θ 0| |shiftDir θ 1|,
      abs_nonneg (shiftDir θ 1)]
  have hsum : (shiftDir θ 0) ^ 2 + (shiftDir θ 1) ^ 2 = 1 := by
    rw [shiftDir_x, shiftDir_y]; exact Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hm0 : 0 ≤ m := le_max_of_le_left (abs_nonneg _)
  have hpos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  by_contra hlt; push Not at hlt
  change m < 1 / Real.sqrt 2 at hlt; nlinarith

/-- At least one coordinate of `shiftDir θ` has strictly positive absolute value. -/
theorem max_abs_shiftDir_pos (θ : ℝ) : 0 < max |shiftDir θ 0| |shiftDir θ 1| :=
  lt_of_lt_of_le (div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num)))
    (inv_sqrt_two_le_max_abs_shiftDir θ)

/-- Places a rectangular cell of side lengths `(s, t)` and orientation `q` centered at `p`. -/
noncomputable def mkCellAt (s t : ℝ) (q : Fin 4) (p : Plane) : PlacedCell :=
  { s := s, t := t, a := p 0, b := p 1, z := orientVertFlag q, lam := orientVec q }

theorem mkCellAt_def (s t : ℝ) (q : Fin 4) (p : Plane) :
    mkCellAt s t q p =
      { s := s, t := t, a := p 0, b := p 1, z := orientVertFlag q, lam := orientVec q } := rfl

@[simp, grind =] theorem mkCellAt_s (s t : ℝ) (q : Fin 4) (p : Plane) :
    (mkCellAt s t q p).s = s := rfl
@[simp, grind =] theorem mkCellAt_t (s t : ℝ) (q : Fin 4) (p : Plane) :
    (mkCellAt s t q p).t = t := rfl
@[simp, grind =] theorem mkCellAt_a (s t : ℝ) (q : Fin 4) (p : Plane) :
    (mkCellAt s t q p).a = p 0 := rfl
@[simp, grind =] theorem mkCellAt_b (s t : ℝ) (q : Fin 4) (p : Plane) :
    (mkCellAt s t q p).b = p 1 := rfl
@[simp, grind =] theorem mkCellAt_z (s t : ℝ) (q : Fin 4) (p : Plane) :
    (mkCellAt s t q p).z = orientVertFlag q := rfl
@[simp, grind =] theorem mkCellAt_lam (s t : ℝ) (q : Fin 4) (p : Plane) :
    (mkCellAt s t q p).lam = orientVec q := rfl
@[simp] theorem mkCellAt_center (s t : ℝ) (q : Fin 4) (p : Plane) :
    (mkCellAt s t q p).center = p := pt_eta p

/-- A cell constructed via `mkCellAt` with positive dimensions `s, t > 0` is well-formed. -/
theorem isWellFormed_mkCellAt {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (q : Fin 4) (p : Plane) :
    (mkCellAt s t q p).IsWellFormed :=
  PlacedCell.isWellFormed_iff.mpr ⟨hs, ht, isCellOrientation_orientVec q⟩

private lemma smul_shiftDir_coords (τ θ : ℝ) :
    (τ • shiftDir θ) 0 = τ * shiftDir θ 0 ∧ (τ • shiftDir θ) 1 = τ * shiftDir θ 1 :=
  ⟨by change (τ • pt _ _) 0 = _; rw [pt_smul, pt_x, shiftDir_x],
   by change (τ • pt _ _) 1 = _; rw [pt_smul, pt_y, shiftDir_y]⟩

/-- Ray-shift non-overlap theorem: for any finite set `placed` of well-formed cells, positive cell
dimensions `s, t > 0`, orientation `q`, and shift gene `θ`, there exists `T ≥ 0` such that for
every `τ ≥ T`, `mkCellAt s t q (τ • shiftDir θ)` has open interior disjoint from every cell in
`placed`. -/
theorem exists_rayShift_threshold_disjoint (placed : Finset PlacedCell)
    (hplaced : ∀ c ∈ placed, c.IsWellFormed) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (q : Fin 4) (θ : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ τ : ℝ, T ≤ τ → ∀ c ∈ placed,
      Disjoint (mkCellAt s t q (τ • shiftDir θ)).openRect c.openRect := by
  let c₀ := mkCellAt s t q 0
  let term : PlacedCell → ℝ := fun c ↦ |c.a| + |c.b| + |c.width| + |c.height|
  let R : ℝ := (∑ c ∈ placed, term c) + |c₀.width| + |c₀.height|
  have hterm_nn : ∀ c, 0 ≤ term c := fun c ↦ by positivity
  have hR_nn : 0 ≤ R := add_nonneg (add_nonneg (Finset.sum_nonneg fun c _ ↦ hterm_nn c)
    (abs_nonneg _)) (abs_nonneg _)
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨Real.sqrt 2 * R, mul_nonneg hsqrt2.le hR_nn, fun τ hτ c hc ↦ ?_⟩
  have hτ_nn : 0 ≤ τ := le_trans (mul_nonneg hsqrt2.le hR_nn) hτ
  have hc_le : |c.a| + |c.b| + |c.width| + |c.height| ≤ ∑ c' ∈ placed, term c' :=
    Finset.single_le_sum (fun c' _ ↦ hterm_nn c') hc
  have hR_def : R = (∑ c' ∈ placed, term c') + |c₀.width| + |c₀.height| := rfl
  have hRx : |c.a| + (c₀.width + c.width) / 2 ≤ R := by
    linarith [le_abs_self c₀.width, le_abs_self c.width, abs_nonneg c₀.width, abs_nonneg c.width,
      abs_nonneg c.b, abs_nonneg c.height, abs_nonneg c₀.height]
  have hRy : |c.b| + (c₀.height + c.height) / 2 ≤ R := by
    linarith [le_abs_self c₀.height, le_abs_self c.height, abs_nonneg c₀.height,
      abs_nonneg c.height, abs_nonneg c.a, abs_nonneg c.width, abs_nonneg c₀.width]
  rw [disjoint_openRect_iff_sep (isWellFormed_mkCellAt hs ht q _) (hplaced c hc)]
  have hw_eq : (mkCellAt s t q (τ • shiftDir θ)).width = c₀.width := rfl
  have hh_eq : (mkCellAt s t q (τ • shiftDir θ)).height = c₀.height := rfl
  obtain ⟨hcx, hcy⟩ := smul_shiftDir_coords τ θ
  rw [hw_eq, hh_eq, mkCellAt_a, mkCellAt_b, hcx, hcy]
  have hR_prod : (Real.sqrt 2 * R) * (1 / Real.sqrt 2) = R := by field_simp [hsqrt2.ne']
  rcases le_max_iff.mp (inv_sqrt_two_le_max_abs_shiftDir θ) with hdx | hdy
  · left
    have hmul : R ≤ |τ * shiftDir θ 0| := by
      rw [abs_mul, abs_of_nonneg hτ_nn, ← hR_prod]
      exact mul_le_mul hτ hdx (by positivity) hτ_nn
    linarith [abs_sub_abs_le_abs_sub (τ * shiftDir θ 0) c.a]
  · right
    have hmul : R ≤ |τ * shiftDir θ 1| := by
      rw [abs_mul, abs_of_nonneg hτ_nn, ← hR_prod]
      exact mul_le_mul hτ hdy (by positivity) hτ_nn
    linarith [abs_sub_abs_le_abs_sub (τ * shiftDir θ 1) c.b]

/-- Discrete ray-shift termination: for any positive step size `δ > 0`, iterative displacement by
multiples `(k : ℝ) * δ` along `shiftDir θ` reaches a non-overlapping placement. -/
theorem exists_nat_rayShift_disjoint (placed : Finset PlacedCell)
    (hplaced : ∀ c ∈ placed, c.IsWellFormed) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (q : Fin 4) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ c ∈ placed,
      Disjoint (mkCellAt s t q (((k : ℝ) * δ) • shiftDir θ)).openRect c.openRect := by
  obtain ⟨T, -, hT⟩ := exists_rayShift_threshold_disjoint placed hplaced hs ht q θ
  obtain ⟨k, hk⟩ := exists_nat_ge (T / δ)
  exact ⟨k, hT ((k : ℝ) * δ) ((div_le_iff₀ hδ).mp hk)⟩

/-- Least discrete step index `k : ℕ` along `shiftDir θ` with step size `δ` whose shifted cell has
open interior disjoint from every cell in `placed`. -/
noncomputable def firstFreeStep (placed : List PlacedCell) (s t : ℝ) (q : Fin 4) (θ δ : ℝ) : ℕ :=
  sInf {k : ℕ | ∀ c ∈ placed,
    Disjoint (mkCellAt s t q (((k : ℝ) * δ) • shiftDir θ)).openRect c.openRect}

@[simp]
theorem firstFreeStep_nil (s t : ℝ) (q : Fin 4) (θ δ : ℝ) : firstFreeStep [] s t q θ δ = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (by simp))

/-- When `placed` consists of well-formed cells and `s, t, δ > 0`, `firstFreeStep` produces a step
index disjoint from every cell in `placed`. -/
theorem firstFreeStep_disjoint {placed : List PlacedCell}
    (hplaced : ∀ c ∈ placed, c.IsWellFormed) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (q : Fin 4) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ c ∈ placed,
      Disjoint
        (mkCellAt s t q (((firstFreeStep placed s t q θ δ : ℝ) * δ) • shiftDir θ)).openRect
        c.openRect := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_rayShift_disjoint placed.toFinset
    (fun c hc ↦ hplaced c (List.mem_toFinset.mp hc)) hs ht q θ hδ
  exact Nat.sInf_mem (s := {k : ℕ | ∀ c ∈ placed,
    Disjoint (mkCellAt s t q (((k : ℝ) * δ) • shiftDir θ)).openRect c.openRect})
    ⟨k, fun c hc ↦ hk c (List.mem_toFinset.mpr hc)⟩

/-- Minimality of `firstFreeStep`: every strictly earlier step `k < firstFreeStep ...` overlaps in
open interior with at least one cell in `placed`. -/
theorem firstFreeStep_min {placed : List PlacedCell} {s t : ℝ} {q : Fin 4} {θ δ : ℝ} {k : ℕ}
    (hk : k < firstFreeStep placed s t q θ δ) :
    ∃ c ∈ placed,
      ¬ Disjoint (mkCellAt s t q (((k : ℝ) * δ) • shiftDir θ)).openRect c.openRect := by
  by_contra hnot; push Not at hnot
  have hle : firstFreeStep placed s t q θ δ ≤ k := Nat.sInf_le hnot
  omega

/-- Prefix list of the first `r` cells placed sequentially in insertion order `insertionPerm`. -/
noncomputable def decodeChromosomePrefix {n : ℕ} (s t : Fin n → ℝ) (δ : ℝ)
    (chrom : Chromosome n) : ℕ → List PlacedCell
  | 0 => []
  | r + 1 =>
    if hr : r < n then
      let i := insertionPerm chrom ⟨r, hr⟩
      let q := decodeOrientationIdx (chrom.rotationGene i)
      let prev := decodeChromosomePrefix s t δ chrom r
      let k := firstFreeStep prev (s i) (t i) q (chrom.shiftGene i) δ
      prev ++ [mkCellAt (s i) (t i) q (((k : ℝ) * δ) • shiftDir (chrom.shiftGene i))]
    else
      decodeChromosomePrefix s t δ chrom r

/-- Constructive chromosome decoder placing all `n` cells sequentially in sorted order of
`chrom.insertionKey`, rotating each cell `i` by `decodeOrientationIdx (chrom.rotationGene i)`, and
shifting it from the origin along `shiftDir (chrom.shiftGene i)` in increments of `δ` until its
open interior is disjoint from all previously placed cells. -/
noncomputable def decodeChromosome {n : ℕ} (s t : Fin n → ℝ) (δ : ℝ)
    (chrom : Chromosome n) (i : Fin n) : PlacedCell :=
  mkCellAt (s i) (t i) (decodeOrientationIdx (chrom.rotationGene i))
    (((firstFreeStep (decodeChromosomePrefix s t δ chrom ((insertionPerm chrom).symm i).1)
        (s i) (t i) (decodeOrientationIdx (chrom.rotationGene i))
        (chrom.shiftGene i) δ : ℝ) * δ) • shiftDir (chrom.shiftGene i))

theorem decodeChromosome_def {n : ℕ} (s t : Fin n → ℝ) (δ : ℝ)
    (chrom : Chromosome n) (i : Fin n) :
    decodeChromosome s t δ chrom i =
      mkCellAt (s i) (t i) (decodeOrientationIdx (chrom.rotationGene i))
        (((firstFreeStep (decodeChromosomePrefix s t δ chrom ((insertionPerm chrom).symm i).1)
            (s i) (t i) (decodeOrientationIdx (chrom.rotationGene i))
            (chrom.shiftGene i) δ : ℝ) * δ) • shiftDir (chrom.shiftGene i)) := rfl

@[simp, grind =]
theorem decodeChromosome_s {n : ℕ} (s t : Fin n → ℝ) (δ : ℝ) (chrom : Chromosome n) (i : Fin n) :
    (decodeChromosome s t δ chrom i).s = s i := rfl

@[simp, grind =]
theorem decodeChromosome_t {n : ℕ} (s t : Fin n → ℝ) (δ : ℝ) (chrom : Chromosome n) (i : Fin n) :
    (decodeChromosome s t δ chrom i).t = t i := rfl

/-- `decodeChromosome` assigns orientation `decodeOrientationIdx (chrom.rotationGene i)`. -/
theorem decodeChromosome_orientation {n : ℕ} (s t : Fin n → ℝ) (δ : ℝ)
    (chrom : Chromosome n) (i : Fin n) :
    (decodeChromosome s t δ chrom i).z =
        orientVertFlag (decodeOrientationIdx (chrom.rotationGene i)) ∧
      (decodeChromosome s t δ chrom i).lam =
        orientVec (decodeOrientationIdx (chrom.rotationGene i)) := ⟨rfl, rfl⟩

/-- The first cell in insertion order is placed directly at the coordinate origin `(0, 0)`. -/
theorem decodeChromosome_first_center_eq_zero {n : ℕ} (hn : 0 < n) (s t : Fin n → ℝ) (δ : ℝ)
    (chrom : Chromosome n) :
    (decodeChromosome s t δ chrom (insertionPerm chrom ⟨0, hn⟩)).center = 0 := by
  rw [decodeChromosome_def, Equiv.symm_apply_apply]
  change (mkCellAt _ _ _ (((firstFreeStep [] _ _ _ _ δ : ℝ) * δ) • _)).center = 0
  rw [firstFreeStep_nil, Nat.cast_zero, zero_mul, zero_smul, mkCellAt_center]

private lemma mem_decodeChromosomePrefix_iff {n : ℕ} (s t : Fin n → ℝ) (δ : ℝ)
    (chrom : Chromosome n) :
    ∀ {r : ℕ} (_ : r ≤ n) {c : PlacedCell},
      c ∈ decodeChromosomePrefix s t δ chrom r ↔
        ∃ m : Fin n, m.1 < r ∧ c = decodeChromosome s t δ chrom (insertionPerm chrom m)
  | 0, _, c => by simp [decodeChromosomePrefix]
  | r + 1, hrn, c => by
    have hr : r < n := Nat.lt_of_succ_le hrn
    simp only [decodeChromosomePrefix, hr, ↓reduceDIte, List.mem_append, List.mem_singleton,
      mem_decodeChromosomePrefix_iff s t δ chrom hr.le]
    constructor
    · rintro (⟨m, hmr, rfl⟩ | rfl)
      · exact ⟨m, Nat.lt_succ_of_lt hmr, rfl⟩
      · refine ⟨⟨r, hr⟩, Nat.lt_succ_self r, ?_⟩
        rw [decodeChromosome_def, Equiv.symm_apply_apply]
    · rintro ⟨m, hmr1, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmr1 with hlt | heq
      · exact Or.inl ⟨m, hlt, rfl⟩
      · right
        have hm : m = ⟨r, hr⟩ := Fin.ext heq
        subst hm
        rw [decodeChromosome_def, Equiv.symm_apply_apply]

/-- Every cell decoded by `decodeChromosome` with positive side lengths is well-formed. -/
theorem isWellFormed_decodeChromosome {n : ℕ} {s t : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (δ : ℝ) (chrom : Chromosome n) (i : Fin n) :
    (decodeChromosome s t δ chrom i).IsWellFormed :=
  isWellFormed_mkCellAt (hs i) (ht i) _ _

/-- Feasibility of the constructive chromosome decoder: for any positive cell dimensions
`s i, t i > 0`, any positive ray-shift step `δ > 0`, and any real-coded chromosome `chrom`,
`decodeChromosome s t δ chrom` produces a feasible non-overlapping layout. -/
theorem isFeasibleLayout_decodeChromosome {n : ℕ} {s t : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) {δ : ℝ} (hδ : 0 < δ) (chrom : Chromosome n) :
    IsFeasibleLayout (decodeChromosome s t δ chrom) := by
  rw [isFeasibleLayout_iff]
  refine ⟨isWellFormed_decodeChromosome hs ht δ chrom, ?_⟩
  have hpref_wf : ∀ {r : ℕ} (hr : r ≤ n),
      ∀ c ∈ decodeChromosomePrefix s t δ chrom r, c.IsWellFormed := by
    intro r hr c hc
    obtain ⟨m, -, rfl⟩ := (mem_decodeChromosomePrefix_iff s t δ chrom hr).mp hc
    exact isWellFormed_decodeChromosome hs ht δ chrom _
  have hpair : ∀ {i j : Fin n},
      ((insertionPerm chrom).symm i).1 < ((insertionPerm chrom).symm j).1 →
        Disjoint (decodeChromosome s t δ chrom i).openRect
          (decodeChromosome s t δ chrom j).openRect := by
    intro i j hlt
    let mi := (insertionPerm chrom).symm i
    let mj := (insertionPerm chrom).symm j
    have hmem : decodeChromosome s t δ chrom i ∈ decodeChromosomePrefix s t δ chrom mj.1 :=
      (mem_decodeChromosomePrefix_iff s t δ chrom mj.2.le).mpr
        ⟨mi, hlt, by simp only [mi, Equiv.apply_symm_apply]⟩
    exact (firstFreeStep_disjoint (hpref_wf mj.2.le) (hs j) (ht j)
      (decodeOrientationIdx (chrom.rotationGene j)) (chrom.shiftGene j) hδ
      (decodeChromosome s t δ chrom i) hmem).symm
  intro i j hij
  have hmne : ((insertionPerm chrom).symm i).1 ≠ ((insertionPerm chrom).symm j).1 := fun heq ↦
    hij ((insertionPerm chrom).symm.injective (Fin.ext heq))
  rcases lt_or_gt_of_ne hmne with hlt | hgt
  · exact hpair hlt
  · exact (hpair hgt).symm

/-! ### Evolutionary Optimization Operators: PSO, DE, SADE, and SGA -/

/-- Pure-data swarm state of Particle Swarm Optimization for `N` particles in `ℝ^d`. -/
@[ext]
structure PSOState (N d : ℕ) where
  /-- Current position vector `x_i` of each particle `i`. -/
  pos : Fin N → Fin d → ℝ
  /-- Current velocity vector `v_i` of each particle `i`. -/
  vel : Fin N → Fin d → ℝ
  /-- Personal best position vector `p_i` recorded by each particle `i`. -/
  pbest : Fin N → Fin d → ℝ
  /-- Global best position vector `g` recorded across the swarm. -/
  gbest : Fin d → ℝ

instance (N d : ℕ) : Inhabited (PSOState N d) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Particle Swarm Optimization velocity update combining inertia, cognitive, and social terms. -/
def psoVelUpdate {d : ℕ} (w c₁ c₂ r₁ r₂ : ℝ) (v x p g : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ w * v j + c₁ * r₁ * (p j - x j) + c₂ * r₂ * (g j - x j)

theorem psoVelUpdate_def {d : ℕ} (w c₁ c₂ r₁ r₂ : ℝ) (v x p g : Fin d → ℝ) :
    psoVelUpdate w c₁ c₂ r₁ r₂ v x p g =
      fun j ↦ w * v j + c₁ * r₁ * (p j - x j) + c₂ * r₂ * (g j - x j) := rfl

@[simp, grind =]
theorem psoVelUpdate_apply {d : ℕ} (w c₁ c₂ r₁ r₂ : ℝ) (v x p g : Fin d → ℝ) (j : Fin d) :
    psoVelUpdate w c₁ c₂ r₁ r₂ v x p g j =
      w * v j + c₁ * r₁ * (p j - x j) + c₂ * r₂ * (g j - x j) := rfl

/-- Particle Swarm Optimization position update `x + v`. -/
def psoPosUpdate {d : ℕ} (x v : Fin d → ℝ) : Fin d → ℝ := fun j ↦ x j + v j

theorem psoPosUpdate_def {d : ℕ} (x v : Fin d → ℝ) : psoPosUpdate x v = fun j ↦ x j + v j := rfl

@[simp, grind =]
theorem psoPosUpdate_apply {d : ℕ} (x v : Fin d → ℝ) (j : Fin d) :
    psoPosUpdate x v j = x j + v j := rfl

/-- Greedy best-vector replacement retaining `cand` whenever `f cand ≤ f curr`. -/
noncomputable def psoBestUpdate {d : ℕ} (f : (Fin d → ℝ) → ℝ) (cand curr : Fin d → ℝ) :
    Fin d → ℝ := by
  classical exact if f cand ≤ f curr then cand else curr

/-- Evaluating `f` on `psoBestUpdate f cand curr` yields `min (f cand) (f curr)`. -/
theorem f_psoBestUpdate_eq_min {d : ℕ} (f : (Fin d → ℝ) → ℝ) (cand curr : Fin d → ℝ) :
    f (psoBestUpdate f cand curr) = min (f cand) (f curr) := by
  classical
  change f (if f cand ≤ f curr then cand else curr) = min (f cand) (f curr)
  split_ifs with h
  · exact (min_eq_left h).symm
  · push Not at h; exact (min_eq_right h.le).symm

@[simp]
theorem psoBestUpdate_self {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    psoBestUpdate f x x = x := by
  classical change (if f x ≤ f x then x else x) = x; split_ifs <;> rfl

/-- Folds `psoBestUpdate` across `N` candidate vectors starting from `init`. -/
noncomputable def foldBest {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    {N : ℕ} → (Fin N → Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, _, init => init
  | _ + 1, cands, init => psoBestUpdate f (cands 0) (foldBest f (fun i ↦ cands i.succ) init)

theorem f_foldBest_le_init {N d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (cands : Fin N → Fin d → ℝ) (init : Fin d → ℝ) :
    f (foldBest f cands init) ≤ f init := by
  induction N with
  | zero => exact le_rfl
  | succ _ ih => simp only [foldBest, f_psoBestUpdate_eq_min]; exact (min_le_right _ _).trans (ih _)

theorem f_foldBest_le_cand {N d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (cands : Fin N → Fin d → ℝ) (init : Fin d → ℝ) (i : Fin N) :
    f (foldBest f cands init) ≤ f (cands i) := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ _ ih =>
    simp only [foldBest, f_psoBestUpdate_eq_min]
    exact Fin.cases (min_le_left _ _)
      (fun j ↦ (min_le_right _ _).trans (ih (fun k ↦ cands k.succ) j)) i

theorem foldBest_const {N d : ℕ} (f : (Fin d → ℝ) → ℝ) (g : Fin d → ℝ) :
    foldBest f (fun _ : Fin N ↦ g) g = g := by
  induction N with
  | zero => rfl
  | succ _ ih => simp only [foldBest, ih, psoBestUpdate_self]

theorem foldBest_mem_Icc {N d : ℕ} (f : (Fin d → ℝ) → ℝ) {lo hi : ℝ}
    {cands : Fin N → Fin d → ℝ} {init : Fin d → ℝ}
    (hcands : ∀ i j, cands i j ∈ Set.Icc lo hi) (hinit : ∀ j, init j ∈ Set.Icc lo hi) (j : Fin d) :
    foldBest f cands init j ∈ Set.Icc lo hi := by
  induction N with
  | zero => exact hinit j
  | succ _ ih =>
    classical
    dsimp only [foldBest, psoBestUpdate]
    split_ifs
    · exact hcands 0 j
    · exact ih (fun i k ↦ hcands i.succ k)

/-- One generation of Particle Swarm Optimization updating personal bests, global best, velocities,
and positions. -/
noncomputable def psoStep {N d : ℕ} (f : (Fin d → ℝ) → ℝ) (w c₁ c₂ : ℝ)
    (r₁ r₂ : Fin N → ℝ) (state : PSOState N d) : PSOState N d :=
  let p' : Fin N → Fin d → ℝ := fun i ↦ psoBestUpdate f (state.pos i) (state.pbest i)
  let g' : Fin d → ℝ := foldBest f p' state.gbest
  let v' : Fin N → Fin d → ℝ := fun i ↦
    psoVelUpdate w c₁ c₂ (r₁ i) (r₂ i) (state.vel i) (state.pos i) (p' i) g'
  { pos := fun i ↦ psoPosUpdate (state.pos i) (v' i), vel := v', pbest := p', gbest := g' }

/-- Multi-generation PSO trajectory driven by generation-indexed random multipliers `r₁, r₂`. -/
noncomputable def psoIter {N d : ℕ} (f : (Fin d → ℝ) → ℝ) (w c₁ c₂ : ℝ)
    (r₁ r₂ : ℕ → Fin N → ℝ) (init : PSOState N d) : ℕ → PSOState N d
  | 0 => init
  | g + 1 => psoStep f w c₁ c₂ (r₁ g) (r₂ g) (psoIter f w c₁ c₂ r₁ r₂ init g)

/-- Personal-best fitness is nonincreasing across every PSO generation. -/
theorem f_pbest_psoIter_succ_le {N d : ℕ} (f : (Fin d → ℝ) → ℝ) (w c₁ c₂ : ℝ)
    (r₁ r₂ : ℕ → Fin N → ℝ) (init : PSOState N d) (g : ℕ) (i : Fin N) :
    f ((psoIter f w c₁ c₂ r₁ r₂ init (g + 1)).pbest i) ≤
      f ((psoIter f w c₁ c₂ r₁ r₂ init g).pbest i) := by
  simp only [psoIter, psoStep, f_psoBestUpdate_eq_min]; exact min_le_right _ _

/-- Each particle's personal-best objective sequence is antitone in the generation index. -/
theorem antitone_f_pbest_psoIter {N d : ℕ} (f : (Fin d → ℝ) → ℝ) (w c₁ c₂ : ℝ)
    (r₁ r₂ : ℕ → Fin N → ℝ) (init : PSOState N d) (i : Fin N) :
    Antitone (fun g ↦ f ((psoIter f w c₁ c₂ r₁ r₂ init g).pbest i)) :=
  antitone_nat_of_succ_le fun g ↦ f_pbest_psoIter_succ_le f w c₁ c₂ r₁ r₂ init g i

/-- Global-best objective value is antitone in the PSO generation index. -/
theorem antitone_f_gbest_psoIter {N d : ℕ} (f : (Fin d → ℝ) → ℝ) (w c₁ c₂ : ℝ)
    (r₁ r₂ : ℕ → Fin N → ℝ) (init : PSOState N d) :
    Antitone (fun g ↦ f ((psoIter f w c₁ c₂ r₁ r₂ init g).gbest)) :=
  antitone_nat_of_succ_le fun g ↦ by simp only [psoIter, psoStep]; exact f_foldBest_le_init f _ _

/-- After any PSO step, the global best dominates every particle's personal best. -/
theorem f_gbest_le_f_pbest_psoIter_succ {N d : ℕ} (f : (Fin d → ℝ) → ℝ) (w c₁ c₂ : ℝ)
    (r₁ r₂ : ℕ → Fin N → ℝ) (init : PSOState N d) (g : ℕ) (i : Fin N) :
    f ((psoIter f w c₁ c₂ r₁ r₂ init (g + 1)).gbest) ≤
      f ((psoIter f w c₁ c₂ r₁ r₂ init (g + 1)).pbest i) := by
  simp only [psoIter, psoStep]; exact f_foldBest_le_cand f _ _ i

/-- Consensus with zero velocity is a fixed point of `psoStep`. -/
theorem psoStep_eq_self_of_consensus {N d : ℕ} (f : (Fin d → ℝ) → ℝ) (w c₁ c₂ : ℝ)
    (r₁ r₂ : Fin N → ℝ) {state : PSOState N d}
    (hpos : ∀ i, state.pos i = state.gbest) (hpbest : ∀ i, state.pbest i = state.gbest)
    (hvel : ∀ i, state.vel i = 0) :
    psoStep f w c₁ c₂ r₁ r₂ state = state := by
  have hp' : (fun i ↦ psoBestUpdate f (state.pos i) (state.pbest i)) =
      fun _ : Fin N ↦ state.gbest := by ext i j; rw [hpos i, hpbest i, psoBestUpdate_self]
  have hg' : foldBest f (fun i ↦ psoBestUpdate f (state.pos i) (state.pbest i)) state.gbest =
      state.gbest := by rw [hp', foldBest_const]
  have hpi : ∀ i, psoBestUpdate f (state.pos i) (state.pbest i) = state.gbest :=
    fun i ↦ congr_fun hp' i
  ext i j
  · dsimp only [psoStep]
    rw [psoPosUpdate_apply, psoVelUpdate_apply, hpi i, hg', hpos i, hvel i, Pi.zero_apply]; ring
  · dsimp only [psoStep]
    rw [psoVelUpdate_apply, hpi i, hg', hpos i, hvel i, Pi.zero_apply]; ring
  · dsimp only [psoStep]; rw [hpi i, hpbest i]
  · dsimp only [psoStep]; rw [hg']

/-- Differential Evolution mutant vector `x_{r₁} + F * (x_{r₂} - x_{r₃})`. -/
def deMutant {d : ℕ} (F : ℝ) (xr₁ xr₂ xr₃ : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ xr₁ j + F * (xr₂ j - xr₃ j)

theorem deMutant_def {d : ℕ} (F : ℝ) (xr₁ xr₂ xr₃ : Fin d → ℝ) :
    deMutant F xr₁ xr₂ xr₃ = fun j ↦ xr₁ j + F * (xr₂ j - xr₃ j) := rfl

@[simp, grind =]
theorem deMutant_apply {d : ℕ} (F : ℝ) (xr₁ xr₂ xr₃ : Fin d → ℝ) (j : Fin d) :
    deMutant F xr₁ xr₂ xr₃ j = xr₁ j + F * (xr₂ j - xr₃ j) := rfl

/-- Differential Evolution binomial crossover inheriting from mutant `v` whenever `r j ≤ CR` or
`j = jRand`, and retaining target `x` otherwise. -/
noncomputable def deCrossover {d : ℕ} (CR : ℝ) (jRand : Fin d) (r x v : Fin d → ℝ) : Fin d → ℝ := by
  classical exact fun j ↦ if r j ≤ CR ∨ j = jRand then v j else x j

theorem deCrossover_def {d : ℕ} (CR : ℝ) (jRand : Fin d) (r x v : Fin d → ℝ) :
    deCrossover CR jRand r x v =
      by classical exact fun j ↦ if r j ≤ CR ∨ j = jRand then v j else x j := rfl

/-- At the forced index `jRand`, `deCrossover` always inherits the mutant coordinate `v jRand`. -/
@[simp]
theorem deCrossover_at_jRand {d : ℕ} (CR : ℝ) (jRand : Fin d) (r x v : Fin d → ℝ) :
    deCrossover CR jRand r x v jRand = v jRand := by
  classical change (if r jRand ≤ CR ∨ jRand = jRand then v jRand else x jRand) = v jRand; simp

/-- Whenever `v jRand ≠ x jRand`, the trial vector `deCrossover` differs from target `x`. -/
theorem deCrossover_ne_target_of_mutant_ne_at_jRand {d : ℕ} (CR : ℝ) (jRand : Fin d)
    (r x v : Fin d → ℝ) (hne : v jRand ≠ x jRand) :
    deCrossover CR jRand r x v ≠ x := fun heq ↦ hne (by simpa using congr_fun heq jRand)

/-- Differential Evolution greedy selection retaining trial `u` if `f u ≤ f x` and `x` otherwise. -/
noncomputable def deSelect {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x u : Fin d → ℝ) : Fin d → ℝ :=
  psoBestUpdate f u x

theorem deSelect_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x u : Fin d → ℝ) :
    deSelect f x u = psoBestUpdate f u x := rfl

/-- Objective value after `deSelect f x u` equals `min (f x) (f u)`. -/
theorem f_deSelect_eq_min {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x u : Fin d → ℝ) :
    f (deSelect f x u) = min (f x) (f u) :=
  (f_psoBestUpdate_eq_min f u x).trans (min_comm _ _)

/-- Minimum objective value attained across a nonempty population of size `N`. -/
noncomputable def popBestFitness {N d : ℕ} [NeZero N] (f : (Fin d → ℝ) → ℝ)
    (pop : Fin N → Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f (pop i))

theorem popBestFitness_le {N d : ℕ} [NeZero N] (f : (Fin d → ℝ) → ℝ)
    (pop : Fin N → Fin d → ℝ) (i : Fin N) :
    popBestFitness f pop ≤ f (pop i) :=
  Finset.inf'_le (fun k ↦ f (pop k)) (Finset.mem_univ i)

/-- One generation of Self-Adaptive Differential Evolution (specializing to DE for constant `F`
and `CR`). -/
noncomputable def sadeStep {N d : ℕ} (f : (Fin d → ℝ) → ℝ) (F CR : Fin N → ℝ)
    (donors : Fin N → Fin 3 → Fin N) (jRand : Fin N → Fin d)
    (rand : Fin N → Fin d → ℝ) (pop : Fin N → Fin d → ℝ) (i : Fin N) : Fin d → ℝ :=
  deSelect f (pop i)
    (deCrossover (CR i) (jRand i) (rand i) (pop i)
      (deMutant (F i) (pop (donors i 0)) (pop (donors i 1)) (pop (donors i 2))))

/-- Multi-generation SADE population trajectory with adaptive sequences `F_seq` and `CR_seq`. -/
noncomputable def sadeTrajectory {N d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (F_seq CR_seq : ℕ → Fin N → ℝ) (donors : ℕ → Fin N → Fin 3 → Fin N)
    (jRand : ℕ → Fin N → Fin d) (rand : ℕ → Fin N → Fin d → ℝ)
    (pop₀ : Fin N → Fin d → ℝ) : ℕ → Fin N → Fin d → ℝ
  | 0 => pop₀
  | g + 1 => sadeStep f (F_seq g) (CR_seq g) (donors g) (jRand g) (rand g)
      (sadeTrajectory f F_seq CR_seq donors jRand rand pop₀ g)

/-- Empirical SADE generation success rate across `N` individuals. -/
noncomputable def sadeSuccessRate {N d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (pop trial : Fin N → Fin d → ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i : Fin N ↦ f (trial i) ≤ f (pop i)).card : ℝ) / (N : ℝ)

/-- For a nonempty population (`[NeZero N]`), `sadeSuccessRate` lies in `[0, 1]`. -/
theorem sadeSuccessRate_mem_Icc {N d : ℕ} [NeZero N] (f : (Fin d → ℝ) → ℝ)
    (pop trial : Fin N → Fin d → ℝ) :
    sadeSuccessRate f pop trial ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hle : ((Finset.univ.filter fun i : Fin N ↦ f (trial i) ≤ f (pop i)).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin N)) _).trans_eq
      (Fintype.card_fin N)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_one hN).mpr hle⟩

/-- Individual-wise objective fitness is antitone along any SADE (and standard DE) trajectory. -/
theorem antitone_f_sadeTrajectory {N d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (F_seq CR_seq : ℕ → Fin N → ℝ) (donors : ℕ → Fin N → Fin 3 → Fin N)
    (jRand : ℕ → Fin N → Fin d) (rand : ℕ → Fin N → Fin d → ℝ)
    (pop₀ : Fin N → Fin d → ℝ) (i : Fin N) :
    Antitone (fun g ↦ f (sadeTrajectory f F_seq CR_seq donors jRand rand pop₀ g i)) :=
  antitone_nat_of_succ_le fun _ ↦ by
    simp only [sadeTrajectory, sadeStep, f_deSelect_eq_min]; exact min_le_left _ _

/-- Population-minimum objective fitness is antitone along any SADE (and standard DE) trajectory. -/
theorem antitone_popBestFitness_sadeTrajectory {N d : ℕ} [NeZero N] (f : (Fin d → ℝ) → ℝ)
    (F_seq CR_seq : ℕ → Fin N → ℝ) (donors : ℕ → Fin N → Fin 3 → Fin N)
    (jRand : ℕ → Fin N → Fin d) (rand : ℕ → Fin N → Fin d → ℝ)
    (pop₀ : Fin N → Fin d → ℝ) :
    Antitone (fun g ↦ popBestFitness f (sadeTrajectory f F_seq CR_seq donors jRand rand pop₀ g)) :=
  antitone_nat_of_succ_le fun g ↦
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      (popBestFitness_le f _ i).trans
        (antitone_f_sadeTrajectory f F_seq CR_seq donors jRand rand pop₀ i (Nat.le_succ g))

/-- Binary tournament selection choosing the fitter of two candidate indices `a, b : Fin N`. -/
noncomputable def tournamentSelect {N d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (pop : Fin N → Fin d → ℝ) (a b : Fin N) : Fin d → ℝ :=
  deSelect f (pop a) (pop b)

theorem tournamentSelect_def {N d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (pop : Fin N → Fin d → ℝ) (a b : Fin N) :
    tournamentSelect f pop a b = deSelect f (pop a) (pop b) := rfl

theorem f_tournamentSelect_eq_min {N d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (pop : Fin N → Fin d → ℝ) (a b : Fin N) :
    f (tournamentSelect f pop a b) = min (f (pop a)) (f (pop b)) :=
  f_deSelect_eq_min f (pop a) (pop b)

/-- Simple Genetic Algorithm binomial crossover operator with crossover probability `p_c`. -/
noncomputable def sgaBinomialCrossover {d : ℕ} (p_c : ℝ) (r parent₁ parent₂ : Fin d → ℝ) :
    Fin d → ℝ := by
  classical exact fun j ↦ if r j ≤ p_c then parent₁ j else parent₂ j

theorem sgaBinomialCrossover_mem_Icc {d : ℕ} (p_c : ℝ) (r : Fin d → ℝ)
    {parent₁ parent₂ : Fin d → ℝ}
    (hp₁ : ∀ j, parent₁ j ∈ Set.Icc (0 : ℝ) 1) (hp₂ : ∀ j, parent₂ j ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin d) : sgaBinomialCrossover p_c r parent₁ parent₂ j ∈ Set.Icc (0 : ℝ) 1 := by
  classical dsimp only [sgaBinomialCrossover]; split_ifs <;> [exact hp₁ j; exact hp₂ j]

/-- Simple Genetic Algorithm uniform mutation operator with mutation rate `p_m`. -/
noncomputable def sgaUniformMutate {d : ℕ} (p_m : ℝ) (r u child : Fin d → ℝ) : Fin d → ℝ := by
  classical exact fun j ↦ if r j ≤ p_m then u j else child j

theorem sgaUniformMutate_mem_Icc {d : ℕ} (p_m : ℝ) (r : Fin d → ℝ) {u child : Fin d → ℝ}
    (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ j, child j ∈ Set.Icc (0 : ℝ) 1) (j : Fin d) :
    sgaUniformMutate p_m r u child j ∈ Set.Icc (0 : ℝ) 1 := by
  classical dsimp only [sgaUniformMutate]; split_ifs <;> [exact hu j; exact hc j]

/-- Elitist SGA generational replacement installing the best individual at index `0`. -/
noncomputable def sgaElitistReplace {N d : ℕ} [NeZero N] (f : (Fin d → ℝ) → ℝ)
    (pop offspring : Fin N → Fin d → ℝ) (i : Fin N) : Fin d → ℝ :=
  if i = 0 then foldBest f pop (foldBest f offspring (offspring 0)) else offspring i

/-- Multi-generation SGA trajectory combining tournament selection, binomial crossover, uniform
mutation, and elitist generational replacement. -/
noncomputable def sgaElitistTrajectory {N d : ℕ} [NeZero N] (f : (Fin d → ℝ) → ℝ)
    (p_c p_m : ℝ) (tour₁ tour₂ : ℕ → Fin N → Fin N × Fin N)
    (rCross rMut uMut : ℕ → Fin N → Fin d → ℝ)
    (pop₀ : Fin N → Fin d → ℝ) : ℕ → Fin N → Fin d → ℝ
  | 0 => pop₀
  | g + 1 =>
    let pop := sgaElitistTrajectory f p_c p_m tour₁ tour₂ rCross rMut uMut pop₀ g
    let offspring : Fin N → Fin d → ℝ := fun i ↦
      sgaUniformMutate p_m (rMut g i) (uMut g i)
        (sgaBinomialCrossover p_c (rCross g i)
          (tournamentSelect f pop (tour₁ g i).1 (tour₁ g i).2)
          (tournamentSelect f pop (tour₂ g i).1 (tour₂ g i).2))
    sgaElitistReplace f pop offspring

/-- Population-minimum objective fitness is antitone along any elitist SGA trajectory. -/
theorem antitone_popBestFitness_sgaElitistTrajectory {N d : ℕ} [NeZero N] (f : (Fin d → ℝ) → ℝ)
    (p_c p_m : ℝ) (tour₁ tour₂ : ℕ → Fin N → Fin N × Fin N)
    (rCross rMut uMut : ℕ → Fin N → Fin d → ℝ) (pop₀ : Fin N → Fin d → ℝ) :
    Antitone (fun g ↦
      popBestFitness f (sgaElitistTrajectory f p_c p_m tour₁ tour₂ rCross rMut uMut pop₀ g)) :=
  antitone_nat_of_succ_le fun _ ↦
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      (popBestFitness_le f _ 0).trans (by
        simp only [sgaElitistTrajectory, sgaElitistReplace, ↓reduceIte]
        exact f_foldBest_le_cand f _ _ i)

/-- Every generation of `sgaElitistTrajectory` remains inside `[0, 1]^d` whenever `pop₀` and
`uMut` lie in `[0, 1]^d`. -/
theorem sgaElitistTrajectory_mem_Icc {N d : ℕ} [NeZero N] (f : (Fin d → ℝ) → ℝ)
    (p_c p_m : ℝ) (tour₁ tour₂ : ℕ → Fin N → Fin N × Fin N)
    (rCross rMut uMut : ℕ → Fin N → Fin d → ℝ) {pop₀ : Fin N → Fin d → ℝ}
    (hpop₀ : ∀ i j, pop₀ i j ∈ Set.Icc (0 : ℝ) 1)
    (huMut : ∀ g i j, uMut g i j ∈ Set.Icc (0 : ℝ) 1) :
    ∀ g i j,
      sgaElitistTrajectory f p_c p_m tour₁ tour₂ rCross rMut uMut pop₀ g i j ∈ Set.Icc (0 : ℝ) 1
  | 0, i, j => hpop₀ i j
  | g + 1, i, j => by
    let pop := sgaElitistTrajectory f p_c p_m tour₁ tour₂ rCross rMut uMut pop₀ g
    have ih : ∀ i' k, pop i' k ∈ Set.Icc (0 : ℝ) 1 :=
      sgaElitistTrajectory_mem_Icc f p_c p_m tour₁ tour₂ rCross rMut uMut hpop₀ huMut g
    have htourn : ∀ a b k, tournamentSelect f pop a b k ∈ Set.Icc (0 : ℝ) 1 := fun a b k ↦ by
      classical dsimp only [tournamentSelect, deSelect, psoBestUpdate]
      split_ifs <;> [exact ih b k; exact ih a k]
    have hoff : ∀ i' k,
        sgaUniformMutate p_m (rMut g i') (uMut g i')
          (sgaBinomialCrossover p_c (rCross g i')
            (tournamentSelect f pop (tour₁ g i').1 (tour₁ g i').2)
            (tournamentSelect f pop (tour₂ g i').1 (tour₂ g i').2)) k ∈ Set.Icc (0 : ℝ) 1 :=
      fun i' k ↦ sgaUniformMutate_mem_Icc p_m (rMut g i') (huMut g i')
        (sgaBinomialCrossover_mem_Icc p_c (rCross g i') (htourn _ _) (htourn _ _)) k
    simp only [sgaElitistTrajectory, sgaElitistReplace]
    split_ifs
    · exact foldBest_mem_Icc f ih (foldBest_mem_Icc f hoff (hoff 0)) j
    · exact hoff i j

/-! ### Layout Efficiency Metrics: Occupied Area, Bounding Box, Hull & Perimeter Efficiency -/

/-- Planar union of the closed rectangular regions occupied by a layout `L : ι → PlacedCell`. -/
def layoutRegion {ι : Type*} (L : ι → PlacedCell) : Set Plane := ⋃ i : ι, (L i).closedRect

theorem layoutRegion_def {ι : Type*} (L : ι → PlacedCell) :
    layoutRegion L = ⋃ i : ι, (L i).closedRect := rfl

@[simp, grind =]
theorem mem_layoutRegion_iff {ι : Type*} {L : ι → PlacedCell} {p : Plane} :
    p ∈ layoutRegion L ↔ ∃ i : ι, p ∈ (L i).closedRect := Set.mem_iUnion

/-- Real-valued 2D Lebesgue area of the occupied layout region `layoutRegion L`. -/
noncomputable def occupiedArea {ι : Type*} (L : ι → PlacedCell) : ℝ :=
  MeasureTheory.volume.real (layoutRegion L)

theorem occupiedArea_def {ι : Type*} (L : ι → PlacedCell) :
    occupiedArea L = MeasureTheory.volume.real (layoutRegion L) := rfl

/-- For a finite cell index type, `layoutRegion L` is compact. -/
theorem isCompact_layoutRegion {ι : Type*} [Finite ι] (L : ι → PlacedCell) :
    IsCompact (layoutRegion L) :=
  isCompact_iUnion fun i ↦ (L i).isCompact_closedRect

/-- For a finite cell index type, `layoutRegion L` is Lebesgue/Borel measurable. -/
theorem measurableSet_layoutRegion {ι : Type*} [Finite ι] (L : ι → PlacedCell) :
    MeasurableSet (layoutRegion L) :=
  (isCompact_layoutRegion L).isClosed.measurableSet

private lemma measure_biUnion_finset_null {ι : Type*} (s : Finset ι) (f : ι → Set Plane)
    (hf : ∀ i ∈ s, MeasureTheory.volume (f i) = 0) :
    MeasureTheory.volume (⋃ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact MeasureTheory.measure_union_null (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Exact 2D `ENNReal` Lebesgue volume of `layoutRegion L` for a feasible finite layout. -/
theorem IsFeasibleLayout.volume_layoutRegion {ι : Type*} [Fintype ι] {L : ι → PlacedCell}
    (hL : IsFeasibleLayout L) :
    MeasureTheory.volume (layoutRegion L) = ∑ i : ι, ENNReal.ofReal ((L i).s * (L i).t) := by
  rw [isFeasibleLayout_iff] at hL
  let Uopen : Set Plane := ⋃ i : ι, (L i).openRect
  have hdisj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint (fun i ↦ (L i).openRect) :=
    fun i _ j _ hij ↦ hL.2 hij
  have hvol_open : MeasureTheory.volume Uopen = ∑ i : ι, ENNReal.ofReal ((L i).s * (L i).t) := by
    have heq : Uopen = ⋃ i ∈ (Finset.univ : Finset ι), (L i).openRect := by simp [Uopen]
    rw [heq, MeasureTheory.measure_biUnion_finset hdisj fun i _ ↦ (L i).measurableSet_openRect]
    exact Finset.sum_congr rfl fun i _ ↦ (hL.1 i).volume_openRect
  have hsub_open : Uopen ⊆ layoutRegion L := fun p hp ↦ by
    obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
    exact mem_layoutRegion_iff.mpr ⟨i, (L i).openRect_subset_closedRect hpi⟩
  have hsub_cov : layoutRegion L ⊆
      Uopen ∪ ⋃ i ∈ (Finset.univ : Finset ι), ((L i).closedRect \ (L i).openRect) := by
    intro p hp
    obtain ⟨i, hpi⟩ := mem_layoutRegion_iff.mp hp
    by_cases ho : p ∈ (L i).openRect
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, ho⟩)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_univ i) ⟨hpi, ho⟩)
  have hnull : MeasureTheory.volume
      (⋃ i ∈ (Finset.univ : Finset ι), ((L i).closedRect \ (L i).openRect)) = 0 :=
    measure_biUnion_finset_null Finset.univ _ fun i _ ↦ (hL.1 i).volume_diff_openRect_eq_zero
  have hle₂ : MeasureTheory.volume (layoutRegion L) ≤ MeasureTheory.volume Uopen := by
    calc MeasureTheory.volume (layoutRegion L)
        ≤ MeasureTheory.volume Uopen +
            MeasureTheory.volume
              (⋃ i ∈ (Finset.univ : Finset ι), ((L i).closedRect \ (L i).openRect)) :=
          (MeasureTheory.measure_mono hsub_cov).trans (MeasureTheory.measure_union_le _ _)
      _ = MeasureTheory.volume Uopen := by rw [hnull, add_zero]
  rw [le_antisymm hle₂ (MeasureTheory.measure_mono hsub_open), hvol_open]

/-- Exact area additivity: for any feasible layout indexed by a finite type `ι`, the occupied 2D
Lebesgue area equals `∑ i, s_i * t_i`. -/
theorem IsFeasibleLayout.occupiedArea_eq_sum {ι : Type*} [Fintype ι] {L : ι → PlacedCell}
    (hL : IsFeasibleLayout L) :
    occupiedArea L = ∑ i : ι, (L i).s * (L i).t := by
  have hwf := (isFeasibleLayout_iff.mp hL).1
  rw [occupiedArea_def, MeasureTheory.Measure.real, hL.volume_layoutRegion,
    ENNReal.toReal_sum fun i _ ↦ ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := PlacedCell.isWellFormed_iff.mp (hwf i)
  exact ENNReal.toReal_ofReal (mul_nonneg hi.1.le hi.2.1.le)

/-- For a nonempty finite feasible layout, `occupiedArea L` is strictly positive. -/
theorem IsFeasibleLayout.occupiedArea_pos {ι : Type*} [Finite ι] [Nonempty ι]
    {L : ι → PlacedCell} (hL : IsFeasibleLayout L) :
    0 < occupiedArea L := by
  let _ := Fintype.ofFinite ι
  have hwf := (isFeasibleLayout_iff.mp hL).1
  rw [hL.occupiedArea_eq_sum]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hi := PlacedCell.isWellFormed_iff.mp (hwf i)
  exact mul_pos hi.1 hi.2.1

/-- Leftmost horizontal coordinate across all cells in a nonempty finite layout. -/
noncomputable def layoutXMin {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (L i).xMin)

theorem layoutXMin_def {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) :
    layoutXMin L = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (L i).xMin) := rfl

/-- Rightmost horizontal coordinate across all cells in a nonempty finite layout. -/
noncomputable def layoutXMax {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (L i).xMax)

theorem layoutXMax_def {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) :
    layoutXMax L = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (L i).xMax) := rfl

/-- Bottommost vertical coordinate across all cells in a nonempty finite layout. -/
noncomputable def layoutYMin {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (L i).yMin)

theorem layoutYMin_def {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) :
    layoutYMin L = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (L i).yMin) := rfl

/-- Topmost vertical coordinate across all cells in a nonempty finite layout. -/
noncomputable def layoutYMax {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (L i).yMax)

theorem layoutYMax_def {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) :
    layoutYMax L = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (L i).yMax) := rfl

theorem layoutXMin_le {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) (i : ι) :
    layoutXMin L ≤ (L i).xMin := Finset.inf'_le (fun k ↦ (L k).xMin) (Finset.mem_univ i)

theorem le_layoutXMax {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) (i : ι) :
    (L i).xMax ≤ layoutXMax L := Finset.le_sup' (fun k ↦ (L k).xMax) (Finset.mem_univ i)

theorem layoutYMin_le {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) (i : ι) :
    layoutYMin L ≤ (L i).yMin := Finset.inf'_le (fun k ↦ (L k).yMin) (Finset.mem_univ i)

theorem le_layoutYMax {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) (i : ι) :
    (L i).yMax ≤ layoutYMax L := Finset.le_sup' (fun k ↦ (L k).yMax) (Finset.mem_univ i)

/-- In any nonempty finite feasible layout, `layoutXMin L < layoutXMax L`. -/
theorem IsFeasibleLayout.layoutXMin_lt_layoutXMax {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : ι → PlacedCell} (hL : IsFeasibleLayout L) : layoutXMin L < layoutXMax L := by
  let ⟨i₀⟩ := ‹Nonempty ι›
  exact lt_of_le_of_lt (layoutXMin_le L i₀)
    (lt_of_lt_of_le ((isFeasibleLayout_iff.mp hL).1 i₀).xMin_lt_xMax (le_layoutXMax L i₀))

/-- In any nonempty finite feasible layout, `layoutYMin L < layoutYMax L`. -/
theorem IsFeasibleLayout.layoutYMin_lt_layoutYMax {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : ι → PlacedCell} (hL : IsFeasibleLayout L) : layoutYMin L < layoutYMax L := by
  let ⟨i₀⟩ := ‹Nonempty ι›
  exact lt_of_le_of_lt (layoutYMin_le L i₀)
    (lt_of_lt_of_le ((isFeasibleLayout_iff.mp hL).1 i₀).yMin_lt_yMax (le_layoutYMax L i₀))

/-- Minimal axis-aligned closed bounding rectangle accommodating `layoutRegion L`. -/
def minBoundingBox {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) : Set Plane :=
  {p : Plane | (layoutXMin L ≤ p 0 ∧ p 0 ≤ layoutXMax L) ∧
    (layoutYMin L ≤ p 1 ∧ p 1 ≤ layoutYMax L)}

theorem minBoundingBox_def {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) :
    minBoundingBox L = {p : Plane | (layoutXMin L ≤ p 0 ∧ p 0 ≤ layoutXMax L) ∧
      (layoutYMin L ≤ p 1 ∧ p 1 ≤ layoutYMax L)} := rfl

@[simp, grind =]
theorem mem_minBoundingBox_iff {ι : Type*} [Fintype ι] [Nonempty ι] {L : ι → PlacedCell}
    {p : Plane} :
    p ∈ minBoundingBox L ↔
      (layoutXMin L ≤ p 0 ∧ p 0 ≤ layoutXMax L) ∧
        (layoutYMin L ≤ p 1 ∧ p 1 ≤ layoutYMax L) := Iff.rfl

/-- Real-valued 2D Lebesgue area of `minBoundingBox L`. -/
noncomputable def minBoundingBoxArea {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : ι → PlacedCell) : ℝ :=
  MeasureTheory.volume.real (minBoundingBox L)

theorem minBoundingBoxArea_def {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) :
    minBoundingBoxArea L = MeasureTheory.volume.real (minBoundingBox L) := rfl

private noncomputable def boundingBoxCell (x₁ x₂ y₁ y₂ : ℝ) : PlacedCell :=
  { s := y₂ - y₁, t := x₂ - x₁, a := (x₁ + x₂) / 2, b := (y₁ + y₂) / 2,
    z := orientVertFlag qBottom, lam := orientVec qBottom }

private lemma closedRect_boundingBoxCell (x₁ x₂ y₁ y₂ : ℝ) :
    (boundingBoxCell x₁ x₂ y₁ y₂).closedRect =
      {p : Plane | (x₁ ≤ p 0 ∧ p 0 ≤ x₂) ∧ (y₁ ≤ p 1 ∧ p 1 ≤ y₂)} := by
  have hz : orientVertFlag qBottom = 0 := rfl
  have hxMin : (boundingBoxCell x₁ x₂ y₁ y₂).xMin = x₁ := by
    change (x₁ + x₂) / 2 - ((1 - orientVertFlag qBottom) * (x₂ - x₁) +
      orientVertFlag qBottom * (y₂ - y₁)) / 2 = x₁; rw [hz]; ring
  have hxMax : (boundingBoxCell x₁ x₂ y₁ y₂).xMax = x₂ := by
    change (x₁ + x₂) / 2 + ((1 - orientVertFlag qBottom) * (x₂ - x₁) +
      orientVertFlag qBottom * (y₂ - y₁)) / 2 = x₂; rw [hz]; ring
  have hyMin : (boundingBoxCell x₁ x₂ y₁ y₂).yMin = y₁ := by
    change (y₁ + y₂) / 2 - ((1 - orientVertFlag qBottom) * (y₂ - y₁) +
      orientVertFlag qBottom * (x₂ - x₁)) / 2 = y₁; rw [hz]; ring
  have hyMax : (boundingBoxCell x₁ x₂ y₁ y₂).yMax = y₂ := by
    change (y₁ + y₂) / 2 + ((1 - orientVertFlag qBottom) * (y₂ - y₁) +
      orientVertFlag qBottom * (x₂ - x₁)) / 2 = y₂; rw [hz]; ring
  ext p; simp only [PlacedCell.mem_closedRect_iff, Set.mem_ofPred_eq, hxMin, hxMax, hyMin, hyMax]

private lemma minBoundingBox_eq_closedRect {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : ι → PlacedCell) :
    minBoundingBox L =
      (boundingBoxCell (layoutXMin L) (layoutXMax L) (layoutYMin L) (layoutYMax L)).closedRect :=
  (closedRect_boundingBoxCell _ _ _ _).symm

/-- `layoutRegion L` is contained in `minBoundingBox L`. -/
theorem subset_minBoundingBox {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) :
    layoutRegion L ⊆ minBoundingBox L := by
  intro p hp
  obtain ⟨i, hpi⟩ := mem_layoutRegion_iff.mp hp
  rw [PlacedCell.mem_closedRect_iff] at hpi
  exact ⟨⟨(layoutXMin_le L i).trans hpi.1.1, hpi.1.2.trans (le_layoutXMax L i)⟩,
    ⟨(layoutYMin_le L i).trans hpi.2.1, hpi.2.2.trans (le_layoutYMax L i)⟩⟩

/-- `minBoundingBox L` is convex in `Plane`. -/
theorem convex_minBoundingBox {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) :
    Convex ℝ (minBoundingBox L) := by
  rw [minBoundingBox_eq_closedRect]; exact (boundingBoxCell _ _ _ _).convex_closedRect

/-- `minBoundingBox L` is compact in `Plane`. -/
theorem isCompact_minBoundingBox {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) :
    IsCompact (minBoundingBox L) := by
  rw [minBoundingBox_eq_closedRect]; exact (boundingBoxCell _ _ _ _).isCompact_closedRect

/-- `minBoundingBox L` is Lebesgue/Borel measurable in `Plane`. -/
theorem measurableSet_minBoundingBox {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) :
    MeasurableSet (minBoundingBox L) := by
  rw [minBoundingBox_eq_closedRect]; exact (boundingBoxCell _ _ _ _).measurableSet_closedRect

/-- Minimality of `minBoundingBox`: any axis-aligned closed rectangle containing `layoutRegion L`
for a feasible layout contains `minBoundingBox L`. -/
theorem IsFeasibleLayout.minBoundingBox_minimal {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : ι → PlacedCell} (hL : IsFeasibleLayout L) {x₁ x₂ y₁ y₂ : ℝ}
    (hsub : layoutRegion L ⊆ {p : Plane | (x₁ ≤ p 0 ∧ p 0 ≤ x₂) ∧ (y₁ ≤ p 1 ∧ p 1 ≤ y₂)}) :
    minBoundingBox L ⊆ {p : Plane | (x₁ ≤ p 0 ∧ p 0 ≤ x₂) ∧ (y₁ ≤ p 1 ∧ p 1 ≤ y₂)} := by
  have hwf := (isFeasibleLayout_iff.mp hL).1
  have hlo : ∀ i : ι, x₁ ≤ (L i).xMin ∧ y₁ ≤ (L i).yMin := fun i ↦ by
    have hB := hsub (mem_layoutRegion_iff.mpr ⟨i,
      (PlacedCell.mem_closedRect_iff (p := pt (L i).xMin (L i).yMin)).mpr
        ⟨⟨by rw [pt_x], by rw [pt_x]; exact (hwf i).xMin_lt_xMax.le⟩,
         ⟨by rw [pt_y], by rw [pt_y]; exact (hwf i).yMin_lt_yMax.le⟩⟩⟩)
    simpa only [Set.mem_ofPred_eq, pt_x, pt_y] using ⟨hB.1.1, hB.2.1⟩
  have hhi : ∀ i : ι, (L i).xMax ≤ x₂ ∧ (L i).yMax ≤ y₂ := fun i ↦ by
    have hB := hsub (mem_layoutRegion_iff.mpr ⟨i,
      (PlacedCell.mem_closedRect_iff (p := pt (L i).xMax (L i).yMax)).mpr
        ⟨⟨by rw [pt_x]; exact (hwf i).xMin_lt_xMax.le, by rw [pt_x]⟩,
         ⟨by rw [pt_y]; exact (hwf i).yMin_lt_yMax.le, by rw [pt_y]⟩⟩⟩)
    simpa only [Set.mem_ofPred_eq, pt_x, pt_y] using ⟨hB.1.2, hB.2.2⟩
  have hx₁ : x₁ ≤ layoutXMin L := Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (hlo i).1
  have hx₂ : layoutXMax L ≤ x₂ := Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hhi i).1
  have hy₁ : y₁ ≤ layoutYMin L := Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (hlo i).2
  have hy₂ : layoutYMax L ≤ y₂ := Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hhi i).2
  intro p hp; rw [mem_minBoundingBox_iff] at hp
  exact ⟨⟨hx₁.trans hp.1.1, hp.1.2.trans hx₂⟩, ⟨hy₁.trans hp.2.1, hp.2.2.trans hy₂⟩⟩

/-- Exact `ENNReal` Lebesgue volume of `minBoundingBox L` for a feasible layout. -/
theorem IsFeasibleLayout.volume_minBoundingBox {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : ι → PlacedCell} (hL : IsFeasibleLayout L) :
    MeasureTheory.volume (minBoundingBox L) =
      ENNReal.ofReal ((layoutXMax L - layoutXMin L) * (layoutYMax L - layoutYMin L)) := by
  have hwf : (boundingBoxCell (layoutXMin L) (layoutXMax L)
      (layoutYMin L) (layoutYMax L)).IsWellFormed :=
    PlacedCell.isWellFormed_iff.mpr
      ⟨sub_pos.mpr hL.layoutYMin_lt_layoutYMax, sub_pos.mpr hL.layoutXMin_lt_layoutXMax,
       isCellOrientation_orientVec qBottom⟩
  rw [minBoundingBox_eq_closedRect, hwf.volume_closedRect]
  change ENNReal.ofReal ((layoutYMax L - layoutYMin L) * (layoutXMax L - layoutXMin L)) = _
  rw [mul_comm]

/-- Exact area formula for `minBoundingBoxArea L` on a feasible layout. -/
theorem IsFeasibleLayout.minBoundingBoxArea_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : ι → PlacedCell} (hL : IsFeasibleLayout L) :
    minBoundingBoxArea L = (layoutXMax L - layoutXMin L) * (layoutYMax L - layoutYMin L) := by
  rw [minBoundingBoxArea_def, MeasureTheory.Measure.real, hL.volume_minBoundingBox,
    ENNReal.toReal_ofReal (mul_nonneg (sub_pos.mpr hL.layoutXMin_lt_layoutXMax).le
      (sub_pos.mpr hL.layoutYMin_lt_layoutYMax).le)]

/-- For a nonempty finite feasible layout, `minBoundingBoxArea L` is strictly positive. -/
theorem IsFeasibleLayout.minBoundingBoxArea_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : ι → PlacedCell} (hL : IsFeasibleLayout L) : 0 < minBoundingBoxArea L := by
  rw [hL.minBoundingBoxArea_eq]
  exact mul_pos (sub_pos.mpr hL.layoutXMin_lt_layoutXMax) (sub_pos.mpr hL.layoutYMin_lt_layoutYMax)

/-- Real-valued 2D Lebesgue area of the convex hull of `layoutRegion L`. -/
noncomputable def hullArea {ι : Type*} (L : ι → PlacedCell) : ℝ :=
  MeasureTheory.volume.real (convexHull ℝ (layoutRegion L))

theorem hullArea_def {ι : Type*} (L : ι → PlacedCell) :
    hullArea L = MeasureTheory.volume.real (convexHull ℝ (layoutRegion L)) := rfl

/-- Hull efficiency `HE = A_hull / A_{min bounding box}` measuring layout compactness. -/
noncomputable def hullEfficiency {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) : ℝ :=
  hullArea L / minBoundingBoxArea L

theorem hullEfficiency_def {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) :
    hullEfficiency L = hullArea L / minBoundingBoxArea L := rfl

/-- The convex hull of `layoutRegion L` is contained in `minBoundingBox L`. -/
theorem convexHull_layoutRegion_subset_minBoundingBox {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : ι → PlacedCell) : convexHull ℝ (layoutRegion L) ⊆ minBoundingBox L :=
  convexHull_min (subset_minBoundingBox L) (convex_minBoundingBox L)

/-- For a nonempty finite feasible layout, `occupiedArea L ≤ hullArea L`. -/
theorem IsFeasibleLayout.occupiedArea_le_hullArea {ι : Type*} [Finite ι] [Nonempty ι]
    {L : ι → PlacedCell} (hL : IsFeasibleLayout L) : occupiedArea L ≤ hullArea L := by
  let _ := Fintype.ofFinite ι
  have hbox_fin : MeasureTheory.volume (minBoundingBox L) ≠ ⊤ := by
    rw [hL.volume_minBoundingBox]; exact ENNReal.ofReal_ne_top
  have hhull_fin : MeasureTheory.volume (convexHull ℝ (layoutRegion L)) ≠ ⊤ :=
    ne_top_of_le_ne_top hbox_fin
      (MeasureTheory.measure_mono (convexHull_layoutRegion_subset_minBoundingBox L))
  exact ENNReal.toReal_mono hhull_fin
    (MeasureTheory.measure_mono (subset_convexHull ℝ (layoutRegion L)))

/-- For a nonempty finite feasible layout, `hullArea L ≤ minBoundingBoxArea L`. -/
theorem IsFeasibleLayout.hullArea_le_minBoundingBoxArea {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : ι → PlacedCell} (hL : IsFeasibleLayout L) : hullArea L ≤ minBoundingBoxArea L := by
  have hbox_fin : MeasureTheory.volume (minBoundingBox L) ≠ ⊤ := by
    rw [hL.volume_minBoundingBox]; exact ENNReal.ofReal_ne_top
  exact ENNReal.toReal_mono hbox_fin
    (MeasureTheory.measure_mono (convexHull_layoutRegion_subset_minBoundingBox L))

/-- For a nonempty finite feasible layout, `0 < hullArea L`. -/
theorem IsFeasibleLayout.hullArea_pos {ι : Type*} [Finite ι] [Nonempty ι]
    {L : ι → PlacedCell} (hL : IsFeasibleLayout L) : 0 < hullArea L :=
  lt_of_lt_of_le hL.occupiedArea_pos hL.occupiedArea_le_hullArea

/-- Sharp hull efficiency bounds: every nonempty finite feasible layout satisfies
`0 < hullEfficiency L ∧ hullEfficiency L ≤ 1`. -/
theorem IsFeasibleLayout.hullEfficiency_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : ι → PlacedCell} (hL : IsFeasibleLayout L) :
    0 < hullEfficiency L ∧ hullEfficiency L ≤ 1 :=
  ⟨div_pos hL.hullArea_pos hL.minBoundingBoxArea_pos,
   (div_le_one hL.minBoundingBoxArea_pos).mpr hL.hullArea_le_minBoundingBoxArea⟩

/-- Single-cell attainment: any single-cell feasible layout achieves `hullEfficiency L = 1`. -/
theorem IsFeasibleLayout.hullEfficiency_of_subsingleton {ι : Type*} [Fintype ι] [Nonempty ι]
    [Subsingleton ι] {L : ι → PlacedCell} (hL : IsFeasibleLayout L) :
    hullEfficiency L = 1 := by
  let ⟨i₀⟩ := ‹Nonempty ι›
  have hreg : layoutRegion L = (L i₀).closedRect := by
    ext p; simp only [mem_layoutRegion_iff]
    exact ⟨fun ⟨i, hp⟩ ↦ Subsingleton.elim i i₀ ▸ hp, fun hp ↦ ⟨i₀, hp⟩⟩
  have hxmin : layoutXMin L = (L i₀).xMin := le_antisymm (layoutXMin_le L i₀)
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by rw [Subsingleton.elim i i₀])
  have hxmax : layoutXMax L = (L i₀).xMax := le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by rw [Subsingleton.elim i i₀])
    (le_layoutXMax L i₀)
  have hymin : layoutYMin L = (L i₀).yMin := le_antisymm (layoutYMin_le L i₀)
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by rw [Subsingleton.elim i i₀])
  have hymax : layoutYMax L = (L i₀).yMax := le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by rw [Subsingleton.elim i i₀])
    (le_layoutYMax L i₀)
  have hbox : minBoundingBox L = (L i₀).closedRect := by
    ext p
    simp only [mem_minBoundingBox_iff, PlacedCell.mem_closedRect_iff, hxmin, hxmax, hymin, hymax]
  have hhull : convexHull ℝ (layoutRegion L) = minBoundingBox L := by
    rw [hreg, hbox, (L i₀).convex_closedRect.convexHull_eq]
  rw [hullEfficiency_def, hullArea_def, minBoundingBoxArea_def, hhull]
  exact div_self hL.minBoundingBoxArea_pos.ne'

private lemma unitCell_bounds (x y : ℝ) :
    let c := mkCellAt 1 1 qBottom (pt x y)
    c.width = 1 ∧ c.height = 1 ∧ c.xMin = x - 1 / 2 ∧ c.xMax = x + 1 / 2 ∧
      c.yMin = y - 1 / 2 ∧ c.yMax = y + 1 / 2 := by
  have hz : orientVertFlag qBottom = 0 := rfl
  have hw : (mkCellAt 1 1 qBottom (pt x y)).width = 1 := by
    change (1 - orientVertFlag qBottom) * 1 + orientVertFlag qBottom * 1 = 1; rw [hz]; ring
  have hh : (mkCellAt 1 1 qBottom (pt x y)).height = 1 := by
    change (1 - orientVertFlag qBottom) * 1 + orientVertFlag qBottom * 1 = 1; rw [hz]; ring
  refine ⟨hw, hh, ?_, ?_, ?_, ?_⟩
  · change x - (mkCellAt 1 1 qBottom (pt x y)).width / 2 = _; rw [hw]
  · change x + (mkCellAt 1 1 qBottom (pt x y)).width / 2 = _; rw [hw]
  · change y - (mkCellAt 1 1 qBottom (pt x y)).height / 2 = _; rw [hh]
  · change y + (mkCellAt 1 1 qBottom (pt x y)).height / 2 = _; rw [hh]

/-- Non-triviality of hull efficiency: there exists a feasible two-cell layout whose hull
efficiency is strictly less than `1`. -/
theorem exists_twoCell_feasibleLayout_hullEfficiency_lt_one :
    ∃ L : Fin 2 → PlacedCell, IsFeasibleLayout L ∧ hullEfficiency L < 1 := by
  let L : Fin 2 → PlacedCell := ![mkCellAt 1 1 qBottom (pt 0 0), mkCellAt 1 1 qBottom (pt 3 3)]
  have hL0 : L 0 = mkCellAt 1 1 qBottom (pt 0 0) := rfl
  have hL1 : L 1 = mkCellAt 1 1 qBottom (pt 3 3) := rfl
  have h0 : (L 0).IsWellFormed := isWellFormed_mkCellAt zero_lt_one zero_lt_one qBottom (pt 0 0)
  have h1 : (L 1).IsWellFormed := isWellFormed_mkCellAt zero_lt_one zero_lt_one qBottom (pt 3 3)
  obtain ⟨hw0, _, hxmin0, hxmax0, hymin0, _⟩ := hL0 ▸ unitCell_bounds 0 0
  obtain ⟨hw1, _, _, hxmax1, hymin1, hymax1⟩ := hL1 ▸ unitCell_bounds 3 3
  have hdisj01 : Disjoint (L 0).openRect (L 1).openRect := by
    rw [disjoint_openRect_iff_sep h0 h1]; left
    change ((L 0).width + (L 1).width) / 2 ≤ |(0 : ℝ) - 3|; rw [hw0, hw1]; norm_num
  have hL : IsFeasibleLayout L := by
    rw [isFeasibleLayout_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨h0, h1⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · exact Fin.forall_fin_two.mpr ⟨fun h ↦ absurd rfl h, fun _ ↦ hdisj01⟩
    · exact Fin.forall_fin_two.mpr ⟨fun _ ↦ hdisj01.symm, fun h ↦ absurd rfl h⟩
  let cornerCell := boundingBoxCell 2 3 0 1
  have hcorner_wf : cornerCell.IsWellFormed :=
    PlacedCell.isWellFormed_iff.mpr
      ⟨by change (0 : ℝ) < 1 - 0; norm_num, by change (0 : ℝ) < 3 - 2; norm_num,
       isCellOrientation_orientVec qBottom⟩
  have hcorner_eq := closedRect_boundingBoxCell 2 3 0 1
  let H : Set Plane := {p : Plane | p 0 - p 1 ≤ 1}
  have hH_conv : Convex ℝ H := fun p hp q hq u v hu hv huv ↦ by
    have hx : (u • p + v • q) 0 = u * p 0 + v * q 0 := rfl
    have hy : (u • p + v • q) 1 = u * p 1 + v * q 1 := rfl
    change (u • p + v • q) 0 - (u • p + v • q) 1 ≤ 1; rw [hx, hy]
    change p 0 - p 1 ≤ 1 at hp; change q 0 - q 1 ≤ 1 at hq; nlinarith
  have hreg_sub_H : layoutRegion L ⊆ H := by
    intro p hp
    obtain ⟨i, hpi⟩ := mem_layoutRegion_iff.mp hp
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;> rw [PlacedCell.mem_closedRect_iff] at hpi <;>
      change p 0 - p 1 ≤ 1
    · linarith [hpi.1.2, hpi.2.1, hxmax0, hymin0]
    · linarith [hpi.1.2, hpi.2.1, hxmax1, hymin1]
  have hcorner_sub_box : cornerCell.openRect ⊆ minBoundingBox L := fun p hp ↦ by
    have hpc := cornerCell.openRect_subset_closedRect hp
    rw [hcorner_eq, Set.mem_ofPred_eq] at hpc
    exact mem_minBoundingBox_iff.mpr
      ⟨⟨by linarith [layoutXMin_le L 0, hxmin0, hpc.1.1],
        by linarith [le_layoutXMax L 1, hxmax1, hpc.1.2]⟩,
       ⟨by linarith [layoutYMin_le L 0, hymin0, hpc.2.1],
        by linarith [le_layoutYMax L 1, hymax1, hpc.2.2]⟩⟩
  have hdisj_hull_corner : Disjoint (convexHull ℝ (layoutRegion L)) cornerCell.openRect := by
    rw [Set.disjoint_left]; intro p hp_hull hp_cor
    have hpH : p 0 - p 1 ≤ 1 := convexHull_min hreg_sub_H hH_conv hp_hull
    have hpc := cornerCell.openRect_subset_closedRect hp_cor
    rw [hcorner_eq, Set.mem_ofPred_eq] at hpc
    rw [PlacedCell.mem_openRect_iff] at hp_cor
    have hyMax_c : cornerCell.yMax = 1 := by
      have hz : orientVertFlag qBottom = 0 := rfl
      change (0 + 1 : ℝ) / 2 + ((1 - orientVertFlag qBottom) * (1 - 0) +
        orientVertFlag qBottom * (3 - 2)) / 2 = 1; rw [hz]; ring
    linarith [hpc.1.1, hp_cor.2.2]
  have hhull_sub_diff : convexHull ℝ (layoutRegion L) ⊆ minBoundingBox L \ cornerCell.openRect :=
    Set.subset_sdiff.mpr ⟨convexHull_layoutRegion_subset_minBoundingBox L, hdisj_hull_corner⟩
  have hvol_corner : MeasureTheory.volume cornerCell.openRect = 1 := by
    rw [hcorner_wf.volume_openRect]; change ENNReal.ofReal ((1 - 0) * (3 - 2)) = 1; norm_num
  have hvol_box_fin : MeasureTheory.volume (minBoundingBox L) ≠ ⊤ := by
    rw [hL.volume_minBoundingBox]; exact ENNReal.ofReal_ne_top
  have hvol_diff : MeasureTheory.volume (minBoundingBox L \ cornerCell.openRect) =
      MeasureTheory.volume (minBoundingBox L) - 1 := by
    rw [MeasureTheory.measure_sdiff hcorner_sub_box
      cornerCell.measurableSet_openRect.nullMeasurableSet
      (by rw [hvol_corner]; exact ENNReal.one_ne_top), hvol_corner]
  have hhull_lt_box : hullArea L < minBoundingBoxArea L := by
    have hle_diff : MeasureTheory.volume (convexHull ℝ (layoutRegion L)) ≤
        MeasureTheory.volume (minBoundingBox L) - 1 :=
      hvol_diff ▸ MeasureTheory.measure_mono hhull_sub_diff
    have hge_one : (1 : ENNReal) ≤ MeasureTheory.volume (minBoundingBox L) :=
      hvol_corner ▸ MeasureTheory.measure_mono hcorner_sub_box
    have hstrict : MeasureTheory.volume (convexHull ℝ (layoutRegion L)) <
        MeasureTheory.volume (minBoundingBox L) :=
      lt_of_le_of_lt hle_diff (ENNReal.sub_lt_self hvol_box_fin
        (ne_of_gt (lt_of_lt_of_le zero_lt_one hge_one)) one_ne_zero)
    exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hstrict) hvol_box_fin).mpr hstrict
  have hlt1 : hullEfficiency L < 1 := by
    rw [hullEfficiency_def]; exact (div_lt_one hL.minBoundingBoxArea_pos).mpr hhull_lt_box
  exact ⟨L, hL, hlt1⟩

/-- Perimeter of the minimal axis-aligned bounding box `minBoundingBox L`. -/
noncomputable def boundingBoxPerimeter {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : ι → PlacedCell) : ℝ :=
  2 * ((layoutXMax L - layoutXMin L) + (layoutYMax L - layoutYMin L))

theorem boundingBoxPerimeter_def {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) :
    boundingBoxPerimeter L = 2 * ((layoutXMax L - layoutXMin L) + (layoutYMax L - layoutYMin L)) :=
  rfl

/-- Sum of boundary perimeters `2 * (s_i + t_i)` across all cells in a finite layout. -/
noncomputable def totalCellPerimeter {ι : Type*} [Fintype ι] (L : ι → PlacedCell) : ℝ :=
  ∑ i : ι, 2 * ((L i).s + (L i).t)

theorem totalCellPerimeter_def {ι : Type*} [Fintype ι] (L : ι → PlacedCell) :
    totalCellPerimeter L = ∑ i : ι, 2 * ((L i).s + (L i).t) := rfl

/-- Rotation invariance of cell perimeter: `totalCellPerimeter L` equals
`∑ i, 2 * (width_i + height_i)`. -/
theorem totalCellPerimeter_eq_sum_width_height {ι : Type*} [Fintype ι] (L : ι → PlacedCell) :
    totalCellPerimeter L = ∑ i : ι, 2 * ((L i).width + (L i).height) := by
  rw [totalCellPerimeter_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change 2 * ((L i).s + (L i).t) =
    2 * (((1 - (L i).z) * (L i).t + (L i).z * (L i).s) +
      ((1 - (L i).z) * (L i).s + (L i).z * (L i).t)); ring

/-- Bounding-box perimeter efficiency: ratio of `boundingBoxPerimeter L` to `occupiedArea L`. -/
noncomputable def perimeterEfficiency {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : ι → PlacedCell) : ℝ :=
  boundingBoxPerimeter L / occupiedArea L

theorem perimeterEfficiency_def {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → PlacedCell) :
    perimeterEfficiency L = boundingBoxPerimeter L / occupiedArea L := rfl

/-- Total-cell perimeter efficiency: ratio of `totalCellPerimeter L` to `occupiedArea L`. -/
noncomputable def cellPerimeterEfficiency {ι : Type*} [Fintype ι] (L : ι → PlacedCell) : ℝ :=
  totalCellPerimeter L / occupiedArea L

theorem cellPerimeterEfficiency_def {ι : Type*} [Fintype ι] (L : ι → PlacedCell) :
    cellPerimeterEfficiency L = totalCellPerimeter L / occupiedArea L := rfl

/-- For any nonempty finite feasible layout, `boundingBoxPerimeter L > 0` and
`perimeterEfficiency L > 0`. -/
theorem IsFeasibleLayout.perimeterEfficiency_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : ι → PlacedCell} (hL : IsFeasibleLayout L) :
    0 < boundingBoxPerimeter L ∧ 0 < perimeterEfficiency L := by
  have hperim : 0 < boundingBoxPerimeter L := by
    rw [boundingBoxPerimeter_def]
    linarith [sub_pos.mpr hL.layoutXMin_lt_layoutXMax, sub_pos.mpr hL.layoutYMin_lt_layoutYMax]
  exact ⟨hperim, div_pos hperim hL.occupiedArea_pos⟩

/-- For any nonempty finite feasible layout, `totalCellPerimeter L > 0` and
`cellPerimeterEfficiency L > 0`. -/
theorem IsFeasibleLayout.cellPerimeterEfficiency_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {L : ι → PlacedCell} (hL : IsFeasibleLayout L) :
    0 < totalCellPerimeter L ∧ 0 < cellPerimeterEfficiency L := by
  have hwf := (isFeasibleLayout_iff.mp hL).1
  have hperim : 0 < totalCellPerimeter L := by
    rw [totalCellPerimeter_def]; refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    have hi := PlacedCell.isWellFormed_iff.mp (hwf i); linarith [hi.1, hi.2.1]
  exact ⟨hperim, div_pos hperim hL.occupiedArea_pos⟩

/-- Rectangular isoperimetric lower bound on `perimeterEfficiency`: for any nonempty finite
feasible layout, `4 / √(occupiedArea L) ≤ perimeterEfficiency L`. -/
theorem IsFeasibleLayout.four_div_sqrt_occupiedArea_le_perimeterEfficiency
    {ι : Type*} [Fintype ι] [Nonempty ι] {L : ι → PlacedCell} (hL : IsFeasibleLayout L) :
    4 / Real.sqrt (occupiedArea L) ≤ perimeterEfficiency L := by
  have hocc_pos := hL.occupiedArea_pos
  have hsqrt_pos : 0 < Real.sqrt (occupiedArea L) := Real.sqrt_pos.mpr hocc_pos
  have hocc_le_box : occupiedArea L ≤ minBoundingBoxArea L :=
    le_trans hL.occupiedArea_le_hullArea hL.hullArea_le_minBoundingBoxArea
  let W := layoutXMax L - layoutXMin L
  let H := layoutYMax L - layoutYMin L
  have hbox_eq : minBoundingBoxArea L = W * H := hL.minBoundingBoxArea_eq
  have hsq : (4 * Real.sqrt (occupiedArea L)) ^ 2 ≤ (2 * (W + H)) ^ 2 := by
    calc (4 * Real.sqrt (occupiedArea L)) ^ 2
        = 16 * (Real.sqrt (occupiedArea L)) ^ 2 := by ring
      _ = 16 * occupiedArea L := by rw [Real.sq_sqrt hocc_pos.le]
      _ ≤ 16 * (W * H) := by linarith
      _ ≤ (2 * (W + H)) ^ 2 := by nlinarith [sq_nonneg (W - H)]
  have hperim_ge : 4 * Real.sqrt (occupiedArea L) ≤ boundingBoxPerimeter L := by
    have : 0 < W + H := add_pos (sub_pos.mpr hL.layoutXMin_lt_layoutXMax)
      (sub_pos.mpr hL.layoutYMin_lt_layoutYMax)
    change 4 * Real.sqrt (occupiedArea L) ≤ 2 * (W + H)
    by_contra hlt; push Not at hlt; nlinarith
  rw [perimeterEfficiency_def, div_le_div_iff₀ hsqrt_pos hocc_pos]
  calc 4 * occupiedArea L
      = 4 * (Real.sqrt (occupiedArea L) * Real.sqrt (occupiedArea L)) := by
        rw [Real.mul_self_sqrt hocc_pos.le]
    _ = (4 * Real.sqrt (occupiedArea L)) * Real.sqrt (occupiedArea L) := by ring
    _ ≤ boundingBoxPerimeter L * Real.sqrt (occupiedArea L) :=
        mul_le_mul_of_nonneg_right hperim_ge hsqrt_pos.le

end Papers.arxiv_2504_12792
