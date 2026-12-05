module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Logunov and Dmitrii Zakharov,
   "A fractal-like configuration of point-line pairs for the minimal distance problem",
   arXiv:2511.10509 (v1, main.tex), https://arxiv.org/abs/2511.10509. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Point-Line Configuration Space and Affine Shear-Rescaling (`arXiv:2511.10509v1`)

This module formalizes, under standard Lean axioms, the planar point-line geometry, elementary
baseline bounds, configuration space $\Omega = [-1, 1]^2 \times [-1, 1]$, vertical separation
distance $d(\omega, \omega')$, extremal configuration size $n(\delta)$, and affine shear-rescaling
maps $\psi^{(w)}_{p_0, \theta_0}$ from *A fractal-like configuration of point-line pairs for the
minimal distance problem* by Alexander Logunov and Dmitrii Zakharov (`arXiv:2511.10509v1`).

## Main declarations

- **Sloped lines and point-to-line distance** (built on `EuclideanGeometry.planarPoint` and
  `EuclideanGeometry.unitCoordSquare`):
  - `Papers.arxiv_2511_10509.slopeLine`, `Papers.arxiv_2511_10509.mem_slopeLine_iff`,
    `Papers.arxiv_2511_10509.self_mem_slopeLine`,
    `Papers.arxiv_2511_10509.finrank_direction_slopeLine`: the affine line
    $\ell(p, \theta) = p + (1, \theta)\mathbb{R}$ of slope $\theta$ through $p$.
  - `Papers.arxiv_2511_10509.infDist_slopeLine_eq`,
    `Papers.arxiv_2511_10509.div_sqrt_two_le_infDist_slopeLine`,
    `Papers.arxiv_2511_10509.infDist_slopeLine_le`: exact Euclidean point-to-line distance
    $|y - y' - \theta'(x - x')| / \sqrt{1 + \theta'^2}$ and two-sided comparison with vertical
    distance when $|\theta'| \le 1$.
- **Elementary baseline bounds in the unit square**:
  - `Papers.arxiv_2511_10509.exists_vertical_lines_unitSquare_infDist_ge`: parallel vertical lines
    in $[0, 1]^2$ achieving pairwise point-to-line distance at least $1 / n$.
  - `Papers.arxiv_2511_10509.exists_ne_dist_le_sqrt_two_div_floor_sqrt`,
    `Papers.arxiv_2511_10509.exists_ne_infDist_le_sqrt_two_div_floor_sqrt`: pigeonhole tiling
    bounds showing every $n$ points (and hence $n$ incident point-line pairs) in $[0, 1]^2$ have a
    distinct pair at distance at most $\sqrt{2} / \lfloor \sqrt{n - 1} \rfloor$.
- **Configuration space $\Omega$, vertical distance, and extremal count $n(\delta)$**:
  - `Papers.arxiv_2511_10509.configSpace`, `Papers.arxiv_2511_10509.vertDist`,
    `Papers.arxiv_2511_10509.IsVertSeparated`, `Papers.arxiv_2511_10509.minVertDist`,
    `Papers.arxiv_2511_10509.minVertDist_of_card_lt_two`: the cube $\Omega = [-1, 1]^2 \times
    [-1, 1]$, vertical distance $d(\omega, \omega') = |y - y' - \theta'(x - x')|$,
    $\delta$-separation, and minimal pairwise vertical distance $d(X)$.
  - `Papers.arxiv_2511_10509.configCardSet`, `Papers.arxiv_2511_10509.maxConfigCard`,
    `Papers.arxiv_2511_10509.bddAbove_configCardSet`,
    `Papers.arxiv_2511_10509.maxConfigCard_mem_configCardSet`,
    `Papers.arxiv_2511_10509.exists_config_card_eq_maxConfigCard`,
    `Papers.arxiv_2511_10509.le_maxConfigCard`, `Papers.arxiv_2511_10509.one_le_maxConfigCard`,
    `Papers.arxiv_2511_10509.two_le_maxConfigCard`,
    `Papers.arxiv_2511_10509.maxConfigCard_eq_one_of_four_lt`,
    `Papers.arxiv_2511_10509.maxConfigCard_anti`: the extremal configuration cardinality
    $n(\delta)$ and its attainment, finiteness, base bounds, and antitonicity.
- **Affine shear-rescaling maps $\psi^{(w)}_{p_0, \theta_0}$**:
  - `Papers.arxiv_2511_10509.shearRescalePlane`, `Papers.arxiv_2511_10509.shearRescale`,
    `Papers.arxiv_2511_10509.shearRescale_injective`,
    `Papers.arxiv_2511_10509.shearRescale_mem_configSpace`,
    `Papers.arxiv_2511_10509.vertDist_shearRescale`,
    `Papers.arxiv_2511_10509.isVertSeparated_image_shearRescale`,
    `Papers.arxiv_2511_10509.minVertDist_image_shearRescale`: the inclined $w \times w^2$ affine
    shear-rescaling on $\mathbb{R}^2$ and $\mathbb{R}^2 \times \mathbb{R}$, stability of $\Omega$,
    and exact $w^2$-scaling of vertical distance.

## Source correspondence

- Section 1 (`arXiv:2511.10509v1`, opening paragraph):
  `Papers.arxiv_2511_10509.exists_vertical_lines_unitSquare_infDist_ge`,
  `Papers.arxiv_2511_10509.exists_ne_dist_le_sqrt_two_div_floor_sqrt`,
  `Papers.arxiv_2511_10509.exists_ne_infDist_le_sqrt_two_div_floor_sqrt`.
- Section 2 (`arXiv:2511.10509v1`, setup before `\label{thm}`):
  `Papers.arxiv_2511_10509.slopeLine`, `Papers.arxiv_2511_10509.infDist_slopeLine_eq`,
  `Papers.arxiv_2511_10509.div_sqrt_two_le_infDist_slopeLine`,
  `Papers.arxiv_2511_10509.infDist_slopeLine_le`, `Papers.arxiv_2511_10509.configSpace`,
  `Papers.arxiv_2511_10509.vertDist`, `Papers.arxiv_2511_10509.IsVertSeparated`,
  `Papers.arxiv_2511_10509.minVertDist`, `Papers.arxiv_2511_10509.configCardSet`,
  `Papers.arxiv_2511_10509.maxConfigCard`.
- Section 2 (`arXiv:2511.10509v1`, affine rescaling before proof of `\label{lem2}`):
  `Papers.arxiv_2511_10509.shearRescalePlane`, `Papers.arxiv_2511_10509.shearRescale`,
  `Papers.arxiv_2511_10509.shearRescale_injective`,
  `Papers.arxiv_2511_10509.shearRescale_mem_configSpace`,
  `Papers.arxiv_2511_10509.vertDist_shearRescale`,
  `Papers.arxiv_2511_10509.isVertSeparated_image_shearRescale`,
  `Papers.arxiv_2511_10509.minVertDist_image_shearRescale`.
-/

public section

namespace Papers.arxiv_2511_10509

open EuclideanGeometry

/-! ### Sloped lines in `EuclideanSpace ℝ (Fin 2)` -/

private lemma dist_euclidean_fin_two (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

/-- The affine line $\ell(p, \theta) = p + \mathbb{R} \cdot (1, \theta)$ in the Euclidean plane
passing through $p$ with finite slope $\theta$. -/
@[expose] noncomputable def slopeLine (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' p (ℝ ∙ planarPoint 1 θ)

/-- Definitional expansion of `Papers.arxiv_2511_10509.slopeLine`. -/
theorem slopeLine_def (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    slopeLine p θ = AffineSubspace.mk' p (ℝ ∙ planarPoint 1 θ) := rfl

/-- Membership in `Papers.arxiv_2511_10509.slopeLine p θ` is equivalent to the point-slope
equation $q_1 - p_1 = \theta (q_0 - p_0)$. -/
@[simp, grind =]
theorem mem_slopeLine_iff (q p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    q ∈ slopeLine p θ ↔ q 1 - p 1 = θ * (q 0 - p 0) := by
  have hparam : q ∈ slopeLine p θ ↔ ∃ t : ℝ, t • planarPoint 1 θ +ᵥ p = q := by
    rw [slopeLine_def, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
    exact exists_congr fun t ↦ ⟨fun ht ↦ by rw [ht, vsub_vadd], fun ht ↦ by rw [← ht, vadd_vsub]⟩
  rw [hparam]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPoint_apply_zero,
      planarPoint_apply_one]
    ring
  · intro h
    refine ⟨q 0 - p 0, ?_⟩
    ext i
    fin_cases i
    · simp [vadd_eq_add, planarPoint_apply_zero]
    · simp only [Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planarPoint_apply_one]
      linarith

/-- Every basepoint $p$ lies on its sloped line `Papers.arxiv_2511_10509.slopeLine p θ`. -/
theorem self_mem_slopeLine (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : p ∈ slopeLine p θ := by
  simp

/-- Every sloped line `Papers.arxiv_2511_10509.slopeLine p θ` has one-dimensional direction
subspace. -/
theorem finrank_direction_slopeLine (p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Module.finrank ℝ (slopeLine p θ).direction = 1 := by
  rw [slopeLine_def, AffineSubspace.direction_mk']
  apply finrank_span_singleton
  intro h0
  have h1 : (planarPoint 1 θ) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (· 0) h0
  rw [planarPoint_apply_zero] at h1
  simp at h1

/-- Exact Euclidean distance from a point $q$ to the sloped line
`Papers.arxiv_2511_10509.slopeLine p θ`:
$\mathrm{dist}(q, \ell(p, \theta)) = |q_1 - p_1 - \theta (q_0 - p_0)| / \sqrt{1 + \theta^2}$. -/
theorem infDist_slopeLine_eq (q p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Metric.infDist q (slopeLine p θ : Set (EuclideanSpace ℝ (Fin 2))) =
      |q 1 - p 1 - θ * (q 0 - p 0)| / Real.sqrt (1 + θ ^ 2) := by
  have hden_pos : 0 < 1 + θ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + θ ^ 2) := Real.sqrt_pos.mpr hden_pos
  apply le_antisymm
  · let t₀ : ℝ := ((q 0 - p 0) + θ * (q 1 - p 1)) / (1 + θ ^ 2)
    let r : EuclideanSpace ℝ (Fin 2) := t₀ • planarPoint 1 θ +ᵥ p
    have hr : r ∈ (slopeLine p θ : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [SetLike.mem_coe, mem_slopeLine_iff]
      simp only [r, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planarPoint_apply_zero, planarPoint_apply_one]
      ring
    refine (Metric.infDist_le_dist_of_mem hr).trans_eq ?_
    rw [dist_euclidean_fin_two]
    have hsq : (q 0 - r 0) ^ 2 + (q 1 - r 1) ^ 2 =
        (|q 1 - p 1 - θ * (q 0 - p 0)| / Real.sqrt (1 + θ ^ 2)) ^ 2 := by
      simp only [r, t₀, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planarPoint_apply_zero, planarPoint_apply_one]
      rw [div_pow, sq_abs, Real.sq_sqrt hden_pos.le]
      field_simp
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  · refine (Metric.le_infDist ⟨p, self_mem_slopeLine p θ⟩).mpr fun r hr ↦ ?_
    have hr' : r 1 - p 1 = θ * (r 0 - p 0) := (mem_slopeLine_iff r p θ).mp hr
    have hlin : q 1 - p 1 - θ * (q 0 - p 0) = q 1 - r 1 - θ * (q 0 - r 0) := by linarith
    rw [hlin, dist_euclidean_fin_two, div_le_iff₀ hsqrt_pos,
      ← Real.sqrt_mul (by positivity) (1 + θ ^ 2), ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg ((q 0 - r 0) + θ * (q 1 - r 1))]

/-- When $|\theta| \le 1$, the Euclidean distance from $q$ to
`Papers.arxiv_2511_10509.slopeLine p θ` is at least
$|q_1 - p_1 - \theta (q_0 - p_0)| / \sqrt{2}$. -/
theorem div_sqrt_two_le_infDist_slopeLine {q p : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hθ : |θ| ≤ 1) :
    |q 1 - p 1 - θ * (q 0 - p 0)| / Real.sqrt 2 ≤
      Metric.infDist q (slopeLine p θ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [infDist_slopeLine_eq]
  rcases abs_le.mp hθ with ⟨hθ1, hθ2⟩
  have hθsq : θ ^ 2 ≤ 1 := by nlinarith
  have hpos : 0 < Real.sqrt (1 + θ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  exact div_le_div_of_nonneg_left (abs_nonneg _) hpos (Real.sqrt_le_sqrt (by linarith))

/-- The Euclidean distance from $q$ to `Papers.arxiv_2511_10509.slopeLine p θ` is at most the
vertical distance $|q_1 - p_1 - \theta (q_0 - p_0)|$. -/
theorem infDist_slopeLine_le (q p : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Metric.infDist q (slopeLine p θ : Set (EuclideanSpace ℝ (Fin 2))) ≤
      |q 1 - p 1 - θ * (q 0 - p 0)| := by
  rw [infDist_slopeLine_eq]
  have hone : 1 ≤ Real.sqrt (1 + θ ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + θ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg θ])
  exact div_le_self (abs_nonneg _) hone

/-! ### Elementary baseline bounds in the unit square -/

private noncomputable def unitCellIdx {m : ℕ} (hm : 0 < m) (u : ℝ) : Fin m :=
  ⟨min (m - 1) ⌊(m : ℝ) * u⌋₊, min_lt_of_left_lt (Nat.sub_lt hm zero_lt_one)⟩

private lemma unitCellIdx_bounds {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ((unitCellIdx hm u : ℕ) : ℝ) ≤ (m : ℝ) * u ∧
      (m : ℝ) * u ≤ ((unitCellIdx hm u : ℕ) : ℝ) + 1 := by
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmu_nonneg : 0 ≤ (m : ℝ) * u := mul_nonneg hm_nonneg hu.1
  dsimp only [unitCellIdx]
  by_cases hlt : ⌊(m : ℝ) * u⌋₊ ≤ m - 1
  · rw [Nat.min_eq_right hlt]
    exact ⟨Nat.floor_le hmu_nonneg, (Nat.lt_floor_add_one ((m : ℝ) * u)).le⟩
  · rw [Nat.min_eq_left (Nat.le_of_not_le hlt)]
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
    constructor
    · exact (Nat.cast_le.mpr (Nat.le_of_not_le hlt)).trans (Nat.floor_le hmu_nonneg)
    · rw [hm1]
      nlinarith [hu.2]

private lemma abs_sub_le_inv_of_unitCellIdx_eq {m : ℕ} (hm : 0 < m) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (heq : unitCellIdx hm u = unitCellIdx hm v) :
    |u - v| ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨hu1, hu2⟩ := unitCellIdx_bounds hm hu
  obtain ⟨hv1, hv2⟩ := unitCellIdx_bounds hm hv
  rw [heq] at hu1 hu2
  rw [le_div_iff₀ hm_pos, ← abs_of_pos hm_pos, ← abs_mul, abs_le]
  constructor <;> linarith

/-- Parallel vertical lines at horizontal spacing $1 / n$ in $[0, 1]^2$ realize $n$ incident
point-line pairs with pairwise point-to-line distance at least $1 / n$. -/
theorem exists_vertical_lines_unitSquare_infDist_ge {n : ℕ} (hn : 2 ≤ n) :
    ∃ (p : Fin n → EuclideanSpace ℝ (Fin 2))
      (ℓ : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ i, p i ∈ EuclideanGeometry.unitCoordSquare) ∧
      (∀ i, Module.finrank ℝ (ℓ i).direction = 1) ∧
      (∀ i, p i ∈ ℓ i) ∧
      (∀ i j, i ≠ j →
        Metric.infDist (p i) (ℓ j : Set (EuclideanSpace ℝ (Fin 2))) ≥ 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let p : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ planarPoint ((i : ℝ) / (n : ℝ)) 0
  let ℓ : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ AffineSubspace.mk' (p i) (ℝ ∙ planarPoint 0 1)
  refine ⟨p, ℓ, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [EuclideanGeometry.mem_unitCoordSquare_iff]
    simp only [p, planarPoint_apply_zero, planarPoint_apply_one, Set.mem_Icc]
    exact ⟨⟨div_nonneg (Nat.cast_nonneg i) hn_pos.le,
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr i.isLt.le)⟩, ⟨le_rfl, zero_le_one⟩⟩
  · intro i
    rw [AffineSubspace.direction_mk']
    apply finrank_span_singleton
    intro h0
    have h1 : (planarPoint 0 1) 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (· 1) h0
    rw [planarPoint_apply_one] at h1
    simp at h1
  · intro i
    exact AffineSubspace.self_mem_mk' (p i) _
  · intro i j hij
    refine (Metric.le_infDist ⟨p j, AffineSubspace.self_mem_mk' (p j) _⟩).mpr fun r hr ↦ ?_
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton] at hr
    obtain ⟨t, ht⟩ := hr
    have hr0 : r 0 = p j 0 := by
      have hsub := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ht
      simp only [PiLp.smul_apply, smul_eq_mul, planarPoint_apply_zero, mul_zero, vsub_eq_sub,
        PiLp.sub_apply] at hsub
      linarith
    have hij_nat : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    have hij_abs : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne hij_nat with hlt | hgt
      · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have hdiff : 1 / (n : ℝ) ≤ |p i 0 - r 0| := by
      rw [hr0]
      simp only [p, planarPoint_apply_zero]
      rw [← sub_div, abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right hij_abs hn_pos.le
    refine hdiff.trans ?_
    rw [dist_euclidean_fin_two, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p i 1 - r 1)])

/-- Tiling $[0, 1]^2$ into $\lfloor \sqrt{n - 1} \rfloor^2$ closed squares of side length
$1 / \lfloor \sqrt{n - 1} \rfloor$ shows that any $n \ge 2$ points in $[0, 1]^2$ admit two
distinct indices $i \neq j$ with
$\mathrm{dist}(p_i, p_j) \le \sqrt{2} / \lfloor \sqrt{n - 1} \rfloor$. -/
theorem exists_ne_dist_le_sqrt_two_div_floor_sqrt {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (hp : ∀ i, p i ∈ EuclideanGeometry.unitCoordSquare) :
    ∃ i j, i ≠ j ∧
      dist (p i) (p j) ≤ Real.sqrt 2 / (Nat.floor (Real.sqrt ((n - 1 : ℕ) : ℝ)) : ℝ) := by
  let m : ℕ := Nat.floor (Real.sqrt ((n - 1 : ℕ) : ℝ))
  have hm_pos : 0 < m := by
    have h1 : ((1 : ℕ) : ℝ) ≤ Real.sqrt ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_one]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((n - 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n - 1))
    exact Nat.lt_of_lt_of_le zero_lt_one (Nat.le_floor h1)
  have hm_sq : m * m < n := by
    have hle : (m : ℝ) ≤ Real.sqrt ((n - 1 : ℕ) : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    have hsq_real : ((m * m : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      calc ((m * m : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; ring
        _ ≤ (Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg m) hle 2
        _ = ((n - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hsq_nat : m * m ≤ n - 1 := Nat.cast_le.mp hsq_real
    omega
  let f : Fin n → Fin m × Fin m := fun i ↦ (unitCellIdx hm_pos (p i 0), unitCellIdx hm_pos (p i 1))
  have hcard : Fintype.card (Fin m × Fin m) < Fintype.card (Fin n) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using hm_sq
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hx := abs_sub_le_inv_of_unitCellIdx_eq hm_pos
    (EuclideanGeometry.mem_unitCoordSquare_iff.mp (hp i)).1
    (EuclideanGeometry.mem_unitCoordSquare_iff.mp (hp j)).1
    (Prod.ext_iff.mp hfij).1
  have hy := abs_sub_le_inv_of_unitCellIdx_eq hm_pos
    (EuclideanGeometry.mem_unitCoordSquare_iff.mp (hp i)).2
    (EuclideanGeometry.mem_unitCoordSquare_iff.mp (hp j)).2
    (Prod.ext_iff.mp hfij).2
  refine ⟨i, j, hij, ?_⟩
  rw [dist_euclidean_fin_two]
  have hm_pos_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hx2 : (p i 0 - p j 0) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by
    rw [← sq_abs (p i 0 - p j 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy2 : (p i 1 - p j 1) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by
    rw [← sq_abs (p i 1 - p j 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hsum : (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 ≤ (Real.sqrt 2 / (m : ℝ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    linarith [ show (1 / (m : ℝ)) ^ 2 + (1 / (m : ℝ)) ^ 2 = 2 / (m : ℝ) ^ 2 by ring ]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

/-- Tiling $[0, 1]^2$ into $\lfloor \sqrt{n - 1} \rfloor^2$ closed squares of side length
$1 / \lfloor \sqrt{n - 1} \rfloor$ shows that any $n \ge 2$ incident point-line pairs in $[0, 1]^2$
admit two distinct indices $i \neq j$ with
$\mathrm{dist}(p_i, \ell_j) \le \sqrt{2} / \lfloor \sqrt{n - 1} \rfloor$. -/
theorem exists_ne_infDist_le_sqrt_two_div_floor_sqrt {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (hp : ∀ i, p i ∈ EuclideanGeometry.unitCoordSquare)
    (ℓ : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (hinc : ∀ i, p i ∈ ℓ i) :
    ∃ i j, i ≠ j ∧
      Metric.infDist (p i) (ℓ j : Set (EuclideanSpace ℝ (Fin 2))) ≤
        Real.sqrt 2 / (Nat.floor (Real.sqrt ((n - 1 : ℕ) : ℝ)) : ℝ) := by
  obtain ⟨i, j, hij, hdist⟩ := exists_ne_dist_le_sqrt_two_div_floor_sqrt hn p hp
  exact ⟨i, j, hij, (Metric.infDist_le_dist_of_mem (hinc j)).trans hdist⟩

/-! ### Configuration space $\Omega$, vertical distance, and extremal size $n(\delta)$ -/

/-- The compact point-line configuration cube $\Omega = [-1, 1]^2 \times [-1, 1]$, identifying each
$(p, \theta) \in \Omega$ with the incident pair $(p, \ell(p, \theta))$. -/
@[expose] def configSpace : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {ω | ω.1 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ ω.1 1 ∈ Set.Icc (-1 : ℝ) 1 ∧ ω.2 ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional expansion of `Papers.arxiv_2511_10509.configSpace`. -/
theorem configSpace_def :
    configSpace =
      {ω | ω.1 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ ω.1 1 ∈ Set.Icc (-1 : ℝ) 1 ∧ ω.2 ∈ Set.Icc (-1 : ℝ) 1} :=
  rfl

@[simp, grind =]
theorem mem_configSpace_iff {ω : EuclideanSpace ℝ (Fin 2) × ℝ} :
    ω ∈ configSpace ↔
      ω.1 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ ω.1 1 ∈ Set.Icc (-1 : ℝ) 1 ∧ ω.2 ∈ Set.Icc (-1 : ℝ) 1 :=
  Iff.rfl

/-- Vertical distance $d(\omega, \omega') = |y - y' - \theta' (x - x')|$ from the point $p = (x, y)$
of $\omega = (p, \theta)$ to the sloped line $\ell(p', \theta')$ of $\omega' = (p', \theta')$. -/
@[expose] def vertDist (ω ω' : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  |ω.1 1 - ω'.1 1 - ω'.2 * (ω.1 0 - ω'.1 0)|

/-- Definitional expansion of `Papers.arxiv_2511_10509.vertDist`. -/
theorem vertDist_def (ω ω' : EuclideanSpace ℝ (Fin 2) × ℝ) :
    vertDist ω ω' = |ω.1 1 - ω'.1 1 - ω'.2 * (ω.1 0 - ω'.1 0)| := rfl

@[simp]
theorem vertDist_self (ω : EuclideanSpace ℝ (Fin 2) × ℝ) : vertDist ω ω = 0 := by
  simp [vertDist_def]

/-- Vertical distance is always nonnegative. -/
theorem vertDist_nonneg (ω ω' : EuclideanSpace ℝ (Fin 2) × ℝ) : 0 ≤ vertDist ω ω' :=
  abs_nonneg _

/-- Any two elements of `Papers.arxiv_2511_10509.configSpace` have vertical distance at most
$4$. -/
theorem vertDist_le_four {ω ω' : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hω : ω ∈ configSpace) (hω' : ω' ∈ configSpace) :
    vertDist ω ω' ≤ 4 := by
  rcases mem_configSpace_iff.mp hω with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, -⟩
  rcases mem_configSpace_iff.mp hω' with ⟨⟨hx1', hx2'⟩, ⟨hy1', hy2'⟩, ⟨hθ1', hθ2'⟩⟩
  rw [vertDist_def, abs_le]
  constructor <;> nlinarith

/-- Predicate stating that every pair of distinct elements $\omega \neq \omega'$ in a finite
configuration $X$ satisfies $\delta \le d(\omega, \omega')$. -/
@[expose] def IsVertSeparated (δ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)) : Prop :=
  ∀ ω ∈ X, ∀ ω' ∈ X, ω ≠ ω' → δ ≤ vertDist ω ω'

/-- Definitional expansion of `Papers.arxiv_2511_10509.IsVertSeparated`. -/
theorem isVertSeparated_def (δ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    IsVertSeparated δ X = (∀ ω ∈ X, ∀ ω' ∈ X, ω ≠ ω' → δ ≤ vertDist ω ω') := rfl

@[simp, grind =]
theorem isVertSeparated_iff {δ : ℝ} {X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)} :
    IsVertSeparated δ X ↔ ∀ ω ∈ X, ∀ ω' ∈ X, ω ≠ ω' → δ ≤ vertDist ω ω' := Iff.rfl

/-- The empty configuration is vacuously $\delta$-separated for every $\delta$. -/
theorem isVertSeparated_empty (δ : ℝ) : IsVertSeparated δ ∅ := by
  simp

/-- Every singleton configuration is vacuously $\delta$-separated for every $\delta$. -/
theorem isVertSeparated_singleton (δ : ℝ) (ω : EuclideanSpace ℝ (Fin 2) × ℝ) :
    IsVertSeparated δ {ω} := by
  simp

/-- Decreasing the separation threshold $\delta$ preserves
`Papers.arxiv_2511_10509.IsVertSeparated`. -/
theorem IsVertSeparated.mono {δ₁ δ₂ : ℝ} {X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (h : IsVertSeparated δ₂ X) (hδ : δ₁ ≤ δ₂) : IsVertSeparated δ₁ X :=
  fun ω hω ω' hω' hne ↦ hδ.trans (h ω hω ω' hω' hne)

/-- Passing to a subconfiguration preserves `Papers.arxiv_2511_10509.IsVertSeparated`. -/
theorem IsVertSeparated.subset {δ : ℝ} {X Y : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (h : IsVertSeparated δ Y) (hXY : X ⊆ Y) : IsVertSeparated δ X :=
  fun ω hω ω' hω' hne ↦ h ω (hXY hω) ω' (hXY hω') hne

/-- Minimal vertical distance $d(X) = \min_{\omega \neq \omega' \in X} d(\omega, \omega')$ of a
finite configuration $X$, defaulting to $0$ when $|X| < 2$. -/
noncomputable def minVertDist (X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)) : ℝ :=
  if h : 2 ≤ X.card then
    (X.offDiag.image fun q ↦ vertDist q.1 q.2).min' (by
      obtain ⟨ω, hω, ω', hω', hne⟩ := Finset.one_lt_card.mp h
      have hp : (ω, ω') ∈ X.offDiag := Finset.mem_offDiag.mpr ⟨hω, hω', hne⟩
      exact ⟨_, Finset.mem_image_of_mem _ hp⟩)
  else 0

/-- Definitional expansion of `Papers.arxiv_2511_10509.minVertDist`. -/
theorem minVertDist_def (X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    minVertDist X =
      if h : 2 ≤ X.card then
        (X.offDiag.image fun q ↦ vertDist q.1 q.2).min' (by
          obtain ⟨ω, hω, ω', hω', hne⟩ := Finset.one_lt_card.mp h
          have hp : (ω, ω') ∈ X.offDiag := Finset.mem_offDiag.mpr ⟨hω, hω', hne⟩
          exact ⟨_, Finset.mem_image_of_mem _ hp⟩)
      else 0 := by
  unfold minVertDist
  rfl

/-- When $|X| < 2$, the minimal vertical distance `Papers.arxiv_2511_10509.minVertDist X`
defaults to $0$. -/
theorem minVertDist_of_card_lt_two {X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hX : X.card < 2) : minVertDist X = 0 := by
  rw [minVertDist_def]
  simp [Nat.not_le.mpr hX]

/-- For $|X| \ge 2$, a lower bound $\delta \le d(X)$ holds if and only if $X$ is
$\delta$-vertically separated. -/
theorem le_minVertDist_iff {X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)} (hX : 2 ≤ X.card)
    (δ : ℝ) : δ ≤ minVertDist X ↔ IsVertSeparated δ X := by
  rw [minVertDist_def]
  simp only [hX, ↓reduceDIte, Finset.le_min'_iff, isVertSeparated_iff]
  constructor
  · intro h ω hω ω' hω' hne
    have hp : (ω, ω') ∈ X.offDiag := Finset.mem_offDiag.mpr ⟨hω, hω', hne⟩
    exact h _ (Finset.mem_image_of_mem _ hp)
  · intro h y hy
    rcases Finset.mem_image.mp hy with ⟨⟨ω, ω'⟩, hmem, rfl⟩
    rcases Finset.mem_offDiag.mp hmem with ⟨hω, hω', hne⟩
    exact h ω hω ω' hω' hne

/-- The minimal vertical distance `Papers.arxiv_2511_10509.minVertDist X` is always
nonnegative. -/
theorem minVertDist_nonneg (X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)) : 0 ≤ minVertDist X := by
  by_cases hX : 2 ≤ X.card
  · exact (le_minVertDist_iff hX 0).mpr fun ω _ ω' _ _ ↦ vertDist_nonneg ω ω'
  · exact (minVertDist_of_card_lt_two (Nat.lt_of_not_le hX)).ge

/-- Set of cardinalities of $\delta$-vertically separated finite subsets $X \subseteq \Omega$. -/
@[expose] def configCardSet (δ : ℝ) : Set ℕ :=
  {n : ℕ | ∃ X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ),
    (X : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ⊆ configSpace ∧ IsVertSeparated δ X ∧ X.card = n}

/-- Definitional expansion of `Papers.arxiv_2511_10509.configCardSet`. -/
theorem configCardSet_def (δ : ℝ) :
    configCardSet δ =
      {n : ℕ | ∃ X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ),
        (X : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ⊆ configSpace ∧
          IsVertSeparated δ X ∧ X.card = n} := rfl

@[simp, grind =]
theorem mem_configCardSet_iff {δ : ℝ} {n : ℕ} :
    n ∈ configCardSet δ ↔
      ∃ X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ),
        (X : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ⊆ configSpace ∧
          IsVertSeparated δ X ∧ X.card = n := Iff.rfl

/-- Extremal configuration cardinality $n(\delta) = \sup \{|X| : X \subseteq \Omega,\ d(X) \ge
\delta\}$. -/
@[expose] noncomputable def maxConfigCard (δ : ℝ) : ℕ :=
  sSup (configCardSet δ)

/-- Definitional expansion of `Papers.arxiv_2511_10509.maxConfigCard`. -/
theorem maxConfigCard_def (δ : ℝ) : maxConfigCard δ = sSup (configCardSet δ) := rfl

/-- Singleton configurations witness $1 \in \mathrm{configCardSet}(\delta)$ for every $\delta$. -/
theorem one_mem_configCardSet (δ : ℝ) : 1 ∈ configCardSet δ := by
  refine ⟨{(planarPoint 0 0, 0)}, ?_, isVertSeparated_singleton δ _, Finset.card_singleton _⟩
  intro ω hω
  rw [Finset.mem_coe, Finset.mem_singleton] at hω
  subst hω
  simp [planarPoint_apply_zero, planarPoint_apply_one]

/-- For $\delta \le 4$, the opposite corners $((-1, -1), -1)$ and $((1, 1), -1)$ of $\Omega$
witness $2 \in \mathrm{configCardSet}(\delta)$. -/
theorem two_mem_configCardSet {δ : ℝ} (hδ : δ ≤ 4) : 2 ∈ configCardSet δ := by
  let ω₁ : EuclideanSpace ℝ (Fin 2) × ℝ := (planarPoint (-1) (-1), -1)
  let ω₂ : EuclideanSpace ℝ (Fin 2) × ℝ := (planarPoint 1 1, -1)
  have hne : ω₁ ≠ ω₂ := by
    intro h
    have h0 : ω₁.1 0 = ω₂.1 0 := congrArg (fun z ↦ z.1 0) h
    simp only [ω₁, ω₂, planarPoint_apply_zero] at h0
    norm_num at h0
  refine ⟨{ω₁, ω₂}, ?_, ?_, Finset.card_pair hne⟩
  · intro ω hω
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hω
    rcases hω with rfl | rfl <;>
      simp [ω₁, ω₂, planarPoint_apply_zero, planarPoint_apply_one]
  · rw [isVertSeparated_iff]
    intro ω hω ω' hω' hne'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hω hω'
    rcases hω with rfl | rfl <;> rcases hω' with rfl | rfl
    · exact False.elim (hne' rfl)
    · have hd : vertDist ω₁ ω₂ = 4 := by
        simp only [vertDist_def, ω₁, ω₂, planarPoint_apply_zero, planarPoint_apply_one]
        norm_num
      linarith
    · have hd : vertDist ω₂ ω₁ = 4 := by
        simp only [vertDist_def, ω₁, ω₂, planarPoint_apply_zero, planarPoint_apply_one]
        norm_num
      linarith
    · exact False.elim (hne' rfl)

private lemma abs_sub_lt_of_shift_unitCellIdx_eq {m : ℕ} (hm : 0 < m) {s t bound : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (hgrid : 2 / (m : ℝ) < bound)
    (heq : unitCellIdx hm ((s + 1) / 2) = unitCellIdx hm ((t + 1) / 2)) :
    |s - t| < bound := by
  have hu : (s + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hv : (t + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcell := abs_sub_le_inv_of_unitCellIdx_eq hm hu hv heq
  calc |s - t|
      = 2 * |(s + 1) / 2 - (t + 1) / 2| := by
        rw [← abs_of_pos (zero_lt_two' ℝ), ← abs_mul]
        congr 1
        ring
    _ ≤ 2 * (1 / (m : ℝ)) := by linarith
    _ = 2 / (m : ℝ) := by ring
    _ < bound := hgrid

/-- For $\delta > 0$, the set of $\delta$-separated configuration sizes in $\Omega$ is bounded
above. -/
theorem bddAbove_configCardSet {δ : ℝ} (hδ : 0 < δ) : BddAbove (configCardSet δ) := by
  let M : ℕ := ⌊4 / δ⌋₊ + 1
  have hM : 0 < M := Nat.succ_pos _
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hgrid : 2 / (M : ℝ) < δ / 2 := by
    have hlt : 4 / δ < (M : ℝ) := by
      simpa [M, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (4 / δ)
    rw [div_lt_iff₀ hδ] at hlt
    rw [div_lt_div_iff₀ hM_real zero_lt_two]
    linarith
  refine ⟨M * M, ?_⟩
  rintro n ⟨X, hX, hsep, rfl⟩
  let g : X → Fin M × Fin M := fun ω ↦
    (unitCellIdx hM ((ω.1.1 0 + 1) / 2), unitCellIdx hM ((ω.1.1 1 + 1) / 2))
  have hg : Function.Injective g := by
    intro ω ω' heq
    by_contra hne
    have hne_val : ω.1 ≠ ω'.1 := fun h ↦ hne (Subtype.ext h)
    rcases mem_configSpace_iff.mp (hX ω.2) with ⟨hx, hy, -⟩
    rcases mem_configSpace_iff.mp (hX ω'.2) with ⟨hx', hy', hθ'⟩
    have hdx := abs_sub_lt_of_shift_unitCellIdx_eq hM hx hx' hgrid (Prod.ext_iff.mp heq).1
    have hdy := abs_sub_lt_of_shift_unitCellIdx_eq hM hy hy' hgrid (Prod.ext_iff.mp heq).2
    have hθ_abs : |ω'.1.2| ≤ 1 := abs_le.mpr hθ'
    have hvd_lt : vertDist ω.1 ω'.1 < δ := by
      calc vertDist ω.1 ω'.1
          = |(ω.1.1 1 - ω'.1.1 1) - ω'.1.2 * (ω.1.1 0 - ω'.1.1 0)| := rfl
        _ ≤ |ω.1.1 1 - ω'.1.1 1| + |ω'.1.2 * (ω.1.1 0 - ω'.1.1 0)| := abs_sub _ _
        _ = |ω.1.1 1 - ω'.1.1 1| + |ω'.1.2| * |ω.1.1 0 - ω'.1.1 0| := by rw [abs_mul]
        _ ≤ |ω.1.1 1 - ω'.1.1 1| + 1 * |ω.1.1 0 - ω'.1.1 0| := by
            gcongr
        _ < δ / 2 + 1 * (δ / 2) := by linarith
        _ = δ := by ring
    exact hvd_lt.not_ge (hsep ω.1 ω.2 ω'.1 ω'.2 hne_val)
  have hcard := Fintype.card_le_of_injective g hg
  simpa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using hcard

/-- For $\delta > 0$, the supremum `Papers.arxiv_2511_10509.maxConfigCard δ` is attained in
`Papers.arxiv_2511_10509.configCardSet δ`. -/
theorem maxConfigCard_mem_configCardSet {δ : ℝ} (hδ : 0 < δ) :
    maxConfigCard δ ∈ configCardSet δ :=
  Nat.sSup_mem ⟨1, one_mem_configCardSet δ⟩ (bddAbove_configCardSet hδ)

/-- For $\delta > 0$, there exists a $\delta$-separated finite configuration $X \subseteq \Omega$
of exact cardinality `Papers.arxiv_2511_10509.maxConfigCard δ`. -/
theorem exists_config_card_eq_maxConfigCard {δ : ℝ} (hδ : 0 < δ) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ),
      (X : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ⊆ configSpace ∧
        IsVertSeparated δ X ∧ X.card = maxConfigCard δ :=
  maxConfigCard_mem_configCardSet hδ

/-- Every $\delta$-separated finite configuration $X \subseteq \Omega$ with $\delta > 0$ has
cardinality at most `Papers.arxiv_2511_10509.maxConfigCard δ`. -/
theorem le_maxConfigCard {δ : ℝ} {X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)} (hδ : 0 < δ)
    (hX : (X : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ⊆ configSpace) (hsep : IsVertSeparated δ X) :
    X.card ≤ maxConfigCard δ :=
  le_csSup (bddAbove_configCardSet hδ) ⟨X, hX, hsep, rfl⟩

/-- For every $\delta > 0$, `Papers.arxiv_2511_10509.maxConfigCard δ` is at least $1$. -/
theorem one_le_maxConfigCard {δ : ℝ} (hδ : 0 < δ) : 1 ≤ maxConfigCard δ :=
  le_csSup (bddAbove_configCardSet hδ) (one_mem_configCardSet δ)

/-- For every $0 < \delta \le 4$, `Papers.arxiv_2511_10509.maxConfigCard δ` is at least $2$. -/
theorem two_le_maxConfigCard {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 4) : 2 ≤ maxConfigCard δ :=
  le_csSup (bddAbove_configCardSet hδ) (two_mem_configCardSet hδ4)

/-- For $\delta > 4$, no two points in $\Omega$ can be $\delta$-separated, so
`Papers.arxiv_2511_10509.maxConfigCard δ = 1`. -/
theorem maxConfigCard_eq_one_of_four_lt {δ : ℝ} (hδ : 4 < δ) : maxConfigCard δ = 1 := by
  have hδ_pos : 0 < δ := by linarith
  obtain ⟨X, hX, hsep, hcard⟩ := exists_config_card_eq_maxConfigCard hδ_pos
  have hle : X.card ≤ 1 := by
    by_contra! hgt
    obtain ⟨ω, hω, ω', hω', hne⟩ := Finset.one_lt_card.mp hgt
    have h1 : δ ≤ vertDist ω ω' := hsep ω hω ω' hω' hne
    have h2 : vertDist ω ω' ≤ 4 := vertDist_le_four (hX hω) (hX hω')
    linarith
  exact le_antisymm (hcard ▸ hle) (one_le_maxConfigCard hδ_pos)

/-- `Papers.arxiv_2511_10509.maxConfigCard` is antitone on $(0, \infty)$. -/
theorem maxConfigCard_anti {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (h : δ₁ ≤ δ₂) :
    maxConfigCard δ₂ ≤ maxConfigCard δ₁ := by
  obtain ⟨X, hX, hsep, hcard⟩ := exists_config_card_eq_maxConfigCard (hδ₁.trans_le h)
  exact hcard ▸ le_maxConfigCard hδ₁ hX (hsep.mono h)

/-! ### Affine shear-rescaling map $\psi^{(w)}_{p_0, \theta_0}$ -/

/-- Planar component $\psi^{(w)}_{p_0, \theta_0}(x, y) = (x_0 + w x, y_0 + w \theta_0 x + w^2 y)$
of the inclined $w \times w^2$ affine shear-rescaling centered at $\omega_0 = (p_0, \theta_0)$. -/
@[expose] noncomputable def shearRescalePlane (w : ℝ) (ω₀ : EuclideanSpace ℝ (Fin 2) × ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (ω₀.1 0 + w * p 0) (ω₀.1 1 + w * ω₀.2 * p 0 + w ^ 2 * p 1)

/-- Definitional expansion of `Papers.arxiv_2511_10509.shearRescalePlane`. -/
theorem shearRescalePlane_def (w : ℝ) (ω₀ : EuclideanSpace ℝ (Fin 2) × ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    shearRescalePlane w ω₀ p =
      planarPoint (ω₀.1 0 + w * p 0) (ω₀.1 1 + w * ω₀.2 * p 0 + w ^ 2 * p 1) := rfl

@[simp, grind =]
theorem shearRescalePlane_zero (w : ℝ) (ω₀ : EuclideanSpace ℝ (Fin 2) × ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    shearRescalePlane w ω₀ p 0 = ω₀.1 0 + w * p 0 := by
  rw [shearRescalePlane_def, planarPoint_apply_zero]

@[simp, grind =]
theorem shearRescalePlane_one (w : ℝ) (ω₀ : EuclideanSpace ℝ (Fin 2) × ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    shearRescalePlane w ω₀ p 1 = ω₀.1 1 + w * ω₀.2 * p 0 + w ^ 2 * p 1 := by
  rw [shearRescalePlane_def, planarPoint_apply_one]

/-- Full affine shear-rescaling map
$\psi^{(w)}_{p_0, \theta_0}(x, y, \theta) =
(x_0 + w x, y_0 + w \theta_0 x + w^2 y, \theta_0 + w \theta)$
on point-slope space `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
@[expose] noncomputable def shearRescale (w : ℝ) (ω₀ ω : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (shearRescalePlane w ω₀ ω.1, ω₀.2 + w * ω.2)

/-- Definitional expansion of `Papers.arxiv_2511_10509.shearRescale`. -/
theorem shearRescale_def (w : ℝ) (ω₀ ω : EuclideanSpace ℝ (Fin 2) × ℝ) :
    shearRescale w ω₀ ω = (shearRescalePlane w ω₀ ω.1, ω₀.2 + w * ω.2) := rfl

@[simp, grind =]
theorem shearRescale_fst (w : ℝ) (ω₀ ω : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (shearRescale w ω₀ ω).1 = shearRescalePlane w ω₀ ω.1 := rfl

@[simp, grind =]
theorem shearRescale_snd (w : ℝ) (ω₀ ω : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (shearRescale w ω₀ ω).2 = ω₀.2 + w * ω.2 := rfl

/-- For $w \neq 0$, the affine shear-rescaling `Papers.arxiv_2511_10509.shearRescale w ω₀` is
injective. -/
theorem shearRescale_injective {w : ℝ} (hw : w ≠ 0) (ω₀ : EuclideanSpace ℝ (Fin 2) × ℝ) :
    Function.Injective (shearRescale w ω₀) := by
  intro ω ω' h
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hθ : ω.2 = ω'.2 := by
    have hs := congrArg Prod.snd h
    simp only [shearRescale_snd, add_right_inj] at hs
    exact mul_left_cancel₀ hw hs
  have hx : ω.1 0 = ω'.1 0 := by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 0) h
    simp only [shearRescale_fst, shearRescalePlane_zero, add_right_inj] at h0
    exact mul_left_cancel₀ hw h0
  have hy : ω.1 1 = ω'.1 1 := by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 1) h
    simp only [shearRescale_fst, shearRescalePlane_one, hx, add_right_inj] at h1
    exact mul_left_cancel₀ hw2 h1
  apply Prod.ext
  · ext i
    fin_cases i
    · exact hx
    · exact hy
  · exact hθ

/-- When $0 \le w \le 1 / 2$ and $|x_0|, |y_0|, |\theta_0| \le 1 / 2$, the shear-rescaling map
`Papers.arxiv_2511_10509.shearRescale w ω₀` maps `Papers.arxiv_2511_10509.configSpace` into
itself. -/
theorem shearRescale_mem_configSpace {w : ℝ} {ω₀ ω : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2)
    (hx₀ : |ω₀.1 0| ≤ 1 / 2) (hy₀ : |ω₀.1 1| ≤ 1 / 2) (hθ₀ : |ω₀.2| ≤ 1 / 2)
    (hω : ω ∈ configSpace) :
    shearRescale w ω₀ ω ∈ configSpace := by
  rcases abs_le.mp hx₀ with ⟨hx0_lo, hx0_hi⟩
  rcases abs_le.mp hy₀ with ⟨hy0_lo, hy0_hi⟩
  rcases abs_le.mp hθ₀ with ⟨hθ0_lo, hθ0_hi⟩
  rcases mem_configSpace_iff.mp hω with ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩, ⟨hθ_lo, hθ_hi⟩⟩
  have hwθ : -(1 / 4) ≤ w * ω₀.2 ∧ w * ω₀.2 ≤ 1 / 4 := by constructor <;> nlinarith
  have hw2 : 0 ≤ w ^ 2 ∧ w ^ 2 ≤ 1 / 4 := by constructor <;> nlinarith
  rw [mem_configSpace_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [shearRescale_fst, shearRescale_snd,
      shearRescalePlane_zero, shearRescalePlane_one] <;>
    nlinarith

/-- Exact $w^2$-scaling of vertical distance under `Papers.arxiv_2511_10509.shearRescale`:
$d(\psi(\omega), \psi(\omega')) = w^2 d(\omega, \omega')$. -/
@[simp, grind =]
theorem vertDist_shearRescale (w : ℝ) (ω₀ ω ω' : EuclideanSpace ℝ (Fin 2) × ℝ) :
    vertDist (shearRescale w ω₀ ω) (shearRescale w ω₀ ω') = w ^ 2 * vertDist ω ω' := by
  simp only [vertDist_def, shearRescale_fst, shearRescale_snd, shearRescalePlane_zero,
    shearRescalePlane_one]
  have halg : ω₀.1 1 + w * ω₀.2 * ω.1 0 + w ^ 2 * ω.1 1 -
      (ω₀.1 1 + w * ω₀.2 * ω'.1 0 + w ^ 2 * ω'.1 1) -
      (ω₀.2 + w * ω'.2) * (ω₀.1 0 + w * ω.1 0 - (ω₀.1 0 + w * ω'.1 0)) =
      w ^ 2 * (ω.1 1 - ω'.1 1 - ω'.2 * (ω.1 0 - ω'.1 0)) := by ring
  rw [halg, abs_mul, abs_of_nonneg (sq_nonneg w)]

/-- Image of a $\delta$-vertically separated finite configuration under
`Papers.arxiv_2511_10509.shearRescale w ω₀` is $(w^2 \delta)$-vertically separated. -/
theorem isVertSeparated_image_shearRescale {w δ : ℝ} {ω₀ : EuclideanSpace ℝ (Fin 2) × ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)} (hsep : IsVertSeparated δ X) :
    IsVertSeparated (w ^ 2 * δ) (X.image (shearRescale w ω₀)) := by
  rw [isVertSeparated_iff]
  intro z hz z' hz' hne
  rcases Finset.mem_image.mp hz with ⟨ω, hω, rfl⟩
  rcases Finset.mem_image.mp hz' with ⟨ω', hω', rfl⟩
  have hω_ne : ω ≠ ω' := by
    rintro rfl
    exact hne rfl
  rw [vertDist_shearRescale]
  exact mul_le_mul_of_nonneg_left (hsep ω hω ω' hω' hω_ne) (sq_nonneg w)

/-- For $w > 0$ and $|X| \ge 2$, minimal vertical distance scales by $w^2$ under
`Papers.arxiv_2511_10509.shearRescale w ω₀`: $d(\psi(X)) = w^2 d(X)$. -/
theorem minVertDist_image_shearRescale {w : ℝ} (hw : 0 < w) (ω₀ : EuclideanSpace ℝ (Fin 2) × ℝ)
    {X : Finset (EuclideanSpace ℝ (Fin 2) × ℝ)} (hX : 2 ≤ X.card) :
    minVertDist (X.image (shearRescale w ω₀)) = w ^ 2 * minVertDist X := by
  have hinj := shearRescale_injective hw.ne' ω₀
  have hX' : 2 ≤ (X.image (shearRescale w ω₀)).card := by
    rw [Finset.card_image_of_injective X hinj]
    exact hX
  apply le_antisymm
  · have hw2 : 0 < w ^ 2 := pow_pos hw 2
    rw [← div_le_iff₀' hw2, le_minVertDist_iff hX]
    intro ω hω ω' hω' hne
    have himg := (le_minVertDist_iff hX' (minVertDist (X.image (shearRescale w ω₀)))).mp le_rfl
      (shearRescale w ω₀ ω) (Finset.mem_image_of_mem _ hω)
      (shearRescale w ω₀ ω') (Finset.mem_image_of_mem _ hω')
      (fun h ↦ hne (hinj h))
    rw [vertDist_shearRescale] at himg
    rwa [div_le_iff₀' hw2]
  · rw [le_minVertDist_iff hX']
    exact isVertSeparated_image_shearRescale ((le_minVertDist_iff hX (minVertDist X)).mp le_rfl)

end Papers.arxiv_2511_10509

end
