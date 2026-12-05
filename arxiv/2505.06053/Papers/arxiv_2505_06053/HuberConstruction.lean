module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06053.ZeroRespecting

/-!
# Repaired Hard-Instance Parameters and Convex Huber Construction

Formalization of the repaired minimax lower-bound instance parameters (`m = ⌊3 δ T⌋`,
`d = 10 T`, `K = ⌈d δ⌉`, `C = M / 2`, `μ = M / (R √m)`) and convex Huber-smoothed worst-case
objective from Section 3.1 and Appendix E of `arXiv:2505.06053v1`, all inside
`namespace Papers.arxiv_2505_06053` under standard Lean axioms:

1. **Hard-instance parameters (`HardInstanceParams`)**: `lowerBoundActiveCoords`,
   `lowerBoundDim`, `lowerBoundK`, `lowerBoundC`, `lowerBoundMu`, and regime bounds for
   $\delta \in (0, 3/10]$ and $T \ge \delta^{-2}$.
2. **Convex Huber radial construction (`HuberConstruction`)**: `huberRadial`,
   `activePrefixCoords`, `maxActiveCoordIdx`, `huberMaxFun`, `huberMaxSubgrad`, `huberMinPoint`,
   global convexity (`huberMax_isConvexSubgradOracle`), $M$-boundedness
   (`huberMax_hasBoundedSubgradOracle`), global minimality (`huberMaxFun_huberMinPoint`,
   `huberMax_ge_min`), support-based gap lower bound (`huberMax_sub_min_ge_of_prog_lt_of_le`), and
   unit-step progression (`coordSupportProg_huberMaxSubgrad_le`).
3. **Instantiated objective and constraint (`HuberInstance`)**: `huberInstanceFun`,
   `huberInstanceSubgrad`, `huberInstanceMin`, and `huberInstanceConstr`.

## Formalization Notes
Repairs the non-convex Huber branch, `C > M` scaling, and `d < T` dimension choice in the
Appendix E draft; see `README.md#formalization-notes`.
-/

public section

open Finset BigOperators
open scoped InnerProductSpace

namespace Papers.arxiv_2505_06053

/-! ### 1. Hard-instance parameters -/

section HardInstanceParams

/-- Number of active coordinates $m = \lfloor 3 \delta T \rfloor$ for the lower-bound instance. -/
noncomputable def lowerBoundActiveCoords (δ : ℝ) (T : ℕ) : ℕ :=
  Nat.floor (3 * δ * (T : ℝ))

/-- Definitional unfolding of `lowerBoundActiveCoords`. -/
theorem lowerBoundActiveCoords_def (δ : ℝ) (T : ℕ) :
    lowerBoundActiveCoords δ T = Nat.floor (3 * δ * (T : ℝ)) := by
  unfold lowerBoundActiveCoords; rfl

/-- Ambient dimension $d = 10 T$ for the unidirectional lower-bound construction. -/
def lowerBoundDim (T : ℕ) : ℕ := 10 * T

/-- Definitional unfolding of `lowerBoundDim`. -/
theorem lowerBoundDim_def (T : ℕ) : lowerBoundDim T = 10 * T := by unfold lowerBoundDim; rfl

/-- Sparsification level $K = \lceil d \delta \rceil = \lceil 10 T \delta \rceil$. -/
noncomputable def lowerBoundK (δ : ℝ) (T : ℕ) : ℕ :=
  Nat.ceil ((lowerBoundDim T : ℝ) * δ)

/-- Definitional unfolding of `lowerBoundK`. -/
theorem lowerBoundK_def (δ : ℝ) (T : ℕ) :
    lowerBoundK δ T = Nat.ceil ((lowerBoundDim T : ℝ) * δ) := by unfold lowerBoundK; rfl

/-- Slope parameter $C = M / 2$ of the Huber lower-bound objective. -/
noncomputable def lowerBoundC (M : ℝ) : ℝ := M / 2

/-- Definitional unfolding of `lowerBoundC`. -/
theorem lowerBoundC_def (M : ℝ) : lowerBoundC M = M / 2 := by unfold lowerBoundC; rfl

/-- Quadratic curvature parameter $\mu = M / (R \sqrt{m})$ of the Huber lower-bound objective. -/
noncomputable def lowerBoundMu (R M : ℝ) (m : ℕ) : ℝ :=
  M / (R * Real.sqrt (m : ℝ))

/-- Definitional unfolding of `lowerBoundMu`. -/
theorem lowerBoundMu_def (R M : ℝ) (m : ℕ) :
    lowerBoundMu R M m = M / (R * Real.sqrt (m : ℝ)) := by unfold lowerBoundMu; rfl

/-- Under `δ ∈ (0, 3 / 10]` and `δ⁻¹ ^ 2 ≤ T`, we have `12 ≤ T`. -/
theorem twelve_le_of_mem_Ioc_inv_sq_le {δ : ℝ} {T : ℕ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (3 / 10))
    (hT : δ⁻¹ ^ 2 ≤ (T : ℝ)) : 12 ≤ T := by
  have hinv : (10 : ℝ) / 3 ≤ δ⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hδ.1]; nlinarith [hδ.2]
  have hTgt : (11 : ℝ) < (T : ℝ) := by nlinarith [hinv, hT]
  by_contra hle; have hleR : (T : ℝ) ≤ 11 := by exact_mod_cast (show T ≤ 11 by omega)
  linarith

/-- Under `δ ∈ (0, 3 / 10]` and `δ⁻¹ ^ 2 ≤ T`, we have `10 / 3 ≤ δ * T`. -/
theorem ten_thirds_le_mul_of_mem_Ioc_inv_sq_le {δ : ℝ} {T : ℕ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (3 / 10)) (hT : δ⁻¹ ^ 2 ≤ (T : ℝ)) :
    (10 : ℝ) / 3 ≤ δ * (T : ℝ) := by
  have hinv : (10 : ℝ) / 3 ≤ δ⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hδ.1]; nlinarith [hδ.2]
  have hmul : δ * δ⁻¹ ^ 2 ≤ δ * (T : ℝ) := mul_le_mul_of_nonneg_left hT hδ.1.le
  have hid : δ * δ⁻¹ ^ 2 = δ⁻¹ := by field_simp [hδ.1.ne']
  linarith

/-- Under `δ ∈ (0, 3 / 10]` and `δ⁻¹ ^ 2 ≤ T`, `9 ≤ lowerBoundActiveCoords δ T`. -/
theorem nine_le_lowerBoundActiveCoords {δ : ℝ} {T : ℕ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (3 / 10))
    (hT : δ⁻¹ ^ 2 ≤ (T : ℝ)) : 9 ≤ lowerBoundActiveCoords δ T :=
  Nat.le_floor (by have h := ten_thirds_le_mul_of_mem_Ioc_inv_sq_le hδ hT; norm_num; linarith)

/-- `lowerBoundActiveCoords δ T` is bounded above in `ℝ` by `3 * δ * T` when `0 < δ`. -/
theorem lowerBoundActiveCoords_le_real {δ : ℝ} (hδ : 0 ≤ δ) (T : ℕ) :
    (lowerBoundActiveCoords δ T : ℝ) ≤ 3 * δ * (T : ℝ) :=
  Nat.floor_le (by positivity)

/-- Under `δ ∈ (0, 3 / 10]` and `δ⁻¹ ^ 2 ≤ T`, `lowerBoundActiveCoords δ T < T`. -/
theorem lowerBoundActiveCoords_lt {δ : ℝ} {T : ℕ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (3 / 10))
    (hT : δ⁻¹ ^ 2 ≤ (T : ℝ)) : lowerBoundActiveCoords δ T < T := by
  have h12 : 12 ≤ T := twelve_le_of_mem_Ioc_inv_sq_le hδ hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
  have hm := lowerBoundActiveCoords_le_real hδ.1.le T
  exact Nat.cast_lt.mp
    (show (lowerBoundActiveCoords δ T : ℝ) < (T : ℝ) by nlinarith [hδ.2, hTpos])

/-- `T ≤ lowerBoundDim T`. -/
theorem le_lowerBoundDim (T : ℕ) : T ≤ lowerBoundDim T := by rw [lowerBoundDim_def]; omega

/-- Under `δ ∈ (0, 3 / 10]` and `δ⁻¹ ^ 2 ≤ T`, `0 < lowerBoundDim T`. -/
theorem lowerBoundDim_pos {δ : ℝ} {T : ℕ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (3 / 10))
    (hT : δ⁻¹ ^ 2 ≤ (T : ℝ)) : 0 < lowerBoundDim T :=
  lt_of_lt_of_le (lt_of_lt_of_le (by omega) (twelve_le_of_mem_Ioc_inv_sq_le hδ hT))
    (le_lowerBoundDim T)

/-- Under `δ ∈ (0, 3 / 10]` and `δ⁻¹ ^ 2 ≤ T`, `lowerBoundActiveCoords δ T < lowerBoundDim T`. -/
theorem lowerBoundActiveCoords_lt_lowerBoundDim {δ : ℝ} {T : ℕ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (3 / 10)) (hT : δ⁻¹ ^ 2 ≤ (T : ℝ)) :
    lowerBoundActiveCoords δ T < lowerBoundDim T :=
  lt_of_lt_of_le (lowerBoundActiveCoords_lt hδ hT) (le_lowerBoundDim T)

/-- Under `δ ∈ (0, 3 / 10]` and `δ⁻¹ ^ 2 ≤ T`, `1 ≤ lowerBoundK δ T`. -/
theorem one_le_lowerBoundK {δ : ℝ} {T : ℕ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (3 / 10))
    (hT : δ⁻¹ ^ 2 ≤ (T : ℝ)) : 1 ≤ lowerBoundK δ T := by
  have hd : 0 < lowerBoundDim T := lowerBoundDim_pos hδ hT
  exact Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hd) hδ.1)

/-- Under `δ ∈ (0, 3 / 10]` and `δ⁻¹ ^ 2 ≤ T`, `lowerBoundK δ T ≤ lowerBoundDim T`. -/
theorem lowerBoundK_le_lowerBoundDim {δ : ℝ} {T : ℕ} (hδ : δ ∈ Set.Ioc (0 : ℝ) (3 / 10)) :
    lowerBoundK δ T ≤ lowerBoundDim T :=
  Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (lowerBoundDim T), hδ.2])

/-- Lower bound `δ ≤ lowerBoundK δ T / lowerBoundDim T`. -/
theorem le_lowerBoundK_div_lowerBoundDim {δ : ℝ} {T : ℕ} (hT : 0 < T) :
    δ ≤ (lowerBoundK δ T : ℝ) / (lowerBoundDim T : ℝ) := by
  have hd : (0 : ℝ) < (lowerBoundDim T : ℝ) := by rw [lowerBoundDim_def]; positivity
  rw [le_div_iff₀ hd, lowerBoundK_def, mul_comm]; exact Nat.le_ceil _

/-- Upper bound `lowerBoundK δ T / lowerBoundDim T ≤ δ + (10 * T)⁻¹`. -/
theorem lowerBoundK_div_lowerBoundDim_le {δ : ℝ} (hδ : 0 ≤ δ) {T : ℕ} (hT : 0 < T) :
    (lowerBoundK δ T : ℝ) / (lowerBoundDim T : ℝ) ≤ δ + (10 * (T : ℝ))⁻¹ := by
  have hd_pos : (0 : ℝ) < (lowerBoundDim T : ℝ) := by rw [lowerBoundDim_def]; positivity
  have hceil : (lowerBoundK δ T : ℝ) < (lowerBoundDim T : ℝ) * δ + 1 := by
    rw [lowerBoundK_def]; exact Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) hδ)
  have hd_eq : (lowerBoundDim T : ℝ) = 10 * (T : ℝ) := by rw [lowerBoundDim_def]; push_cast; rfl
  rw [div_le_iff₀ hd_pos]
  exact hceil.le.trans_eq (by rw [hd_eq]; field_simp)

end HardInstanceParams

/-! ### 2. Convex Huber radial construction -/

section HuberConstruction

/-- Convex Huber radial function on `ℝ`:
`huberRadial R μ r = (μ / 2) * r ^ 2` for `r ≤ R / 2` and
`(μ * R / 2) * r - μ * R ^ 2 / 8` for `r > R / 2`. -/
noncomputable def huberRadial (R μ r : ℝ) : ℝ :=
  if r ≤ R / 2 then (μ / 2) * r ^ 2 else (μ * R / 2) * r - μ * R ^ 2 / 8

/-- Definitional unfolding of `huberRadial`. -/
theorem huberRadial_def (R μ r : ℝ) :
    huberRadial R μ r =
      if r ≤ R / 2 then (μ / 2) * r ^ 2 else (μ * R / 2) * r - μ * R ^ 2 / 8 := by
  unfold huberRadial; rfl

/-- Nonnegativity of `huberRadial R μ r` for `0 < R` and `0 ≤ μ`. -/
theorem huberRadial_nonneg {R μ r : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ) :
    0 ≤ huberRadial R μ r := by
  rw [huberRadial_def]; split_ifs with h
  · positivity
  · have hlt : R / 2 < r := not_le.mp h
    have hprod : 0 ≤ μ * R * (4 * r - R) / 8 :=
      div_nonneg (mul_nonneg (mul_nonneg hμ hR.le) (by linarith)) (by norm_num)
    linarith

/-- One-dimensional convexity inequality for `huberRadial` on `ℝ`. -/
theorem huberRadial_subgrad_ineq {R μ r s : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ) :
    huberRadial R μ r + (if r ≤ R / 2 then μ else μ * R / (2 * r)) * r * (s - r) ≤
      huberRadial R μ s := by
  rw [huberRadial_def, huberRadial_def]; split_ifs with h1 h2
  · have hsq : 0 ≤ (μ / 2) * (s - r) ^ 2 := by positivity
    linarith
  · have hgt : R / 2 < s := not_le.mp h2
    have hprod : 0 ≤ (μ / 2) * (R / 2 - r) * (2 * s - R / 2 - r) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    linarith
  · have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) (not_le.mp h1).le
    rw [show μ * R / (2 * r) * r = μ * R / 2 by field_simp [hr_pos.ne']]
    have hsq : 0 ≤ (μ / 2) * (s - R / 2) ^ 2 := by positivity
    linarith
  · have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) (not_le.mp h1).le
    rw [show μ * R / (2 * r) * r = μ * R / 2 by field_simp [hr_pos.ne']]; linarith

/-- Global subgradient inequality for `x ↦ huberRadial R μ ‖x‖` on any inner product space. -/
theorem huberRadial_norm_subgrad_ineq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R μ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ) (x y : E) :
    huberRadial R μ ‖x‖ +
        ⟪(if ‖x‖ ≤ R / 2 then μ else μ * R / (2 * ‖x‖)) • x, y - x⟫_ℝ ≤
      huberRadial R μ ‖y‖ := by
  set α : ℝ := if ‖x‖ ≤ R / 2 then μ else μ * R / (2 * ‖x‖)
  have hα : 0 ≤ α := by
    dsimp [α]; split_ifs
    · exact hμ
    · exact div_nonneg (mul_nonneg hμ hR.le) (mul_nonneg zero_le_two (norm_nonneg x))
  have hcs : ⟪x, y - x⟫_ℝ ≤ ‖x‖ * (‖y‖ - ‖x‖) := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; nlinarith [real_inner_le_norm x y]
  have hinner : ⟪α • x, y - x⟫_ℝ ≤ α * ‖x‖ * (‖y‖ - ‖x‖) := by
    rw [real_inner_smul_left]; exact (mul_le_mul_of_nonneg_left hcs hα).trans_eq (by ring)
  exact (add_le_add_right hinner _).trans (huberRadial_subgrad_ineq hR hμ)

/-- Active coordinate prefix `{j : Fin d | j.1 < m}` used in the Huber lower-bound objective. -/
def activePrefixCoords (m d : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun j : Fin d ↦ j.1 < m

/-- Definitional unfolding of `activePrefixCoords`. -/
theorem activePrefixCoords_def (m d : ℕ) :
    activePrefixCoords m d = Finset.univ.filter fun j : Fin d ↦ j.1 < m := by
  unfold activePrefixCoords; rfl

@[simp, grind =] theorem mem_activePrefixCoords_iff {m d : ℕ} {j : Fin d} :
    j ∈ activePrefixCoords m d ↔ j.1 < m := by
  simp [activePrefixCoords_def]

/-- When `0 < m` and `0 < d`, `activePrefixCoords m d` is nonempty. -/
theorem activePrefixCoords_nonempty {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    (activePrefixCoords m d).Nonempty :=
  ⟨⟨0, hd⟩, mem_activePrefixCoords_iff.mpr hm⟩

/-- When `m ≤ d`, `#(activePrefixCoords m d) = m`. -/
theorem card_activePrefixCoords_of_le {m d : ℕ} (hmd : m ≤ d) :
    #(activePrefixCoords m d) = m := by
  let f : Fin m → Fin d := Fin.castLE hmd
  have hbij : Finset.image f Finset.univ = activePrefixCoords m d := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_activePrefixCoords_iff]
    refine ⟨?_, fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩⟩
    rintro ⟨i, rfl⟩
    exact i.isLt
  rw [← hbij, Finset.card_image_of_injective Finset.univ (Fin.castLE_injective hmd),
    Finset.card_univ, Fintype.card_fin]

/-- Least active coordinate index in `activePrefixCoords m d` attaining the maximum coordinate. -/
noncomputable def maxActiveCoordIdx (m d : ℕ) (hne : (activePrefixCoords m d).Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d :=
  let s := (activePrefixCoords m d).filter fun j ↦
    x j = (activePrefixCoords m d).sup' hne (fun i ↦ x i)
  s.min' (by
    obtain ⟨j, hj, hxj⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ x i)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hxj.symm⟩⟩)

/-- `maxActiveCoordIdx` belongs to `activePrefixCoords m d`. -/
theorem maxActiveCoordIdx_mem (m d : ℕ) (hne : (activePrefixCoords m d).Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : maxActiveCoordIdx m d hne x ∈ activePrefixCoords m d := by
  unfold maxActiveCoordIdx
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- `x (maxActiveCoordIdx m d hne x)` equals the supremum over `activePrefixCoords m d`. -/
theorem apply_maxActiveCoordIdx (m d : ℕ) (hne : (activePrefixCoords m d).Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    x (maxActiveCoordIdx m d hne x) = (activePrefixCoords m d).sup' hne (fun i ↦ x i) := by
  unfold maxActiveCoordIdx
  let s : Finset (Fin d) := (activePrefixCoords m d).filter fun j ↦
    x j = (activePrefixCoords m d).sup' hne (fun i ↦ x i)
  have hs : s.Nonempty := by
    obtain ⟨j, hj, hxj⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ x i)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hxj.symm⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem s hs)).2

/-- Any active coordinate `j` satisfies `x j ≤ x (maxActiveCoordIdx m d hne x)`. -/
theorem le_apply_maxActiveCoordIdx (m d : ℕ) (hne : (activePrefixCoords m d).Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) {j : Fin d} (hj : j ∈ activePrefixCoords m d) :
    x j ≤ x (maxActiveCoordIdx m d hne x) := by
  rw [apply_maxActiveCoordIdx]
  exact Finset.le_sup' (fun i ↦ x i) hj

/-- `maxActiveCoordIdx` is the least index in `activePrefixCoords m d` attaining the maximum. -/
theorem maxActiveCoordIdx_le_of_eq (m d : ℕ) (hne : (activePrefixCoords m d).Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) {j : Fin d} (hj : j ∈ activePrefixCoords m d)
    (heq : x j = x (maxActiveCoordIdx m d hne x)) :
    maxActiveCoordIdx m d hne x ≤ j := by
  unfold maxActiveCoordIdx
  refine Finset.min'_le _ j ?_
  rw [Finset.mem_filter, ← apply_maxActiveCoordIdx m d hne x]
  exact ⟨hj, heq⟩

/-- Convex Huber lower-bound objective
$f(x) = C \max_{j < m} x_j + \mathrm{huberRadial}_{R,\mu}(\|x\|_2)$ on `EuclideanSpace ℝ (Fin d)`.
-/
noncomputable def huberMaxFun (R C μ : ℝ) (m d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  C * (if hne : (activePrefixCoords m d).Nonempty then
    (activePrefixCoords m d).sup' hne (fun i ↦ x i) else 0) + huberRadial R μ ‖x‖

/-- Definitional unfolding of `huberMaxFun`. -/
theorem huberMaxFun_def (R C μ : ℝ) (m d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    huberMaxFun R C μ m d x =
      C * (if hne : (activePrefixCoords m d).Nonempty then
        (activePrefixCoords m d).sup' hne (fun i ↦ x i) else 0) + huberRadial R μ ‖x‖ := by
  unfold huberMaxFun; rfl

/-- Evaluation lemma for `huberMaxFun` when `activePrefixCoords m d` is nonempty. -/
theorem huberMaxFun_eq (R C μ : ℝ) {m d : ℕ} (hne : (activePrefixCoords m d).Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    huberMaxFun R C μ m d x =
      C * (activePrefixCoords m d).sup' hne (fun i ↦ x i) + huberRadial R μ ‖x‖ := by
  simp [huberMaxFun_def, hne]

/-- Subgradient oracle for `huberMaxFun` selecting the least maximizing active index `k`. -/
noncomputable def huberMaxSubgrad (R C μ : ℝ) (m d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (if hne : (activePrefixCoords m d).Nonempty then
    C • EuclideanSpace.single (maxActiveCoordIdx m d hne x) 1 else 0) +
    (if ‖x‖ ≤ R / 2 then μ else μ * R / (2 * ‖x‖)) • x

/-- Definitional unfolding of `huberMaxSubgrad`. -/
theorem huberMaxSubgrad_def (R C μ : ℝ) (m d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    huberMaxSubgrad R C μ m d x =
      (if hne : (activePrefixCoords m d).Nonempty then
        C • EuclideanSpace.single (maxActiveCoordIdx m d hne x) 1 else 0) +
        (if ‖x‖ ≤ R / 2 then μ else μ * R / (2 * ‖x‖)) • x := by
  unfold huberMaxSubgrad; rfl

/-- Evaluation lemma for `huberMaxSubgrad` when `activePrefixCoords m d` is nonempty. -/
theorem huberMaxSubgrad_eq (R C μ : ℝ) {m d : ℕ} (hne : (activePrefixCoords m d).Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    huberMaxSubgrad R C μ m d x =
      C • EuclideanSpace.single (maxActiveCoordIdx m d hne x) 1 +
        (if ‖x‖ ≤ R / 2 then μ else μ * R / (2 * ‖x‖)) • x := by
  simp [huberMaxSubgrad_def, hne]

/-- `huberMaxSubgrad` is a valid global convex subgradient oracle for `huberMaxFun`. -/
theorem huberMax_isConvexSubgradOracle {R C μ : ℝ} {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hR : 0 < R) (hC : 0 ≤ C) (hμ : 0 ≤ μ) :
    IsConvexSubgradOracle (huberMaxFun R C μ m d) (huberMaxSubgrad R C μ m d) := by
  have hne := activePrefixCoords_nonempty hm hd
  intro x y
  rw [huberMaxFun_eq R C μ hne x, huberMaxFun_eq R C μ hne y, huberMaxSubgrad_eq R C μ hne x,
    inner_add_left]
  set k := maxActiveCoordIdx m d hne x
  have hmax_part :
      C * (activePrefixCoords m d).sup' hne (fun i ↦ x i) +
          ⟪C • EuclideanSpace.single k 1, y - x⟫_ℝ ≤
        C * (activePrefixCoords m d).sup' hne (fun i ↦ y i) := by
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left, PiLp.sub_apply,
      conj_trivial, one_mul, ← apply_maxActiveCoordIdx m d hne x]
    have hid : C * x k + C * (y k - x k) = C * y k := by ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun i ↦ y i) (maxActiveCoordIdx_mem m d hne x)) hC
  have hrad_part := huberRadial_norm_subgrad_ineq hR hμ x y
  linarith

/-- For `9 ≤ m`, `0 < d`, `0 < R`, `0 < M`, `huberMaxSubgrad` is `M`-bounded globally. -/
theorem huberMax_hasBoundedSubgradOracle {R M : ℝ} {m d : ℕ} (hm : 9 ≤ m) (hd : 0 < d)
    (hR : 0 < R) (hM : 0 < M) :
    HasBoundedSubgradOracle M
      (huberMaxSubgrad R (lowerBoundC M) (lowerBoundMu R M m) m d) := by
  have hm_pos : 0 < m := lt_of_lt_of_le (by omega) hm
  have hne := activePrefixCoords_nonempty hm_pos hd
  have hsqrt3 : (3 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have hm9 : (9 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h9 : Real.sqrt 9 = (3 : ℝ) := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h9 ▸ Real.sqrt_le_sqrt hm9
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := by positivity
  intro x
  rw [huberMaxSubgrad_eq _ _ _ hne x]
  have h1 : ‖lowerBoundC M • EuclideanSpace.single (maxActiveCoordIdx m d hne x) (1 : ℝ)‖ =
      M / 2 := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, lowerBoundC_def,
      Real.norm_of_nonneg (by positivity)]
  have h2 :
      ‖(if ‖x‖ ≤ R / 2 then lowerBoundMu R M m
          else lowerBoundMu R M m * R / (2 * ‖x‖)) • x‖ ≤ M / 6 := by
    rw [lowerBoundMu_def, norm_smul]
    split_ifs with hx
    · rw [Real.norm_of_nonneg (by positivity)]
      calc
        M / (R * Real.sqrt (m : ℝ)) * ‖x‖ ≤ M / (R * Real.sqrt (m : ℝ)) * (R / 2) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
        _ = M / (2 * Real.sqrt (m : ℝ)) := by field_simp [hR.ne', hsqrt_pos.ne']
        _ ≤ M / (2 * 3) :=
          div_le_div_of_nonneg_left hM.le (by positivity) (by linarith)
        _ = M / 6 := by ring
    · have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) (not_le.mp hx).le
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        M / (R * Real.sqrt (m : ℝ)) * R / (2 * ‖x‖) * ‖x‖ =
            M / (2 * Real.sqrt (m : ℝ)) := by
          field_simp [hR.ne', hsqrt_pos.ne', hx_pos.ne']
        _ ≤ M / (2 * 3) :=
          div_le_div_of_nonneg_left hM.le (by positivity) (by linarith)
        _ = M / 6 := by ring
  calc
    ‖lowerBoundC M • EuclideanSpace.single (maxActiveCoordIdx m d hne x) (1 : ℝ) +
        (if ‖x‖ ≤ R / 2 then lowerBoundMu R M m
          else lowerBoundMu R M m * R / (2 * ‖x‖)) • x‖
      ≤ ‖lowerBoundC M • EuclideanSpace.single (maxActiveCoordIdx m d hne x) (1 : ℝ)‖ +
          ‖(if ‖x‖ ≤ R / 2 then lowerBoundMu R M m
            else lowerBoundMu R M m * R / (2 * ‖x‖)) • x‖ := norm_add_le _ _
    _ ≤ M / 2 + M / 6 := add_le_add h1.le h2
    _ ≤ M := by linarith

/-- Explicit global minimizer `xStar` of `huberMaxFun`:
$-R / (2 \sqrt{m})$ on coordinates `j < m` and `0` on `j ≥ m`. -/
noncomputable def huberMinPoint (R : ℝ) (m d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ if j.1 < m then -R / (2 * Real.sqrt (m : ℝ)) else 0)

/-- Definitional unfolding of `huberMinPoint`. -/
theorem huberMinPoint_def (R : ℝ) (m d : ℕ) :
    huberMinPoint R m d =
      WithLp.toLp 2 (fun j : Fin d ↦ if j.1 < m then -R / (2 * Real.sqrt (m : ℝ)) else 0) := by
  unfold huberMinPoint; rfl

@[simp, grind =] theorem huberMinPoint_apply (R : ℝ) (m d : ℕ) (j : Fin d) :
    huberMinPoint R m d j = if j.1 < m then -R / (2 * Real.sqrt (m : ℝ)) else 0 := by
  unfold huberMinPoint; rfl

/-- Euclidean norm of `huberMinPoint R m d` is `R / 2` when `0 < m ≤ d` and `0 < R`. -/
theorem norm_huberMinPoint {R : ℝ} {m d : ℕ} (hm : 0 < m) (hmd : m ≤ d) (hR : 0 < R) :
    ‖huberMinPoint R m d‖ = R / 2 := by
  have hsqrt_sq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsq : ‖huberMinPoint R m d‖ ^ 2 = (R / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin d, ‖huberMinPoint R m d j‖ ^ 2 =
        if j ∈ activePrefixCoords m d then (-R / (2 * Real.sqrt (m : ℝ))) ^ 2 else 0 := by
      intro j
      rw [Real.norm_eq_abs, sq_abs]
      by_cases hjm : j.1 < m <;> simp [huberMinPoint_apply, hjm]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, card_activePrefixCoords_of_le hmd, nsmul_eq_mul]
    rw [div_pow, neg_sq, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hsqrt_sq]
    field_simp [hm_pos.ne']
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]

/-- `‖0 - huberMinPoint R m d‖ ≤ R` when `0 < m ≤ d` and `0 < R`. -/
theorem norm_zero_sub_huberMinPoint_le {R : ℝ} {m d : ℕ} (hm : 0 < m) (hmd : m ≤ d)
    (hR : 0 < R) : ‖(0 : EuclideanSpace ℝ (Fin d)) - huberMinPoint R m d‖ ≤ R := by
  rw [zero_sub, norm_neg, norm_huberMinPoint hm hmd hR]
  linarith

/-- Minimum value `huberMaxFun ... (huberMinPoint R m d) = -M * R / (8 * √m)`. -/
theorem huberMaxFun_huberMinPoint {R M : ℝ} {m d : ℕ} (hm : 0 < m) (hmd : m ≤ d)
    (hR : 0 < R) :
    huberMaxFun R (lowerBoundC M) (lowerBoundMu R M m) m d (huberMinPoint R m d) =
      -M * R / (8 * Real.sqrt (m : ℝ)) := by
  have hd : 0 < d := lt_of_lt_of_le hm hmd
  have hne := activePrefixCoords_nonempty hm hd
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hsup : (activePrefixCoords m d).sup' hne (fun i ↦ huberMinPoint R m d i) =
      -R / (2 * Real.sqrt (m : ℝ)) := by
    refine le_antisymm (Finset.sup'_le hne _ fun j hj ↦ ?_) ?_
    · rw [huberMinPoint_apply,
        ite_eq_left_iff.mpr fun h ↦ (h (mem_activePrefixCoords_iff.mp hj)).elim]
    · obtain ⟨j0, hj0⟩ := activePrefixCoords_nonempty hm hd
      exact (by rw [huberMinPoint_apply,
        ite_eq_left_iff.mpr fun h ↦ (h (mem_activePrefixCoords_iff.mp hj0)).elim] :
        -R / (2 * Real.sqrt (m : ℝ)) = huberMinPoint R m d j0).trans_le
        (Finset.le_sup' (fun i ↦ huberMinPoint R m d i) hj0)
  rw [huberMaxFun_eq _ _ _ hne, hsup, norm_huberMinPoint hm hmd hR, huberRadial_def,
    ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim), lowerBoundC_def, lowerBoundMu_def]
  field_simp [hR.ne', hsqrt_pos.ne']; ring

/-- Global optimality of `huberMinPoint R m d` for `huberMaxFun`. -/
theorem huberMax_ge_min {R M : ℝ} {m d : ℕ} (hm : 0 < m) (hmd : m ≤ d) (hR : 0 < R)
    (hM : 0 ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    -M * R / (8 * Real.sqrt (m : ℝ)) ≤
      huberMaxFun R (lowerBoundC M) (lowerBoundMu R M m) m d x := by
  have hd : 0 < d := lt_of_lt_of_le hm hmd
  have hne := activePrefixCoords_nonempty hm hd
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hC : 0 ≤ lowerBoundC M := by rw [lowerBoundC_def]; positivity
  have hμ : 0 ≤ lowerBoundMu R M m := by rw [lowerBoundMu_def]; positivity
  rw [huberMaxFun_eq _ _ _ hne]
  set α : ℝ := (activePrefixCoords m d).sup' hne (fun i ↦ x i)
  rcases le_or_gt 0 α with hα | hα
  · have hrad : 0 ≤ huberRadial R (lowerBoundMu R M m) ‖x‖ := huberRadial_nonneg hR hμ
    have hmin_le : -M * R / (8 * Real.sqrt (m : ℝ)) ≤ 0 := by
      rw [div_le_iff₀ (by positivity), zero_mul]; nlinarith
    linarith [mul_nonneg hC hα]
  · have hsum_sq : (m : ℝ) * (-α) ^ 2 ≤ ‖x‖ ^ 2 := by
      calc (m : ℝ) * (-α) ^ 2 = ∑ _j ∈ activePrefixCoords m d, (-α) ^ 2 := by
            rw [Finset.sum_const, card_activePrefixCoords_of_le hmd, nsmul_eq_mul]
        _ ≤ ∑ j ∈ activePrefixCoords m d, (x j) ^ 2 :=
            Finset.sum_le_sum fun j hj ↦ by
              have hxj : x j ≤ α := Finset.le_sup' (fun i ↦ x i) hj
              nlinarith [hxj, hα]
        _ ≤ ∑ j : Fin d, (x j) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun j ↦ sq_nonneg (x j))
        _ = ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hnorm_ge : Real.sqrt (m : ℝ) * (-α) ≤ ‖x‖ := by
      have hsq_le : (Real.sqrt (m : ℝ) * (-α)) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; exact hsum_sq
      nlinarith [norm_nonneg x, mul_nonneg hsqrt_pos.le (neg_pos.mpr hα).le]
    rw [huberRadial_def, lowerBoundC_def, lowerBoundMu_def]
    split_ifs with hx
    · have hstep : M / (2 * R * Real.sqrt (m : ℝ)) * (m : ℝ) * (-α) ^ 2 ≤
          M / (R * Real.sqrt (m : ℝ)) / 2 * ‖x‖ ^ 2 := by
        rw [show M / (2 * R * Real.sqrt (m : ℝ)) = M / (R * Real.sqrt (m : ℝ)) / 2 by ring,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      have hsqrt_sq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
      have hdiff : (M / 2 * α + M / (2 * R * Real.sqrt (m : ℝ)) * (m : ℝ) * (-α) ^ 2) -
            (-M * R / (8 * Real.sqrt (m : ℝ))) =
            M / (2 * R * Real.sqrt (m : ℝ)) * (Real.sqrt (m : ℝ) * (-α) - R / 2) ^ 2 := by
        have hm_eq : M / (2 * R * Real.sqrt (m : ℝ)) * (m : ℝ) * (-α) ^ 2 =
            M / (2 * R * Real.sqrt (m : ℝ)) * (Real.sqrt (m : ℝ) ^ 2) * (-α) ^ 2 := by
          rw [hsqrt_sq]
        rw [hm_eq]; field_simp [hR.ne', hsqrt_pos.ne']; ring
      have hnonneg :
          0 ≤ M / (2 * R * Real.sqrt (m : ℝ)) * (Real.sqrt (m : ℝ) * (-α) - R / 2) ^ 2 :=
        mul_nonneg (div_nonneg hM (by positivity)) (sq_nonneg _)
      linarith
    · have hlin : M / (R * Real.sqrt (m : ℝ)) * R / 2 * (Real.sqrt (m : ℝ) * (-α)) ≤
          M / (R * Real.sqrt (m : ℝ)) * R / 2 * ‖x‖ :=
        mul_le_mul_of_nonneg_left hnorm_ge (by positivity)
      have hcancel : M / 2 * α + M / (R * Real.sqrt (m : ℝ)) * R / 2 * (Real.sqrt (m : ℝ) * (-α)) -
            M / (R * Real.sqrt (m : ℝ)) * R ^ 2 / 8 = -M * R / (8 * Real.sqrt (m : ℝ)) := by
        field_simp [hR.ne', hsqrt_pos.ne']; ring
      linarith

/-- If `coordSupportProg x < m` (`m ≤ d`), then `0 ≤ huberMaxFun ... x`. -/
theorem huberMax_nonneg_of_prog_lt {R C μ : ℝ} {m d : ℕ} (hm : 0 < m) (hmd : m ≤ d)
    (hR : 0 < R) (hC : 0 ≤ C) (hμ : 0 ≤ μ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : coordSupportProg x < m) :
    0 ≤ huberMaxFun R C μ m d x := by
  have hd : 0 < d := lt_of_lt_of_le hm hmd
  have hne := activePrefixCoords_nonempty hm hd
  let idx : Fin d := ⟨coordSupportProg x, lt_of_lt_of_le hx hmd⟩
  have hidx_zero : x idx = 0 := eq_zero_of_coordSupportProg_le le_rfl le_rfl
  have hsup_nonneg : 0 ≤ (activePrefixCoords m d).sup' hne (fun i ↦ x i) :=
    hidx_zero ▸ Finset.le_sup' (fun i ↦ x i) (mem_activePrefixCoords_iff.mpr hx)
  rw [huberMaxFun_eq _ _ _ hne]
  exact add_nonneg (mul_nonneg hC hsup_nonneg) (huberRadial_nonneg hR hμ)

/-- If `coordSupportProg x < m`, then `huberMaxFun x - huberMaxFun xStar ≥ M * R / (8 * √m)`. -/
theorem huberMax_sub_min_ge_of_prog_lt {R M : ℝ} {m d : ℕ} (hm : 0 < m) (hmd : m ≤ d)
    (hR : 0 < R) (hM : 0 ≤ M) {x : EuclideanSpace ℝ (Fin d)}
    (hx : coordSupportProg x < m) :
    M * R / (8 * Real.sqrt (m : ℝ)) ≤
      huberMaxFun R (lowerBoundC M) (lowerBoundMu R M m) m d x -
        huberMaxFun R (lowerBoundC M) (lowerBoundMu R M m) m d (huberMinPoint R m d) := by
  have hC : 0 ≤ lowerBoundC M := by rw [lowerBoundC_def]; positivity
  have hμ : 0 ≤ lowerBoundMu R M m := by rw [lowerBoundMu_def]; positivity
  have hnonneg := huberMax_nonneg_of_prog_lt hm hmd hR hC hμ hx
  rw [huberMaxFun_huberMinPoint hm hmd hR]
  linarith [show -M * R / (8 * Real.sqrt (m : ℝ)) = -(M * R / (8 * Real.sqrt (m : ℝ))) by ring]

/-- If `coordSupportProg x < m` and `(m : ℝ) ≤ 3 * δ * T`, then
`M * R / (8 * √(3 * δ * T)) ≤ huberMaxFun x - huberMaxFun xStar`. -/
theorem huberMax_sub_min_ge_of_prog_lt_of_le {R M δ : ℝ} {m d T : ℕ} (hm : 0 < m) (hmd : m ≤ d)
    (hR : 0 < R) (hM : 0 ≤ M) (hm_le : (m : ℝ) ≤ 3 * δ * (T : ℝ))
    {x : EuclideanSpace ℝ (Fin d)} (hx : coordSupportProg x < m) :
    M * R / (8 * Real.sqrt (3 * δ * (T : ℝ))) ≤
      huberMaxFun R (lowerBoundC M) (lowerBoundMu R M m) m d x -
        huberMaxFun R (lowerBoundC M) (lowerBoundMu R M m) m d (huberMinPoint R m d) := by
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (3 * δ * (T : ℝ)) := Real.sqrt_le_sqrt hm_le
  have hdiv : M * R / (8 * Real.sqrt (3 * δ * (T : ℝ))) ≤ M * R / (8 * Real.sqrt (m : ℝ)) :=
    div_le_div_of_nonneg_left (mul_nonneg hM hR.le) (by positivity) (by linarith)
  exact hdiv.trans (huberMax_sub_min_ge_of_prog_lt hm hmd hR hM hx)

/-- Unit-step coordinate progression for `huberMaxSubgrad`:
`coordSupportProg (huberMaxSubgrad R C μ m d x) ≤ coordSupportProg x + 1`. -/
theorem coordSupportProg_huberMaxSubgrad_le {R C μ : ℝ} {m d : ℕ} (hm : 0 < m) (hmd : m ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordSupportProg (huberMaxSubgrad R C μ m d x) ≤ coordSupportProg x + 1 := by
  have hd : 0 < d := lt_of_lt_of_le hm hmd
  have hne := activePrefixCoords_nonempty hm hd
  rw [huberMaxSubgrad_eq R C μ hne x]
  set k := maxActiveCoordIdx m d hne x
  have hk_lt : k.1 < m := mem_activePrefixCoords_iff.mp (maxActiveCoordIdx_mem m d hne x)
  have hk_add : k.1 + 1 ≤ coordSupportProg x + 1 := by
    rcases lt_or_ge (coordSupportProg x) m with hlt | hge
    · let idx : Fin d := ⟨coordSupportProg x, lt_of_lt_of_le hlt hmd⟩
      have hidx_zero : x idx = 0 := eq_zero_of_coordSupportProg_le le_rfl le_rfl
      have hk_le : k.1 ≤ coordSupportProg x := by
        by_contra hgt
        have hgt' : coordSupportProg x < k.1 := Nat.lt_of_not_ge hgt
        have hle_idx := maxActiveCoordIdx_le_of_eq m d hne x (mem_activePrefixCoords_iff.mpr hlt)
          (hidx_zero.trans (eq_zero_of_coordSupportProg_le le_rfl hgt'.le).symm)
        exact absurd (Fin.val_le_of_le hle_idx) (Nat.not_le_of_gt hgt')
      omega
    · omega
  have hsingle : coordSupportProg (EuclideanSpace.single k (1 : ℝ)) ≤ k.1 + 1 := by
    refine coordSupportProg_le_iff.mpr fun j hj ↦ ?_
    rw [PiLp.single_apply] at hj; split_ifs at hj with hjk
    · subst hjk; exact le_rfl
    · exact (hj rfl).elim
  have h1 : coordSupportProg (C • EuclideanSpace.single k (1 : ℝ)) ≤ coordSupportProg x + 1 :=
    (coordSupportProg_smul_le _ _).trans (hsingle.trans hk_add)
  have h2 : coordSupportProg ((if ‖x‖ ≤ R / 2 then μ else μ * R / (2 * ‖x‖)) • x) ≤
      coordSupportProg x + 1 :=
    (coordSupportProg_smul_le _ _).trans (Nat.le_succ _)
  exact (coordSupportProg_add_le _ _).trans (max_le h1 h2)

end HuberConstruction

/-! ### 3. Instantiated hard objective, subgradient, minimizer, and constraint -/

section HuberInstance

/-- Hard-instance scalar objective `huberInstanceFun R M δ T` on
`EuclideanSpace ℝ (Fin (10 * T))`. -/
noncomputable def huberInstanceFun (R M δ : ℝ) (T : ℕ) :
    EuclideanSpace ℝ (Fin (lowerBoundDim T)) → ℝ :=
  huberMaxFun R (lowerBoundC M) (lowerBoundMu R M (lowerBoundActiveCoords δ T))
    (lowerBoundActiveCoords δ T) (lowerBoundDim T)

/-- Definitional unfolding of `huberInstanceFun`. -/
theorem huberInstanceFun_def (R M δ : ℝ) (T : ℕ) :
    huberInstanceFun R M δ T =
      huberMaxFun R (lowerBoundC M) (lowerBoundMu R M (lowerBoundActiveCoords δ T))
        (lowerBoundActiveCoords δ T) (lowerBoundDim T) := by
  unfold huberInstanceFun; rfl

/-- Subgradient oracle `huberInstanceSubgrad R M δ T` for `huberInstanceFun R M δ T`. -/
noncomputable def huberInstanceSubgrad (R M δ : ℝ) (T : ℕ) :
    EuclideanSpace ℝ (Fin (lowerBoundDim T)) → EuclideanSpace ℝ (Fin (lowerBoundDim T)) :=
  huberMaxSubgrad R (lowerBoundC M) (lowerBoundMu R M (lowerBoundActiveCoords δ T))
    (lowerBoundActiveCoords δ T) (lowerBoundDim T)

/-- Definitional unfolding of `huberInstanceSubgrad`. -/
theorem huberInstanceSubgrad_def (R M δ : ℝ) (T : ℕ) :
    huberInstanceSubgrad R M δ T =
      huberMaxSubgrad R (lowerBoundC M) (lowerBoundMu R M (lowerBoundActiveCoords δ T))
        (lowerBoundActiveCoords δ T) (lowerBoundDim T) := by
  unfold huberInstanceSubgrad; rfl

/-- Global minimizer `huberInstanceMin R δ T` of `huberInstanceFun R M δ T`. -/
noncomputable def huberInstanceMin (R δ : ℝ) (T : ℕ) :
    EuclideanSpace ℝ (Fin (lowerBoundDim T)) :=
  huberMinPoint R (lowerBoundActiveCoords δ T) (lowerBoundDim T)

/-- Definitional unfolding of `huberInstanceMin`. -/
theorem huberInstanceMin_def (R δ : ℝ) (T : ℕ) :
    huberInstanceMin R δ T =
      huberMinPoint R (lowerBoundActiveCoords δ T) (lowerBoundDim T) := by
  unfold huberInstanceMin; rfl

/-- Shifted constraint function `g_i(x) = f_i(x) - f_i(x^*)` for the constrained lower bound. -/
noncomputable def huberInstanceConstr (R M δ : ℝ) (T : ℕ)
    (x : EuclideanSpace ℝ (Fin (lowerBoundDim T))) : ℝ :=
  huberInstanceFun R M δ T x - huberInstanceFun R M δ T (huberInstanceMin R δ T)

/-- Definitional unfolding of `huberInstanceConstr`. -/
theorem huberInstanceConstr_def (R M δ : ℝ) (T : ℕ)
    (x : EuclideanSpace ℝ (Fin (lowerBoundDim T))) :
    huberInstanceConstr R M δ T x =
      huberInstanceFun R M δ T x - huberInstanceFun R M δ T (huberInstanceMin R δ T) := by
  unfold huberInstanceConstr; rfl

end HuberInstance

end Papers.arxiv_2505_06053
