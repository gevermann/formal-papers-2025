module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, John Sabol, Roan Talbut, Ruriko
   Yoshida, "Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics", arXiv:2505.09584v1,
   https://arxiv.org/abs/2505.09584v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-!
# Tropical Projective Torus, Tropical Polytope Projection, and Fermat–Weber Stability

This file develops the tropical metric geometry and Fermat–Weber stability theory underlying
*Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics* (`arXiv:2505.09584v1`) under standard
Lean axioms:
1. The tropical seminorm, symmetric tropical metric, and min-plus / max-plus asymmetric tropical
   distances on `ι → ℝ`, together with translation invariance and the averaging identity.
2. The tropical projective torus `TropProjTorus ι` (`ℝ^q / ℝ ∙ 1`), with its exact tropical
   `NormedAddCommGroup`, `NormedSpace ℝ`, `FiniteDimensional ℝ`, and `ProperSpace` instances.
3. Tropical projective space `TropProjSpace ι` over `WithBot ℝ`, tropical convex hulls
   `tconvFinset` / `tconvTP`, and `1`-Lipschitz nearest-point tropical projection `tropProjTorus`.
4. The Fermat–Weber functional `fermatWeberFun`, minimizer set `fermatWeberSet`, reverse-Lipschitz
   lower bound, and Hausdorff stability of `fermatWeberSet` on `TropProjTorus ι`.

## Main declarations

* `Papers.arxiv_2505_09584.tropNorm`, `Papers.arxiv_2505_09584.tropDist`: tropical seminorm
  and symmetric tropical distance on `ι → ℝ`.
* `Papers.arxiv_2505_09584.tropAsymMinDist`, `Papers.arxiv_2505_09584.tropAsymMaxDist`:
  min-plus and max-plus asymmetric tropical distances on `ι → ℝ`.
* `Papers.arxiv_2505_09584.TropProjTorus`, `Papers.arxiv_2505_09584.TropProjSpace`: the
  tropical projective torus and tropical projective space.
* `Papers.arxiv_2505_09584.tconvFinset`, `Papers.arxiv_2505_09584.tconvTP`,
  `Papers.arxiv_2505_09584.tropProjReal`, `Papers.arxiv_2505_09584.tropProjTorus`: tropical
  convex hulls and tropical polytope projection.
* `Papers.arxiv_2505_09584.fermatWeberFun`, `Papers.arxiv_2505_09584.fermatWeberSet`,
  `Papers.arxiv_2505_09584.infDist_fermatWeberSet_le_card_mul_sub`,
  `Papers.arxiv_2505_09584.hausdorffDist_fermatWeberSet_le`: Fermat–Weber stability theory.

## Source correspondence

* `eq:sym_dist` — `tropDist_eq_sup'_sub_inf'`, `tropDist_eq_sup'_prod`, `TropProjTorus.dist_mk`
* `eq:asym_dist` — `tropAsymMinDist`, `tropAsymMaxDist`, `tropDist_eq_inv_card_mul_add_asym`,
  `TropProjTorus.dist_eq_inv_card_mul_add_asym`
* `defn: tropical projection` — `tropCoeff`, `tropProjTPVec`, `tropProjReal`, `tropProjTorus`,
  `tropDist_tropProjReal_le`, `TropProjTorus.dist_tropProjTorus_le`
* `lem: non-expansive` — `tropDist_tropProjReal_le_tropDist`, `lipschitzWith_one_tropProjTorus`
* `def:FW` — `fermatWeberFun`, `fermatWeberSet`
* `lem:FWfunction_reverse_Lipschitz` — `infDist_fermatWeberSet_le_card_mul_sub`,
  `infDist_fermatWeberSet_le_card_mul_sub_sInf`
* `lem: hausdorff` — `hausdorffDist_fermatWeberSet_le`, `hausdorffDist_fermatWeberSet_le_sum_dist`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_09584

/-! ### 1. Tropical seminorm and symmetric/asymmetric distances on `ι → ℝ` -/

section TropNormDist
variable {ι : Type*} [Fintype ι]

/-- The tropical seminorm on `ι → ℝ`, equal to `max_i x_i - min_i x_i` when `ι` is nonempty and
`0` when `ι` is empty. -/
noncomputable def tropNorm (x : ι → ℝ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h x - Finset.univ.inf' h x else 0

lemma tropNorm_def (x : ι → ℝ) : tropNorm x = if h : (Finset.univ : Finset ι).Nonempty then
    Finset.univ.sup' h x - Finset.univ.inf' h x else 0 := by rfl

/-- On a nonempty finite index type, `tropNorm x` is `max_i x_i - min_i x_i`. -/
theorem tropNorm_of_nonempty [Nonempty ι] (x : ι → ℝ) :
    tropNorm x =
      Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x := by
  simp [tropNorm, Finset.univ_nonempty]

@[simp] lemma tropNorm_of_isEmpty [IsEmpty ι] (x : ι → ℝ) : tropNorm x = 0 := by simp [tropNorm]

/-- Every coordinate difference `x i - x j` is bounded above by `tropNorm x`. -/
theorem sub_le_tropNorm (x : ι → ℝ) (i j : ι) : x i - x j ≤ tropNorm x := by
  have h : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [tropNorm, h, ↓reduceDIte]
  linarith [Finset.le_sup' x (Finset.mem_univ i), Finset.inf'_le x (Finset.mem_univ j)]

/-- The tropical seminorm is nonnegative. -/
theorem tropNorm_nonneg (x : ι → ℝ) : 0 ≤ tropNorm x := by
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i, -⟩ := h; simpa using sub_le_tropNorm x i i
  · simp [tropNorm, h]

/-- Characterization of upper bounds on `tropNorm x` via pairwise coordinate differences. -/
theorem tropNorm_le_iff {x : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    tropNorm x ≤ C ↔ ∀ i j : ι, x i - x j ≤ C := by
  refine ⟨fun h i j ↦ (sub_le_tropNorm x i j).trans h, fun h ↦ ?_⟩
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · simp only [tropNorm, hne, ↓reduceDIte]
    obtain ⟨i, -, hsup⟩ := Finset.exists_mem_eq_sup' hne x
    obtain ⟨j, -, hinf⟩ := Finset.exists_mem_eq_inf' hne x
    rw [hsup, hinf]; exact h i j
  · simpa [tropNorm, hne] using hC

@[simp] theorem tropNorm_zero : tropNorm (0 : ι → ℝ) = 0 :=
  le_antisymm ((tropNorm_le_iff le_rfl).2 fun _ _ ↦ by simp) (tropNorm_nonneg _)

@[simp] theorem tropNorm_neg (x : ι → ℝ) : tropNorm (-x) = tropNorm x := by
  refine le_antisymm ((tropNorm_le_iff (tropNorm_nonneg x)).2 fun i j ↦ ?_)
    ((tropNorm_le_iff (tropNorm_nonneg (-x))).2 fun i j ↦ ?_)
  · have := sub_le_tropNorm x j i; simp only [Pi.neg_apply]; linarith
  · have := sub_le_tropNorm (-x) j i; simp only [Pi.neg_apply] at this; linarith

/-- Positive homogeneity of `tropNorm` under scalar multiplication. -/
theorem tropNorm_smul (c : ℝ) (x : ι → ℝ) : tropNorm (c • x) = |c| * tropNorm x := by
  have hpos_case : ∀ {a : ℝ}, 0 < a → tropNorm (a • x) = a * tropNorm x := fun {a} ha ↦ by
    refine le_antisymm ((tropNorm_le_iff (mul_nonneg ha.le (tropNorm_nonneg x))).2 fun i j ↦ ?_)
      ((le_inv_mul_iff₀ ha).1 <| (tropNorm_le_iff (mul_nonneg (inv_nonneg.2 ha.le)
        (tropNorm_nonneg _))).2 fun i j ↦ ?_)
    · simpa [mul_sub] using mul_le_mul_of_nonneg_left (sub_le_tropNorm x i j) ha.le
    · rw [show x i - x j = a⁻¹ * ((a • x) i - (a • x) j) by
        simp only [Pi.smul_apply, smul_eq_mul]; field_simp [ha.ne']]
      exact mul_le_mul_of_nonneg_left (sub_le_tropNorm (a • x) i j) (inv_nonneg.2 ha.le)
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [show c • x = -((-c) • x) by ext i; simp, tropNorm_neg, abs_of_neg hc,
      hpos_case (neg_pos.2 hc)]
  · simp
  · rw [abs_of_pos hc, hpos_case hc]

/-- Subadditivity of `tropNorm`. -/
theorem tropNorm_add_le (x y : ι → ℝ) : tropNorm (x + y) ≤ tropNorm x + tropNorm y := by
  refine (tropNorm_le_iff (add_nonneg (tropNorm_nonneg x) (tropNorm_nonneg y))).2 fun i j ↦ ?_
  simp only [Pi.add_apply]; linarith [sub_le_tropNorm x i j, sub_le_tropNorm y i j]

/-- Reverse triangle inequality for `tropNorm`. -/
theorem tropNorm_sub_tropNorm_le (x y : ι → ℝ) : |tropNorm x - tropNorm y| ≤ tropNorm (x - y) := by
  rw [abs_sub_le_iff]
  refine ⟨by simpa [sub_add_cancel] using sub_le_iff_le_add.2 (tropNorm_add_le (x - y) y), ?_⟩
  rw [← tropNorm_neg (x - y), neg_sub]
  simpa [sub_add_cancel] using sub_le_iff_le_add.2 (tropNorm_add_le (y - x) x)

@[simp] theorem tropNorm_const (c : ℝ) : tropNorm (Function.const ι c) = 0 :=
  le_antisymm ((tropNorm_le_iff le_rfl).2 fun _ _ ↦ by simp) (tropNorm_nonneg _)
@[simp] theorem tropNorm_one : tropNorm (1 : ι → ℝ) = 0 :=
  le_antisymm ((tropNorm_le_iff le_rfl).2 fun _ _ ↦ by simp) (tropNorm_nonneg _)
@[simp] theorem tropNorm_add_const (x : ι → ℝ) (c : ℝ) :
    tropNorm (x + Function.const ι c) = tropNorm x :=
  le_antisymm ((tropNorm_le_iff (tropNorm_nonneg x)).2 fun i j ↦ by
    simpa [Function.const_apply] using sub_le_tropNorm x i j)
    ((tropNorm_le_iff (tropNorm_nonneg _)).2 fun i j ↦ by
      simpa [Function.const_apply] using sub_le_tropNorm (x + Function.const ι c) i j)
@[simp] theorem tropNorm_add_smul_one (x : ι → ℝ) (c : ℝ) :
    tropNorm (x + c • (1 : ι → ℝ)) = tropNorm x := by
  rw [show c • (1 : ι → ℝ) = Function.const ι c by ext i; simp, tropNorm_add_const]

/-- A vector has tropical seminorm zero if and only if all of its coordinates coincide. -/
theorem tropNorm_eq_zero_iff (x : ι → ℝ) : tropNorm x = 0 ↔ ∀ i j : ι, x i = x j :=
  ⟨fun h i j ↦ by
    linarith [(sub_le_tropNorm x i j).trans h.le, (sub_le_tropNorm x j i).trans h.le],
    fun h ↦ le_antisymm ((tropNorm_le_iff le_rfl).2 fun i j ↦ by simp [h i j]) (tropNorm_nonneg x)⟩

/-- Over a nonempty index type, `tropNorm x = 0` iff `x` is a scalar multiple of `1`. -/
theorem tropNorm_eq_zero_iff_exists_smul_one [Nonempty ι] (x : ι → ℝ) :
    tropNorm x = 0 ↔ ∃ c : ℝ, x = c • (1 : ι → ℝ) := by
  rw [tropNorm_eq_zero_iff]
  refine ⟨fun h ↦ let ⟨i₀⟩ := ‹Nonempty ι›; ⟨x i₀, funext fun i ↦ by simp [h i i₀]⟩, ?_⟩
  rintro ⟨c, rfl⟩ _ _; simp

/-- If every entry of `ε` has absolute value `< r` (`r > 0`), then `tropNorm ε < 2 * r`. -/
theorem tropNorm_lt_two_mul_of_abs_lt {ε : ι → ℝ} {r : ℝ} (hr : 0 < r) (hε : ∀ i : ι, |ε i| < r) :
    tropNorm ε < 2 * r := by
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · simp only [tropNorm, hne, ↓reduceDIte]
    obtain ⟨i, -, hsup⟩ := Finset.exists_mem_eq_sup' hne ε
    obtain ⟨j, -, hinf⟩ := Finset.exists_mem_eq_inf' hne ε
    rw [hsup, hinf]; linarith [(abs_lt.1 (hε i)).2, (abs_lt.1 (hε j)).1]
  · simp only [tropNorm, hne, ↓reduceDIte]; linarith

/-- Symmetric tropical distance on `ι → ℝ`, defined by `tropNorm (y - x)`. -/
noncomputable def tropDist (x y : ι → ℝ) : ℝ := tropNorm (y - x)
lemma tropDist_def (x y : ι → ℝ) : tropDist x y = tropNorm (y - x) := by rfl

/-- Explicit `max - min` formula for the symmetric tropical distance on a nonempty index set. -/
theorem tropDist_eq_sup'_sub_inf' [Nonempty ι] (x y : ι → ℝ) :
    tropDist x y = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i - x i) -
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ y i - x i) := tropNorm_of_nonempty (y - x)

/-- Double-index maximum formula `max_{(i,j)} (x_i - y_i - x_j + y_j)` for `tropDist`. -/
theorem tropDist_eq_sup'_prod [Nonempty ι] (x y : ι → ℝ) :
    tropDist x y = (Finset.univ : Finset (ι × ι)).sup' Finset.univ_nonempty
      (fun p ↦ x p.1 - y p.1 - x p.2 + y p.2) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun p _ ↦ ?_)
  · rw [tropDist_eq_sup'_sub_inf']
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ y k - x k)
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ y k - x k)
    rw [hj, hi]
    linarith [Finset.le_sup' (fun p : ι × ι ↦ x p.1 - y p.1 - x p.2 + y p.2)
      (Finset.mem_univ (i, j))]
  · have h := sub_le_tropNorm (y - x) p.2 p.1
    simp only [Pi.sub_apply] at h; rw [tropDist_def]; linarith

@[simp] theorem tropDist_self (x : ι → ℝ) : tropDist x x = 0 := by simp [tropDist_def]
theorem tropDist_comm (x y : ι → ℝ) : tropDist x y = tropDist y x := by
  rw [tropDist_def, tropDist_def, ← neg_sub y x, tropNorm_neg]
theorem tropDist_nonneg (x y : ι → ℝ) : 0 ≤ tropDist x y := tropNorm_nonneg (y - x)
theorem tropDist_triangle (x y z : ι → ℝ) : tropDist x z ≤ tropDist x y + tropDist y z := by
  rw [tropDist_def, tropDist_def, tropDist_def, show z - x = (y - x) + (z - y) by abel]
  exact tropNorm_add_le (y - x) (z - y)
@[simp] theorem tropDist_add_smul_one_left (x y : ι → ℝ) (c : ℝ) :
    tropDist (x + c • (1 : ι → ℝ)) y = tropDist x y := by
  rw [tropDist_def, tropDist_def,
    show y - (x + c • (1 : ι → ℝ)) = (y - x) + (-c) • (1 : ι → ℝ) by ext i; simp; ring,
    tropNorm_add_smul_one]
@[simp] theorem tropDist_add_smul_one_right (x y : ι → ℝ) (c : ℝ) :
    tropDist x (y + c • (1 : ι → ℝ)) = tropDist x y := by
  rw [tropDist_comm, tropDist_add_smul_one_left, tropDist_comm]

/-- Simultaneous translation invariance of `tropDist` along `1` in both arguments. -/
theorem tropDist_add_smul_one (x y : ι → ℝ) (c₁ c₂ : ℝ) :
    tropDist (x + c₁ • (1 : ι → ℝ)) (y + c₂ • (1 : ι → ℝ)) = tropDist x y := by simp

/-- The min-plus asymmetric tropical distance $d_\Delta(x, y)$ on `ι → ℝ`. -/
noncomputable def tropAsymMinDist (x y : ι → ℝ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then
    (∑ i : ι, (y i - x i)) - (Fintype.card ι : ℝ) * Finset.univ.inf' h (fun i ↦ y i - x i) else 0

/-- The max-plus asymmetric tropical distance $d_\nabla(x, y)$ on `ι → ℝ`. -/
noncomputable def tropAsymMaxDist (x y : ι → ℝ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then
    (Fintype.card ι : ℝ) * Finset.univ.sup' h (fun i ↦ y i - x i) - (∑ i : ι, (y i - x i)) else 0

lemma tropAsymMinDist_def (x y : ι → ℝ) : tropAsymMinDist x y =
    if h : (Finset.univ : Finset ι).Nonempty then
      (∑ i : ι, (y i - x i)) - (Fintype.card ι : ℝ) * Finset.univ.inf' h (fun i ↦ y i - x i)
    else 0 := by rfl
lemma tropAsymMaxDist_def (x y : ι → ℝ) : tropAsymMaxDist x y =
    if h : (Finset.univ : Finset ι).Nonempty then
      (Fintype.card ι : ℝ) * Finset.univ.sup' h (fun i ↦ y i - x i) - (∑ i : ι, (y i - x i))
    else 0 := by rfl

theorem tropAsymMinDist_of_nonempty [Nonempty ι] (x y : ι → ℝ) :
    tropAsymMinDist x y = (∑ i : ι, (y i - x i)) -
      (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ y i - x i) := by
  simp [tropAsymMinDist, Finset.univ_nonempty]
theorem tropAsymMaxDist_of_nonempty [Nonempty ι] (x y : ι → ℝ) :
    tropAsymMaxDist x y =
      (Fintype.card ι : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i - x i) -
        (∑ i : ι, (y i - x i)) := by simp [tropAsymMaxDist, Finset.univ_nonempty]

/-- Duality $d_\Delta(x, y) = d_\nabla(y, x)$ between the asymmetric tropical distances. -/
theorem tropAsymMinDist_eq_tropAsymMaxDist_symm (x y : ι → ℝ) :
    tropAsymMinDist x y = tropAsymMaxDist y x := by
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · simp only [tropAsymMinDist, tropAsymMaxDist, h, ↓reduceDIte]
    have hinf : Finset.univ.inf' h (fun i ↦ y i - x i) =
        -Finset.univ.sup' h (fun i ↦ x i - y i) := by
      refine le_antisymm ?_ (Finset.le_inf' h _ fun i hi ↦ by
        linarith [Finset.le_sup' (fun j ↦ x j - y j) hi])
      obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup' h (fun i ↦ x i - y i)
      rw [hsup]; linarith [Finset.inf'_le (fun j ↦ y j - x j) hi]
    rw [hinf, show (∑ i : ι, (y i - x i)) = -(∑ i : ι, (x i - y i)) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  · simp [tropAsymMinDist, tropAsymMaxDist, h]

@[simp] theorem tropAsymMaxDist_self (x : ι → ℝ) : tropAsymMaxDist x x = 0 := by
  by_cases h : (Finset.univ : Finset ι).Nonempty <;> simp [tropAsymMaxDist, h]
@[simp] theorem tropAsymMinDist_self (x : ι → ℝ) : tropAsymMinDist x x = 0 := by
  rw [tropAsymMinDist_eq_tropAsymMaxDist_symm, tropAsymMaxDist_self]

theorem tropAsymMaxDist_nonneg (x y : ι → ℝ) : 0 ≤ tropAsymMaxDist x y := by
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · simp only [tropAsymMaxDist, h, ↓reduceDIte]
    have hsum : ∑ i : ι, (y i - x i) ≤ ∑ _i : ι, Finset.univ.sup' h (fun j ↦ y j - x j) :=
      Finset.sum_le_sum fun _ hi ↦ Finset.le_sup' (fun j ↦ y j - x j) hi
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum; linarith
  · simp [tropAsymMaxDist, h]

theorem tropAsymMinDist_nonneg (x y : ι → ℝ) : 0 ≤ tropAsymMinDist x y :=
  tropAsymMinDist_eq_tropAsymMaxDist_symm x y ▸ tropAsymMaxDist_nonneg y x

theorem tropAsymMaxDist_triangle (x y z : ι → ℝ) :
    tropAsymMaxDist x z ≤ tropAsymMaxDist x y + tropAsymMaxDist y z := by
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · simp only [tropAsymMaxDist, h, ↓reduceDIte]
    have hsup : Finset.univ.sup' h (fun i ↦ z i - x i) ≤
        Finset.univ.sup' h (fun i ↦ y i - x i) + Finset.univ.sup' h (fun i ↦ z i - y i) :=
      Finset.sup'_le h _ fun _ hi ↦ by
        linarith [Finset.le_sup' (fun j ↦ y j - x j) hi, Finset.le_sup' (fun j ↦ z j - y j) hi]
    have hmul := mul_le_mul_of_nonneg_left hsup (Nat.cast_nonneg (Fintype.card ι))
    linarith [show (∑ i : ι, (z i - x i)) = (∑ i : ι, (y i - x i)) + (∑ i : ι, (z i - y i)) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  · simp [tropAsymMaxDist, h]

theorem tropAsymMinDist_triangle (x y z : ι → ℝ) :
    tropAsymMinDist x z ≤ tropAsymMinDist x y + tropAsymMinDist y z := by
  rw [tropAsymMinDist_eq_tropAsymMaxDist_symm x z, tropAsymMinDist_eq_tropAsymMaxDist_symm x y,
    tropAsymMinDist_eq_tropAsymMaxDist_symm y z, add_comm]
  exact tropAsymMaxDist_triangle z y x

@[simp] theorem tropAsymMaxDist_add_smul_one_right (x y : ι → ℝ) (c : ℝ) :
    tropAsymMaxDist x (y + c • (1 : ι → ℝ)) = tropAsymMaxDist x y := by
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · simp only [tropAsymMaxDist, h, ↓reduceDIte]
    have hsup : Finset.univ.sup' h (fun i ↦ (y i - x i) + c) =
        Finset.univ.sup' h (fun i ↦ y i - x i) + c := by
      refine le_antisymm (Finset.sup'_le h _ fun _ hi ↦ by
        linarith [Finset.le_sup' (fun j ↦ y j - x j) hi]) ?_
      obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' h (fun j ↦ y j - x j)
      rw [hmax]; exact Finset.le_sup' (fun j ↦ (y j - x j) + c) hi
    rw [show (fun i : ι ↦ (y + c • (1 : ι → ℝ)) i - x i) = fun i ↦ (y i - x i) + c by
      ext i; simp; ring, hsup, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]; ring
  · simp [tropAsymMaxDist, h]

@[simp] theorem tropAsymMaxDist_add_smul_one_left (x y : ι → ℝ) (c : ℝ) :
    tropAsymMaxDist (x + c • (1 : ι → ℝ)) y = tropAsymMaxDist x y := by
  rw [tropAsymMaxDist_def, show (fun i ↦ y i - (x + c • (1 : ι → ℝ)) i) =
    fun i ↦ (y + (-c) • (1 : ι → ℝ)) i - x i by ext i; simp; ring,
    ← tropAsymMaxDist_def, tropAsymMaxDist_add_smul_one_right]
theorem tropAsymMaxDist_add_smul_one (x y : ι → ℝ) (c₁ c₂ : ℝ) :
    tropAsymMaxDist (x + c₁ • (1 : ι → ℝ)) (y + c₂ • (1 : ι → ℝ)) = tropAsymMaxDist x y := by simp
@[simp] theorem tropAsymMinDist_add_smul_one_left (x y : ι → ℝ) (c : ℝ) :
    tropAsymMinDist (x + c • (1 : ι → ℝ)) y = tropAsymMinDist x y := by
  rw [tropAsymMinDist_eq_tropAsymMaxDist_symm, tropAsymMaxDist_add_smul_one_right,
    ← tropAsymMinDist_eq_tropAsymMaxDist_symm]
@[simp] theorem tropAsymMinDist_add_smul_one_right (x y : ι → ℝ) (c : ℝ) :
    tropAsymMinDist x (y + c • (1 : ι → ℝ)) = tropAsymMinDist x y := by
  rw [tropAsymMinDist_eq_tropAsymMaxDist_symm, tropAsymMaxDist_add_smul_one_left,
    ← tropAsymMinDist_eq_tropAsymMaxDist_symm]
theorem tropAsymMinDist_add_smul_one (x y : ι → ℝ) (c₁ c₂ : ℝ) :
    tropAsymMinDist (x + c₁ • (1 : ι → ℝ)) (y + c₂ • (1 : ι → ℝ)) = tropAsymMinDist x y := by simp

/-- The symmetric tropical distance is `1 / |ι|` times the sum of the two asymmetric distances. -/
theorem tropDist_eq_inv_card_mul_add_asym [Nonempty ι] (x y : ι → ℝ) :
    tropDist x y =
      (1 / (Fintype.card ι : ℝ)) * (tropAsymMinDist x y + tropAsymMaxDist x y) := by
  have hq : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [tropDist_eq_sup'_sub_inf', tropAsymMinDist_of_nonempty, tropAsymMaxDist_of_nonempty]
  field_simp [hq]; ring

end TropNormDist

/-! ### 2. The tropical projective torus `TropProjTorus ι` -/

/-- The lineality subspace `ℝ ∙ 1` of constant vectors in `ι → ℝ`. -/
def linealitySubmodule (ι : Type*) : Submodule ℝ (ι → ℝ) := ℝ ∙ (1 : ι → ℝ)
lemma linealitySubmodule_def (ι : Type*) : linealitySubmodule ι = (ℝ ∙ (1 : ι → ℝ)) := by rfl
lemma mem_linealitySubmodule_iff {ι : Type*} {v : ι → ℝ} :
    v ∈ linealitySubmodule ι ↔ ∃ c : ℝ, v = c • (1 : ι → ℝ) := by
  rw [linealitySubmodule_def, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- The tropical projective torus `(ι → ℝ) / ℝ ∙ 1`, carrying the exact tropical norm and metric. -/
@[ext] structure TropProjTorus (ι : Type*) where
  /-- Construct a point of `TropProjTorus ι` from an equivalence class in the quotient. -/
  ofQuot ::
  /-- Underlying equivalence class in `(ι → ℝ) ⧸ linealitySubmodule ι`. -/
  toQuot : (ι → ℝ) ⧸ linealitySubmodule ι

namespace TropProjTorus
section Algebraic
variable {ι : Type*}

instance instZero : Zero (TropProjTorus ι) := ⟨⟨0⟩⟩
instance instAdd : Add (TropProjTorus ι) := ⟨fun x y ↦ ⟨x.toQuot + y.toQuot⟩⟩
instance instNeg : Neg (TropProjTorus ι) := ⟨fun x ↦ ⟨-x.toQuot⟩⟩
instance instSub : Sub (TropProjTorus ι) := ⟨fun x y ↦ ⟨x.toQuot - y.toQuot⟩⟩
instance instSMulNat : SMul ℕ (TropProjTorus ι) := ⟨fun n x ↦ ⟨n • x.toQuot⟩⟩
instance instSMulInt : SMul ℤ (TropProjTorus ι) := ⟨fun n x ↦ ⟨n • x.toQuot⟩⟩
instance instSMulReal : SMul ℝ (TropProjTorus ι) := ⟨fun c x ↦ ⟨c • x.toQuot⟩⟩

/-- Additive commutative group structure on `TropProjTorus ι`. -/
instance instAddCommGroup : AddCommGroup (TropProjTorus ι) :=
  Function.Injective.addCommGroup toQuot (fun _ _ ↦ TropProjTorus.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `TropProjTorus ι`. -/
instance instModuleReal : Module ℝ (TropProjTorus ι) :=
  Function.Injective.module ℝ ⟨⟨toQuot, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ TropProjTorus.ext)
    fun _ _ ↦ rfl

/-- Linear equivalence with the underlying quotient `(ι → ℝ) ⧸ linealitySubmodule ι`. -/
def equivQuot : TropProjTorus ι ≃ₗ[ℝ] ((ι → ℝ) ⧸ linealitySubmodule ι) :=
  { toFun := toQuot, invFun := ofQuot, map_add' := fun _ _ ↦ by rfl,
    map_smul' := fun _ _ ↦ by rfl, left_inv := fun _ ↦ by rfl, right_inv := fun _ ↦ by rfl }

/-- Canonical `ℝ`-linear quotient projection `(ι → ℝ) →ₗ[ℝ] TropProjTorus ι`. -/
def mk : (ι → ℝ) →ₗ[ℝ] TropProjTorus ι := equivQuot.symm.toLinearMap.comp (linealitySubmodule ι).mkQ
lemma mk_def (x : ι → ℝ) : mk x = ⟨Submodule.Quotient.mk x⟩ := by rfl

/-- Surjectivity of `TropProjTorus.mk`. -/
theorem mk_surjective : Function.Surjective (mk (ι := ι)) := fun q ↦
  let ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (linealitySubmodule ι) q.toQuot
  ⟨x, TropProjTorus.ext hx⟩

/-- Quotient induction principle for `TropProjTorus ι`. -/
@[elab_as_elim] theorem induction_on {motive : TropProjTorus ι → Prop} (q : TropProjTorus ι)
    (h : ∀ x : ι → ℝ, motive (mk x)) : motive q := let ⟨x, hx⟩ := mk_surjective q; hx ▸ h x

/-- Two vectors project to the same point of `TropProjTorus ι` iff they differ by `c • 1`. -/
theorem mk_eq_mk_iff {x y : ι → ℝ} : mk x = mk y ↔ ∃ c : ℝ, y = x + c • (1 : ι → ℝ) := by
  rw [mk_def, mk_def, TropProjTorus.ext_iff, Submodule.Quotient.eq, mem_linealitySubmodule_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨-c, by ext i; have := congr_fun hc i; simp at this ⊢; linarith⟩,
    fun ⟨c, h⟩ ↦ ⟨-c, by subst h; ext i; simp⟩⟩

theorem mk_eq_zero_iff {x : ι → ℝ} : mk x = 0 ↔ ∃ c : ℝ, x = c • (1 : ι → ℝ) := by
  rw [← mk.map_zero, mk_eq_mk_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨-c, by ext i; have := congr_fun hc i; simp at this ⊢; linarith⟩,
    fun ⟨c, h⟩ ↦ ⟨-c, by subst h; ext i; simp⟩⟩

@[simp] theorem mk_one : mk (1 : ι → ℝ) = 0 := mk_eq_zero_iff.2 ⟨1, by simp⟩
theorem mk_smul_one (c : ℝ) : mk (c • (1 : ι → ℝ)) = 0 := by rw [mk.map_smul, mk_one, smul_zero]

instance instSubsingleton [Subsingleton ι] : Subsingleton (TropProjTorus ι) := ⟨fun x y ↦ by
  induction x using induction_on with | h u =>
  induction y using induction_on with | h v =>
  refine mk_eq_mk_iff.2 ?_
  by_cases h : Nonempty ι
  · obtain ⟨i₀⟩ := h; exact ⟨v i₀ - u i₀, funext fun i ↦ by rw [Subsingleton.elim i i₀]; simp⟩
  · exact ⟨0, funext fun i ↦ (h ⟨i⟩).elim⟩⟩

/-- Finite-dimensionality of `TropProjTorus ι` over `ℝ`. -/
instance instFiniteDimensional [Finite ι] : FiniteDimensional ℝ (TropProjTorus ι) :=
  Module.Finite.equiv equivQuot.symm

end Algebraic
section Metric
variable {ι : Type*} [Fintype ι]

/-- Exact tropical `NormedAddCommGroup` structure on `TropProjTorus ι`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (TropProjTorus ι) where
  norm q := Quotient.liftOn' q.toQuot tropNorm fun x y h ↦ by
    obtain ⟨c, rfl⟩ := mk_eq_mk_iff.1 (TropProjTorus.ext (Quotient.sound' h))
    exact (tropNorm_add_smul_one x c).symm
  dist p q := Quotient.liftOn₂' p.toQuot q.toQuot tropDist fun x₁ y₁ x₂ y₂ hx hy ↦ by
    obtain ⟨c₁, rfl⟩ := mk_eq_mk_iff.1 (TropProjTorus.ext (Quotient.sound' hx))
    obtain ⟨c₂, rfl⟩ := mk_eq_mk_iff.1 (TropProjTorus.ext (Quotient.sound' hy))
    exact (tropDist_add_smul_one x₁ y₁ c₁ c₂).symm
  dist_self p := by induction p using induction_on with | h x => exact tropDist_self x
  dist_comm p q := by
    induction p using induction_on with | h x =>
    induction q using induction_on with | h y => exact tropDist_comm x y
  dist_triangle p q r := by
    induction p using induction_on with | h x =>
    induction q using induction_on with | h y =>
    induction r using induction_on with | h z => exact tropDist_triangle x y z
  eq_of_dist_eq_zero {p q} h := by
    induction p using induction_on with | h x =>
    induction q using induction_on with | h y =>
    change tropDist x y = 0 at h; rw [tropDist_def, tropNorm_eq_zero_iff] at h
    refine mk_eq_mk_iff.2 ?_
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      refine ⟨y i₀ - x i₀, funext fun i ↦ ?_⟩
      have hi := h i i₀; simp only [Pi.sub_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; linarith
    · exact ⟨0, funext fun i ↦ (hne ⟨i⟩).elim⟩
  dist_eq p q := by
    induction p using induction_on with | h x =>
    induction q using induction_on with | h y =>
    change tropDist x y = tropNorm (-x + y); rw [tropDist_def]; congr 1; ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring

@[simp] theorem norm_mk (x : ι → ℝ) : ‖mk x‖ = tropNorm x := by rfl
@[simp] theorem dist_mk (x y : ι → ℝ) : dist (mk x) (mk y) = tropDist x y := by rfl

/-- Real normed space structure on `TropProjTorus ι`. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ (TropProjTorus ι) where
  norm_smul_le c p := by
    induction p using induction_on with | h x =>
    rw [← mk.map_smul, norm_mk, norm_mk, Real.norm_eq_abs, tropNorm_smul]

instance instNontrivial [Nontrivial ι] : Nontrivial (TropProjTorus ι) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι; classical
  refine ⟨mk (fun k ↦ if k = i then (1 : ℝ) else 0), 0, fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := mk_eq_zero_iff.1 h
  have hi := congr_fun hc i; have hj := congr_fun hc j; simp [hij.symm] at hi hj; linarith

/-- Min-plus asymmetric tropical distance descended to `TropProjTorus ι`. -/
noncomputable def asymMinDist (p q : TropProjTorus ι) : ℝ :=
  Quotient.liftOn₂' p.toQuot q.toQuot tropAsymMinDist fun x₁ y₁ x₂ y₂ hx hy ↦ by
    obtain ⟨c₁, rfl⟩ := mk_eq_mk_iff.1 (TropProjTorus.ext (Quotient.sound' hx))
    obtain ⟨c₂, rfl⟩ := mk_eq_mk_iff.1 (TropProjTorus.ext (Quotient.sound' hy))
    exact (tropAsymMinDist_add_smul_one x₁ y₁ c₁ c₂).symm

/-- Max-plus asymmetric tropical distance descended to `TropProjTorus ι`. -/
noncomputable def asymMaxDist (p q : TropProjTorus ι) : ℝ :=
  Quotient.liftOn₂' p.toQuot q.toQuot tropAsymMaxDist fun x₁ y₁ x₂ y₂ hx hy ↦ by
    obtain ⟨c₁, rfl⟩ := mk_eq_mk_iff.1 (TropProjTorus.ext (Quotient.sound' hx))
    obtain ⟨c₂, rfl⟩ := mk_eq_mk_iff.1 (TropProjTorus.ext (Quotient.sound' hy))
    exact (tropAsymMaxDist_add_smul_one x₁ y₁ c₁ c₂).symm

@[simp] theorem asymMinDist_mk (x y : ι → ℝ) : asymMinDist (mk x) (mk y) = tropAsymMinDist x y := by
  rfl
@[simp] theorem asymMaxDist_mk (x y : ι → ℝ) : asymMaxDist (mk x) (mk y) = tropAsymMaxDist x y := by
  rfl
@[simp] theorem asymMinDist_self (x : TropProjTorus ι) : asymMinDist x x = 0 := by
  induction x using induction_on with | h u => exact tropAsymMinDist_self u
@[simp] theorem asymMaxDist_self (x : TropProjTorus ι) : asymMaxDist x x = 0 := by
  induction x using induction_on with | h u => exact tropAsymMaxDist_self u
theorem asymMinDist_eq_asymMaxDist_symm (x y : TropProjTorus ι) :
    asymMinDist x y = asymMaxDist y x := by
  induction x using induction_on with | h u =>
  induction y using induction_on with | h v => exact tropAsymMinDist_eq_tropAsymMaxDist_symm u v
theorem asymMinDist_nonneg (x y : TropProjTorus ι) : 0 ≤ asymMinDist x y := by
  induction x using induction_on with | h u =>
  induction y using induction_on with | h v => exact tropAsymMinDist_nonneg u v
theorem asymMaxDist_nonneg (x y : TropProjTorus ι) : 0 ≤ asymMaxDist x y := by
  induction x using induction_on with | h u =>
  induction y using induction_on with | h v => exact tropAsymMaxDist_nonneg u v
theorem asymMinDist_triangle (x y z : TropProjTorus ι) :
    asymMinDist x z ≤ asymMinDist x y + asymMinDist y z := by
  induction x using induction_on with | h u =>
  induction y using induction_on with | h v =>
  induction z using induction_on with | h w => exact tropAsymMinDist_triangle u v w
theorem asymMaxDist_triangle (x y z : TropProjTorus ι) :
    asymMaxDist x z ≤ asymMaxDist x y + asymMaxDist y z := by
  induction x using induction_on with | h u =>
  induction y using induction_on with | h v =>
  induction z using induction_on with | h w => exact tropAsymMaxDist_triangle u v w

/-- Averaging identity for `dist` on `TropProjTorus ι` via `asymMinDist` and `asymMaxDist`. -/
theorem dist_eq_inv_card_mul_add_asym [Nonempty ι] (x y : TropProjTorus ι) :
    dist x y = (1 / (Fintype.card ι : ℝ)) * (asymMinDist x y + asymMaxDist x y) := by
  induction x using induction_on with | h u =>
  induction y using induction_on with | h v => exact tropDist_eq_inv_card_mul_add_asym u v

/-- If `dist x y < 2 * r` on `TropProjTorus ι` (`[Nonempty ι]`) and `mk w = x`, then `y` has an
additive perturbation representative `w + ε` with `|ε i| < r` in every coordinate. -/
theorem exists_rep_add_lt_of_dist_lt [Nonempty ι] {x y : TropProjTorus ι} {w : ι → ℝ} {r : ℝ}
    (hw : mk w = x) (hd : dist x y < 2 * r) :
    ∃ ε : ι → ℝ, (∀ i : ι, |ε i| < r) ∧ mk (w + ε) = y := by
  subst hw; obtain ⟨u, rfl⟩ := mk_surjective y; rw [dist_mk, tropDist_eq_sup'_sub_inf'] at hd
  set c := (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ u i - w i) +
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ u i - w i)) / 2
  refine ⟨fun i ↦ u i - w i - c, fun i ↦ ?_, mk_eq_mk_iff.2 ⟨c, ?_⟩⟩
  · rw [abs_lt]; constructor <;> dsimp [c] <;>
      linarith [Finset.le_sup' (fun j ↦ u j - w j) (Finset.mem_univ i),
        Finset.inf'_le (fun j ↦ u j - w j) (Finset.mem_univ i)]
  · ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; ring

/-- Coordinatewise `L^∞` perturbations bounded strictly by `r > 0` move `mk w` by `< 2 * r`. -/
theorem dist_mk_add_lt_two_mul {w ε : ι → ℝ} {r : ℝ} (hr : 0 < r) (hε : ∀ i : ι, |ε i| < r) :
    dist (mk w) (mk (w + ε)) < 2 * r := by
  rw [dist_mk, tropDist_def, add_sub_cancel_left]; exact tropNorm_lt_two_mul_of_abs_lt hr hε

end Metric
end TropProjTorus

/-! ### 3. Tropical projective space `TropProjSpace ι`, `tconv`, and tropical projection -/

section TropProjSpaceAndConv
variable {ι : Type*}

/-- A vector over `WithBot ℝ` is tropically nonzero if at least one coordinate is not `⊥`. -/
def IsTropNonzero (v : ι → WithBot ℝ) : Prop := ∃ i : ι, v i ≠ ⊥
lemma isTropNonzero_def (v : ι → WithBot ℝ) : IsTropNonzero v = (∃ i : ι, v i ≠ ⊥) := by rfl
@[simp] theorem isTropNonzero_coe [Nonempty ι] (x : ι → ℝ) :
    IsTropNonzero (fun i ↦ (x i : WithBot ℝ)) := let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, WithBot.coe_ne_bot⟩

/-- Tropical scalar action of `c : ℝ` on `ι → WithBot ℝ` by coordinatewise addition of `↑c`. -/
def tropRealAct (c : ℝ) (v : ι → WithBot ℝ) : ι → WithBot ℝ := fun i ↦ (c : WithBot ℝ) + v i
lemma tropRealAct_def (c : ℝ) (v : ι → WithBot ℝ) :
    tropRealAct c v = fun i ↦ (c : WithBot ℝ) + v i := by rfl
@[simp] lemma tropRealAct_apply (c : ℝ) (v : ι → WithBot ℝ) (i : ι) :
    tropRealAct c v i = (c : WithBot ℝ) + v i := by rfl
private lemma coe_add_eq_bot_iff (c : ℝ) (a : WithBot ℝ) :
    (c : WithBot ℝ) + a = ⊥ ↔ a = ⊥ := by cases a <;> simp [← WithBot.coe_add]
@[simp] theorem tropRealAct_zero (v : ι → WithBot ℝ) : tropRealAct 0 v = v := by
  ext i; rw [tropRealAct_apply]; cases v i <;> simp
theorem tropRealAct_add (c₁ c₂ : ℝ) (v : ι → WithBot ℝ) :
    tropRealAct (c₁ + c₂) v = tropRealAct c₁ (tropRealAct c₂ v) := by
  ext i; rw [tropRealAct_apply, tropRealAct_apply, tropRealAct_apply]
  cases v i with | bot => simp | coe _ => simp only [← WithBot.coe_add, WithBot.coe_inj]; ring
theorem IsTropNonzero.tropRealAct {v : ι → WithBot ℝ} (hv : IsTropNonzero v) (c : ℝ) :
    IsTropNonzero (tropRealAct c v) :=
  let ⟨i, hi⟩ := hv; ⟨i, by simpa [tropRealAct_apply, coe_add_eq_bot_iff] using hi⟩

private lemma coe_add_le_iff_le_neg_add (c : ℝ) (a b : WithBot ℝ) :
    (c : WithBot ℝ) + a ≤ b ↔ a ≤ ((-c : ℝ) : WithBot ℝ) + b := by
  cases a with
  | bot => simp
  | coe _ =>
    cases b with
    | bot => simp
    | coe _ =>
      simp only [← WithBot.coe_add, WithBot.coe_le_coe]; constructor <;> intro h <;> linarith

private lemma coe_add_finset_sup {α : Type*} (c : ℝ) (s : Finset α) (f : α → WithBot ℝ) :
    (c : WithBot ℝ) + s.sup f = s.sup (fun a ↦ (c : WithBot ℝ) + f a) := by
  refine le_antisymm ?_ (Finset.sup_le fun _ ha ↦ add_le_add_right (Finset.le_sup ha) _)
  rw [coe_add_le_iff_le_neg_add]; refine Finset.sup_le fun a ha ↦ ?_
  rw [← coe_add_le_iff_le_neg_add]; exact Finset.le_sup (f := fun b ↦ (c : WithBot ℝ) + f b) ha

/-- Equivalence relation `(v ~ w) ↔ ∃ c : ℝ, w = tropRealAct c v` on tropically nonzero vectors. -/
def tropProjSetoid (ι : Type*) : Setoid {v : ι → WithBot ℝ // IsTropNonzero v} where
  r v w := ∃ c : ℝ, w.1 = tropRealAct c v.1
  iseqv := {
    refl v := ⟨0, (tropRealAct_zero v.1).symm⟩
    symm := fun ⟨c, hc⟩ ↦ ⟨-c, by rw [hc, ← tropRealAct_add, neg_add_cancel, tropRealAct_zero]⟩
    trans := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₂ + c₁, by rw [hc₂, hc₁, tropRealAct_add]⟩ }

/-- Tropical projective space $\mathbb{TP}^{q-1} = (\mathbb{T}^q \setminus \{-\infty \mathbf{1}\}) /
\mathbb{R}\mathbf{1}$ over index type `ι`. -/
def TropProjSpace (ι : Type*) : Type _ := Quotient (tropProjSetoid ι)

namespace TropProjSpace
/-- Quotient projection onto `TropProjSpace ι` from a tropically nonzero vector. -/
def mk (v : ι → WithBot ℝ) (hv : IsTropNonzero v) : TropProjSpace ι := Quotient.mk'' ⟨v, hv⟩

/-- Surjectivity of `TropProjSpace.mk`. -/
theorem mk_surjective (p : TropProjSpace ι) :
    ∃ (v : ι → WithBot ℝ) (hv : IsTropNonzero v), mk v hv = p :=
  let ⟨⟨v, hv⟩, h⟩ := Quotient.exists_rep p; ⟨v, hv, h⟩

@[simp] theorem mk_eq_mk_iff {v w : ι → WithBot ℝ} {hv : IsTropNonzero v} {hw : IsTropNonzero w} :
    mk v hv = mk w hw ↔ ∃ c : ℝ, w = tropRealAct c v := Quotient.eq''

/-- Canonical embedding of `TropProjTorus ι` into `TropProjSpace ι`. -/
def ofTorus [Nonempty ι] (q : TropProjTorus ι) : TropProjSpace ι :=
  Quotient.liftOn' q.toQuot (fun x ↦ mk (fun i ↦ (x i : WithBot ℝ)) (isTropNonzero_coe x))
    fun x y h ↦ by
      obtain ⟨c, rfl⟩ := TropProjTorus.mk_eq_mk_iff.1 (TropProjTorus.ext (Quotient.sound' h))
      exact mk_eq_mk_iff.2
        ⟨c, funext fun i ↦ by simp [tropRealAct_apply, ← WithBot.coe_add, add_comm]⟩

@[simp] theorem ofTorus_mk [Nonempty ι] (x : ι → ℝ) :
    ofTorus (TropProjTorus.mk x) = mk (fun i ↦ (x i : WithBot ℝ)) (isTropNonzero_coe x) := by rfl

/-- Injectivity of `TropProjSpace.ofTorus`. -/
theorem ofTorus_injective [Nonempty ι] : Function.Injective (ofTorus (ι := ι)) := by
  intro p q h
  induction p using TropProjTorus.induction_on with | h x =>
  induction q using TropProjTorus.induction_on with | h y =>
  obtain ⟨c, hc⟩ := mk_eq_mk_iff.1 h
  refine TropProjTorus.mk_eq_mk_iff.2 ⟨c, funext fun i ↦ ?_⟩
  have hi := congr_fun hc i; simp only [tropRealAct_apply, ← WithBot.coe_add, WithBot.coe_inj] at hi
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; linarith
end TropProjSpace

/-- Tropical convex hull $\mathrm{tconv}(V) \subseteq \mathbb{T}^\iota$ of `V`. -/
def tconvFinset (V : Finset (ι → WithBot ℝ)) : Set (ι → WithBot ℝ) :=
  { w | ∃ μ : (ι → WithBot ℝ) → WithBot ℝ, w = fun i ↦ V.sup (fun v ↦ μ v + v i) }
lemma tconvFinset_def (V : Finset (ι → WithBot ℝ)) : tconvFinset V =
    { w | ∃ μ : (ι → WithBot ℝ) → WithBot ℝ, w = fun i ↦ V.sup (fun v ↦ μ v + v i) } := by rfl
@[simp] theorem mem_tconvFinset_iff {V : Finset (ι → WithBot ℝ)} {w : ι → WithBot ℝ} :
    w ∈ tconvFinset V ↔
      ∃ μ : (ι → WithBot ℝ) → WithBot ℝ, w = fun i ↦ V.sup (fun v ↦ μ v + v i) := by rfl

/-- `tconvFinset V` is closed under `tropRealAct`. -/
theorem tropRealAct_mem_tconvFinset {V : Finset (ι → WithBot ℝ)} {w : ι → WithBot ℝ}
    (hw : w ∈ tconvFinset V) (c : ℝ) : tropRealAct c w ∈ tconvFinset V := by
  obtain ⟨μ, rfl⟩ := hw; refine ⟨fun v ↦ (c : WithBot ℝ) + μ v, funext fun i ↦ ?_⟩
  rw [tropRealAct_apply, coe_add_finset_sup]
  exact Finset.sup_congr rfl fun _ _ ↦ (add_assoc _ _ _).symm

/-- Every generator in `V` belongs to `tconvFinset V`. -/
theorem mem_tconvFinset_of_mem {V : Finset (ι → WithBot ℝ)} {v : ι → WithBot ℝ} (hv : v ∈ V) :
    v ∈ tconvFinset V := by
  classical
  refine ⟨fun u ↦ if u = v then 0 else ⊥, funext fun i ↦ le_antisymm ?_ ?_⟩
  · simpa using Finset.le_sup (f := fun u ↦ (if u = v then (0 : WithBot ℝ) else ⊥) + u i) hv
  · refine Finset.sup_le fun u _ ↦ ?_; dsimp only; split_ifs with huv <;> simp [huv]

/-- Projective tropical convex hull $\mathrm{tconv}(V) \subseteq \mathbb{TP}^{\iota}$. -/
def tconvTP (V : Finset (ι → WithBot ℝ)) : Set (TropProjSpace ι) :=
  { p | ∃ (w : ι → WithBot ℝ) (hw : IsTropNonzero w),
      w ∈ tconvFinset V ∧ TropProjSpace.mk w hw = p }
lemma tconvTP_def (V : Finset (ι → WithBot ℝ)) :
    tconvTP V = { p | ∃ (w : ι → WithBot ℝ) (hw : IsTropNonzero w),
      w ∈ tconvFinset V ∧ TropProjSpace.mk w hw = p } := by rfl
@[simp] theorem mk_mem_tconvTP_iff {V : Finset (ι → WithBot ℝ)} {w : ι → WithBot ℝ}
    (hw : IsTropNonzero w) : TropProjSpace.mk w hw ∈ tconvTP V ↔ w ∈ tconvFinset V := by
  rw [tconvTP_def]; refine ⟨?_, fun hmem ↦ ⟨w, hw, hmem, rfl⟩⟩
  rintro ⟨w', _, hmem, heq⟩; obtain ⟨c, rfl⟩ := TropProjSpace.mk_eq_mk_iff.1 heq
  exact tropRealAct_mem_tconvFinset hmem c
theorem ofTorus_mem_tconvTP_iff [Nonempty ι] {V : Finset (ι → WithBot ℝ)} {x : ι → ℝ} :
    TropProjSpace.ofTorus (TropProjTorus.mk x) ∈ tconvTP V ↔
      (fun i ↦ (x i : WithBot ℝ)) ∈ tconvFinset V := by
  rw [TropProjSpace.ofTorus_mk, mk_mem_tconvTP_iff]
end TropProjSpaceAndConv

section TropicalProjection
variable {ι : Type*} [Fintype ι]

/-- Tropical residuation coefficient $\lambda_v(x) = \min_{e : v_e \neq -\infty} (x_e - v_e)$. -/
noncomputable def tropCoeff (x : ι → ℝ) (v : ι → WithBot ℝ) : ℝ :=
  if h : (Finset.univ.filter (fun e ↦ v e ≠ ⊥)).Nonempty then
    (Finset.univ.filter (fun e ↦ v e ≠ ⊥)).inf' h (fun e ↦ x e - (v e).unbotD 0) else 0
lemma tropCoeff_def (x : ι → ℝ) (v : ι → WithBot ℝ) :
    tropCoeff x v = if h : (Finset.univ.filter (fun e ↦ v e ≠ ⊥)).Nonempty then
      (Finset.univ.filter (fun e ↦ v e ≠ ⊥)).inf' h (fun e ↦ x e - (v e).unbotD 0) else 0 := by rfl

/-- Residuation characterizing `tropCoeff x v` as the largest real `c` with `c ⊙ v ≤ x`. -/
theorem tropCoeff_le_iff {x : ι → ℝ} {v : ι → WithBot ℝ} (hv : IsTropNonzero v) {c : ℝ} :
    (c : WithBot ℝ) ≤ (tropCoeff x v : WithBot ℝ) ↔
      ∀ e : ι, (c : WithBot ℝ) + v e ≤ (x e : WithBot ℝ) := by
  obtain ⟨i, hi⟩ := hv
  have hne : (Finset.univ.filter (fun e ↦ v e ≠ ⊥)).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  simp only [tropCoeff, hne, ↓reduceDIte, WithBot.coe_le_coe, Finset.le_inf'_iff,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h e ↦ ?_, fun h e he ↦ ?_⟩
  · cases hve : v e with
    | bot => simp
    | coe _ =>
      have hr := h e (by simp [hve]); simp only [hve, WithBot.unbotD_coe] at hr
      rw [← WithBot.coe_add, WithBot.coe_le_coe]; linarith
  · cases hve : v e with
    | bot => exact (he hve).elim
    | coe _ =>
      have hr := h e; rw [hve, ← WithBot.coe_add, WithBot.coe_le_coe] at hr
      simp only [WithBot.unbotD_coe]; linarith

private lemma tropCoeff_mono {u w : ι → ℝ} (huw : u ≤ w) (v : ι → WithBot ℝ) :
    tropCoeff u v ≤ tropCoeff w v := by
  by_cases h : (Finset.univ.filter (fun e ↦ v e ≠ ⊥)).Nonempty
  · simp only [tropCoeff, h, ↓reduceDIte]
    exact Finset.le_inf' h _ fun e he ↦ by
      linarith [Finset.inf'_le (fun f ↦ u f - (v f).unbotD 0) he, huw e]
  · simp [tropCoeff, h]

private lemma tropCoeff_add_smul_one_of_nonzero {x : ι → ℝ} {v : ι → WithBot ℝ}
    (hv : IsTropNonzero v) (c : ℝ) : tropCoeff (x + c • (1 : ι → ℝ)) v = c + tropCoeff x v := by
  obtain ⟨i, hi⟩ := hv
  have hne : (Finset.univ.filter (fun e ↦ v e ≠ ⊥)).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  simp only [tropCoeff, hne, ↓reduceDIte]
  rw [show (fun f : ι ↦ (x + c • (1 : ι → ℝ)) f - (v f).unbotD 0) =
    fun f ↦ x f + c - (v f).unbotD 0 by ext f; simp]
  refine le_antisymm ?_ (Finset.le_inf' hne _ fun _ he ↦ by
    linarith [Finset.inf'_le (fun f ↦ x f - (v f).unbotD 0) he])
  obtain ⟨e, he, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun f ↦ x f - (v f).unbotD 0)
  rw [hmin]; linarith [Finset.inf'_le (fun f ↦ x f + c - (v f).unbotD 0) he]

/-- Extended tropical residuation coefficient on `ι → WithBot ℝ`. -/
noncomputable def tropCoeffTP (x v : ι → WithBot ℝ) : WithBot ℝ :=
  if h : (Finset.univ.filter (fun e ↦ v e ≠ ⊥)).Nonempty then
    if ∀ e ∈ Finset.univ.filter (fun e ↦ v e ≠ ⊥), x e ≠ ⊥ then
      (((Finset.univ.filter (fun e ↦ v e ≠ ⊥)).inf' h
        (fun e ↦ (x e).unbotD 0 - (v e).unbotD 0) : ℝ) : WithBot ℝ) else ⊥ else ⊥

/-- Tropical projection map on ambient `WithBot ℝ` vectors onto `tconvFinset V`. -/
noncomputable def tropProjTPVec (V : Finset (ι → WithBot ℝ)) (x : ι → WithBot ℝ) :
    ι → WithBot ℝ := fun j ↦ V.sup (fun v ↦ tropCoeffTP x v + v j)
lemma tropProjTPVec_def (V : Finset (ι → WithBot ℝ)) (x : ι → WithBot ℝ) :
    tropProjTPVec V x = fun j ↦ V.sup (fun v ↦ tropCoeffTP x v + v j) := by rfl
theorem tropProjTPVec_mem_tconvFinset (V : Finset (ι → WithBot ℝ)) (x : ι → WithBot ℝ) :
    tropProjTPVec V x ∈ tconvFinset V := ⟨tropCoeffTP x, rfl⟩

/-- Real-valued tropical projection of `x : ι → ℝ` onto `V : Finset (ι → WithBot ℝ)`. -/
noncomputable def tropProjReal (V : Finset (ι → WithBot ℝ)) (x : ι → ℝ) : ι → ℝ :=
  fun j ↦ (V.sup (fun v ↦ (tropCoeff x v : WithBot ℝ) + v j)).unbotD (x j)
lemma tropProjReal_def (V : Finset (ι → WithBot ℝ)) (x : ι → ℝ) : tropProjReal V x =
    fun j ↦ (V.sup (fun v ↦ (tropCoeff x v : WithBot ℝ) + v j)).unbotD (x j) := by rfl
lemma tropProjReal_apply (V : Finset (ι → WithBot ℝ)) (x : ι → ℝ) (j : ι) : tropProjReal V x j =
    (V.sup (fun v ↦ (tropCoeff x v : WithBot ℝ) + v j)).unbotD (x j) := by rfl

/-- Under coordinatewise support coverage `∀ j, ∃ v ∈ V, v j ≠ ⊥`, the `j`-th coordinate of
`tropProjReal V x` equals `V.sup (fun v ↦ tropCoeff x v + v j)` in `WithBot ℝ`. -/
theorem coe_tropProjReal_apply {V : Finset (ι → WithBot ℝ)}
    (hV_cov : ∀ j : ι, ∃ v ∈ V, v j ≠ ⊥) (x : ι → ℝ) (j : ι) :
    ((tropProjReal V x j : ℝ) : WithBot ℝ) = V.sup (fun v ↦ (tropCoeff x v : WithBot ℝ) + v j) := by
  obtain ⟨v₀, hv₀, hv₀j⟩ := hV_cov j
  have hne_bot : V.sup (fun v ↦ (tropCoeff x v : WithBot ℝ) + v j) ≠ ⊥ := fun hbot ↦ hv₀j <| by
    have hle : (tropCoeff x v₀ : WithBot ℝ) + v₀ j ≤ ⊥ :=
      hbot ▸ Finset.le_sup (f := fun v ↦ (tropCoeff x v : WithBot ℝ) + v j) hv₀
    rwa [le_bot_iff, coe_add_eq_bot_iff] at hle
  rw [tropProjReal_apply]
  cases h : V.sup (fun v ↦ (tropCoeff x v : WithBot ℝ) + v j) with
  | bot => exact (hne_bot h).elim | coe _ => rfl

/-- Compatibility of `tropProjReal V` with `tropProjTPVec V` on `(x : ι → WithBot ℝ)`. -/
theorem coe_tropProjReal_eq_tropProjTPVec {V : Finset (ι → WithBot ℝ)}
    (hV_nz : ∀ v ∈ V, IsTropNonzero v) (hV_cov : ∀ j : ι, ∃ v ∈ V, v j ≠ ⊥) (x : ι → ℝ) :
    (fun j ↦ (tropProjReal V x j : WithBot ℝ)) = tropProjTPVec V (fun j ↦ (x j : WithBot ℝ)) := by
  ext j; rw [coe_tropProjReal_apply hV_cov, tropProjTPVec_def]
  refine Finset.sup_congr rfl fun v hv ↦ ?_
  obtain ⟨i, hi⟩ := hV_nz v hv
  have hne : (Finset.univ.filter (fun e ↦ v e ≠ ⊥)).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  simp [tropCoeffTP, tropCoeff, hne]

/-- `tropProjReal V x` lies in `tconvFinset V`. -/
theorem tropProjReal_mem_tconvFinset {V : Finset (ι → WithBot ℝ)}
    (hV_cov : ∀ j : ι, ∃ v ∈ V, v j ≠ ⊥) (x : ι → ℝ) :
    (fun j ↦ (tropProjReal V x j : WithBot ℝ)) ∈ tconvFinset V :=
  ⟨fun v ↦ (tropCoeff x v : WithBot ℝ), funext (coe_tropProjReal_apply hV_cov x)⟩

/-- `tropProjReal V x` is coordinatewise bounded above by `x`. -/
theorem tropProjReal_le {V : Finset (ι → WithBot ℝ)}
    (hV_nz : ∀ v ∈ V, IsTropNonzero v) (hV_cov : ∀ j : ι, ∃ v ∈ V, v j ≠ ⊥) (x : ι → ℝ) :
    tropProjReal V x ≤ x := fun j ↦ by
  rw [← WithBot.coe_le_coe, coe_tropProjReal_apply hV_cov]
  exact Finset.sup_le fun v hv ↦ ((tropCoeff_le_iff (hV_nz v hv)).1 le_rfl) j

/-- `tropProjReal V x` is the greatest vector in `tconvFinset V ∩ ℝ^ι` coordinatewise below `x`. -/
theorem le_tropProjReal {V : Finset (ι → WithBot ℝ)}
    (hV_nz : ∀ v ∈ V, IsTropNonzero v) (hV_cov : ∀ j : ι, ∃ v ∈ V, v j ≠ ⊥)
    {x y : ι → ℝ} (hy : (fun j ↦ (y j : WithBot ℝ)) ∈ tconvFinset V) (hyx : y ≤ x) :
    y ≤ tropProjReal V x := by
  obtain ⟨μ, hμ⟩ := hy; intro j
  rw [← WithBot.coe_le_coe, coe_tropProjReal_apply hV_cov, congr_fun hμ j]
  refine Finset.sup_mono_fun fun v hv ↦ ?_
  cases hμv : μ v with
  | bot => simp
  | coe c =>
    refine add_le_add_left ((tropCoeff_le_iff (hV_nz v hv)).2 fun e ↦ ?_) (v j)
    have hle : (c : WithBot ℝ) + v e ≤ (y e : WithBot ℝ) := by
      rw [congr_fun hμ e, ← hμv]; exact Finset.le_sup (f := fun u ↦ μ u + u e) hv
    exact hle.trans (WithBot.coe_le_coe.2 (hyx e))

/-- Idempotence of `tropProjReal V` on points already lying in `tconvFinset V`. -/
theorem tropProjReal_eq_self {V : Finset (ι → WithBot ℝ)}
    (hV_nz : ∀ v ∈ V, IsTropNonzero v) (hV_cov : ∀ j : ι, ∃ v ∈ V, v j ≠ ⊥)
    {x : ι → ℝ} (hx : (fun j ↦ (x j : WithBot ℝ)) ∈ tconvFinset V) : tropProjReal V x = x :=
  le_antisymm (tropProjReal_le hV_nz hV_cov x) (le_tropProjReal hV_nz hV_cov hx le_rfl)

/-- Monotonicity of `tropProjReal V` with respect to the coordinatewise order on `ι → ℝ`. -/
theorem tropProjReal_mono (V : Finset (ι → WithBot ℝ)) : Monotone (tropProjReal V) := by
  intro u w huw j; rw [tropProjReal_apply, tropProjReal_apply]
  set su := V.sup (fun v ↦ (tropCoeff u v : WithBot ℝ) + v j)
  set sw := V.sup (fun v ↦ (tropCoeff w v : WithBot ℝ) + v j)
  have hle : su ≤ sw := Finset.sup_mono_fun fun v _ ↦
    add_le_add_left (WithBot.coe_le_coe.2 (tropCoeff_mono huw v)) (v j)
  have hbot_iff : su = ⊥ ↔ sw = ⊥ := by
    simp only [su, sw, Finset.sup_eq_bot_iff, coe_add_eq_bot_iff]
  cases hsu : su with
  | bot => rw [hbot_iff.1 hsu]; exact huw j
  | coe _ =>
    cases hsw : sw with
    | bot => exact (WithBot.coe_ne_bot (hsu.symm.trans (hbot_iff.2 hsw))).elim
    | coe _ => rw [hsu, hsw, WithBot.coe_le_coe] at hle; simpa [hsw] using hle

/-- Shift equivariance of `tropProjReal V` along constant vectors `c • 1`. -/
@[simp] theorem tropProjReal_add_smul_one (V : Finset (ι → WithBot ℝ)) (x : ι → ℝ) (c : ℝ) :
    tropProjReal V (x + c • (1 : ι → ℝ)) = tropProjReal V x + c • (1 : ι → ℝ) := by
  ext j; simp only [tropProjReal_apply, Pi.add_apply]
  rw [show V.sup (fun v ↦ (tropCoeff (x + c • (1 : ι → ℝ)) v : WithBot ℝ) + v j) =
      (c : WithBot ℝ) + V.sup (fun v ↦ (tropCoeff x v : WithBot ℝ) + v j) by
    rw [coe_add_finset_sup]; refine Finset.sup_congr rfl fun v _ ↦ ?_
    cases hvj : v j with
    | bot => simp
    | coe _ =>
      rw [tropCoeff_add_smul_one_of_nonzero ⟨j, by simp [hvj]⟩ c, WithBot.coe_add, add_assoc]]
  cases V.sup (fun v ↦ (tropCoeff x v : WithBot ℝ) + v j) with
  | bot => simp
  | coe _ =>
    simp only [← WithBot.coe_add, WithBot.unbotD_coe, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one]; ring

/-- Tropical projection descended to `TropProjTorus ι`. -/
noncomputable def tropProjTorus (V : Finset (ι → WithBot ℝ)) (q : TropProjTorus ι) :
    TropProjTorus ι :=
  Quotient.liftOn' q.toQuot (fun x ↦ TropProjTorus.mk (tropProjReal V x)) fun x y h ↦ by
    obtain ⟨c, rfl⟩ := TropProjTorus.mk_eq_mk_iff.1 (TropProjTorus.ext (Quotient.sound' h))
    rw [tropProjReal_add_smul_one]; exact TropProjTorus.mk_eq_mk_iff.2 ⟨c, rfl⟩
@[simp] theorem tropProjTorus_mk (V : Finset (ι → WithBot ℝ)) (x : ι → ℝ) :
    tropProjTorus V (TropProjTorus.mk x) = TropProjTorus.mk (tropProjReal V x) := by rfl

/-- Nearest-point optimality of `tropProjReal V` in `tropDist`. -/
theorem tropDist_tropProjReal_le [Nonempty ι] {V : Finset (ι → WithBot ℝ)}
    (hV_nz : ∀ v ∈ V, IsTropNonzero v) (hV_cov : ∀ j : ι, ∃ v ∈ V, v j ≠ ⊥)
    (x : ι → ℝ) {y : ι → ℝ} (hy : (fun j ↦ (y j : WithBot ℝ)) ∈ tconvFinset V) :
    tropDist (tropProjReal V x) x ≤ tropDist y x := by
  set p := tropProjReal V x; have hpx : p ≤ x := tropProjReal_le hV_nz hV_cov x
  set m := Finset.univ.inf' Finset.univ_nonempty (fun e ↦ x e - y e)
  have hym_mem : (fun j ↦ ((y + m • (1 : ι → ℝ)) j : WithBot ℝ)) ∈ tconvFinset V := by
    rw [show (fun j ↦ ((y + m • (1 : ι → ℝ)) j : WithBot ℝ)) =
      tropRealAct m (fun j ↦ (y j : WithBot ℝ)) by
      ext j; simp [tropRealAct_apply, ← WithBot.coe_add, add_comm]]
    exact tropRealAct_mem_tconvFinset hy m
  have hym_le : y + m • (1 : ι → ℝ) ≤ x := fun e ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith [Finset.inf'_le (fun f ↦ x f - y f) (Finset.mem_univ e)]
  have hym_le_p : y + m • (1 : ι → ℝ) ≤ p := le_tropProjReal hV_nz hV_cov hym_mem hym_le
  rw [tropDist_def]; refine (tropNorm_le_iff (tropDist_nonneg y x)).2 fun i j ↦ ?_
  have hpi : y i + m ≤ p i := by simpa [Pi.add_apply, Pi.smul_apply] using hym_le_p i
  simp only [Pi.sub_apply]
  linarith [sub_nonneg.2 (hpx j), Finset.le_sup' (fun e ↦ x e - y e) (Finset.mem_univ i),
    tropDist_eq_sup'_sub_inf' y x]

/-- Nearest-point optimality of `tropProjTorus V` on `TropProjTorus ι`. -/
theorem TropProjTorus.dist_tropProjTorus_le [Nonempty ι] {V : Finset (ι → WithBot ℝ)}
    (hV_nz : ∀ v ∈ V, IsTropNonzero v) (hV_cov : ∀ j : ι, ∃ v ∈ V, v j ≠ ⊥)
    (x : TropProjTorus ι) {y : TropProjTorus ι} (hy : TropProjSpace.ofTorus y ∈ tconvTP V) :
    dist (tropProjTorus V x) x ≤ dist y x := by
  induction x using TropProjTorus.induction_on with | h u =>
  induction y using TropProjTorus.induction_on with | h w =>
  rw [ofTorus_mem_tconvTP_iff] at hy; simpa using tropDist_tropProjReal_le hV_nz hV_cov u hy

/-- Non-expansiveness of `tropProjReal V` with respect to the symmetric tropical metric. -/
theorem tropDist_tropProjReal_le_tropDist (V : Finset (ι → WithBot ℝ)) (x y : ι → ℝ) :
    tropDist (tropProjReal V x) (tropProjReal V y) ≤ tropDist x y := by
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · set M := Finset.univ.sup' h (fun e ↦ y e - x e); set m := Finset.univ.inf' h (fun e ↦ y e - x e)
    have hlow : x + m • (1 : ι → ℝ) ≤ y := fun e ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      linarith [Finset.inf'_le (fun f ↦ y f - x f) (Finset.mem_univ e)]
    have hhigh : y ≤ x + M • (1 : ι → ℝ) := fun e ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      linarith [Finset.le_sup' (fun f ↦ y f - x f) (Finset.mem_univ e)]
    have hp1 : tropProjReal V x + m • (1 : ι → ℝ) ≤ tropProjReal V y :=
      tropProjReal_add_smul_one V x m ▸ tropProjReal_mono V hlow
    have hp2 : tropProjReal V y ≤ tropProjReal V x + M • (1 : ι → ℝ) :=
      tropProjReal_add_smul_one V x M ▸ tropProjReal_mono V hhigh
    rw [tropDist_def]; refine (tropNorm_le_iff (tropDist_nonneg x y)).2 fun i j ↦ ?_
    have hi := hp2 i; have hj := hp1 j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hi hj
    have hd : tropDist x y = M - m := by
      simp only [tropDist_def, tropNorm, h, ↓reduceDIte, M, m, Pi.sub_apply]
    simp only [Pi.sub_apply, hd]; linarith
  · have : IsEmpty ι := ⟨fun i ↦ h ⟨i, Finset.mem_univ i⟩⟩; simp [tropDist_def]

/-- `tropProjTorus V` is `1`-Lipschitz (non-expansive) on `TropProjTorus ι`. -/
theorem lipschitzWith_one_tropProjTorus (V : Finset (ι → WithBot ℝ)) :
    LipschitzWith 1 (tropProjTorus V) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  induction x using TropProjTorus.induction_on with | h u =>
  induction y using TropProjTorus.induction_on with | h w =>
  simpa using tropDist_tropProjReal_le_tropDist V u w
end TropicalProjection

/-! ### 4. Fermat–Weber functional, reverse-Lipschitz bound, and Hausdorff stability -/

section FermatWeberGeneral
variable {X : Type*} [PseudoMetricSpace X] {κ : Type*} [Fintype κ]

/-- Fermat–Weber objective function $f_v(x) = \frac{1}{|\kappa|} \sum_{j \in \kappa} d(x, v_j)$. -/
noncomputable def fermatWeberFun (v : κ → X) (x : X) : ℝ :=
  (1 / (Fintype.card κ : ℝ)) * ∑ j : κ, dist x (v j)
lemma fermatWeberFun_def (v : κ → X) (x : X) :
    fermatWeberFun v x = (1 / (Fintype.card κ : ℝ)) * ∑ j : κ, dist x (v j) := by rfl

/-- Set $\mathrm{FW}(v)$ of global minimizers of `fermatWeberFun v` on `X`. -/
def fermatWeberSet (v : κ → X) : Set X := {x : X | ∀ y : X, fermatWeberFun v x ≤ fermatWeberFun v y}
lemma fermatWeberSet_def (v : κ → X) :
    fermatWeberSet v = {x : X | ∀ y : X, fermatWeberFun v x ≤ fermatWeberFun v y} := by rfl
@[simp] theorem mem_fermatWeberSet_iff {v : κ → X} {x : X} :
    x ∈ fermatWeberSet v ↔ ∀ y : X, fermatWeberFun v x ≤ fermatWeberFun v y := by rfl
theorem fermatWeberFun_nonneg (v : κ → X) (x : X) : 0 ≤ fermatWeberFun v x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)

/-- Explicit `max (sSup ...) (sSup ...)` formula for `Metric.hausdorffDist` on nonempty compacts. -/
theorem hausdorffDist_eq_max_sSup_infDist {A B : Set X}
    (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty) :
    Metric.hausdorffDist A B =
      max (sSup ((fun x ↦ Metric.infDist x B) '' A))
        (sSup ((fun y ↦ Metric.infDist y A) '' B)) := by
  set I₁ := (fun x ↦ Metric.infDist x B) '' A; set I₂ := (fun y ↦ Metric.infDist y A) '' B
  have hI₁ : IsCompact I₁ := hA.image (Metric.continuous_infDist_pt B)
  have hI₂ : IsCompact I₂ := hB.image (Metric.continuous_infDist_pt A)
  obtain ⟨x₀, hx₀A, hx₀_eq⟩ := hI₁.sSup_mem (hAne.image _)
  obtain ⟨y₀, hy₀B, hy₀_eq⟩ := hI₂.sSup_mem (hBne.image _)
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hA.isBounded hB.isBounded
  refine le_antisymm ?_ (max_le (hx₀_eq ▸ Metric.infDist_le_hausdorffDist_of_mem hx₀A hfin) ?_)
  · exact Metric.hausdorffDist_le_of_infDist
      (le_max_of_le_left (hx₀_eq ▸ Metric.infDist_nonneg))
      (fun x hx ↦ (le_csSup hI₁.bddAbove ⟨x, hx, rfl⟩).trans (le_max_left _ _))
      (fun y hy ↦ (le_csSup hI₂.bddAbove ⟨y, hy, rfl⟩).trans (le_max_right _ _))
  · rw [← hy₀_eq, Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hy₀B (by rwa [Metric.hausdorffEDist_comm])
end FermatWeberGeneral

section FermatWeberTorus
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]

/-- Classical convexity of `fermatWeberFun v` on `TropProjTorus ι`. -/
theorem convexOn_fermatWeberFun (v : κ → TropProjTorus ι) :
    ConvexOn ℝ Set.univ (fermatWeberFun v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [fermatWeberFun_def, smul_eq_mul]
  have hsum : ∑ j : κ, dist (a • x + b • y) (v j) ≤
      a * (∑ j : κ, dist x (v j)) + b * (∑ j : κ, dist y (v j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show a • x + b • y - v j = a • (x - v j) + b • (y - v j) by
        calc a • x + b • y - v j = a • x + b • y - (1 : ℝ) • v j := by rw [one_smul]
          _ = a • x + b • y - (a + b) • v j := by rw [hab]
          _ = a • (x - v j) + b • (y - v j) := by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc (1 / (Fintype.card κ : ℝ)) * ∑ j : κ, dist (a • x + b • y) (v j)
    _ ≤ (1 / (Fintype.card κ : ℝ)) * (a * ∑ j : κ, dist x (v j) + b * ∑ j : κ, dist y (v j)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = a * ((1 / (Fintype.card κ : ℝ)) * ∑ j : κ, dist x (v j)) +
        b * ((1 / (Fintype.card κ : ℝ)) * ∑ j : κ, dist y (v j)) := by ring

/-- `fermatWeberFun v` is `1`-Lipschitz on `TropProjTorus ι`. -/
theorem lipschitzWith_one_fermatWeberFun (v : κ → TropProjTorus ι) :
    LipschitzWith 1 (fermatWeberFun v) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, fermatWeberFun_def, fermatWeberFun_def, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (Fintype.card κ : ℝ))]
  have hsum : |∑ j : κ, (dist x (v j) - dist y (v j))| ≤ ∑ _j : κ, dist x y :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ abs_dist_sub_le x y (v j))
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  calc (1 / (Fintype.card κ : ℝ)) * |∑ j : κ, (dist x (v j) - dist y (v j))|
    _ ≤ (1 / (Fintype.card κ : ℝ)) * ∑ _j : κ, dist x y :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = dist x y := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard]

/-- Classical convexity of `fermatWeberSet v` on `TropProjTorus ι`. -/
theorem convex_fermatWeberSet (v : κ → TropProjTorus ι) : Convex ℝ (fermatWeberSet v) := by
  intro x hx y hy a b ha hb hab z
  have hconv := (convexOn_fermatWeberFun v).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv
  linarith [mul_le_mul_of_nonneg_left (hx z) ha, mul_le_mul_of_nonneg_left (hy z) hb,
    show a * fermatWeberFun v z + b * fermatWeberFun v z = fermatWeberFun v z by
      rw [← add_mul, hab, one_mul]]

theorem isClosed_fermatWeberSet (v : κ → TropProjTorus ι) : IsClosed (fermatWeberSet v) := by
  rw [show fermatWeberSet v =
    ⋂ y : TropProjTorus ι, {x | fermatWeberFun v x ≤ fermatWeberFun v y} by ext x; simp]
  exact isClosed_iInter fun _ ↦
    isClosed_le (lipschitzWith_one_fermatWeberFun v).continuous continuous_const

private lemma dist_le_fermatWeberFun_add (v : κ → TropProjTorus ι) (x : TropProjTorus ι) (j₀ : κ) :
    dist x (v j₀) ≤ fermatWeberFun v x + fermatWeberFun v (v j₀) := by
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hsum : ∑ _j : κ, dist x (v j₀) ≤ ∑ j : κ, (dist x (v j) + dist (v j₀) (v j)) :=
    Finset.sum_le_sum fun j _ ↦ by
      have htri := dist_triangle x (v j) (v j₀); rwa [dist_comm (v j) (v j₀)] at htri
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (Fintype.card κ : ℝ))
  rw [fermatWeberFun_def, fermatWeberFun_def]
  linarith [show (1 / (Fintype.card κ : ℝ)) * ((Fintype.card κ : ℝ) * dist x (v j₀)) =
      dist x (v j₀) by field_simp [hcard.ne']]

/-- Compactness of `fermatWeberSet v` in `TropProjTorus ι`. -/
theorem isCompact_fermatWeberSet (v : κ → TropProjTorus ι) : IsCompact (fermatWeberSet v) := by
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  refine (isCompact_closedBall (v j₀) (2 * fermatWeberFun v (v j₀))).of_isClosed_subset
    (isClosed_fermatWeberSet v) fun x hx ↦ ?_
  rw [Metric.mem_closedBall]; linarith [dist_le_fermatWeberFun_add v x j₀, hx (v j₀)]

/-- Nonemptiness of `fermatWeberSet v` in `TropProjTorus ι`. -/
theorem fermatWeberSet_nonempty (v : κ → TropProjTorus ι) : (fermatWeberSet v).Nonempty := by
  obtain ⟨j₀⟩ := ‹Nonempty κ›; set R := 2 * fermatWeberFun v (v j₀)
  have hmem0 : v j₀ ∈ Metric.closedBall (v j₀) R := by simp [R, fermatWeberFun_nonneg v (v j₀)]
  obtain ⟨x₀, -, hx₀min⟩ := (isCompact_closedBall (v j₀) R).exists_isMinOn ⟨v j₀, hmem0⟩
    (lipschitzWith_one_fermatWeberFun v).continuous.continuousOn
  refine ⟨x₀, fun y ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (v j₀) R
  · exact hx₀min hy
  · rw [Metric.mem_closedBall, not_le] at hy
    have h0 : fermatWeberFun v x₀ ≤ fermatWeberFun v (v j₀) := hx₀min hmem0
    dsimp [R] at hy; linarith [dist_le_fermatWeberFun_add v y j₀]

/-- Existence of a closest Fermat–Weber point realizing `Metric.infDist x (fermatWeberSet v)`. -/
theorem exists_mem_fermatWeberSet_dist_eq_infDist (v : κ → TropProjTorus ι) (x : TropProjTorus ι) :
    ∃ y ∈ fermatWeberSet v, Metric.infDist x (fermatWeberSet v) = dist x y :=
  (isCompact_fermatWeberSet v).exists_infDist_eq_dist (fermatWeberSet_nonempty v) x

private lemma sup'_add_eq_of_small_pert [Nonempty ι] {z η : ι → ℝ} {t : ℝ}
    (hη0 : ∀ a : ι, 0 ≤ η a) (hηt : ∀ a : ι, η a ≤ t)
    (hgap : ∀ a b : ι, z b < z a → t < z a - z b)
    (hA : (Finset.univ.filter (fun a ↦ z a = Finset.univ.sup' Finset.univ_nonempty z)).Nonempty) :
    Finset.univ.sup' Finset.univ_nonempty (fun a ↦ z a + η a) =
      Finset.univ.sup' Finset.univ_nonempty z +
        (Finset.univ.filter (fun a ↦ z a = Finset.univ.sup' Finset.univ_nonempty z)).sup' hA η := by
  set M := Finset.univ.sup' Finset.univ_nonempty z; set A := Finset.univ.filter (fun a ↦ z a = M)
  refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) ?_
  · by_cases hb : z b = M
    · have hbA : b ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩
      linarith [Finset.le_sup' η hbA]
    · obtain ⟨a₀, ha₀⟩ := hA; have ha₀z : z a₀ = M := (Finset.mem_filter.1 ha₀).2
      linarith [hgap a₀ b (lt_of_le_of_ne (ha₀z ▸ Finset.le_sup' z (Finset.mem_univ b))
        (ha₀z ▸ hb)), (hη0 a₀).trans (Finset.le_sup' η ha₀), hηt b]
  · obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_sup' hA η
    have haz : z a = Finset.univ.sup' Finset.univ_nonempty z := (Finset.mem_filter.1 ha).2
    rw [ha_eq, ← haz]; exact Finset.le_sup' (fun b ↦ z b + η b) (Finset.mem_univ a)

private lemma inf'_add_eq_of_small_pert [Nonempty ι] {z η : ι → ℝ} {t : ℝ}
    (hη0 : ∀ a : ι, 0 ≤ η a) (hηt : ∀ a : ι, η a ≤ t)
    (hgap : ∀ a b : ι, z b < z a → t < z a - z b)
    (hB : (Finset.univ.filter (fun a ↦ z a = Finset.univ.inf' Finset.univ_nonempty z)).Nonempty) :
    Finset.univ.inf' Finset.univ_nonempty (fun a ↦ z a + η a) =
      Finset.univ.inf' Finset.univ_nonempty z +
        (Finset.univ.filter (fun a ↦ z a = Finset.univ.inf' Finset.univ_nonempty z)).inf' hB η := by
  set m := Finset.univ.inf' Finset.univ_nonempty z; set B := Finset.univ.filter (fun a ↦ z a = m)
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun b _ ↦ ?_)
  · obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' hB η
    have haz : z a = Finset.univ.inf' Finset.univ_nonempty z := (Finset.mem_filter.1 ha).2
    rw [ha_eq, ← haz]; exact Finset.inf'_le (fun b ↦ z b + η b) (Finset.mem_univ a)
  · by_cases hb : z b = m
    · have hbB : b ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩
      linarith [Finset.inf'_le η hbB]
    · obtain ⟨a₀, ha₀⟩ := hB; have ha₀z : z a₀ = m := (Finset.mem_filter.1 ha₀).2
      linarith [hgap b a₀ (lt_of_le_of_ne (ha₀z ▸ Finset.inf'_le z (Finset.mem_univ b))
        (ha₀z ▸ Ne.symm hb)), (Finset.inf'_le η ha₀).trans (hηt a₀), hη0 b]

private lemma level_step_decomp [Nonempty ι] {w : ι → ℝ}
    (hinf0 : Finset.univ.inf' Finset.univ_nonempty w = 0) :
    ∃ (S : Finset ℝ) (γ : ℝ → ℝ),
      (∀ c ∈ S, 0 < c ∧ c ≤ Finset.univ.sup' Finset.univ_nonempty w ∧ 0 < γ c) ∧
      (∀ a : ι, ∑ c ∈ S, γ c * (if c ≤ w a then (1 : ℝ) else 0) = w a) ∧
      (∑ c ∈ S, γ c = Finset.univ.sup' Finset.univ_nonempty w) := by
  set V : Finset ℝ := Finset.univ.image w
  have h0V : (0 : ℝ) ∈ V := by
    obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
    exact Finset.mem_image.2 ⟨a₀, Finset.mem_univ a₀, ha₀.symm.trans hinf0⟩
  have hV_nonneg : ∀ v ∈ V, 0 ≤ v := fun v hv ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
    exact hinf0 ▸ Finset.inf'_le w (Finset.mem_univ a)
  set S : Finset ℝ := V.filter (0 < ·)
  let γ : ℝ → ℝ := fun c ↦
    if h : (V.filter (· < c)).Nonempty then c - (V.filter (· < c)).sup' h (fun v ↦ v) else 0
  have hγ_pos : ∀ c ∈ S, 0 < γ c := fun c hc ↦ by
    have hlt_ne : (V.filter (· < c)).Nonempty :=
      ⟨0, Finset.mem_filter.2 ⟨h0V, (Finset.mem_filter.1 hc).2⟩⟩
    obtain ⟨v, hv, hv_eq⟩ := Finset.exists_mem_eq_sup' hlt_ne (fun x ↦ x)
    have hγc : γ c = c - v := by simp only [γ, hlt_ne, ↓reduceDIte, hv_eq]
    linarith [(Finset.mem_filter.1 hv).2]
  have htelescope : ∀ (n : ℕ) (r : ℝ), r ∈ V → (V.filter (· ≤ r)).card = n →
      ∑ c ∈ S.filter (· ≤ r), γ c = r := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hrV hcard
      rcases eq_or_lt_of_le (hV_nonneg r hrV) with rfl | hr_pos
      · rw [show S.filter (· ≤ (0 : ℝ)) = ∅ by
          ext c; simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨-, hc1⟩ hc2; linarith]; simp
      · have hlt_ne : (V.filter (· < r)).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0V, hr_pos⟩⟩
        set r' := (V.filter (· < r)).sup' hlt_ne (fun v ↦ v)
        obtain ⟨v₀, hv₀, hv₀_eq⟩ := Finset.exists_mem_eq_sup' hlt_ne (fun v ↦ v)
        have hr'_eq : r' = v₀ := hv₀_eq
        have hr'V : r' ∈ V := hr'_eq ▸ (Finset.mem_filter.1 hv₀).1
        have hr'_lt : r' < r := hr'_eq ▸ (Finset.mem_filter.1 hv₀).2
        have hcard_lt : (V.filter (· ≤ r')).card < n := by
          rw [← hcard]; refine Finset.card_lt_card ⟨fun v hv ↦ Finset.mem_filter.2
            ⟨(Finset.mem_filter.1 hv).1, ((Finset.mem_filter.1 hv).2).trans hr'_lt.le⟩,
            fun hsub ↦ ?_⟩
          linarith [(Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hrV, le_rfl⟩))).2]
        have hsplit : S.filter (· ≤ r) = insert r (S.filter (· ≤ r')) := by
          ext c; simp only [S, Finset.mem_filter, Finset.mem_insert]; refine ⟨?_, ?_⟩
          · rintro ⟨⟨hcV, hc_pos⟩, hcr⟩
            rcases eq_or_lt_of_le hcr with rfl | hclt
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨hcV, hc_pos⟩,
                Finset.le_sup' (fun v ↦ v) (Finset.mem_filter.2 ⟨hcV, hclt⟩)⟩
          · rintro (rfl | ⟨⟨hcV, hc_pos⟩, hcr'⟩)
            · exact ⟨⟨hrV, hr_pos⟩, le_rfl⟩
            · exact ⟨⟨hcV, hc_pos⟩, hcr'.trans hr'_lt.le⟩
        have hr_notMem : r ∉ S.filter (· ≤ r') := by
          simp only [Finset.mem_filter, not_and]; intro _ hle; linarith
        rw [hsplit, Finset.sum_insert hr_notMem, ih _ hcard_lt r' hr'V rfl]
        have hγr : γ r = r - r' := by simp only [γ, hlt_ne, ↓reduceDIte, r']
        linarith
  refine ⟨S, γ, fun c hc ↦ ?_, fun a ↦ ?_, ?_⟩
  · obtain ⟨hcV, hc_pos⟩ := Finset.mem_filter.1 hc; obtain ⟨a, -, hwa⟩ := Finset.mem_image.1 hcV
    exact ⟨hc_pos, hwa ▸ Finset.le_sup' w (Finset.mem_univ a), hγ_pos c hc⟩
  · calc ∑ c ∈ S, γ c * (if c ≤ w a then (1 : ℝ) else 0)
      _ = ∑ c ∈ S, if c ≤ w a then γ c else 0 :=
          Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> ring
      _ = ∑ c ∈ S.filter (· ≤ w a), γ c := (Finset.sum_filter (· ≤ w a) γ).symm
      _ = w a := htelescope _ (w a) (Finset.mem_image_of_mem w (Finset.mem_univ a)) rfl
  · set D := Finset.univ.sup' Finset.univ_nonempty w
    obtain ⟨a₁, -, ha₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
    rw [← show S.filter (· ≤ D) = S by
      ext c; simp only [S, Finset.mem_filter, and_iff_left_iff_imp]
      rintro ⟨hcV, -⟩; obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hcV
      exact Finset.le_sup' w (Finset.mem_univ a)]
    exact htelescope _ D (Finset.mem_image.2 ⟨a₁, Finset.mem_univ a₁, ha₁.symm⟩) rfl

/-- Reverse-Lipschitz sharp lower bound on `fermatWeberFun v`: for every `x : TropProjTorus ι` and
minimizer `y₀ ∈ fermatWeberSet v`,
`(1 / |κ|) * Metric.infDist x (fermatWeberSet v) ≤ fermatWeberFun v x - fermatWeberFun v y₀`. -/
theorem infDist_fermatWeberSet_le_card_mul_sub (v : κ → TropProjTorus ι)
    (x : TropProjTorus ι) {y₀ : TropProjTorus ι} (hy₀ : y₀ ∈ fermatWeberSet v) :
    (1 / (Fintype.card κ : ℝ)) * Metric.infDist x (fermatWeberSet v) ≤
      fermatWeberFun v x - fermatWeberFun v y₀ := by
  obtain ⟨y, hy_fw, hy_dist⟩ := exists_mem_fermatWeberSet_dist_eq_infDist v x
  rw [hy_dist, ← le_antisymm (hy_fw y₀) (hy₀ y)]; set D := dist x y
  have hD_nonneg : 0 ≤ D := dist_nonneg
  rcases eq_or_lt_of_le hD_nonneg with hD0 | hD_pos
  · rw [← hD0, mul_zero, sub_nonneg]; exact hy_fw x
  have hι_ne : Nonempty ι := by
    by_contra h; have : IsEmpty ι := not_nonempty_iff.1 h
    have hxy : x = y := Subsingleton.elim x y; exact hD_pos.ne' (by simp [D, hxy])
  classical
  obtain ⟨yRep, hyRep⟩ := TropProjTorus.mk_surjective y
  obtain ⟨x₀, hx₀⟩ := TropProjTorus.mk_surjective x
  set sh := Finset.univ.inf' Finset.univ_nonempty (fun a ↦ x₀ a - yRep a)
  set xRep : ι → ℝ := x₀ + (-sh) • (1 : ι → ℝ)
  have hxRep : TropProjTorus.mk xRep = x := hx₀ ▸ (TropProjTorus.mk_eq_mk_iff.2 ⟨-sh, rfl⟩).symm
  set w : ι → ℝ := xRep - yRep
  have hw_inf : Finset.univ.inf' Finset.univ_nonempty w = 0 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun a ha ↦ ?_)
    · obtain ⟨a, ha, ha_eq⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun b ↦ x₀ b - yRep b)
      have hwa : w a = 0 := by
        simp only [w, xRep, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
          mul_one, sh, ha_eq]; ring
      linarith [Finset.inf'_le w ha]
    · have hle := Finset.inf'_le (fun b ↦ x₀ b - yRep b) ha
      simp only [w, xRep, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one]; linarith
  have hw_sup : Finset.univ.sup' Finset.univ_nonempty w = D := by
    rw [show D = tropDist yRep xRep by rw [← TropProjTorus.dist_mk, hyRep, hxRep, dist_comm],
      tropDist_eq_sup'_sub_inf']
    change Finset.univ.sup' Finset.univ_nonempty w =
      Finset.univ.sup' Finset.univ_nonempty w - Finset.univ.inf' Finset.univ_nonempty w
    rw [hw_inf, sub_zero]
  have hw_bounds : ∀ a : ι, 0 ≤ w a ∧ w a ≤ D := fun a ↦
    ⟨hw_inf ▸ Finset.inf'_le w (Finset.mem_univ a), hw_sup ▸ Finset.le_sup' w (Finset.mem_univ a)⟩
  let vRep : κ → ι → ℝ := fun j ↦ (TropProjTorus.mk_surjective (v j)).choose
  have hvRep : ∀ j : κ, TropProjTorus.mk (vRep j) = v j :=
    fun j ↦ (TropProjTorus.mk_surjective (v j)).choose_spec
  set pairs : Finset (ι × ι) := Finset.univ
  set gapsW : Finset ℝ := (pairs.image (fun p ↦ w p.1 - w p.2)).filter (0 < ·)
  set gapsZ : Finset ℝ := Finset.univ.biUnion fun j : κ ↦
    (pairs.image (fun p ↦ (yRep p.1 - vRep j p.1) - (yRep p.2 - vRep j p.2))).filter (0 < ·)
  set G : Finset ℝ := insert D (gapsW ∪ gapsZ)
  have hGne : G.Nonempty := ⟨D, Finset.mem_insert_self _ _⟩; set δ := G.inf' hGne (fun g ↦ g)
  have hδ_pos : 0 < δ := by
    obtain ⟨g, hg, hg_eq⟩ := Finset.exists_mem_eq_inf' hGne (fun g ↦ g); rw [show δ = g from hg_eq]
    rcases Finset.mem_insert.1 hg with rfl | hg'
    · exact hD_pos
    · rcases Finset.mem_union.1 hg' with hgw | hgz
      · exact (Finset.mem_filter.1 hgw).2
      · obtain ⟨j, -, hgj⟩ := Finset.mem_biUnion.1 hgz; exact (Finset.mem_filter.1 hgj).2
  set t := δ / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_lt_δ : t < δ := by dsimp [t]; linarith
  have ht_lt_D : t < D := ht_lt_δ.trans_le (Finset.inf'_le (fun g ↦ g) (Finset.mem_insert_self D _))
  have hgap_w : ∀ a b : ι, w b < w a → t < w a - w b := fun a b hab ↦
    ht_lt_δ.trans_le <| Finset.inf'_le (fun g ↦ g) (show w a - w b ∈ G from
      Finset.mem_insert_of_mem <| Finset.mem_union_left _ <|
        Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩, sub_pos.2 hab⟩)
  have hgap_z : ∀ (j : κ) (a b : ι), yRep b - vRep j b < yRep a - vRep j a →
      t < (yRep a - vRep j a) - (yRep b - vRep j b) := fun j a b hab ↦ by
    have hmemj : (yRep a - vRep j a) - (yRep b - vRep j b) ∈
        (pairs.image (fun p ↦ (yRep p.1 - vRep j p.1) - (yRep p.2 - vRep j p.2))).filter (0 < ·) :=
      Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩, sub_pos.2 hab⟩
    exact ht_lt_δ.trans_le <| Finset.inf'_le (fun g ↦ g) (show _ ∈ G from
      Finset.mem_insert_of_mem <| Finset.mem_union_right _ <|
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hmemj⟩)
  obtain ⟨S, γ, hS_props, hw_sum, hD_sum⟩ := level_step_decomp hw_inf; rw [hw_sup] at hD_sum
  let u : ℝ → ι → ℝ := fun c a ↦ if c ≤ w a then 1 else 0
  let lam : ℝ → ℝ := fun c ↦ γ c / D
  have hlam_nonneg : ∀ c ∈ S, 0 ≤ lam c := fun c hc ↦ div_nonneg (hS_props c hc).2.2.le hD_pos.le
  have hlam_sum : ∑ c ∈ S, lam c = 1 := by
    simp only [lam, ← Finset.sum_div, hD_sum, div_self hD_pos.ne']
  have hlam_u : ∀ a : ι, ∑ c ∈ S, lam c * u c a = w a / D := fun a ↦ by
    simp only [lam, u, div_mul_eq_mul_div, ← Finset.sum_div, hw_sum a]
  have hsample_eq : ∀ j : κ, ∃ a_max a_min : ι,
      (∀ c ∈ S, dist (TropProjTorus.mk (yRep + t • u c)) (v j) - dist y (v j) =
        t * (u c a_max - u c a_min)) ∧
      (dist (TropProjTorus.mk (yRep + (t / D) • w)) (v j) =
        ∑ c ∈ S, lam c * dist (TropProjTorus.mk (yRep + t • u c)) (v j)) := fun j ↦ by
    set z : ι → ℝ := fun a ↦ yRep a - vRep j a
    set Mz := Finset.univ.sup' Finset.univ_nonempty z
    set mz := Finset.univ.inf' Finset.univ_nonempty z
    set A := Finset.univ.filter (fun a ↦ z a = Mz); set B := Finset.univ.filter (fun a ↦ z a = mz)
    have hA : A.Nonempty := let ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
      ⟨a, Finset.mem_filter.2 ⟨ha, he.symm⟩⟩
    have hB : B.Nonempty := let ⟨a, ha, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty z
      ⟨a, Finset.mem_filter.2 ⟨ha, he.symm⟩⟩
    obtain ⟨a_max, ha_maxA, ha_max_eq⟩ := Finset.exists_mem_eq_sup' hA w
    obtain ⟨a_min, ha_minB, ha_min_eq⟩ := Finset.exists_mem_eq_inf' hB w
    have hdist_uc : ∀ c ∈ S, dist (TropProjTorus.mk (yRep + t • u c)) (v j) =
        (Mz + t * u c a_max) - (mz + t * u c a_min) := fun c _ ↦ by
      rw [← hvRep j, dist_comm, TropProjTorus.dist_mk, tropDist_eq_sup'_sub_inf']
      have huc0 : ∀ a : ι, 0 ≤ t * u c a := fun a ↦ by dsimp [u]; split_ifs <;> positivity
      have huct : ∀ a : ι, t * u c a ≤ t := fun a ↦ by dsimp [u]; split_ifs <;> linarith
      rw [show (fun i ↦ (yRep + t • u c) i - vRep j i) = fun a ↦ z a + t * u c a by
          ext a; simp [z]; ring,
        sup'_add_eq_of_small_pert huc0 huct (hgap_z j) hA,
        inf'_add_eq_of_small_pert huc0 huct (hgap_z j) hB]
      have hsup_u : A.sup' hA (fun a ↦ t * u c a) = t * u c a_max :=
        le_antisymm (Finset.sup'_le _ _ fun a ha ↦ mul_le_mul_of_nonneg_left
          (by have := ha_max_eq ▸ Finset.le_sup' w ha; dsimp [u]; split_ifs <;> linarith) ht_pos.le)
          (Finset.le_sup' (fun a ↦ t * u c a) ha_maxA)
      have hinf_u : B.inf' hB (fun a ↦ t * u c a) = t * u c a_min :=
        le_antisymm (Finset.inf'_le (fun a ↦ t * u c a) ha_minB)
          (Finset.le_inf' _ _ fun a ha ↦ mul_le_mul_of_nonneg_left
            (by have := ha_min_eq ▸ Finset.inf'_le w ha; dsimp [u]; split_ifs <;> linarith)
            ht_pos.le)
      change Mz + A.sup' hA (fun a ↦ t * u c a) - (mz + B.inf' hB (fun a ↦ t * u c a)) = _
      rw [hsup_u, hinf_u]
    refine ⟨a_max, a_min, fun c hc ↦ ?_, ?_⟩
    · rw [hdist_uc c hc, show dist y (v j) = Mz - mz by
        rw [← hvRep j, ← hyRep, dist_comm, TropProjTorus.dist_mk, tropDist_eq_sup'_sub_inf']]; ring
    · nth_rw 1 [← hvRep j]
      rw [dist_comm (TropProjTorus.mk _), TropProjTorus.dist_mk, tropDist_eq_sup'_sub_inf']
      have hηw0 : ∀ a : ι, 0 ≤ (t / D) * w a := fun a ↦
        mul_nonneg (div_nonneg ht_pos.le hD_pos.le) (hw_bounds a).1
      have hηwt : ∀ a : ι, (t / D) * w a ≤ t := fun a ↦ by
        rw [div_mul_eq_mul_div, div_le_iff₀ hD_pos]
        exact mul_le_mul_of_nonneg_left (hw_bounds a).2 ht_pos.le
      rw [show (fun i ↦ (yRep + (t / D) • w) i - vRep j i) = fun a ↦ z a + (t / D) * w a by
          ext a; simp [z]; ring,
        sup'_add_eq_of_small_pert hηw0 hηwt (hgap_z j) hA,
        inf'_add_eq_of_small_pert hηw0 hηwt (hgap_z j) hB]
      have hsup_w_A : A.sup' hA (fun a ↦ (t / D) * w a) = t * (w a_max / D) := by
        refine le_antisymm (Finset.sup'_le _ _ fun a ha ↦ ?_)
          (by rw [show t * (w a_max / D) = (t / D) * w a_max by ring]
              exact Finset.le_sup' (fun a ↦ (t / D) * w a) ha_maxA)
        calc (t / D) * w a ≤ (t / D) * w a_max := mul_le_mul_of_nonneg_left
              (ha_max_eq ▸ Finset.le_sup' w ha) (div_nonneg ht_pos.le hD_pos.le)
          _ = t * (w a_max / D) := by ring
      have hinf_w_B : B.inf' hB (fun a ↦ (t / D) * w a) = t * (w a_min / D) := by
        refine le_antisymm (by rw [show t * (w a_min / D) = (t / D) * w a_min by ring]
                               exact Finset.inf'_le (fun a ↦ (t / D) * w a) ha_minB)
          (Finset.le_inf' _ _ fun a ha ↦ ?_)
        calc t * (w a_min / D) = (t / D) * w a_min := by ring
          _ ≤ (t / D) * w a := mul_le_mul_of_nonneg_left (ha_min_eq ▸ Finset.inf'_le w ha)
                (div_nonneg ht_pos.le hD_pos.le)
      change (Mz + A.sup' hA (fun a ↦ (t / D) * w a)) -
        (mz + B.inf' hB (fun a ↦ (t / D) * w a)) = _
      rw [hsup_w_A, hinf_w_B, ← hlam_u a_max, ← hlam_u a_min, Finset.mul_sum, Finset.mul_sum,
        show ∑ c ∈ S, lam c * dist (TropProjTorus.mk (yRep + t • u c)) (v j) =
          ∑ c ∈ S, (lam c * Mz + t * (lam c * u c a_max) - lam c * mz - t * (lam c * u c a_min))
          from Finset.sum_congr rfl fun c hc ↦ by rw [hdist_uc c hc]; ring,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, hlam_sum, one_mul, one_mul]; ring
  choose a_max a_min hdiff_uc hlin_sample using hsample_eq
  have hu_bound : ∀ c ∈ S, (1 / (Fintype.card κ : ℝ)) * t ≤
      fermatWeberFun v (TropProjTorus.mk (yRep + t • u c)) - fermatWeberFun v y := fun c hc ↦ by
    obtain ⟨hc_pos, hc_le_D, -⟩ := hS_props c hc; rw [hw_sup] at hc_le_D
    let m : κ → ℤ := fun j ↦
      (if c ≤ w (a_max j) then 1 else 0) - (if c ≤ w (a_min j) then 1 else 0)
    have hm : ∀ j : κ,
        dist (TropProjTorus.mk (yRep + t • u c)) (v j) - dist y (v j) = t * (m j : ℝ) := fun j ↦ by
      rw [hdiff_uc j c hc]; dsimp [m, u]; push_cast; split_ifs <;> ring
    have hdiff_eq : fermatWeberFun v (TropProjTorus.mk (yRep + t • u c)) - fermatWeberFun v y =
        (1 / (Fintype.card κ : ℝ)) * t * ((∑ j : κ, m j : ℤ) : ℝ) := by
      rw [fermatWeberFun_def, fermatWeberFun_def, ← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [hm, ← Finset.mul_sum, Int.cast_sum]; ring
    set M_int : ℤ := ∑ j : κ, m j
    have hM_nonneg : (0 : ℝ) ≤ (M_int : ℝ) :=
      nonneg_of_mul_nonneg_right (hdiff_eq ▸ sub_nonneg.2 (hy_fw _)) (by positivity)
    have hM_int_nonneg : 0 ≤ M_int := by exact_mod_cast hM_nonneg
    have hM_ne_zero : M_int ≠ 0 := fun hzero ↦ by
      have hfeq : fermatWeberFun v (TropProjTorus.mk (yRep + t • u c)) = fermatWeberFun v y := by
        linarith [show fermatWeberFun v (TropProjTorus.mk (yRep + t • u c)) - fermatWeberFun v y = 0
          by rw [hdiff_eq, hzero, Int.cast_zero, mul_zero]]
      have hmem_fw : TropProjTorus.mk (yRep + t • u c) ∈ fermatWeberSet v := fun z ↦ hfeq ▸ hy_fw z
      have huc0 : ∀ a : ι, 0 ≤ t * u c a := fun a ↦ by dsimp [u]; split_ifs <;> positivity
      have huct : ∀ a : ι, t * u c a ≤ t := fun a ↦ by dsimp [u]; split_ifs <;> linarith
      have hcloser : dist x (TropProjTorus.mk (yRep + t • u c)) < D := by
        rw [← hxRep, dist_comm, TropProjTorus.dist_mk, tropDist_eq_sup'_sub_inf',
          show (fun i ↦ xRep i - (yRep + t • u c) i) = fun a ↦ w a - t * u c a by
            ext a; simp [w]; ring]
        have hsup_le : Finset.univ.sup' Finset.univ_nonempty (fun a ↦ w a - t * u c a) ≤ D - t := by
          refine Finset.sup'_le _ _ fun a _ ↦ ?_
          by_cases haD : w a = D
          · simp [u, haD, hc_le_D]
          · obtain ⟨aD, -, haD_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
            rw [hw_sup] at haD_eq
            linarith [hgap_w aD a (lt_of_le_of_ne (haD_eq.symm ▸ (hw_bounds a).2)
              (haD_eq.symm ▸ haD)), huc0 a]
        have hinf_ge : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun a ↦ w a - t * u c a) := by
          refine Finset.le_inf' _ _ fun a _ ↦ ?_
          by_cases ha0 : w a = 0
          · have hnc0 : ¬ c ≤ 0 := by linarith
            simp [u, ha0, hnc0]
          · obtain ⟨a0, -, ha0_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
            rw [hw_inf] at ha0_eq
            linarith [hgap_w a a0 (lt_of_le_of_ne (ha0_eq.symm ▸ (hw_bounds a).1)
              (ha0_eq.symm ▸ Ne.symm ha0)), huct a]
        linarith
      linarith [hy_dist ▸ Metric.infDist_le_dist_of_mem hmem_fw]
    rw [hdiff_eq]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show (1 : ℤ) ≤ M_int by omega))
  have hpt_eq : TropProjTorus.mk (yRep + (t / D) • w) = (1 - t / D) • y + (t / D) • x := by
    rw [map_add, map_smul, show TropProjTorus.mk w = x - y by rw [map_sub, hxRep, hyRep], hyRep]
    module
  have hfw_lin : fermatWeberFun v ((1 - t / D) • y + (t / D) • x) - fermatWeberFun v y =
      ∑ c ∈ S, lam c *
        (fermatWeberFun v (TropProjTorus.mk (yRep + t • u c)) - fermatWeberFun v y) := by
    rw [← hpt_eq, fermatWeberFun_def]; simp_rw [hlin_sample]; rw [Finset.sum_comm, Finset.mul_sum,
      show (∑ c ∈ S, (1 / (Fintype.card κ : ℝ)) *
          ∑ j : κ, lam c * dist (TropProjTorus.mk (yRep + t • u c)) (v j)) =
        ∑ c ∈ S, lam c * fermatWeberFun v (TropProjTorus.mk (yRep + t • u c))
      from Finset.sum_congr rfl fun c _ ↦ by rw [fermatWeberFun_def, ← Finset.mul_sum]; ring]
    nth_rw 1 [show fermatWeberFun v y = ∑ c ∈ S, lam c * fermatWeberFun v y by
      rw [← Finset.sum_mul, hlam_sum, one_mul]]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hstep2 : (1 / (Fintype.card κ : ℝ)) * t ≤
      fermatWeberFun v ((1 - t / D) • y + (t / D) • x) - fermatWeberFun v y := by
    rw [hfw_lin]
    have hle := Finset.sum_le_sum fun c hc ↦
      mul_le_mul_of_nonneg_left (hu_bound c hc) (hlam_nonneg c hc)
    rwa [← Finset.sum_mul, hlam_sum, one_mul] at hle
  have hconv := (convexOn_fermatWeberFun v).2 (Set.mem_univ y) (Set.mem_univ x)
    (sub_nonneg.2 ((div_le_one hD_pos).2 ht_lt_D.le)) (div_nonneg ht_pos.le hD_pos.le) (by ring)
  simp only [smul_eq_mul] at hconv
  have hcomb : (1 / (Fintype.card κ : ℝ)) * t ≤
      (t / D) * (fermatWeberFun v x - fermatWeberFun v y) := hstep2.trans (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hD_pos.le ht_pos.le)
  linarith [show (D / t) * ((1 / (Fintype.card κ : ℝ)) * t) = (1 / (Fintype.card κ : ℝ)) * D by
    field_simp [ht_pos.ne'],
    show (D / t) * ((t / D) * (fermatWeberFun v x - fermatWeberFun v y)) =
      fermatWeberFun v x - fermatWeberFun v y by field_simp [ht_pos.ne', hD_pos.ne']]

/-- `sInf`-form of the reverse-Lipschitz lower bound on `fermatWeberFun v`. -/
theorem infDist_fermatWeberSet_le_card_mul_sub_sInf (v : κ → TropProjTorus ι)
    (x : TropProjTorus ι) :
    (1 / (Fintype.card κ : ℝ)) * Metric.infDist x (fermatWeberSet v) ≤
      fermatWeberFun v x - sInf (Set.range (fermatWeberFun v)) := by
  obtain ⟨y₀, hy₀⟩ := fermatWeberSet_nonempty v
  rw [show sInf (Set.range (fermatWeberFun v)) = fermatWeberFun v y₀ from
    le_antisymm (csInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact fermatWeberFun_nonneg v z⟩ ⟨y₀, rfl⟩)
      (le_csInf ⟨_, ⟨y₀, rfl⟩⟩ (by rintro _ ⟨z, rfl⟩; exact hy₀ z))]
  exact infDist_fermatWeberSet_le_card_mul_sub v x hy₀

private lemma infDist_fermatWeberSet_le_two_mul_sum_dist (v₁ v₂ : κ → TropProjTorus ι)
    {y : TropProjTorus ι} (hy : y ∈ fermatWeberSet v₂) :
    Metric.infDist y (fermatWeberSet v₁) ≤ 2 * ∑ j : κ, dist (v₁ j) (v₂ j) := by
  obtain ⟨z, hz⟩ := fermatWeberSet_nonempty v₁
  have hrev := infDist_fermatWeberSet_le_card_mul_sub v₁ y hz
  have hyz : 0 ≤ fermatWeberFun v₂ z - fermatWeberFun v₂ y := sub_nonneg.2 (hy z)
  have hsum : (fermatWeberFun v₁ y - fermatWeberFun v₁ z) +
      (fermatWeberFun v₂ z - fermatWeberFun v₂ y) ≤
      (1 / (Fintype.card κ : ℝ)) * (2 * ∑ j : κ, dist (v₁ j) (v₂ j)) := by
    rw [show (fermatWeberFun v₁ y - fermatWeberFun v₁ z) +
        (fermatWeberFun v₂ z - fermatWeberFun v₂ y) = (1 / (Fintype.card κ : ℝ)) *
          ∑ j : κ, ((dist y (v₁ j) - dist y (v₂ j)) + (dist z (v₂ j) - dist z (v₁ j))) by
      simp only [fermatWeberFun_def, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 := dist_triangle y (v₂ j) (v₁ j); rw [dist_comm (v₂ j) (v₁ j)] at h1
    linarith [dist_triangle z (v₁ j) (v₂ j)]
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hcomb : (1 / (Fintype.card κ : ℝ)) * Metric.infDist y (fermatWeberSet v₁) ≤
      (1 / (Fintype.card κ : ℝ)) * (2 * ∑ j : κ, dist (v₁ j) (v₂ j)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb hcard_pos.le
  linarith [show (Fintype.card κ : ℝ) * ((1 / (Fintype.card κ : ℝ)) *
      Metric.infDist y (fermatWeberSet v₁)) = Metric.infDist y (fermatWeberSet v₁) by
    field_simp [hcard_pos.ne'],
    show (Fintype.card κ : ℝ) * ((1 / (Fintype.card κ : ℝ)) *
      (2 * ∑ j : κ, dist (v₁ j) (v₂ j))) = 2 * ∑ j : κ, dist (v₁ j) (v₂ j) by
    field_simp [hcard_pos.ne']]

/-- Hausdorff stability of `fermatWeberSet` on `TropProjTorus ι` for general perturbed samples. -/
theorem hausdorffDist_fermatWeberSet_le_sum_dist (v v' : κ → TropProjTorus ι) :
    Metric.hausdorffDist (fermatWeberSet v) (fermatWeberSet v') ≤ 2 * ∑ j : κ, dist (v j) (v' j) :=
  Metric.hausdorffDist_le_of_infDist
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ dist_nonneg))
    (fun _ hz ↦ by simpa [dist_comm] using infDist_fermatWeberSet_le_two_mul_sum_dist v' v hz)
    (fun _ hy ↦ infDist_fermatWeberSet_le_two_mul_sum_dist v v' hy)

/-- Hausdorff stability of `fermatWeberSet` on `TropProjTorus ι` under additive perturbations
`ε : κ → (ι → ℝ)`: `d_H(FW(v), FW(v + ε)) ≤ 2 * ∑_j tropNorm (ε j)`. -/
theorem hausdorffDist_fermatWeberSet_le (v : κ → TropProjTorus ι) (ε : κ → ι → ℝ) :
    Metric.hausdorffDist (fermatWeberSet v)
        (fermatWeberSet (fun j ↦ v j + TropProjTorus.mk (ε j))) ≤
      2 * ∑ j : κ, tropNorm (ε j) := by
  refine (hausdorffDist_fermatWeberSet_le_sum_dist v
    (fun j ↦ v j + TropProjTorus.mk (ε j))).trans ?_
  simp [show ∀ j : κ, dist (v j) (v j + TropProjTorus.mk (ε j)) = tropNorm (ε j) from fun j ↦ by
    rw [dist_self_add_right, TropProjTorus.norm_mk]]
end FermatWeberTorus
end Papers.arxiv_2505_09584
