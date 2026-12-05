module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglai Wang, Bryn Davies, Marc
   Martí-Sabaté, "Edge modes in modulated metamaterials based on the three-gap theorem",
   arXiv:2501.05402 (v1), https://arxiv.org/abs/2501.05402. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.ThreeDistance

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Gap Circle Point Set and Inter-Mass Distances

Formalization of the three-gap point set
$C_N^\theta = \{N\,\mathrm{frac}(j\theta) : j = 0,\dots,N-1\}$ and its sorted enumeration
$\{x_j\}_{j=0}^{N-1}$ with nearest-neighbour distances $d_j = x_{j+1} - x_j$
(`arXiv:2501.05402v1`, Section 2, eq. `eq:points`), built on `Dynamics.sortedPt`,
`Dynamics.circlePartitionGap`, and `Dynamics.orbitPartitionGap` from
`PaperLib.Dynamics.Circle.ThreeDistance`.

## Main declarations

- `unitOrbitPt`: raw fractional orbit `Int.fract (j * θ)` in `[0, 1)`.
- `injective_unitOrbitPt_of_irrational`, `injective_unitOrbitPt_of_rat`,
  `injective_unitOrbitPt_rat_iff`: exact distinctness criteria for irrational `θ` and coprime
  rational `θ = p / q` (`N ≤ q`).
- `threeGapUnitSorted`, `threeGapSorted`: sorted enumerations on `[0, 1)` and `[0, N)`.
- `threeGapUnitDist`, `threeGapDist`: nearest-neighbour gaps on `[0, 1)` and `[0, N)`, positivity,
  and sum identities (`∑ d_j = N`).
- `threeGapUnitSorted_eq_of_strictMono_of_image_eq`: uniqueness identifying any strictly increasing
  enumeration of the orbit points with `threeGapUnitSorted`.
- `threeGapUnitDist_eq_orbitPartitionGap`: bridge to `Dynamics.orbitPartitionGap` when `θ` is
  irrational.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:ProblemSetting}`), eq.
  (`\ref{eq:points}`), and Appendix A distinctness convention (`main.tex:684`).
-/

public section

namespace Papers.arxiv_2501_05402

open scoped BigOperators

section ThreeGapPoints

/-- Raw fractional orbit point `Int.fract ((j : ℝ) * θ) ∈ [0, 1)` for `j : Fin N`. -/
noncomputable def unitOrbitPt (θ : ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  Int.fract ((j : ℝ) * θ)

/-- Definitional equation for `unitOrbitPt`. -/
theorem unitOrbitPt_def (θ : ℝ) (N : ℕ) (j : Fin N) :
    unitOrbitPt θ N j = Int.fract ((j : ℝ) * θ) := by
  rw [unitOrbitPt]

/-- Evaluation of `unitOrbitPt` at `0`. -/
@[simp]
theorem unitOrbitPt_zero (θ : ℝ) (N : ℕ) [NeZero N] : unitOrbitPt θ N 0 = 0 := by
  simp [unitOrbitPt_def]

/-- Evaluation of `unitOrbitPt` at `⟨0, hN⟩` for `0 < N`. -/
theorem unitOrbitPt_zero_of_pos (θ : ℝ) {N : ℕ} (hN : 0 < N) :
    unitOrbitPt θ N ⟨0, hN⟩ = 0 := by
  simp [unitOrbitPt_def]

/-- Every `unitOrbitPt θ N j` is nonnegative. -/
theorem unitOrbitPt_nonneg (θ : ℝ) (N : ℕ) (j : Fin N) : 0 ≤ unitOrbitPt θ N j :=
  Int.fract_nonneg _

/-- Every `unitOrbitPt θ N j` is strictly less than `1`. -/
theorem unitOrbitPt_lt_one (θ : ℝ) (N : ℕ) (j : Fin N) : unitOrbitPt θ N j < 1 :=
  Int.fract_lt_one _

/-- For irrational `θ`, the finite orbit map `unitOrbitPt θ N` is injective for every `N`. -/
theorem injective_unitOrbitPt_of_irrational {θ : ℝ} (hθ : Irrational θ) (N : ℕ) :
    Function.Injective (unitOrbitPt θ N) := by
  intro j₁ j₂ hj
  by_contra hne
  have hdiff : ((j₁ : ℤ) - (j₂ : ℤ) : ℝ) * θ = ⌊(j₁ : ℝ) * θ⌋ - ⌊(j₂ : ℝ) * θ⌋ := by
    have := hj
    simp only [unitOrbitPt_def, Int.fract] at this
    push_cast
    linarith
  have hq : ((j₁ : ℤ) - (j₂ : ℤ) : ℚ) ≠ 0 := by
    intro h0
    apply hne
    apply Fin.ext
    have : (j₁ : ℤ) = (j₂ : ℤ) := sub_eq_zero.mp (by exact_mod_cast h0)
    exact_mod_cast this
  have hqR : ((j₁ : ℤ) - (j₂ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hq
  have hrat : θ = (((⌊(j₁ : ℝ) * θ⌋ - ⌊(j₂ : ℝ) * θ⌋ : ℤ) : ℚ) /
      ((j₁ : ℤ) - (j₂ : ℤ) : ℚ) : ℚ) := by
    push_cast
    exact eq_div_of_mul_eq hqR (by simpa [mul_comm] using hdiff)
  exact hθ ⟨_, hrat.symm⟩

/-- For coprime rational `θ = p / q` with `0 < q` and `N ≤ q`, `unitOrbitPt θ N` is injective. -/
theorem injective_unitOrbitPt_of_rat {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q)
    {N : ℕ} (hNq : N ≤ q) :
    Function.Injective (unitOrbitPt ((p : ℝ) / q) N) := by
  intro j₁ j₂ hj
  by_contra hne
  have hsub : (((j₁ : ℤ) - (j₂ : ℤ)) * p : ℤ) =
      (⌊(j₁ : ℝ) * ((p : ℝ) / q)⌋ - ⌊(j₂ : ℝ) * ((p : ℝ) / q)⌋) * (q : ℤ) := by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hj' := hj
    simp only [unitOrbitPt_def, Int.fract] at hj'
    have hjq := congrArg (fun x : ℝ ↦ x * (q : ℝ)) hj'
    simp only [sub_mul, mul_assoc, div_mul_cancel₀ _ hq0] at hjq
    have hR : (((j₁ : ℤ) - (j₂ : ℤ)) * (p : ℤ) : ℝ) =
        ((⌊(j₁ : ℝ) * ((p : ℝ) / q)⌋ - ⌊(j₂ : ℝ) * ((p : ℝ) / q)⌋) * (q : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  have hdvd : (q : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) * (p : ℤ) :=
    ⟨⌊(j₁ : ℝ) * ((p : ℝ) / q)⌋ - ⌊(j₂ : ℝ) * ((p : ℝ) / q)⌋, by rw [hsub, mul_comm]⟩
  have hcopZ : IsCoprime (p : ℤ) (q : ℤ) := hcop.isCoprime
  have hdvd' : (q : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) :=
    hcopZ.symm.dvd_of_dvd_mul_right hdvd
  obtain ⟨k, hk⟩ := hdvd'
  have hlt1 : (j₁ : ℤ) < q := by exact_mod_cast lt_of_lt_of_le j₁.isLt hNq
  have hlt2 : (j₂ : ℤ) < q := by exact_mod_cast lt_of_lt_of_le j₂.isLt hNq
  have hk0 : k = 0 := by
    rcases le_or_gt k (-1) with hk_neg | hk_gt
    · have : (q : ℤ) * k ≤ -(q : ℤ) := by nlinarith
      omega
    · rcases le_or_gt 1 k with hk_pos | hk_lt
      · have : (q : ℤ) ≤ (q : ℤ) * k := by nlinarith
        omega
      · omega
  rw [hk0, mul_zero] at hk
  exact hne (Fin.ext (by omega))

/-- For rational `θ = p / q` with `0 < q`, `Nat.Coprime p q`, and `2 ≤ N`, `unitOrbitPt θ N` is
injective if and only if `N ≤ q`. -/
theorem injective_unitOrbitPt_rat_iff {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q)
    {N : ℕ} (hN : 2 ≤ N) :
    Function.Injective (unitOrbitPt ((p : ℝ) / q) N) ↔ N ≤ q := by
  refine ⟨fun hinj ↦ ?_, injective_unitOrbitPt_of_rat hq hcop⟩
  by_contra hlt
  have hqN : q < N := Nat.lt_of_not_le hlt
  have h0 : unitOrbitPt ((p : ℝ) / q) N ⟨0, by omega⟩ =
      unitOrbitPt ((p : ℝ) / q) N ⟨q, hqN⟩ := by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    simp [unitOrbitPt_def, hq0, mul_div_cancel₀]
  have heq := hinj h0
  exact hq.ne' (congrArg Fin.val heq).symm

/-- The `i`-th sorted point in `[0, 1)` of `{Int.fract (j * θ) : 0 ≤ j < N}`. -/
noncomputable def threeGapUnitSorted (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (i : Fin N) : ℝ :=
  Dynamics.sortedPt (fun j : Fin ((N - 1) + 1) ↦ unitOrbitPt θ N (j.cast (by omega)))
    (fun _ _ h ↦ Fin.ext (@congrArg (Fin N) ℕ _ _ Fin.val (hinj h)))
    (i.cast (by omega))

/-- Definitional equation for `threeGapUnitSorted`. -/
theorem threeGapUnitSorted_def (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (i : Fin N) :
    threeGapUnitSorted θ hN hinj i =
      Dynamics.sortedPt (fun j : Fin ((N - 1) + 1) ↦ unitOrbitPt θ N (j.cast (by omega)))
        (fun _ _ h ↦ Fin.ext (@congrArg (Fin N) ℕ _ _ Fin.val (hinj h)))
        (i.cast (by omega)) := by
  rw [threeGapUnitSorted]

/-- The `i`-th sorted point `x_i ∈ [0, N)` of `C_N^θ = {N * Int.fract (j * θ) : 0 ≤ j < N}`. -/
noncomputable def threeGapSorted (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (i : Fin N) : ℝ :=
  (N : ℝ) * threeGapUnitSorted θ hN hinj i

/-- Definitional equation for `threeGapSorted`. -/
theorem threeGapSorted_def (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (i : Fin N) :
    threeGapSorted θ hN hinj i = (N : ℝ) * threeGapUnitSorted θ hN hinj i := by
  rw [threeGapSorted]

/-- The `i`-th circular gap on `[0, 1)` for `threeGapUnitSorted`. -/
noncomputable def threeGapUnitDist (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (i : Fin N) : ℝ :=
  Dynamics.circlePartitionGap
    (Dynamics.sortedPt (fun j : Fin ((N - 1) + 1) ↦ unitOrbitPt θ N (j.cast (by omega)))
      (fun _ _ h ↦ Fin.ext (@congrArg (Fin N) ℕ _ _ Fin.val (hinj h))))
    (i.cast (by omega))

/-- Definitional equation for `threeGapUnitDist`. -/
theorem threeGapUnitDist_def (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (i : Fin N) :
    threeGapUnitDist θ hN hinj i =
      Dynamics.circlePartitionGap
        (Dynamics.sortedPt (fun j : Fin ((N - 1) + 1) ↦ unitOrbitPt θ N (j.cast (by omega)))
          (fun _ _ h ↦ Fin.ext (@congrArg (Fin N) ℕ _ _ Fin.val (hinj h))))
        (i.cast (by omega)) := by
  rw [threeGapUnitDist]

/-- The `i`-th inter-mass distance `d_i = x_{i+1} - x_i` on `[0, N)` (with `x_N = N`). -/
noncomputable def threeGapDist (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (i : Fin N) : ℝ :=
  (N : ℝ) * threeGapUnitDist θ hN hinj i

/-- Definitional equation for `threeGapDist`. -/
theorem threeGapDist_def (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (i : Fin N) :
    threeGapDist θ hN hinj i = (N : ℝ) * threeGapUnitDist θ hN hinj i := by
  rw [threeGapDist]

/-- `threeGapUnitSorted` is strictly increasing. -/
theorem strictMono_threeGapUnitSorted (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) :
    StrictMono (threeGapUnitSorted θ hN hinj) := by
  intro i j hij
  rw [threeGapUnitSorted_def, threeGapUnitSorted_def]
  exact Dynamics.strictMono_sortedPt _ _ (Fin.mk_lt_mk.mpr hij)

/-- `threeGapSorted` is strictly increasing. -/
theorem strictMono_threeGapSorted (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) :
    StrictMono (threeGapSorted θ hN hinj) := by
  intro i j hij
  have hNpos : (0 : ℝ) < N := by positivity
  rw [threeGapSorted_def, threeGapSorted_def]
  exact mul_lt_mul_of_pos_left (strictMono_threeGapUnitSorted θ hN hinj hij) hNpos

/-- Every sorted unit-circle point belongs to the image finset of `unitOrbitPt θ N`. -/
theorem threeGapUnitSorted_mem_image (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (i : Fin N) :
    threeGapUnitSorted θ hN hinj i ∈ Finset.univ.image (unitOrbitPt θ N) := by
  rw [threeGapUnitSorted_def]
  have hmem := Dynamics.sortedPt_mem_image
    (fun j : Fin ((N - 1) + 1) ↦ unitOrbitPt θ N (j.cast (by omega)))
    (fun _ _ h ↦ Fin.ext (@congrArg (Fin N) ℕ _ _ Fin.val (hinj h)))
    (i.cast (by omega))
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
  exact Finset.mem_image.mpr ⟨j.cast (by omega), Finset.mem_univ _, hj⟩

/-- Every orbit point belongs to the image finset of `threeGapUnitSorted`. -/
theorem unitOrbitPt_mem_image_sorted (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (j : Fin N) :
    unitOrbitPt θ N j ∈ Finset.univ.image (threeGapUnitSorted θ hN hinj) := by
  let f : Fin ((N - 1) + 1) → ℝ := fun k ↦ unitOrbitPt θ N (k.cast (by omega))
  have hfinj : Function.Injective f := fun _ _ h ↦
    Fin.ext (@congrArg (Fin N) ℕ _ _ Fin.val (hinj h))
  let π := Dynamics.sortPerm f hfinj
  refine Finset.mem_image.mpr ⟨(π.symm (j.cast (by omega))).cast (by omega),
    Finset.mem_univ _, ?_⟩
  rw [threeGapUnitSorted_def]
  change Dynamics.sortedPt f hfinj (π.symm (j.cast (by omega))) = unitOrbitPt θ N j
  rw [Dynamics.sortedPt_symm_sortPerm]
  rfl

/-- The image finset of `threeGapUnitSorted` equals the image finset of `unitOrbitPt`. -/
theorem image_threeGapUnitSorted (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) :
    Finset.univ.image (threeGapUnitSorted θ hN hinj) = Finset.univ.image (unitOrbitPt θ N) := by
  ext y
  constructor
  · intro hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact threeGapUnitSorted_mem_image θ hN hinj i
  · intro hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact unitOrbitPt_mem_image_sorted θ hN hinj j

/-- Nonnegativity of `threeGapUnitSorted`. -/
theorem threeGapUnitSorted_nonneg (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (i : Fin N) :
    0 ≤ threeGapUnitSorted θ hN hinj i := by
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (threeGapUnitSorted_mem_image θ hN hinj i)
  rw [← hj]
  exact unitOrbitPt_nonneg θ N j

/-- Upper bound `threeGapUnitSorted θ hN hinj i < 1`. -/
theorem threeGapUnitSorted_lt_one (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (i : Fin N) :
    threeGapUnitSorted θ hN hinj i < 1 := by
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (threeGapUnitSorted_mem_image θ hN hinj i)
  rw [← hj]
  exact unitOrbitPt_lt_one θ N j

/-- The minimum sorted point on `[0, 1)` is `0`. -/
@[simp]
theorem threeGapUnitSorted_zero (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) :
    threeGapUnitSorted θ hN hinj ⟨0, by omega⟩ = 0 := by
  have h0mem : (0 : ℝ) ∈ Finset.univ.image (threeGapUnitSorted θ hN hinj) := by
    rw [image_threeGapUnitSorted]
    exact Finset.mem_image.mpr
      ⟨⟨0, by omega⟩, Finset.mem_univ _, unitOrbitPt_zero_of_pos θ (by omega)⟩
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h0mem
  have hle : threeGapUnitSorted θ hN hinj ⟨0, by omega⟩ ≤
      threeGapUnitSorted θ hN hinj k :=
    (strictMono_threeGapUnitSorted θ hN hinj).monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
  rw [hk] at hle
  exact le_antisymm hle (threeGapUnitSorted_nonneg θ hN hinj ⟨0, by omega⟩)

/-- The minimum sorted point on `[0, N)` is `0`. -/
@[simp]
theorem threeGapSorted_zero (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) :
    threeGapSorted θ hN hinj ⟨0, by omega⟩ = 0 := by
  rw [threeGapSorted_def, threeGapUnitSorted_zero, mul_zero]

/-- Characterization of interior gaps `threeGapUnitDist` (`(i : ℕ) + 1 < N`). -/
theorem threeGapUnitDist_of_lt (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) {i : Fin N} (hi : (i : ℕ) + 1 < N) :
    threeGapUnitDist θ hN hinj i =
      threeGapUnitSorted θ hN hinj ⟨i.1 + 1, hi⟩ - threeGapUnitSorted θ hN hinj i := by
  rw [threeGapUnitDist_def, Dynamics.circlePartitionGap_of_lt _ (by simp; omega),
    threeGapUnitSorted_def, threeGapUnitSorted_def]
  rfl

/-- Wrap-around gap `threeGapUnitDist` at index `N - 1`. -/
theorem threeGapUnitDist_last (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) :
    threeGapUnitDist θ hN hinj ⟨N - 1, by omega⟩ =
      1 - threeGapUnitSorted θ hN hinj ⟨N - 1, by omega⟩ := by
  have heq : (⟨N - 1, by omega⟩ : Fin N).cast (by omega) = Fin.last (N - 1) :=
    Fin.ext rfl
  rw [threeGapUnitDist_def, heq, Dynamics.circlePartitionGap_last]
  have h0 : Dynamics.sortedPt
      (fun j : Fin ((N - 1) + 1) ↦ unitOrbitPt θ N (j.cast (by omega)))
      (fun _ _ h ↦ Fin.ext (@congrArg (Fin N) ℕ _ _ Fin.val (hinj h))) 0 =
      threeGapUnitSorted θ hN hinj ⟨0, by omega⟩ := by
    rw [threeGapUnitSorted_def]
    rfl
  rw [h0, threeGapUnitSorted_zero, threeGapUnitSorted_def]
  change 1 + 0 -
      Dynamics.sortedPt (fun j : Fin ((N - 1) + 1) ↦ unitOrbitPt θ N (j.cast (by omega)))
        _ (Fin.last (N - 1)) =
    1 - Dynamics.sortedPt (fun j : Fin ((N - 1) + 1) ↦ unitOrbitPt θ N (j.cast (by omega)))
      _ ((⟨N - 1, by omega⟩ : Fin N).cast (by omega))
  rw [heq, add_zero]

/-- Characterization of interior gaps `threeGapDist` (`(i : ℕ) + 1 < N`). -/
theorem threeGapDist_of_lt (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) {i : Fin N} (hi : (i : ℕ) + 1 < N) :
    threeGapDist θ hN hinj i =
      threeGapSorted θ hN hinj ⟨i.1 + 1, hi⟩ - threeGapSorted θ hN hinj i := by
  rw [threeGapDist_def, threeGapUnitDist_of_lt θ hN hinj hi,
    threeGapSorted_def, threeGapSorted_def]
  ring

/-- Wrap-around gap `threeGapDist` at index `N - 1`. -/
theorem threeGapDist_last (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) :
    threeGapDist θ hN hinj ⟨N - 1, by omega⟩ =
      N - threeGapSorted θ hN hinj ⟨N - 1, by omega⟩ := by
  rw [threeGapDist_def, threeGapUnitDist_last, threeGapSorted_def]
  ring

/-- Positivity of `threeGapUnitDist`. -/
theorem threeGapUnitDist_pos (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (i : Fin N) :
    0 < threeGapUnitDist θ hN hinj i := by
  rcases lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp i.isLt) with hi | hi
  · rw [threeGapUnitDist_of_lt θ hN hinj hi]
    exact sub_pos.mpr
      (strictMono_threeGapUnitSorted θ hN hinj (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
  · have hil : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hil, threeGapUnitDist_last]
    exact sub_pos.mpr (threeGapUnitSorted_lt_one θ hN hinj _)

/-- Positivity of `threeGapDist`. -/
theorem threeGapDist_pos (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (i : Fin N) :
    0 < threeGapDist θ hN hinj i := by
  rw [threeGapDist_def]
  exact mul_pos (by positivity) (threeGapUnitDist_pos θ hN hinj i)

/-- Sum of all `threeGapUnitDist` equals `1`. -/
theorem sum_threeGapUnitDist (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) :
    ∑ i : Fin N, threeGapUnitDist θ hN hinj i = 1 := by
  let he : Fin N ≃ Fin ((N - 1) + 1) := finCongr (by omega)
  rw [← Equiv.sum_comp he.symm]
  have hsum := Dynamics.sum_circlePartitionGap
    (Dynamics.sortedPt (fun j : Fin ((N - 1) + 1) ↦ unitOrbitPt θ N (j.cast (by omega)))
      (fun _ _ h ↦ Fin.ext (@congrArg (Fin N) ℕ _ _ Fin.val (hinj h))))
  simpa [threeGapUnitDist_def, he] using hsum

/-- Sum of all `threeGapDist` equals `N`. -/
theorem sum_threeGapDist (θ : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) :
    ∑ i : Fin N, threeGapDist θ hN hinj i = N := by
  simp_rw [threeGapDist_def, ← Finset.mul_sum, sum_threeGapUnitDist, mul_one]

/-- Uniqueness of sorted enumeration: if `s : Fin N → ℝ` is strictly increasing and has the same
image finset as `unitOrbitPt θ N`, then `threeGapUnitSorted θ hN hinj = s`. -/
theorem threeGapUnitSorted_eq_of_strictMono_of_image_eq {θ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) {s : Fin N → ℝ} (hs : StrictMono s)
    (himg : Finset.univ.image s = Finset.univ.image (unitOrbitPt θ N)) :
    threeGapUnitSorted θ hN hinj = s := by
  funext i
  have hf := strictMono_threeGapUnitSorted θ hN hinj
  have himg_eq : Finset.univ.image (threeGapUnitSorted θ hN hinj) = Finset.univ.image s := by
    rw [image_threeGapUnitSorted, himg]
  suffices h : ∀ k (hk : k < N), threeGapUnitSorted θ hN hinj ⟨k, hk⟩ = s ⟨k, hk⟩ from
    h i.1 i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let ik : Fin N := ⟨k, hk⟩
    have hmem_f : threeGapUnitSorted θ hN hinj ik ∈ Finset.univ.image s := by
      rw [← himg_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hmem_s : s ik ∈ Finset.univ.image (threeGapUnitSorted θ hN hinj) := by
      rw [himg_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem_f
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hmem_s
    have hle1 : s ik ≤ threeGapUnitSorted θ hN hinj ik := by
      by_contra hlt
      have hj_lt : j < ik := by
        by_contra hge
        have : s ik ≤ s j := hs.monotone (not_lt.mp hge)
        linarith
      have hjeq : threeGapUnitSorted θ hN hinj j = s j := ih j.1 hj_lt j.isLt
      have hfj : threeGapUnitSorted θ hN hinj j = threeGapUnitSorted θ hN hinj ik := by
        rw [hjeq, hj]
      exact (hf.injective hfj).not_lt hj_lt
    have hle2 : threeGapUnitSorted θ hN hinj ik ≤ s ik := by
      by_contra hlt
      have hm_lt : m < ik := by
        by_contra hge
        have : threeGapUnitSorted θ hN hinj ik ≤ threeGapUnitSorted θ hN hinj m :=
          hf.monotone (not_lt.mp hge)
        linarith
      have hmeq : threeGapUnitSorted θ hN hinj m = s m := ih m.1 hm_lt m.isLt
      have hsm : s m = s ik := by
        rw [← hmeq, hm]
      exact (hs.injective hsm).not_lt hm_lt
    exact le_antisymm hle2 hle1

/-- For irrational `θ`, `threeGapUnitDist θ hN hinj i` coincides with `Dynamics.orbitPartitionGap`,
connecting directly to the three-distance theorem in `PaperLib.Dynamics.Circle.ThreeDistance`. -/
theorem threeGapUnitDist_eq_orbitPartitionGap {θ : ℝ} (hθ : Irrational θ) {N : ℕ} (hN : 2 ≤ N)
    (hinj : Function.Injective (unitOrbitPt θ N)) (i : Fin N) :
    threeGapUnitDist θ hN hinj i = Dynamics.orbitPartitionGap hθ (N - 1) (i.cast (by omega)) := by
  rw [threeGapUnitDist_def, Dynamics.orbitPartitionGap_def]
  have hsort :
      Dynamics.sortedPt
          (fun j : Fin ((N - 1) + 1) ↦ unitOrbitPt θ N (j.cast (by omega)))
          (fun _ _ h ↦ Fin.ext (@congrArg (Fin N) ℕ _ _ Fin.val (hinj h))) =
        Dynamics.sortedOrbitPt hθ (N - 1) := by
    let he : Fin N ≃ Fin ((N - 1) + 1) := finCongr (by omega)
    let s : Fin N → ℝ := fun j ↦ Dynamics.sortedOrbitPt hθ (N - 1) (he j)
    have hs : StrictMono s := fun a b hab ↦
      Dynamics.strictMono_sortedOrbitPt hθ (N - 1) (Fin.mk_lt_mk.mpr hab)
    have himg : Finset.univ.image s = Finset.univ.image (unitOrbitPt θ N) := by
      ext y
      simp only [s, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha⟩
        rw [Dynamics.sortedOrbitPt_def] at ha
        have hmem := Dynamics.sortedPt_mem_image (Dynamics.fractOrbitPt θ (N - 1))
          (Dynamics.injective_fractOrbitPt hθ (N - 1)) (he a)
        rw [ha] at hmem
        obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hmem
        refine ⟨he.symm c, ?_⟩
        rw [← hc, unitOrbitPt_def, Dynamics.fractOrbitPt_def]
        rfl
      · rintro ⟨a, rfl⟩
        let π := Dynamics.sortPerm (Dynamics.fractOrbitPt θ (N - 1))
          (Dynamics.injective_fractOrbitPt hθ (N - 1))
        refine ⟨he.symm (π.symm (he a)), ?_⟩
        rw [Equiv.apply_symm_apply, Dynamics.sortedOrbitPt_def, Dynamics.sortedPt_symm_sortPerm,
          unitOrbitPt_def, Dynamics.fractOrbitPt_def]
        rfl
    have huniq := threeGapUnitSorted_eq_of_strictMono_of_image_eq hN hinj hs himg
    funext k
    have hk := congrFun huniq (he.symm k)
    rw [threeGapUnitSorted_def] at hk
    dsimp only [s] at hk
    rw [Equiv.apply_symm_apply] at hk
    exact hk.symm
  rw [hsort]

end ThreeGapPoints

end Papers.arxiv_2501_05402
