module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Xi Chen,
   Simeon Ristic, C. Seshadhri, and Erik Waingarten, "Monotonicity Testing of High-Dimensional
   Distributions with Subcube Conditioning", arXiv:2502.16355 (v1),
   https://arxiv.org/abs/2502.16355v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.BooleanCube
public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import PaperLib.Combinatorics.CubicalComplex.Subcube.Dimension
public import PaperLib.Combinatorics.SignCube
public import PaperLib.Probability.ProbabilityMassFunction.EmpiricalTotalVariation
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

/-!
# Subcube Conditioning Model and Hypercube Distributions

Foundational hypercube probability mass functions, total variation and monotonicity distance,
subcube conditional sampling oracle, and Rademacher product distributions for Chakrabarty, Chen,
Ristic, Seshadhri, and Waingarten (*Monotonicity Testing of High-Dimensional Distributions with
Subcube Conditioning*, `arXiv:2502.16355v1`) over the Boolean hypercube `Fin n → Bool`, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_16355.uniformCubePMF`, `Papers.arxiv_2502_16355.IsMonotonePMF`,
  `Papers.arxiv_2502_16355.tvDistPMF`, `Papers.arxiv_2502_16355.toProbDist_map_eq_sum_filter`,
  `Papers.arxiv_2502_16355.distToMonotonePMF`, `Papers.arxiv_2502_16355.IsEpsFarFromMonotone`,
  `Papers.arxiv_2502_16355.IsEpsFarFromUniform`,
  `Papers.arxiv_2502_16355.one_sub_inv_two_pow_le_distToMonotonePMF_pure_false`,
  `Papers.arxiv_2502_16355.exists_nondegenerate_monotone_and_far_pmf`.
- `Papers.arxiv_2502_16355.subcubePatch`, `Papers.arxiv_2502_16355.subcubeMass`,
  `Papers.arxiv_2502_16355.subcubeCondPMF`, `Papers.arxiv_2502_16355.subcubeCondPMF_prodPMF`,
  `Papers.arxiv_2502_16355.rademacherBitPMF`, `Papers.arxiv_2502_16355.rademacherProdPMF`,
  `Papers.arxiv_2502_16355.isMonotonePMF_rademacherProdPMF`.

## Source correspondence

- `intro.tex`: `uniformCubePMF`, `IsMonotonePMF`, `tvDistPMF`, `distToMonotonePMF`,
  `IsEpsFarFromMonotone`, `IsEpsFarFromUniform`, `subcubeCondPMF`.
- `testing-monotonicity.tex`: `verts_ofVertexFinset_singleton`,
  `toProbDist_map_eval_subcubeCondPMF_singleton_false_of_pos`,
  `toProbDist_map_eval_subcubeCondPMF_singleton_false_le_half`.
- `lower-bound.tex`:
  `rademacherBitPMF`, `rademacherProdPMF`, `isMonotonePMF_rademacherProdPMF`,
  `subcubeCondPMF_prodPMF`.

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2502_16355

open ProbabilityTheory

/-! ### 1. Hypercube PMFs, Total Variation Distance, and Monotonicity Distance -/

/-- The uniform probability mass function over the `n`-dimensional Boolean hypercube. -/
noncomputable abbrev uniformCubePMF (n : ℕ) : PMF (Fin n → Bool) :=
  BooleanCube.uniformCubePMF (Fin n)

/-- Definitional expansion of `uniformCubePMF`. -/
lemma uniformCubePMF_def (n : ℕ) :
    uniformCubePMF n = BooleanCube.uniformCubePMF (Fin n) := by rfl

/-- Pointwise evaluation of `uniformCubePMF` in `ℝ≥0∞`. -/
@[grind =] lemma uniformCubePMF_apply (n : ℕ) (x : Fin n → Bool) :
    uniformCubePMF n x = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [BooleanCube.uniformCubePMF_apply, Fintype.card_fin]

/-- Every vertex of `Fin n → Bool` has probability `1 / 2^n` under `uniformCubePMF n`. -/
@[grind =] theorem toProbDist_uniformCubePMF (n : ℕ) (x : Fin n → Bool) :
    (uniformCubePMF n).toProbDist x = 1 / (2 : ℝ) ^ n := by
  rw [PMF.toProbDist_apply, uniformCubePMF_apply, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, one_div]

/-- A hypercube `PMF` is monotone if `p.toProbDist` is monotone in the coordinatewise order. -/
def IsMonotonePMF {n : ℕ} (p : PMF (Fin n → Bool)) : Prop := Monotone p.toProbDist

/-- Definitional expansion of `IsMonotonePMF`. -/
lemma isMonotonePMF_def {n : ℕ} (p : PMF (Fin n → Bool)) :
    IsMonotonePMF p = Monotone p.toProbDist := by rfl

/-- Characterization of `IsMonotonePMF` via `p.toProbDist`. -/
@[simp, grind =] lemma isMonotonePMF_iff {n : ℕ} {p : PMF (Fin n → Bool)} :
    IsMonotonePMF p ↔ Monotone p.toProbDist := Iff.rfl

/-- Characterization of `IsMonotonePMF` in terms of `ℝ≥0∞` point masses. -/
theorem isMonotonePMF_iff_apply_le {n : ℕ} {p : PMF (Fin n → Bool)} :
    IsMonotonePMF p ↔ ∀ ⦃x y : Fin n → Bool⦄, x ≤ y → p x ≤ p y :=
  forall₂_congr fun x y ↦ imp_congr_right fun _ ↦
    ENNReal.toReal_le_toReal (p.apply_ne_top x) (p.apply_ne_top y)

/-- The uniform distribution on `Fin n → Bool` is monotone. -/
theorem isMonotonePMF_uniformCubePMF (n : ℕ) : IsMonotonePMF (uniformCubePMF n) := by
  intro _ _ _; simp

/-- Normalized `[0, 1]` total variation distance `(1/2) * ∑ x, |p x - q x|` on a finite type. -/
noncomputable abbrev tvDistPMF {α : Type*} [Fintype α] (p q : PMF α) : ℝ := p.tvDist q

/-- Definitional expansion of `tvDistPMF`. -/
lemma tvDistPMF_def {α : Type*} [Fintype α] (p q : PMF α) :
    tvDistPMF p q = (1 / 2 : ℝ) * ∑ x : α, |p.toProbDist x - q.toProbDist x| :=
  PMF.tvDist_def p q

/-- Total variation distance from a `PMF` to itself is `0`. -/
@[grind =] theorem tvDistPMF_self {α : Type*} [Fintype α] (p : PMF α) :
    tvDistPMF p p = 0 := PMF.tvDist_self p

/-- Symmetry of normalized total variation distance. -/
theorem tvDistPMF_comm {α : Type*} [Fintype α] (p q : PMF α) : tvDistPMF p q = tvDistPMF q p :=
  PMF.tvDist_comm p q

/-- Nonnegativity of normalized total variation distance. -/
theorem tvDistPMF_nonneg {α : Type*} [Fintype α] (p q : PMF α) : 0 ≤ tvDistPMF p q :=
  PMF.tvDist_nonneg p q

/-- Total variation distance vanishes if and only if the two PMFs are equal. -/
theorem tvDistPMF_eq_zero_iff {α : Type*} [Fintype α] {p q : PMF α} :
    tvDistPMF p q = 0 ↔ p = q := PMF.tvDist_eq_zero_iff p q

/-- Normalized total variation distance is at most `1`. -/
theorem tvDistPMF_le_one {α : Type*} [Fintype α] (p q : PMF α) : tvDistPMF p q ≤ 1 :=
  PMF.tvDist_le_one p q

/-- Triangle inequality for normalized total variation distance. -/
theorem tvDistPMF_triangle {α : Type*} [Fintype α] (p q r : PMF α) :
    tvDistPMF p r ≤ tvDistPMF p q + tvDistPMF q r := PMF.tvDist_triangle p q r

/-- Expectation difference bound against `[0, 1]`-valued test functions. -/
theorem abs_sum_mul_sub_le_tvDistPMF {α : Type*} [Fintype α] (p q : PMF α) {g : α → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    |∑ x : α, p.toProbDist x * g x - ∑ x : α, q.toProbDist x * g x| ≤ tvDistPMF p q := by
  have hshift : ∑ x : α, p.toProbDist x * g x - ∑ x : α, q.toProbDist x * g x =
      ∑ x : α, (p.toProbDist x - q.toProbDist x) * (g x - 1 / 2) := by
    calc
      ∑ x : α, p.toProbDist x * g x - ∑ x : α, q.toProbDist x * g x
          = ∑ x : α, (p.toProbDist x - q.toProbDist x) * (g x - 1 / 2) +
              (1 / 2 : ℝ) * (∑ x : α, p.toProbDist x - ∑ x : α, q.toProbDist x) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ x : α, (p.toProbDist x - q.toProbDist x) * (g x - 1 / 2) := by
            rw [p.isProbDist_toProbDist.sum_eq_one, q.isProbDist_toProbDist.sum_eq_one]; ring
  rw [hshift, tvDistPMF_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [hg0 x], by linarith [hg1 x]⟩) (abs_nonneg _)

/-- Variational bound for total variation distance over any `S : Finset α`. -/
theorem abs_sum_sub_sum_le_tvDistPMF {α : Type*} [Fintype α] (p q : PMF α) (S : Finset α) :
    |∑ x ∈ S, p.toProbDist x - ∑ x ∈ S, q.toProbDist x| ≤ tvDistPMF p q := by
  classical
  have h := abs_sum_mul_sub_le_tvDistPMF p q (g := fun x ↦ if x ∈ S then (1 : ℝ) else 0)
    (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ by split_ifs <;> norm_num)
  have hsum (r : PMF α) :
      (∑ x : α, r.toProbDist x * if x ∈ S then (1 : ℝ) else 0) = ∑ x ∈ S, r.toProbDist x := by simp
  rwa [hsum p, hsum q] at h

/-- One-sided variational bound for total variation distance over any `S : Finset α`. -/
theorem sum_sub_le_tvDistPMF {α : Type*} [Fintype α] (p q : PMF α) (S : Finset α) :
    ∑ x ∈ S, (p.toProbDist x - q.toProbDist x) ≤ tvDistPMF p q := by
  rw [Finset.sum_sub_distrib]; exact (le_abs_self _).trans (abs_sum_sub_sum_le_tvDistPMF p q S)

/-- Real point mass of a pushforward `p.map f` on a finite source type equals the sum over the
fiber `f x = y`. -/
lemma toProbDist_map_eq_sum_filter {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (y : β) :
    (p.map f).toProbDist y = ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), p.toProbDist x := by
  rw [PMF.toProbDist_apply, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ by split_ifs; exacts [p.apply_ne_top x, by simp],
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hfx : f x = y
  · subst hfx; simp
  · simp [hfx, Ne.symm hfx]

/-- Data-processing inequality for normalized total variation distance under `PMF.map`. -/
theorem tvDistPMF_map_le {α β : Type*} [Fintype α] [Fintype β] (p q : PMF α) (f : α → β) :
    tvDistPMF (p.map f) (q.map f) ≤ tvDistPMF p q := by
  classical
  rw [tvDistPMF_def, tvDistPMF_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    ∑ y : β, |(p.map f).toProbDist y - (q.map f).toProbDist y|
        = ∑ y : β, |∑ x ∈ Finset.univ.filter (fun x ↦ f x = y),
            (p.toProbDist x - q.toProbDist x)| := Finset.sum_congr rfl fun y _ ↦ by
          rw [toProbDist_map_eq_sum_filter, toProbDist_map_eq_sum_filter, ← Finset.sum_sub_distrib]
    _ ≤ ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), |p.toProbDist x - q.toProbDist x| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, |p.toProbDist x - q.toProbDist x| :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Distance of a hypercube distribution `p` to monotonicity. -/
noncomputable def distToMonotonePMF {n : ℕ} (p : PMF (Fin n → Bool)) : ℝ :=
  sInf {tvDistPMF p q | (q : PMF (Fin n → Bool)) (_ : IsMonotonePMF q)}

/-- Definitional expansion of `distToMonotonePMF`. -/
lemma distToMonotonePMF_def {n : ℕ} (p : PMF (Fin n → Bool)) :
    distToMonotonePMF p =
      sInf {tvDistPMF p q | (q : PMF (Fin n → Bool)) (_ : IsMonotonePMF q)} := by rfl

private lemma bddBelow_monotoneTvSet {n : ℕ} (p : PMF (Fin n → Bool)) :
    BddBelow {tvDistPMF p q | (q : PMF (Fin n → Bool)) (_ : IsMonotonePMF q)} :=
  ⟨0, by rintro _ ⟨q, _, rfl⟩; exact tvDistPMF_nonneg p q⟩

/-- Distance to monotonicity is at most `tvDistPMF p q` for any monotone `q`. -/
theorem distToMonotonePMF_le_tvDistPMF {n : ℕ} (p : PMF (Fin n → Bool))
    {q : PMF (Fin n → Bool)} (hq : IsMonotonePMF q) : distToMonotonePMF p ≤ tvDistPMF p q :=
  csInf_le (bddBelow_monotoneTvSet p) ⟨q, hq, rfl⟩

/-- A hypercube distribution `p` is `ε`-far from monotone if `ε ≤ tvDistPMF p q` for all monotone
`q`. -/
def IsEpsFarFromMonotone {n : ℕ} (ε : ℝ) (p : PMF (Fin n → Bool)) : Prop :=
  ∀ q : PMF (Fin n → Bool), IsMonotonePMF q → ε ≤ tvDistPMF p q

/-- Definitional expansion of `IsEpsFarFromMonotone`. -/
lemma isEpsFarFromMonotone_def {n : ℕ} (ε : ℝ) (p : PMF (Fin n → Bool)) :
    IsEpsFarFromMonotone ε p =
      (∀ q : PMF (Fin n → Bool), IsMonotonePMF q → ε ≤ tvDistPMF p q) := by rfl

/-- Characterization of `IsEpsFarFromMonotone` against all monotone hypercube distributions. -/
lemma isEpsFarFromMonotone_iff {n : ℕ} {ε : ℝ} {p : PMF (Fin n → Bool)} :
    IsEpsFarFromMonotone ε p ↔ ∀ q : PMF (Fin n → Bool), IsMonotonePMF q → ε ≤ tvDistPMF p q :=
  Iff.rfl

/-- `IsEpsFarFromMonotone ε p` holds if and only if `ε ≤ distToMonotonePMF p`. -/
theorem isEpsFarFromMonotone_iff_le_distToMonotonePMF {n : ℕ} {ε : ℝ} {p : PMF (Fin n → Bool)} :
    IsEpsFarFromMonotone ε p ↔ ε ≤ distToMonotonePMF p := by
  refine ⟨fun h ↦ le_csInf ⟨tvDistPMF p (uniformCubePMF n), uniformCubePMF n,
    isMonotonePMF_uniformCubePMF n, rfl⟩ ?_,
    fun h q hq ↦ h.trans (distToMonotonePMF_le_tvDistPMF p hq)⟩
  rintro _ ⟨q, hq, rfl⟩; exact h q hq

/-- Distance to monotonicity is nonnegative. -/
theorem distToMonotonePMF_nonneg {n : ℕ} (p : PMF (Fin n → Bool)) : 0 ≤ distToMonotonePMF p :=
  isEpsFarFromMonotone_iff_le_distToMonotonePMF.mp fun q _ ↦ tvDistPMF_nonneg p q

/-- Distance to monotonicity is at most `1`. -/
theorem distToMonotonePMF_le_one {n : ℕ} (p : PMF (Fin n → Bool)) : distToMonotonePMF p ≤ 1 :=
  (distToMonotonePMF_le_tvDistPMF p (isMonotonePMF_uniformCubePMF n)).trans (tvDistPMF_le_one _ _)

/-- Every monotone hypercube distribution has distance `0` to monotonicity. -/
theorem distToMonotonePMF_eq_zero_of_isMonotonePMF {n : ℕ} {p : PMF (Fin n → Bool)}
    (hp : IsMonotonePMF p) : distToMonotonePMF p = 0 :=
  le_antisymm ((distToMonotonePMF_le_tvDistPMF p hp).trans_eq (tvDistPMF_self p))
    (distToMonotonePMF_nonneg p)

/-- A hypercube distribution `p` is `ε`-far from uniform if `ε ≤ tvDistPMF p (uniformCubePMF n)`. -/
def IsEpsFarFromUniform {n : ℕ} (ε : ℝ) (p : PMF (Fin n → Bool)) : Prop :=
  ε ≤ tvDistPMF p (uniformCubePMF n)

/-- Definitional expansion of `IsEpsFarFromUniform`. -/
lemma isEpsFarFromUniform_def {n : ℕ} (ε : ℝ) (p : PMF (Fin n → Bool)) :
    IsEpsFarFromUniform ε p = (ε ≤ tvDistPMF p (uniformCubePMF n)) := by rfl

/-- Characterization of `IsEpsFarFromUniform`. -/
@[simp, grind =] lemma isEpsFarFromUniform_iff {n : ℕ} {ε : ℝ} {p : PMF (Fin n → Bool)} :
    IsEpsFarFromUniform ε p ↔ ε ≤ tvDistPMF p (uniformCubePMF n) := Iff.rfl

/-- The point mass at the all-`false` vertex has distance at least `1 - 1 / 2^n` to
monotonicity. -/
theorem one_sub_inv_two_pow_le_distToMonotonePMF_pure_false {n : ℕ} :
    1 - 1 / (2 : ℝ) ^ n ≤ distToMonotonePMF (PMF.pure (fun _ : Fin n ↦ false)) := by
  rw [← isEpsFarFromMonotone_iff_le_distToMonotonePMF]
  intro q hq
  set x₀ : Fin n → Bool := fun _ ↦ false
  have hq_le : ∀ y : Fin n → Bool, q.toProbDist x₀ ≤ q.toProbDist y :=
    fun y ↦ hq fun i ↦ Bool.false_le (y i)
  have hsum_le : (2 : ℝ) ^ n * q.toProbDist x₀ ≤ 1 := by
    calc
      (2 : ℝ) ^ n * q.toProbDist x₀
          = ∑ _ : Fin n → Bool, q.toProbDist x₀ := by
            rw [Finset.sum_const, Finset.card_univ, BooleanFunction.card_boolCube,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ∑ y : Fin n → Bool, q.toProbDist y :=
          Finset.sum_le_sum fun y _ ↦ hq_le y
      _ = 1 := q.isProbDist_toProbDist.sum_eq_one
  have hx0_le : q.toProbDist x₀ ≤ 1 / (2 : ℝ) ^ n := by
    rw [le_div_iff₀' (by positivity)]
    linarith
  have hv := sum_sub_le_tvDistPMF (PMF.pure x₀) q {x₀}
  rw [Finset.sum_singleton, PMF.toProbDist_apply, PMF.pure_apply_self,
    ENNReal.toReal_one] at hv
  linarith

/-- Intended-domain non-vacuity witness: for every `n ≥ 2`, there exist a monotone hypercube
distribution and a `(3 / 4)`-far-from-monotone hypercube distribution. -/
theorem exists_nondegenerate_monotone_and_far_pmf {n : ℕ} (hn : 2 ≤ n) :
    ∃ p_mono p_far : PMF (Fin n → Bool),
      IsMonotonePMF p_mono ∧ IsEpsFarFromMonotone (3 / 4) p_far := by
  refine ⟨uniformCubePMF n, PMF.pure (fun _ : Fin n ↦ false),
    isMonotonePMF_uniformCubePMF n, ?_⟩
  rw [isEpsFarFromMonotone_iff_le_distToMonotonePMF]
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    linarith
  have hinv : 1 / (2 : ℝ) ^ n ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) hpow
  linarith [@one_sub_inv_two_pow_le_distToMonotonePMF_pure_false n]

/-! ### 2. Subcube Patching, Subcube Conditional Oracle, and Rademacher Product Distributions -/

/-- Patch `x : ι → Bool` onto `ρ` by keeping `x i` on free coordinates and setting fixed
coordinates to `ρ i`. -/
def subcubePatch {ι : Type*} (ρ : Subcube ι) (x : ι → Bool) : ι → Bool := fun i ↦ (ρ i).getD (x i)

/-- Definitional expansion of `subcubePatch`. -/
lemma subcubePatch_def {ι : Type*} (ρ : Subcube ι) (x : ι → Bool) :
    subcubePatch ρ x = fun i ↦ (ρ i).getD (x i) := by rfl

/-- Coordinatewise evaluation of `subcubePatch`. -/
@[simp, grind =] lemma subcubePatch_apply {ι : Type*} (ρ : Subcube ι) (x : ι → Bool) (i : ι) :
    subcubePatch ρ x i = (ρ i).getD (x i) := by rfl

/-- Patching any configuration `x` onto `ρ` produces a vertex in `ρ.verts`. -/
theorem subcubePatch_mem_verts {ι : Type*} (ρ : Subcube ι) (x : ι → Bool) :
    subcubePatch ρ x ∈ ρ.verts := fun _ _ hρ ↦ by simp [hρ]

/-- Every vertex `x ∈ ρ.verts` is fixed by `subcubePatch ρ`. -/
theorem subcubePatch_eq_self_of_mem_verts {ι : Type*} {ρ : Subcube ι} {x : ι → Bool}
    (hx : x ∈ ρ.verts) : subcubePatch ρ x = x := by
  ext i; cases hρ : ρ i with | none => simp [hρ] | some b => simp [hρ, hx i b hρ]

/-- Patching onto the full hypercube `⊤` is the identity map. -/
@[simp] theorem subcubePatch_top {ι : Type*} (x : ι → Bool) : subcubePatch (⊤ : Subcube ι) x = x :=
  by ext i; simp

/-- Total probability mass assigned by `p` to `ρ.verts`. -/
noncomputable def subcubeMass {n : ℕ} (p : PMF (Fin n → Bool)) (ρ : Subcube (Fin n)) : ℝ≥0∞ :=
  by classical exact ∑ x : Fin n → Bool, if x ∈ ρ.verts then p x else 0

/-- Definitional expansion of `subcubeMass`. -/
lemma subcubeMass_def {n : ℕ} (p : PMF (Fin n → Bool)) (ρ : Subcube (Fin n)) :
    subcubeMass p ρ =
      ∑ x : Fin n → Bool, @ite _ (x ∈ ρ.verts) (Classical.propDecidable _) (p x) 0 := by rfl

/-- Evaluation of `subcubeMass` under any decidability instance on `ρ.verts`. -/
lemma subcubeMass_eq_sum_ite {n : ℕ} (p : PMF (Fin n → Bool)) (ρ : Subcube (Fin n))
    [DecidablePred (· ∈ ρ.verts)] :
    subcubeMass p ρ = ∑ x : Fin n → Bool, if x ∈ ρ.verts then p x else 0 :=
  Finset.sum_congr rfl fun _ _ ↦ by congr!

/-- Subcube mass is bounded above by `1`. -/
theorem subcubeMass_le_one {n : ℕ} (p : PMF (Fin n → Bool)) (ρ : Subcube (Fin n)) :
    subcubeMass p ρ ≤ 1 := by
  classical
  rw [subcubeMass_eq_sum_ite, ← (tsum_fintype _).symm.trans p.tsum_coe]
  exact Finset.sum_le_sum fun _ _ ↦ by split_ifs; exacts [le_rfl, zero_le]

/-- Subcube mass is always finite (`≠ ⊤`). -/
theorem subcubeMass_ne_top {n : ℕ} (p : PMF (Fin n → Bool)) (ρ : Subcube (Fin n)) :
    subcubeMass p ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (subcubeMass_le_one p ρ)

/-- The mass of the full hypercube `⊤` under `p` equals `1`. -/
@[simp] theorem subcubeMass_top {n : ℕ} (p : PMF (Fin n → Bool)) : subcubeMass p ⊤ = 1 := by
  classical
  rw [subcubeMass_eq_sum_ite]; simp only [Subcube.verts_top, Set.mem_univ, ↓reduceIte]
  exact (tsum_fintype _).symm.trans p.tsum_coe

/-- Conditional weights `p x / subcubeMass p ρ` on `ρ.verts` sum to `1` for nonzero mass. -/
lemma sum_cond_weights_eq_one {n : ℕ} {p : PMF (Fin n → Bool)} {ρ : Subcube (Fin n)}
    (h : subcubeMass p ρ ≠ 0) :
    (∑ x : Fin n → Bool,
      @ite _ (x ∈ ρ.verts) (Classical.propDecidable _) (p x / subcubeMass p ρ) 0) = 1 := by
  have hterm (x : Fin n → Bool) :
      @ite _ (x ∈ ρ.verts) (Classical.propDecidable _) (p x / subcubeMass p ρ) 0 =
        (@ite _ (x ∈ ρ.verts) (Classical.propDecidable _) (p x) 0) * (subcubeMass p ρ)⁻¹ := by
    split_ifs <;> simp [div_eq_mul_inv]
  simp_rw [hterm, ← Finset.sum_mul, ← subcubeMass_def, ← div_eq_mul_inv]
  exact ENNReal.div_self h (subcubeMass_ne_top p ρ)

/-- Subcube conditional distribution: assigns `p x / subcubeMass p ρ` on `ρ.verts` and `0` outside
when `subcubeMass p ρ ≠ 0`, falling back to `p.map (subcubePatch ρ)` when `subcubeMass p ρ = 0`. -/
noncomputable def subcubeCondPMF {n : ℕ} (p : PMF (Fin n → Bool))
    (ρ : Subcube (Fin n)) : PMF (Fin n → Bool) :=
  if h : subcubeMass p ρ = 0 then p.map (subcubePatch ρ)
  else PMF.ofFintype
    (fun x ↦ @ite _ (x ∈ ρ.verts) (Classical.propDecidable _) (p x / subcubeMass p ρ) 0)
    (sum_cond_weights_eq_one h)

/-- Definitional expansion of `subcubeCondPMF`. -/
lemma subcubeCondPMF_def {n : ℕ} (p : PMF (Fin n → Bool)) (ρ : Subcube (Fin n)) :
    subcubeCondPMF p ρ = if h : subcubeMass p ρ = 0 then p.map (subcubePatch ρ)
      else PMF.ofFintype
        (fun x ↦ @ite _ (x ∈ ρ.verts) (Classical.propDecidable _) (p x / subcubeMass p ρ) 0)
        (sum_cond_weights_eq_one h) := by rfl

/-- When `subcubeMass p ρ = 0`, `subcubeCondPMF p ρ` falls back to `p.map (subcubePatch ρ)`. -/
theorem subcubeCondPMF_of_eq_zero {n : ℕ} {p : PMF (Fin n → Bool)} {ρ : Subcube (Fin n)}
    (h : subcubeMass p ρ = 0) : subcubeCondPMF p ρ = p.map (subcubePatch ρ) := dite_eq_left h

/-- Outside `ρ.verts`, `subcubeCondPMF p ρ` evaluates to `0` unconditionally. -/
theorem subcubeCondPMF_apply_of_notMem_verts {n : ℕ} {p : PMF (Fin n → Bool)}
    {ρ : Subcube (Fin n)} {x : Fin n → Bool} (hx : x ∉ ρ.verts) : subcubeCondPMF p ρ x = 0 := by
  by_cases h : subcubeMass p ρ = 0
  · rw [subcubeCondPMF_of_eq_zero h, PMF.map_apply, tsum_eq_zero_iff]; intro y
    split_ifs with heq; exacts [(hx (heq ▸ subcubePatch_mem_verts ρ y)).elim, rfl]
  · rw [subcubeCondPMF_def, dite_eq_right h, PMF.ofFintype_apply, ite_eq_right hx]

/-- The support of `subcubeCondPMF p ρ` is contained in `ρ.verts`. -/
theorem subcubeCondPMF_support_subset_verts {n : ℕ} (p : PMF (Fin n → Bool))
    (ρ : Subcube (Fin n)) : ∀ x ∈ (subcubeCondPMF p ρ).support, x ∈ ρ.verts :=
  fun _ hx ↦ Classical.byContradiction fun hnx ↦
    (PMF.mem_support_iff _ _).mp hx (subcubeCondPMF_apply_of_notMem_verts hnx)

/-- When `subcubeMass p ρ ≠ 0`, `subcubeCondPMF p ρ x = p x / subcubeMass p ρ` on `ρ.verts`. -/
theorem subcubeCondPMF_apply_of_ne_zero {n : ℕ} {p : PMF (Fin n → Bool)} {ρ : Subcube (Fin n)}
    (h : subcubeMass p ρ ≠ 0) {x : Fin n → Bool} (hx : x ∈ ρ.verts) :
    subcubeCondPMF p ρ x = p x / subcubeMass p ρ := by
  rw [subcubeCondPMF_def, dite_eq_right h, PMF.ofFintype_apply, ite_eq_left hx]

/-- Real probability formula for `(subcubeCondPMF p ρ).toProbDist x` on `ρ.verts` when
`subcubeMass p ρ ≠ 0`. -/
theorem toProbDist_subcubeCondPMF_of_ne_zero {n : ℕ} {p : PMF (Fin n → Bool)}
    {ρ : Subcube (Fin n)} (h : subcubeMass p ρ ≠ 0) {x : Fin n → Bool} (hx : x ∈ ρ.verts) :
    (subcubeCondPMF p ρ).toProbDist x = p.toProbDist x / (subcubeMass p ρ).toReal := by
  rw [PMF.toProbDist_apply, subcubeCondPMF_apply_of_ne_zero h hx, ENNReal.toReal_div,
    PMF.toProbDist_apply]

/-- Conditioning `p` on the full hypercube `⊤` returns `p`. -/
@[simp] theorem subcubeCondPMF_top {n : ℕ} (p : PMF (Fin n → Bool)) : subcubeCondPMF p ⊤ = p := by
  ext x; rw [subcubeCondPMF_apply_of_ne_zero (by simp) (by simp), subcubeMass_top, div_one]

/-- Every single-coordinate edge subcube `Subcube.ofVertexFinset x {i}` has dimension `1`. -/
lemma dim_ofVertexFinset_singleton {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (Subcube.ofVertexFinset x {i}).dim = 1 := by simp

private lemma update_false_ne_update_true {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    Function.update x i false ≠ Function.update x i true :=
  fun h ↦ by have hi := congr_fun h i; simp at hi

/-- The vertex set of `Subcube.ofVertexFinset x {i}` consists solely of `Function.update x i false`
and `Function.update x i true`. -/
theorem verts_ofVertexFinset_singleton {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (Subcube.ofVertexFinset x {i}).verts =
      {Function.update x i false, Function.update x i true} := by
  ext y; rw [Subcube.mem_verts_ofVertexFinset_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · cases hyi : y i <;> [left; right] <;> ext j <;> by_cases hji : j = i
    · subst hji; simp [hyi]
    · simp [hji, hy j (Finset.notMem_singleton.mpr hji)]
    · subst hji; simp [hyi]
    · simp [hji, hy j (Finset.notMem_singleton.mpr hji)]
  · rintro (rfl | rfl) j hj <;> exact Function.update_of_ne (Finset.notMem_singleton.mp hj) _ x

/-- The vertex set of `Subcube.ofVertexFinset x {i}` equals `{x, BooleanFunction.flipCoord i x}`. -/
theorem verts_ofVertexFinset_singleton_eq_pair_flipCoord {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (Subcube.ofVertexFinset x {i}).verts = {x, BooleanFunction.flipCoord i x} := by
  rw [verts_ofVertexFinset_singleton]; cases hxi : x i
  · rw [Function.update_eq_self_iff.mpr hxi.symm, show Function.update x i true =
      BooleanFunction.flipCoord i x by rw [BooleanFunction.flipCoord_def, hxi]; rfl]
  · rw [show Function.update x i false = BooleanFunction.flipCoord i x by
      rw [BooleanFunction.flipCoord_def, hxi]; rfl,
      Function.update_eq_self_iff.mpr hxi.symm, Set.pair_comm]

/-- Subcube mass of the `1`-dimensional edge `Subcube.ofVertexFinset x {i}`. -/
theorem subcubeMass_ofVertexFinset_singleton {n : ℕ} (p : PMF (Fin n → Bool))
    (x : Fin n → Bool) (i : Fin n) :
    subcubeMass p (Subcube.ofVertexFinset x {i}) =
      p (Function.update x i false) + p (Function.update x i true) := by
  classical
  rw [subcubeMass_eq_sum_ite]
  simp_rw [verts_ofVertexFinset_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hpair : Finset.univ.filter
      (fun y ↦ y = Function.update x i false ∨ y = Function.update x i true) =
        {Function.update x i false, Function.update x i true} := by ext y; simp
  rw [← Finset.sum_filter, hpair, Finset.sum_pair (update_false_ne_update_true x i)]

/-- Coordinate-`i` marginal of `subcubeCondPMF p (Subcube.ofVertexFinset x {i})` at `b : Bool`. -/
theorem map_eval_subcubeCondPMF_singleton_apply {n : ℕ} (p : PMF (Fin n → Bool))
    (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    ((subcubeCondPMF p (Subcube.ofVertexFinset x {i})).map (fun y ↦ y i)) b =
      subcubeCondPMF p (Subcube.ofVertexFinset x {i}) (Function.update x i b) := by
  let ρ := Subcube.ofVertexFinset x {i}
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (Function.update x i b)]
  · simp
  · intro y _ hyne; by_cases hy : y ∈ ρ.verts
    · rw [verts_ofVertexFinset_singleton] at hy; rcases hy with rfl | rfl <;> cases b <;> simp_all
    · rw [subcubeCondPMF_apply_of_notMem_verts hy, ite_self]
  · simp

/-- Exact formula for the conditional probability of observing `false` in coordinate `i` on a
positive-mass edge `Subcube.ofVertexFinset x {i}`. -/
theorem toProbDist_map_eval_subcubeCondPMF_singleton_false_of_pos {n : ℕ}
    (p : PMF (Fin n → Bool)) (x : Fin n → Bool) (i : Fin n)
    (hpos : 0 < p.toProbDist (Function.update x i false) +
      p.toProbDist (Function.update x i true)) :
    ((subcubeCondPMF p (Subcube.ofVertexFinset x {i})).map (fun y ↦ y i)).toProbDist false =
      p.toProbDist (Function.update x i false) /
        (p.toProbDist (Function.update x i false) + p.toProbDist (Function.update x i true)) := by
  have hm_real : (subcubeMass p (Subcube.ofVertexFinset x {i})).toReal =
      p.toProbDist (Function.update x i false) + p.toProbDist (Function.update x i true) := by
    rw [subcubeMass_ofVertexFinset_singleton,
      ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _),
      PMF.toProbDist_apply, PMF.toProbDist_apply]
  have hm_ne : subcubeMass p (Subcube.ofVertexFinset x {i}) ≠ 0 := by
    intro h0; rw [h0, ENNReal.toReal_zero] at hm_real; linarith
  have hmem : Function.update x i false ∈ (Subcube.ofVertexFinset x {i}).verts := by
    rw [verts_ofVertexFinset_singleton]; exact Set.mem_insert _ _
  rw [PMF.toProbDist_apply, map_eval_subcubeCondPMF_singleton_apply, ← PMF.toProbDist_apply,
    toProbDist_subcubeCondPMF_of_ne_zero hm_ne hmem, hm_real]

private lemma toProbDist_map_eval_false_le_half_of_isMonotonePMF {n : ℕ}
    {p : PMF (Fin n → Bool)} (hp : IsMonotonePMF p) (i : Fin n) :
    (p.map (fun z ↦ z i)).toProbDist false ≤ 1 / 2 := by
  have hsum1 : (p.map (fun z ↦ z i)).toProbDist true +
      (p.map (fun z ↦ z i)).toProbDist false = 1 := by
    simpa [Fintype.sum_bool] using (p.map (fun z ↦ z i)).isProbDist_toProbDist.sum_eq_one
  have hle : (p.map (fun z ↦ z i)).toProbDist false ≤ (p.map (fun z ↦ z i)).toProbDist true := by
    rw [toProbDist_map_eq_sum_filter, toProbDist_map_eq_sum_filter, Finset.sum_filter,
      Finset.sum_filter, ← (BooleanFunction.flipCoordEquiv i).sum_comp
        (fun z ↦ if z i = true then p.toProbDist z else 0)]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    simp only [BooleanFunction.flipCoordEquiv_apply, BooleanFunction.flipCoord_same,
      Bool.not_eq_true']
    split_ifs with hzi
    · refine hp fun j ↦ ?_; by_cases hji : j = i
      · subst hji; simp [hzi]
      · rw [BooleanFunction.flipCoord_of_ne z hji]
    · exact le_rfl
  linarith

/-- Unconditionally for every monotone hypercube distribution `p`, vertex `x`, and coordinate `i`,
conditioning `p` on `Subcube.ofVertexFinset x {i}` yields `false` at `i` with probability
at most `1 / 2`. -/
theorem toProbDist_map_eval_subcubeCondPMF_singleton_false_le_half {n : ℕ}
    {p : PMF (Fin n → Bool)} (hp : IsMonotonePMF p) (x : Fin n → Bool) (i : Fin n) :
    ((subcubeCondPMF p (Subcube.ofVertexFinset x {i})).map (fun y ↦ y i)).toProbDist false ≤
      1 / 2 := by
  let ρ := Subcube.ofVertexFinset x {i}
  by_cases hm : subcubeMass p ρ = 0
  · have hmap : (subcubeCondPMF p ρ).map (fun y ↦ y i) = p.map (fun z ↦ z i) := by
      rw [subcubeCondPMF_of_eq_zero hm, PMF.map_comp]; congr 1; ext z; simp [ρ]
    rw [hmap]; exact toProbDist_map_eval_false_le_half_of_isMonotonePMF hp i
  · have hpos : 0 < p.toProbDist (Function.update x i false) +
        p.toProbDist (Function.update x i true) := by
      rw [subcubeMass_ofVertexFinset_singleton] at hm
      have hne : p (Function.update x i false) ≠ 0 ∨ p (Function.update x i true) ≠ 0 := by
        by_contra hboth; push Not at hboth; exact hm (by simp [hboth.1, hboth.2])
      have hnn0 := p.toProbDist_nonneg (Function.update x i false)
      have hnn1 := p.toProbDist_nonneg (Function.update x i true)
      rcases hne with hne0 | hne1
      · have hp0 := ENNReal.toReal_pos hne0 (p.apply_ne_top _)
        linarith [PMF.toProbDist_apply p (Function.update x i false)]
      · have hp1 := ENNReal.toReal_pos hne1 (p.apply_ne_top _)
        linarith [PMF.toProbDist_apply p (Function.update x i true)]
    rw [toProbDist_map_eval_subcubeCondPMF_singleton_false_of_pos p x i hpos, div_le_iff₀ hpos]
    have hmono : p.toProbDist (Function.update x i false) ≤
        p.toProbDist (Function.update x i true) := by
      refine hp fun j ↦ ?_; by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    linarith

private lemma subcubeMass_prodPMF_eq_prod {n : ℕ} (P : Fin n → PMF Bool) (ρ : Subcube (Fin n)) :
    subcubeMass (prodPMF P) ρ = ∏ i : Fin n, match ρ i with | none => 1 | some b => P i b := by
  classical
  let g : Fin n → Bool → ℝ≥0∞ := fun i b' ↦
    match ρ i with | none => P i b' | some b => if b' = b then P i b' else 0
  have hpoint (z : Fin n → Bool) :
      (if z ∈ ρ.verts then prodPMF P z else 0) = ∏ i : Fin n, g i (z i) := by
    by_cases hz : z ∈ ρ.verts
    · rw [ite_eq_left hz, prodPMF_apply]; exact Finset.prod_congr rfl fun i _ ↦ by
        cases hρ : ρ i with | none => simp [g, hρ] | some b => simp [g, hρ, hz i b hρ]
    · rw [ite_eq_right hz]; rw [Subcube.mem_verts_iff] at hz; push Not at hz
      obtain ⟨i, b, hρi, hzi⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hρi, hzi])).symm
  rw [subcubeMass_eq_sum_ite, Finset.sum_congr rfl fun z _ ↦ hpoint z, ← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; cases hρ : ρ i with
  | none => simpa [g, hρ] using (tsum_fintype _).symm.trans (P i).tsum_coe
  | some b => simp [g, hρ]

private lemma map_subcubePatch_prodPMF_apply_of_mem_verts {n : ℕ} (P : Fin n → PMF Bool)
    (ρ : Subcube (Fin n)) {x : Fin n → Bool} (hx : x ∈ ρ.verts) :
    ((prodPMF P).map (subcubePatch ρ)) x =
      ∏ i : Fin n, match ρ i with | none => P i (x i) | some _ => 1 := by
  let h : Fin n → Bool → ℝ≥0∞ := fun i b' ↦
    match ρ i with | none => if b' = x i then P i b' else 0 | some _ => P i b'
  rw [PMF.map_apply, tsum_fintype]
  have hpoint (z : Fin n → Bool) :
      @ite _ (x = subcubePatch ρ z) (Classical.propDecidable _) (prodPMF P z) 0 =
        ∏ i : Fin n, h i (z i) := by
    split_ifs with hxz
    · rw [prodPMF_apply]; refine Finset.prod_congr rfl fun i _ ↦ ?_; cases hρ : ρ i with
      | none => simp [h, hρ, (by simpa [hρ] using congr_fun hxz i : x i = z i)]
      | some b => simp [h, hρ]
    · have hex : ∃ i : Fin n, ρ i = none ∧ z i ≠ x i := by
        by_contra hall; push Not at hall; apply hxz; ext i; cases hρ : ρ i with
        | none => simp [hρ, (hall i hρ).symm]
        | some b => simpa [hρ] using hx i b hρ
      obtain ⟨i, hρi, hzi⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h, hρi, hzi])).symm
  rw [Finset.sum_congr rfl fun z _ ↦ hpoint z, ← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; cases hρ : ρ i with
  | none => simp [h, hρ]
  | some b => simpa [h, hρ] using (tsum_fintype _).symm.trans (P i).tsum_coe

/-- Subcube conditioning on an independent product distribution `prodPMF P` equals patching an
unconditioned sample onto `ρ`, unconditionally for every `P` and `ρ`. -/
theorem subcubeCondPMF_prodPMF {n : ℕ} (P : Fin n → PMF Bool) (ρ : Subcube (Fin n)) :
    subcubeCondPMF (prodPMF P) ρ = (prodPMF P).map (subcubePatch ρ) := by
  by_cases hm : subcubeMass (prodPMF P) ρ = 0
  · exact subcubeCondPMF_of_eq_zero hm
  · ext x; by_cases hx : x ∈ ρ.verts
    · rw [subcubeCondPMF_apply_of_ne_zero hm hx,
        map_subcubePatch_prodPMF_apply_of_mem_verts P ρ hx]
      have hprod : (∏ i : Fin n, match ρ i with | none => P i (x i) | some _ => 1) *
          subcubeMass (prodPMF P) ρ = prodPMF P x := by
        rw [subcubeMass_prodPMF_eq_prod, ← Finset.prod_mul_distrib, prodPMF_apply]
        exact Finset.prod_congr rfl fun i _ ↦ by
          cases hρ : ρ i with | none => simp | some b => simp [hx i b hρ]
      rw [← hprod, div_eq_mul_inv, mul_assoc,
        ENNReal.mul_inv_cancel hm (subcubeMass_ne_top _ _), mul_one]
    · rw [subcubeCondPMF_apply_of_notMem_verts hx, PMF.map_apply]
      symm; rw [tsum_eq_zero_iff]; intro z
      split_ifs with heq; exacts [(hx (heq ▸ subcubePatch_mem_verts ρ z)).elim, rfl]

/-- The Rademacher bit weights `(1 + μ)/2` and `(1 - μ)/2` form a probability distribution on `Bool`
for `μ ∈ [-1, 1]`. -/
lemma isProbDist_rademacherBit {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbDist (fun b : Bool ↦ if b then (1 + μ) / 2 else (1 - μ) / 2) := by
  rcases hμ with ⟨hlo, hhi⟩; rw [isProbDist_iff]
  refine ⟨fun b ↦ by cases b <;> simp <;> linarith, ?_⟩; rw [Fintype.sum_bool]; dsimp; ring

/-- Single-bit Rademacher distribution on `Bool` with mean `μ ∈ [-1, 1]`. -/
noncomputable def rademacherBitPMF (μ : ℝ) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) : PMF Bool :=
  (isProbDist_rademacherBit hμ).toPMF

/-- Definitional expansion of `rademacherBitPMF`. -/
lemma rademacherBitPMF_def (μ : ℝ) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    rademacherBitPMF μ hμ = (isProbDist_rademacherBit hμ).toPMF := by rfl

/-- Real probability of `true` under `rademacherBitPMF μ hμ` is `(1 + μ) / 2`. -/
@[grind =] theorem toProbDist_rademacherBitPMF_true (μ : ℝ) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    (rademacherBitPMF μ hμ).toProbDist true = (1 + μ) / 2 := by
  rw [rademacherBitPMF_def, IsProbDist.toProbDist_toPMF]; simp

/-- `ENNReal.toReal` mass of `true` under `rademacherBitPMF μ hμ` is `(1 + μ) / 2`. -/
@[simp, grind =] lemma toReal_rademacherBitPMF_true (μ : ℝ) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    ((rademacherBitPMF μ hμ) true).toReal = (1 + μ) / 2 :=
  toProbDist_rademacherBitPMF_true μ hμ

/-- Real probability of `false` under `rademacherBitPMF μ hμ` is `(1 - μ) / 2`. -/
@[grind =] theorem toProbDist_rademacherBitPMF_false (μ : ℝ) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    (rademacherBitPMF μ hμ).toProbDist false = (1 - μ) / 2 := by
  rw [rademacherBitPMF_def, IsProbDist.toProbDist_toPMF]; simp

/-- `ENNReal.toReal` mass of `false` under `rademacherBitPMF μ hμ` is `(1 - μ) / 2`. -/
@[simp, grind =] lemma toReal_rademacherBitPMF_false (μ : ℝ) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    ((rademacherBitPMF μ hμ) false).toReal = (1 - μ) / 2 :=
  toProbDist_rademacherBitPMF_false μ hμ

/-- Independent Rademacher product distribution on `Fin n → Bool` with mean `μ ∈ [-1, 1]^n`. -/
noncomputable def rademacherProdPMF {n : ℕ} (μ : Fin n → ℝ)
    (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) : PMF (Fin n → Bool) :=
  prodPMF (fun i ↦ rademacherBitPMF (μ i) (hμ i))

/-- Definitional expansion of `rademacherProdPMF`. -/
lemma rademacherProdPMF_def {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) :
    rademacherProdPMF μ hμ = prodPMF (fun i ↦ rademacherBitPMF (μ i) (hμ i)) := by rfl

/-- Point-mass formula for `rademacherProdPMF μ hμ` via `SignCube.vertex`. -/
@[grind =] theorem toProbDist_rademacherProdPMF {n : ℕ} (μ : Fin n → ℝ)
    (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) (x : Fin n → Bool) :
    (rademacherProdPMF μ hμ).toProbDist x =
      ∏ i : Fin n, (1 + SignCube.vertex x i * μ i) / 2 := by
  rw [rademacherProdPMF_def, toProbDist_prodPMF, prodTypeDist_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; cases hxi : x i
  · rw [SignCube.vertex_apply, hxi, toProbDist_rademacherBitPMF_false]; norm_num; ring
  · rw [SignCube.vertex_apply, hxi, toProbDist_rademacherBitPMF_true]; norm_num

/-- `ENNReal.toReal` point mass of `rademacherProdPMF μ hμ` via `SignCube.vertex`. -/
@[simp, grind =] lemma toReal_rademacherProdPMF {n : ℕ} (μ : Fin n → ℝ)
    (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) (x : Fin n → Bool) :
    ((rademacherProdPMF μ hμ) x).toReal =
      ∏ i : Fin n, (1 + SignCube.vertex x i * μ i) / 2 :=
  toProbDist_rademacherProdPMF μ hμ x

/-- At zero mean vector `μ = 0`, `rademacherProdPMF` equals `uniformCubePMF n`. -/
theorem rademacherProdPMF_zero {n : ℕ}
    (h0 : ∀ _ : Fin n, (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩) :
    rademacherProdPMF (fun _ : Fin n ↦ (0 : ℝ)) h0 = uniformCubePMF n := by
  apply (probDistEquivPMF (Fin n → Bool)).symm.injective; ext x
  rw [probDistEquivPMF_symm_apply, probDistEquivPMF_symm_apply, toProbDist_rademacherProdPMF,
    toProbDist_uniformCubePMF]
  simp [one_div]

/-- Every Rademacher product distribution with nonnegative means (`0 ≤ μ i`) is monotone. -/
theorem isMonotonePMF_rademacherProdPMF {n : ℕ} {μ : Fin n → ℝ}
    (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) (hnonneg : ∀ i, 0 ≤ μ i) :
    IsMonotonePMF (rademacherProdPMF μ hμ) := by
  intro x y hxy; rw [toProbDist_rademacherProdPMF, toProbDist_rademacherProdPMF]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · rcases hμ i with ⟨hlo, hhi⟩; cases hxi : x i <;> simp [SignCube.vertex_apply, hxi] <;> linarith
  · have hxyi : x i ≤ y i := hxy i; have hμi := hnonneg i
    cases hxi : x i <;> cases hyi : y i
    · rw [SignCube.vertex_apply, SignCube.vertex_apply, hxi, hyi]
    · rw [SignCube.vertex_apply, SignCube.vertex_apply, hxi, hyi]; norm_num; linarith
    · rw [hxi, hyi] at hxyi; exact False.elim ((by decide : ¬ (true ≤ false)) hxyi)
    · rw [SignCube.vertex_apply, SignCube.vertex_apply, hxi, hyi]

end Papers.arxiv_2502_16355
