module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lkhamsuren Altangerel, "Tseng's Type
   Methods in Continuous and Discrete Time for Quasi-Variational Inequalities",
   arXiv:2505.04102, https://arxiv.org/abs/2505.04102. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.QuasiVariationalInequality

/-!
# Preliminaries for Tseng's Type Methods for Quasi-Variational Inequalities

Formalization of Section 2 (`Preliminaries`) of Altangerel (arXiv:2505.04102v1), anchored to
`PaperLib.Optimization.QuasiVariationalInequality`:

- Quasi-variational inequalities `(QVI)` and variational inequalities `(VI)` in real Hilbert spaces;
- Definition 1: `L`-Lipschitz continuous, monotone, and `ρ`-strongly monotone operators;
- Metric projections onto nonempty closed convex sets and non-expansiveness;
- Proposition 1 and Remark 2: Noor–Oettli unique existence under strict
  `0 ≤ l < 1 / (γ * (γ + √(γ ^ 2 - 1)))` and Nesterov–Scrimali unique existence under strict
  `0 ≤ l < 1 / γ`, together with endpoint counterexamples on `ℝ` (`γ = 1`, `l = 1`) refuting the
  closed-endpoint statements `≤`;
- Lemmas 2.1, 2.2, and 2.3 (eqs. `(2)`–`(4)`): fixed-point projection characterization of QVI
  solutions, variational projection characterization, and `θ`-Lipschitz continuity of
  `x ↦ P_{K(x)}(x - λ • F x)`.

## Main declarations

- `Papers.arxiv_2505_04102.IsLipschitzOp`, `Papers.arxiv_2505_04102.IsMonotoneOp`,
  `Papers.arxiv_2505_04102.IsStronglyMonotoneOp`,
  `Papers.arxiv_2505_04102.IsQVISol`, `Papers.arxiv_2505_04102.IsVISol`,
  `Papers.arxiv_2505_04102.proj`, `Papers.arxiv_2505_04102.thetaConst`,
  `Papers.arxiv_2505_04102.prop1_existsUnique_qvi`,
  `Papers.arxiv_2505_04102.remark2_existsUnique_qvi`,
  `Papers.arxiv_2505_04102.prop1_closed_endpoint_no_sol`,
  `Papers.arxiv_2505_04102.prop1_closed_endpoint_nonunique`,
  `Papers.arxiv_2505_04102.remark2_closed_endpoint_no_sol`,
  `Papers.arxiv_2505_04102.remark2_closed_endpoint_nonunique`,
  `Papers.arxiv_2505_04102.lemma1_qvi_iff_proj_eq`,
  `Papers.arxiv_2505_04102.lemma2_proj_char_ge`,
  `Papers.arxiv_2505_04102.lemma2_proj_char_le`,
  `Papers.arxiv_2505_04102.lemma3_proj_sub_smul_lipschitz`.

## Source correspondence

- `Tseng_QVI_L.Altangerel_May.tex` (`arXiv:2505.04102v1`),
  Section 2 (`Preliminaries`, lines 71–152): `(QVI)`, Remark 1, `(VI)`, Definition 1,
  Proposition 1, Remark 2, Lemma 2.1, Lemma 2.2, Lemma 2.3 (eqs. `(2)`–`(4)`).

## Formalization Notes

Proposition 1 (line 101) and Remark 2 (line 109) state closed inequalities `≤` at the contraction
thresholds `1 / (γ * (γ + √(γ ^ 2 - 1)))` and `1 / γ`. At `γ = 1` (`F = id`), `l = 1` permits
both non-existence (`K x = {x + 1}`) and non-uniqueness (`K x = {x}`). Both results hold under the
corresponding strict inequalities (`prop1_existsUnique_qvi`, `remark2_existsUnique_qvi`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2505_04102

section NormedPrelim

variable {H : Type*} [NormedAddCommGroup H]

/-- An operator `F : H → H` is `L`-Lipschitz continuous (`0 < L`) if
`‖F x - F y‖ ≤ L * ‖x - y‖` for all `x, y ∈ H`. -/
def IsLipschitzOp (L : ℝ) (F : H → H) : Prop :=
  0 < L ∧ ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖

/-- Definitional equality for `IsLipschitzOp`. -/
theorem isLipschitzOp_def (L : ℝ) (F : H → H) :
    IsLipschitzOp L F = (0 < L ∧ ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) :=
  rfl

/-- Logical equivalence unfolding `IsLipschitzOp`. -/
@[simp, grind =]
theorem isLipschitzOp_iff {L : ℝ} {F : H → H} :
    IsLipschitzOp L F ↔ 0 < L ∧ ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

end NormedPrelim

section InnerPrelim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator `F : H → H` is globally monotone on `H`. -/
def IsMonotoneOp (F : H → H) : Prop :=
  GameTheory.IsMonotoneOperatorOn Set.univ F

/-- Definitional equality for `IsMonotoneOp`. -/
theorem isMonotoneOp_def (F : H → H) :
    IsMonotoneOp F = GameTheory.IsMonotoneOperatorOn Set.univ F :=
  rfl

/-- Characterization of global monotonicity of `F : H → H`. -/
@[simp, grind =]
theorem isMonotoneOp_iff {F : H → H} :
    IsMonotoneOp F ↔ ∀ x y : H, 0 ≤ inner ℝ (x - y) (F x - F y) := by
  simp [IsMonotoneOp, GameTheory.isMonotoneOperatorOn_iff, real_inner_comm]

/-- An operator `F : H → H` is globally `ρ`-strongly monotone on `H` with `0 < ρ`. -/
def IsStronglyMonotoneOp (ρ : ℝ) (F : H → H) : Prop :=
  0 < ρ ∧ GameTheory.IsStronglyMonotoneOperatorOn Set.univ ρ F

/-- Definitional equality for `IsStronglyMonotoneOp`. -/
theorem isStronglyMonotoneOp_def (ρ : ℝ) (F : H → H) :
    IsStronglyMonotoneOp ρ F = (0 < ρ ∧ GameTheory.IsStronglyMonotoneOperatorOn Set.univ ρ F) :=
  rfl

/-- Characterization of global `ρ`-strong monotonicity of `F : H → H`. -/
@[simp, grind =]
theorem isStronglyMonotoneOp_iff {ρ : ℝ} {F : H → H} :
    IsStronglyMonotoneOp ρ F ↔
      0 < ρ ∧ ∀ x y : H, ρ * ‖x - y‖ ^ 2 ≤ inner ℝ (x - y) (F x - F y) := by
  simp only [IsStronglyMonotoneOp, GameTheory.isStronglyMonotoneOperatorOn_iff, Set.mem_univ,
    forall_true_left]
  refine and_congr_right fun _ ↦ forall₂_congr fun x y ↦ ?_
  rw [real_inner_comm]

/-- Every `ρ`-strongly monotone operator on a nontrivial real inner product space satisfies
`ρ ≤ L` when `F` is `L`-Lipschitz continuous. -/
theorem strongMonotonicity_le_lipschitz [Nontrivial H] {L ρ : ℝ} {F : H → H}
    (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F) : ρ ≤ L := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne H
  have hnorm_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hsq_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have h1 : ρ * ‖x - y‖ ^ 2 ≤ inner ℝ (x - y) (F x - F y) :=
    (isStronglyMonotoneOp_iff.mp hStrong).2 x y
  have h2 : inner ℝ (x - y) (F x - F y) ≤ ‖x - y‖ * ‖F x - F y‖ :=
    real_inner_le_norm (x - y) (F x - F y)
  have h3 : ‖F x - F y‖ ≤ L * ‖x - y‖ := hLip.2 x y
  have h4 : ‖x - y‖ * ‖F x - F y‖ ≤ L * ‖x - y‖ ^ 2 := by
    calc ‖x - y‖ * ‖F x - F y‖ ≤ ‖x - y‖ * (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left h3 hnorm_pos.le
      _ = L * ‖x - y‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right (h1.trans (h2.trans h4)) hsq_pos

/-- Quasi-variational inequality solution predicate `QVI(K, F)`: `x ∈ K x` and
`0 ≤ inner ℝ (F x) (y - x)` for all `y ∈ K x`. -/
abbrev IsQVISol (K : H → Set H) (F : H → H) (x : H) : Prop :=
  Optimization.IsQuasiVariationalInequalitySol K F x

/-- Classical variational inequality solution predicate `VI(K, F)` for a constant constraint set
`K`. -/
abbrev IsVISol (K : Set H) (F : H → H) (x : H) : Prop :=
  GameTheory.IsVariationalInequalitySol K F x

/-- For a constant constraint map `fun _ ↦ K`, `QVI` reduces to `VI`. -/
theorem remark1_qvi_const_iff_vi (K : Set H) (F : H → H) (x : H) :
    IsQVISol (fun _ ↦ K) F x ↔ IsVISol K F x :=
  Optimization.isQuasiVariationalInequalitySol_const_iff

end InnerPrelim

section HilbertPrelim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Metric projection `P_C` onto a nonempty closed convex subset `C ⊆ H` in a Hilbert space. -/
noncomputable def proj (C : Set H) (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (z : H) : H :=
  GameTheory.hilbertProjection C hne hclosed.isComplete hconv z

/-- Definitional equality for `proj`. -/
theorem proj_def (C : Set H) (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (z : H) :
    proj C hne hclosed hconv z = GameTheory.hilbertProjection C hne hclosed.isComplete hconv z :=
  rfl

/-- Every projection `proj C ... z` belongs to `C`. -/
theorem proj_mem (C : Set H) (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (z : H) : proj C hne hclosed hconv z ∈ C :=
  GameTheory.hilbertProjection_mem C hne hclosed.isComplete hconv z

/-- Non-expansiveness of the metric projection `P_C` on a nonempty closed convex set `C`. -/
theorem proj_nonexpansive (C : Set H) (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (u v : H) :
    ‖proj C hne hclosed hconv u - proj C hne hclosed hconv v‖ ≤ ‖u - v‖ := by
  have h := (GameTheory.lipschitzWith_one_hilbertProjection C hne hclosed.isComplete
    hconv).dist_le_mul u v
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, proj] using h

/-- `x` solves `QVI(K, F)` if and only if `P_{K x}(x - α • F x) = x` for every `α > 0`. -/
theorem lemma1_qvi_iff_proj_eq {K : H → Set H} (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) (F : H → H) (x : H) :
    IsQVISol K F x ↔ ∀ α : ℝ, 0 < α → proj (K x) (hne x) (hclosed x) (hconv x) (x - α • F x) = x :=
  ⟨fun h _ hα ↦
    (Optimization.isQuasiVariationalInequalitySol_iff_hilbertProjection_eq (hne x)
      (hclosed x).isComplete (hconv x) hα).mp h,
   fun h ↦
    (Optimization.isQuasiVariationalInequalitySol_iff_hilbertProjection_eq (hne x)
      (hclosed x).isComplete (hconv x) one_pos).mpr (h 1 one_pos)⟩

/-- Variational characterization of the metric projection (`≥ 0` form): `p = P_{K x}(z)` if and
only if `p ∈ K x` and `0 ≤ inner ℝ (p - z) (y - p)` for all `y ∈ K x`. -/
theorem lemma2_proj_char_ge {K : H → Set H} (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) (x z p : H) :
    p = proj (K x) (hne x) (hclosed x) (hconv x) z ↔
      p ∈ K x ∧ ∀ y ∈ K x, 0 ≤ inner ℝ (p - z) (y - p) := by
  rw [proj_def, GameTheory.eq_hilbertProjection_iff (hne x) (hclosed x).isComplete (hconv x)]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  have hneg : p - z = -(z - p) := by abel
  rw [hneg, inner_neg_left, neg_nonneg]

/-- Variational characterization of the metric projection (`≤ 0` form): `p = P_{K x}(z)` if and
only if `p ∈ K x` and `inner ℝ (z - p) (y - p) ≤ 0` for all `y ∈ K x`. -/
theorem lemma2_proj_char_le {K : H → Set H} (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) (x z p : H) :
    p = proj (K x) (hne x) (hclosed x) (hconv x) z ↔
      p ∈ K x ∧ ∀ y ∈ K x, inner ℝ (z - p) (y - p) ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff (hne x) (hclosed x).isComplete (hconv x)

/-- Contraction modulus `θ = l + √(1 - 2 * λ * ρ + λ ^ 2 * L ^ 2)` for the projected gradient
operator. -/
noncomputable def thetaConst (L ρ l lam : ℝ) : ℝ :=
  l + Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2)

/-- Definitional equality for `thetaConst`. -/
theorem thetaConst_def (L ρ l lam : ℝ) :
    thetaConst L ρ l lam = l + Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) :=
  rfl

/-- Projection-gradient Lipschitz estimate: under `L`-Lipschitz continuity and `ρ`-strong
monotonicity of `F`, uniform `l`-Lipschitz projection dependence
`‖P_{K x}(z) - P_{K y}(z)‖ ≤ l * ‖x - y‖`, and `0 ≤ λ`, the map `x ↦ P_{K x}(x - λ • F x)`
is Lipschitz continuous with constant `thetaConst L ρ l λ`. -/
theorem lemma3_proj_sub_smul_lipschitz {K : H → Set H} (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) {F : H → H}
    {L ρ l lam : ℝ} (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F)
    (hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ l * ‖x - y‖)
    (hlam : 0 ≤ lam) (x y : H) :
    ‖proj (K x) (hne x) (hclosed x) (hconv x) (x - lam • F x) -
        proj (K y) (hne y) (hclosed y) (hconv y) (y - lam • F y)‖ ≤
      thetaConst L ρ l lam * ‖x - y‖ :=
  Optimization.norm_hilbertProjection_sub_smul_sub_le hne (fun z ↦ (hclosed z).isComplete) hconv
    hLip.2 hStrong.2 hK_lip hlam x y

/-- Sharp Noor–Oettli unique existence: on a complete real Hilbert space `H`, if `F` is
`L`-Lipschitz and `ρ`-strongly monotone (`0 < ρ ≤ L`), `K` has nonempty closed convex values with
`‖P_{K x}(z) - P_{K y}(z)‖ ≤ l * ‖x - y‖`, and
`0 ≤ l < Optimization.noorOettliThreshold (L / ρ)`, then `QVI(K, F)` admits a unique solution. -/
theorem prop1_existsUnique_qvi {K : H → Set H} (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) {F : H → H} {L ρ l : ℝ}
    (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F) (hρL : ρ ≤ L)
    (hl : 0 ≤ l) (hl_lt : l < Optimization.noorOettliThreshold (L / ρ))
    (hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ l * ‖x - y‖) :
    ∃! x : H, IsQVISol K F x :=
  Optimization.existsUnique_isQuasiVariationalInequalitySol hne hclosed hconv hStrong.1 hρL hl
    hl_lt hLip.2 hStrong.2 hK_lip

/-- Sharp inverse condition-number unique existence (Nesterov–Scrimali): on a complete real Hilbert
space `H`, if `F` is `L`-Lipschitz and `ρ`-strongly monotone (`0 < ρ ≤ L`), `K` has nonempty closed
convex values with `‖P_{K x}(z) - P_{K y}(z)‖ ≤ l * ‖x - y‖`, and `0 ≤ l < 1 / (L / ρ)`, then
`QVI(K, F)` admits a unique solution. -/
theorem remark2_existsUnique_qvi {K : H → Set H} (hne : ∀ x, (K x).Nonempty)
    (hclosed : ∀ x, IsClosed (K x)) (hconv : ∀ x, Convex ℝ (K x)) {F : H → H} {L ρ l : ℝ}
    (hLip : IsLipschitzOp L F) (hStrong : IsStronglyMonotoneOp ρ F) (hρL : ρ ≤ L)
    (hl : 0 ≤ l) (hl_lt : l < 1 / (L / ρ))
    (hK_lip : ∀ x y z,
      ‖proj (K x) (hne x) (hclosed x) (hconv x) z -
          proj (K y) (hne y) (hclosed y) (hconv y) z‖ ≤ l * ‖x - y‖) :
    ∃! x : H, IsQVISol K F x :=
  Optimization.existsUnique_isQuasiVariationalInequalitySol_of_lt_inv_cond hne hclosed hconv
    hStrong.1 hρL hl hl_lt hLip.2 hStrong.2 hK_lip

end HilbertPrelim

section CounterexamplesAndAlgebra

private lemma proj_singleton (a : ℝ) (hne : ({a} : Set ℝ).Nonempty)
    (hclosed : IsClosed ({a} : Set ℝ)) (hconv : Convex ℝ ({a} : Set ℝ)) (z : ℝ) :
    proj ({a} : Set ℝ) hne hclosed hconv z = a :=
  Set.mem_singleton_iff.mp (proj_mem ({a} : Set ℝ) hne hclosed hconv z)

/-- Closed-endpoint non-existence counterexample for the Noor–Oettli threshold: for `H = ℝ`,
`F = id` (`L = ρ = γ = 1`), and `K x = {x + 1}`, the projection Lipschitz bound holds with
`l = 1 = Optimization.noorOettliThreshold (1 / 1)`, yet `QVI(K, F)` has no solution. -/
theorem prop1_closed_endpoint_no_sol :
    IsLipschitzOp (1 : ℝ) (id : ℝ → ℝ) ∧ IsStronglyMonotoneOp (1 : ℝ) (id : ℝ → ℝ) ∧
      (1 : ℝ) = Optimization.noorOettliThreshold ((1 : ℝ) / 1) ∧
      (∀ x y z : ℝ,
        ‖proj {x + 1} (Set.singleton_nonempty (x + 1)) isClosed_singleton
              (convex_singleton (x + 1)) z -
            proj {y + 1} (Set.singleton_nonempty (y + 1)) isClosed_singleton
              (convex_singleton (y + 1)) z‖ ≤ 1 * ‖x - y‖) ∧
      ¬ ∃ x : ℝ, IsQVISol (fun z : ℝ ↦ {z + 1}) id x := by
  refine ⟨⟨one_pos, fun x y ↦ by simp⟩, ⟨one_pos, fun x _ y _ ↦ by simp⟩, ?_,
    fun x y z ↦ ?_, Optimization.not_exists_isQuasiVariationalInequalitySol_real_shift_one⟩
  · rw [div_one, Optimization.noorOettliThreshold_eq_one_sub_sqrt le_rfl]
    norm_num
  · simp [proj_singleton]

/-- Closed-endpoint non-uniqueness counterexample for the Noor–Oettli threshold: for `H = ℝ`,
`F = id` (`L = ρ = γ = 1`), and `K x = {x}`, the projection Lipschitz bound holds with
`l = 1 = Optimization.noorOettliThreshold (1 / 1)`, and `0 ≠ 1` are distinct solutions of
`QVI(K, F)`. -/
theorem prop1_closed_endpoint_nonunique :
    IsLipschitzOp (1 : ℝ) (id : ℝ → ℝ) ∧ IsStronglyMonotoneOp (1 : ℝ) (id : ℝ → ℝ) ∧
      (1 : ℝ) = Optimization.noorOettliThreshold ((1 : ℝ) / 1) ∧
      (∀ x y z : ℝ,
        ‖proj {x} (Set.singleton_nonempty x) isClosed_singleton (convex_singleton x) z -
            proj {y} (Set.singleton_nonempty y) isClosed_singleton (convex_singleton y) z‖ ≤
          1 * ‖x - y‖) ∧
      IsQVISol (fun z : ℝ ↦ {z}) id 0 ∧ IsQVISol (fun z : ℝ ↦ {z}) id 1 ∧ (0 : ℝ) ≠ 1 := by
  refine ⟨⟨one_pos, fun x y ↦ by simp⟩, ⟨one_pos, fun x _ y _ ↦ by simp⟩, ?_,
    fun x y z ↦ ?_, Optimization.isQuasiVariationalInequalitySol_real_singleton_self 0,
    Optimization.isQuasiVariationalInequalitySol_real_singleton_self 1, zero_ne_one⟩
  · rw [div_one, Optimization.noorOettliThreshold_eq_one_sub_sqrt le_rfl]
    norm_num
  · simp [proj_singleton]

/-- Closed-endpoint non-existence counterexample for the inverse condition-number threshold `1 / γ`:
for `H = ℝ`, `F = id` (`L = ρ = γ = 1`), and `K x = {x + 1}`, the projection Lipschitz bound holds
with `l = 1 = 1 / (1 / 1)`, yet `QVI(K, F)` has no solution. -/
theorem remark2_closed_endpoint_no_sol :
    IsLipschitzOp (1 : ℝ) (id : ℝ → ℝ) ∧ IsStronglyMonotoneOp (1 : ℝ) (id : ℝ → ℝ) ∧
      (1 : ℝ) = 1 / ((1 : ℝ) / 1) ∧
      (∀ x y z : ℝ,
        ‖proj {x + 1} (Set.singleton_nonempty (x + 1)) isClosed_singleton
              (convex_singleton (x + 1)) z -
            proj {y + 1} (Set.singleton_nonempty (y + 1)) isClosed_singleton
              (convex_singleton (y + 1)) z‖ ≤ 1 * ‖x - y‖) ∧
      ¬ ∃ x : ℝ, IsQVISol (fun z : ℝ ↦ {z + 1}) id x :=
  ⟨⟨one_pos, fun x y ↦ by simp⟩, ⟨one_pos, fun x _ y _ ↦ by simp⟩, by norm_num,
    fun x y z ↦ by simp [proj_singleton],
    Optimization.not_exists_isQuasiVariationalInequalitySol_real_shift_one⟩

/-- Closed-endpoint non-uniqueness counterexample for the inverse condition-number threshold
`1 / γ`: for `H = ℝ`, `F = id` (`L = ρ = γ = 1`), and `K x = {x}`, the projection Lipschitz bound
holds with `l = 1 = 1 / (1 / 1)`, while `0 ≠ 1` are distinct solutions of `QVI(K, F)`. -/
theorem remark2_closed_endpoint_nonunique :
    IsLipschitzOp (1 : ℝ) (id : ℝ → ℝ) ∧ IsStronglyMonotoneOp (1 : ℝ) (id : ℝ → ℝ) ∧
      (1 : ℝ) = 1 / ((1 : ℝ) / 1) ∧
      (∀ x y z : ℝ,
        ‖proj {x} (Set.singleton_nonempty x) isClosed_singleton (convex_singleton x) z -
            proj {y} (Set.singleton_nonempty y) isClosed_singleton (convex_singleton y) z‖ ≤
          1 * ‖x - y‖) ∧
      IsQVISol (fun z : ℝ ↦ {z}) id 0 ∧ IsQVISol (fun z : ℝ ↦ {z}) id 1 ∧ (0 : ℝ) ≠ 1 :=
  ⟨⟨one_pos, fun x y ↦ by simp⟩, ⟨one_pos, fun x _ y _ ↦ by simp⟩, by norm_num,
    fun x y z ↦ by simp [proj_singleton],
    Optimization.isQuasiVariationalInequalitySol_real_singleton_self 0,
    Optimization.isQuasiVariationalInequalitySol_real_singleton_self 1, zero_ne_one⟩

/-- Algebraic lower bound showing `2 ≤ (1 + λ * L) * (1 + thetaConst L ρ l λ)` whenever
`0 < ρ ≤ L`, `0 ≤ l`, and `0 < λ`. -/
theorem two_le_one_add_mul_one_add_thetaConst {L ρ l lam : ℝ}
    (hρ : 0 < ρ) (hρL : ρ ≤ L) (hl : 0 ≤ l) (hlam : 0 < lam) :
    2 ≤ (1 + lam * L) * (1 + thetaConst L ρ l lam) := by
  have hL : 0 < L := lt_of_lt_of_le hρ hρL
  have hrad_ge : (1 - lam * L) ^ 2 ≤ 1 - 2 * lam * ρ + lam ^ 2 * L ^ 2 := by
    have hmul : 2 * lam * ρ ≤ 2 * lam * L :=
      mul_le_mul_of_nonneg_left hρL (mul_nonneg two_pos.le hlam.le)
    nlinarith
  have hsqrt_ge : |1 - lam * L| ≤ Real.sqrt (1 - 2 * lam * ρ + lam ^ 2 * L ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hrad_ge
  have htheta_ge : |1 - lam * L| ≤ thetaConst L ρ l lam := by
    rw [thetaConst_def]
    linarith
  have h1 : 0 ≤ 1 + lam * L := by positivity
  have h2 : 2 ≤ (1 + lam * L) * (1 + |1 - lam * L|) := by
    rcases le_total (lam * L) 1 with hu | hu
    · rw [abs_of_nonneg (sub_nonneg.mpr hu)]
      have : (1 + lam * L) * (1 + (1 - lam * L)) = 2 + (lam * L) * (1 - lam * L) := by ring
      nlinarith [mul_nonneg (mul_nonneg hlam.le hL.le) (sub_nonneg.mpr hu)]
    · rw [abs_of_nonpos (sub_nonpos.mpr hu)]
      have : (1 + lam * L) * (1 + -(1 - lam * L)) = (1 + lam * L) * (lam * L) := by ring
      nlinarith
  exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) h1)

end CounterexamplesAndAlgebra

end Papers.arxiv_2505_04102

end
