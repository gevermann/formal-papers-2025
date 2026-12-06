module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorothee Henke, Henri Lefebvre, Martin
   Schmidt, and Johannes Thürauf, "On Coupling Constraints in Pessimistic Linear Bilevel
   Optimization", arXiv:2503.01563v3 (2026-05-07 revision), https://arxiv.org/abs/2503.01563.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_01563.Defs

/-!
# Reformulating Pessimistic Bilevel Problems with Coupling Constraints as Optimistic Ones

This module formalizes the reformulation of a linear pessimistic bilevel optimization problem with
coupling constraints and leader-only objective (`CoupledPessimisticBilevel`) into an equivalent
linear optimistic bilevel problem with coupling constraints (`CoupledOptimisticBilevel`), following
Zeng (2020) and Section 3.1 of Henke, Lefebvre, Schmidt, and Thürauf (`arXiv:2503.01563v3`).

For fixed $(x, \bar{y})$ and coupling index $i$, the auxiliary subproblem
$\tilde{S}^i(x, \bar{y}) = \arg\min_y \{ B_{i\cdot} y \mid C x + D y \ge b,\; f^\top y \le
f^\top \bar{y} \}$ characterizes pessimistic coupling feasibility. Aggregating the independent
follower copies $(y^i)_i$ under objective $\sum_i B_{i\cdot} y^i$ yields `zengCoupledOptimistic P`,
preserving optimal values, global optima under $x$-projection, rational standing assumptions, and
polynomial bit-encoding size (`≤ 16 * P.bitSize ^ 3`).

## Main declarations

- `Papers.arxiv_2503_01563.zengSubproblemFeasible`,
  `Papers.arxiv_2503_01563.zengSubproblemArgmin`:
  auxiliary follower feasible set and optimal solution set $\tilde{S}^i(x, \bar{y})$.
- `Papers.arxiv_2503_01563.satisfiesCouplingAt_iff_exists_zengSubproblem`,
  `Papers.arxiv_2503_01563.satisfiesAllCoupling_iff_exists_zengSubproblem`, and rational
  specializations on `CoupledPessimisticBilevel.SatisfiesStandingAssumptions`.
- `Papers.arxiv_2503_01563.zengCoupledOptimistic`,
  `Papers.arxiv_2503_01563.zengCoupledOptimistic_toReal`,
  `Papers.arxiv_2503_01563.mem_zengCoupledOptimistic_lowerArgmin_iff`: explicit
  `CoupledOptimisticBilevel` reformulation and multi-follower lower-level separability.
- `Papers.arxiv_2503_01563.isFeasible_iff_exists_zengCoupledOptimistic`,
  `Papers.arxiv_2503_01563.zengCoupledOptimistic_isFeasible_proj`,
  `Papers.arxiv_2503_01563.zengCoupledOptimistic_objective_eq`,
  `Papers.arxiv_2503_01563.zengCoupledOptimistic_objective_image_eq`:
  feasibility and objective APIs.
- `Papers.arxiv_2503_01563.zengCoupledOptimistic_globalOptima_proj`,
  `Papers.arxiv_2503_01563.zengCoupledOptimistic_optValueEReal`,
  `Papers.arxiv_2503_01563.zengCoupledOptimistic_optValue`: global optima projection and value
  coincidence, together with rational standing-assumption specializations.
- `CoupledPessimisticBilevel.SatisfiesStandingAssumptions.zengCoupledOptimistic`,
  `CoupledPessimisticBilevel.SatisfiesStandingAssumptions.zengCoupledOptimistic_uncoupled_bddBelow`,
  `Papers.arxiv_2503_01563.zengCoupledOptimistic_bitSize_le`:
  standing assumptions preservation and cubic bit-size bound.

## Source correspondence

Anchored to `pess-w-cc-to-opt-w-cc.tex` (`arXiv:2503.01563v3`,
2026-05-07):
- Eq. (7) (`pess-w-cc-to-opt-w-cc.tex:21-26`), Lemma 3.1 (`pess-w-cc-to-opt-w-cc.tex:31-47`):
  `zengSubproblemFeasible`, `zengSubproblemArgmin`, `satisfiesCouplingAt_iff_exists_zengSubproblem`.
- Corollary 3.2 (`pess-w-cc-to-opt-w-cc.tex:81-95`):
  `satisfiesAllCoupling_iff_exists_zengSubproblem`.
- Eq. (11) (`pess-w-cc-to-opt-w-cc.tex:162-167`): `mem_zengCoupledOptimistic_lowerArgmin_iff`.
- Theorem 3.3 and Eqs. (10a)–(10b) (`pess-w-cc-to-opt-w-cc.tex:115-156`): `zengCoupledOptimistic`,
  `zengCoupledOptimistic_globalOptima_proj`, `zengCoupledOptimistic_optValueEReal`,
  `zengCoupledOptimistic_optValue`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_01563

open scoped Matrix

/-! ### 1. Auxiliary follower subproblems and coupling characterizations -/

section Subproblem
variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x] [Fintype ι_y]

private lemma continuous_dotProduct_const {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Continuous (fun y : ι → ℝ ↦ v ⬝ᵥ y) := by
  let ℓ : (ι → ℝ) →L[ℝ] ℝ := ∑ j : ι, v j • ContinuousLinearMap.proj j
  have hℓ : (fun y : ι → ℝ ↦ v ⬝ᵥ y) = ℓ := by ext y; simp [ℓ, dotProduct]
  exact hℓ ▸ ℓ.continuous

/-- Auxiliary follower feasible set $\{ y \mid C x + D y \ge b,\; f^\top y \le f^\top \bar{y} \}$
at leader decision `x` and reference follower point `yBar`. -/
@[expose] def zengSubproblemFeasible (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) (yBar : ι_y → ℝ) : Set (ι_y → ℝ) :=
  {y ∈ P.lowerFeasible x | P.f ⬝ᵥ y ≤ P.f ⬝ᵥ yBar}
lemma zengSubproblemFeasible_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) (yBar : ι_y → ℝ) :
    zengSubproblemFeasible P x yBar = {y ∈ P.lowerFeasible x | P.f ⬝ᵥ y ≤ P.f ⬝ᵥ yBar} := rfl
@[simp, grind =] lemma mem_zengSubproblemFeasible_iff
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ} {yBar y : ι_y → ℝ} :
    y ∈ zengSubproblemFeasible P x yBar ↔ y ∈ P.lowerFeasible x ∧ P.f ⬝ᵥ y ≤ P.f ⬝ᵥ yBar := Iff.rfl

/-- Auxiliary follower optimal solution set
$\tilde{S}^i(x, \bar{y}) = \arg\min_y \{ B_{i\cdot} y \mid C x + D y \ge b,\;
f^\top y \le f^\top \bar{y} \}$ associated with the `i`-th coupling constraint. -/
@[expose] def zengSubproblemArgmin (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) (yBar : ι_y → ℝ) (i : μ_c) : Set (ι_y → ℝ) :=
  {y ∈ zengSubproblemFeasible P x yBar |
    ∀ y' ∈ zengSubproblemFeasible P x yBar, (P.B *ᵥ y) i ≤ (P.B *ᵥ y') i}
lemma zengSubproblemArgmin_def (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (x : ι_x → ℝ) (yBar : ι_y → ℝ) (i : μ_c) :
    zengSubproblemArgmin P x yBar i = {y ∈ zengSubproblemFeasible P x yBar |
      ∀ y' ∈ zengSubproblemFeasible P x yBar, (P.B *ᵥ y) i ≤ (P.B *ᵥ y') i} := rfl
@[simp, grind =] lemma mem_zengSubproblemArgmin_iff
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ} {yBar y : ι_y → ℝ}
    {i : μ_c} : y ∈ zengSubproblemArgmin P x yBar i ↔ y ∈ zengSubproblemFeasible P x yBar ∧
      ∀ y' ∈ zengSubproblemFeasible P x yBar, (P.B *ᵥ y) i ≤ (P.B *ᵥ y') i := Iff.rfl

private lemma isCompact_zengSubproblemFeasible
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ} {yBar : ι_y → ℝ}
    (hK : IsCompact (P.lowerFeasible x)) : IsCompact (zengSubproblemFeasible P x yBar) := by
  rw [zengSubproblemFeasible_def]
  exact hK.inter_right (isClosed_le (continuous_dotProduct_const P.f) continuous_const)

private lemma zengSubproblemArgmin_nonempty
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ} {yBar : ι_y → ℝ}
    (hyBar : yBar ∈ P.lowerFeasible x) (hK : IsCompact (P.lowerFeasible x)) (i : μ_c) :
    (zengSubproblemArgmin P x yBar i).Nonempty := by
  have hne : (zengSubproblemFeasible P x yBar).Nonempty :=
    ⟨yBar, mem_zengSubproblemFeasible_iff.mpr ⟨hyBar, le_rfl⟩⟩
  obtain ⟨yi, hyi, hmin⟩ :=
    exists_mem_isMin_dotProduct_of_isCompact (P.B i) hne (isCompact_zengSubproblemFeasible hK)
  exact ⟨yi, mem_zengSubproblemArgmin_iff.mpr ⟨hyi, hmin⟩⟩

private lemma zengSubproblemFeasible_eq_lowerArgmin
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ} {yBar : ι_y → ℝ}
    (hyBar : yBar ∈ P.lowerArgmin x) : zengSubproblemFeasible P x yBar = P.lowerArgmin x := by
  ext y; rw [mem_zengSubproblemFeasible_iff, P.mem_lowerArgmin_iff]
  rw [P.mem_lowerArgmin_iff] at hyBar
  exact ⟨fun ⟨hy, hle⟩ ↦ ⟨hy, fun y' hy' ↦ hle.trans (hyBar.2 y' hy')⟩,
    fun ⟨hy, hmin⟩ ↦ ⟨hy, hmin yBar hyBar.1⟩⟩

private lemma lowerArgmin_nonempty_of_isCompact
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ}
    (hne : (P.lowerFeasible x).Nonempty) (hK : IsCompact (P.lowerFeasible x)) :
    (P.lowerArgmin x).Nonempty := by
  rw [P.lowerArgmin_def]; rw [P.lowerFeasible_def] at hne hK
  exact (lowerArgmin_nonempty_and_isCompact hne hK).1

/-- If `P.lowerFeasible x` is nonempty and compact, then leader decision `x` satisfies the `i`-th
coupling constraint pessimistically if and only if there exist a lower-level feasible reference
point `yBar` and an auxiliary minimizer `yi ∈ zengSubproblemArgmin P x yBar i` satisfying
`P.a i - (P.A *ᵥ x) i ≤ (P.B *ᵥ yi) i`. -/
theorem satisfiesCouplingAt_iff_exists_zengSubproblem
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ} {i : μ_c}
    (hne : (P.lowerFeasible x).Nonempty) (hK : IsCompact (P.lowerFeasible x)) :
    P.SatisfiesCouplingAt x i ↔ ∃ yBar ∈ P.lowerFeasible x,
      ∃ yi ∈ zengSubproblemArgmin P x yBar i, P.a i - (P.A *ᵥ x) i ≤ (P.B *ᵥ yi) i := by
  rw [P.satisfiesCouplingAt_iff]; constructor
  · intro h
    obtain ⟨yBar, hyBar⟩ := lowerArgmin_nonempty_of_isCompact hne hK
    have hyBarFeas : yBar ∈ P.lowerFeasible x := (P.mem_lowerArgmin_iff.mp hyBar).1
    obtain ⟨yi, hyi⟩ := zengSubproblemArgmin_nonempty hyBarFeas hK i
    have hyiArgmin : yi ∈ P.lowerArgmin x :=
      zengSubproblemFeasible_eq_lowerArgmin hyBar ▸ (mem_zengSubproblemArgmin_iff.mp hyi).1
    exact ⟨yBar, hyBarFeas, yi, hyi, sub_le_iff_le_add'.mpr (h yi hyiArgmin)⟩
  · rintro ⟨yBar, hyBar, yi, hyi, hle⟩ y hy
    rw [P.mem_lowerArgmin_iff] at hy
    have hySub := mem_zengSubproblemFeasible_iff.mpr ⟨hy.1, hy.2 yBar hyBar⟩
    exact sub_le_iff_le_add'.mp (hle.trans ((mem_zengSubproblemArgmin_iff.mp hyi).2 y hySub))

/-- If `P.lowerFeasible x` is nonempty and compact, then leader decision `x` satisfies all coupling
constraints pessimistically if and only if there exists a single lower-level feasible reference
point `yBar` such that every `i`-th auxiliary subproblem admits a minimizer `yi` with
`P.a i - (P.A *ᵥ x) i ≤ (P.B *ᵥ yi) i`. -/
theorem satisfiesAllCoupling_iff_exists_zengSubproblem
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {x : ι_x → ℝ}
    (hne : (P.lowerFeasible x).Nonempty) (hK : IsCompact (P.lowerFeasible x)) :
    P.SatisfiesAllCoupling x ↔ ∃ yBar ∈ P.lowerFeasible x, ∀ i : μ_c,
      ∃ yi ∈ zengSubproblemArgmin P x yBar i, P.a i - (P.A *ᵥ x) i ≤ (P.B *ᵥ yi) i := by
  rw [P.satisfiesAllCoupling_iff_forall_satisfiesCouplingAt]; constructor
  · intro h
    obtain ⟨yBar, hyBar⟩ := lowerArgmin_nonempty_of_isCompact hne hK
    have hyBarFeas : yBar ∈ P.lowerFeasible x := (P.mem_lowerArgmin_iff.mp hyBar).1
    refine ⟨yBar, hyBarFeas, fun i ↦ ?_⟩
    obtain ⟨yi, hyi⟩ := zengSubproblemArgmin_nonempty hyBarFeas hK i
    have hyiArgmin : yi ∈ P.lowerArgmin x :=
      zengSubproblemFeasible_eq_lowerArgmin hyBar ▸ (mem_zengSubproblemArgmin_iff.mp hyi).1
    exact ⟨yi, hyi, sub_le_iff_le_add'.mpr (P.satisfiesCouplingAt_iff.mp (h i) yi hyiArgmin)⟩
  · rintro ⟨yBar, hyBar, hAll⟩ i
    obtain ⟨yi, hyi, hle⟩ := hAll i
    exact (satisfiesCouplingAt_iff_exists_zengSubproblem hne hK).mpr ⟨yBar, hyBar, yi, hyi, hle⟩

namespace CoupledPessimisticBilevel

/-- Under the rational standing assumptions on `P`, any `x ∈ P.toReal.upperSet` satisfies the
`i`-th pessimistic coupling constraint if and only if there exist `yBar ∈ P.toReal.lowerFeasible x`
and `yi ∈ zengSubproblemArgmin P.toReal x yBar i` with
`P.toReal.a i - (P.toReal.A *ᵥ x) i ≤ (P.toReal.B *ᵥ yi) i`. -/
theorem SatisfiesStandingAssumptions.satisfiesCouplingAt_iff_exists_zengSubproblem
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ} (hP : P.SatisfiesStandingAssumptions)
    {x : ι_x → ℝ} (hx : x ∈ P.toReal.upperSet) (i : μ_c) :
    P.toReal.SatisfiesCouplingAt x i ↔ ∃ yBar ∈ P.toReal.lowerFeasible x,
      ∃ yi ∈ zengSubproblemArgmin P.toReal x yBar i,
        P.toReal.a i - (P.toReal.A *ᵥ x) i ≤ (P.toReal.B *ᵥ yi) i :=
  Papers.arxiv_2503_01563.satisfiesCouplingAt_iff_exists_zengSubproblem
    (hP.lowerFeasible_nonempty_isCompact hx).1 (hP.lowerFeasible_nonempty_isCompact hx).2

/-- Under the rational standing assumptions on `P`, any `x ∈ P.toReal.upperSet` satisfies all
pessimistic coupling constraints if and only if there exists a single
`yBar ∈ P.toReal.lowerFeasible x` witnessing every auxiliary subproblem bound. -/
theorem SatisfiesStandingAssumptions.satisfiesAllCoupling_iff_exists_zengSubproblem
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ} (hP : P.SatisfiesStandingAssumptions)
    {x : ι_x → ℝ} (hx : x ∈ P.toReal.upperSet) :
    P.toReal.SatisfiesAllCoupling x ↔ ∃ yBar ∈ P.toReal.lowerFeasible x, ∀ i : μ_c,
      ∃ yi ∈ zengSubproblemArgmin P.toReal x yBar i,
        P.toReal.a i - (P.toReal.A *ᵥ x) i ≤ (P.toReal.B *ᵥ yi) i :=
  Papers.arxiv_2503_01563.satisfiesAllCoupling_iff_exists_zengSubproblem
    (hP.lowerFeasible_nonempty_isCompact hx).1 (hP.lowerFeasible_nonempty_isCompact hx).2

end CoupledPessimisticBilevel
end Subproblem

/-! ### 2. Explicit `CoupledOptimisticBilevel` reformulation (`zengCoupledOptimistic`) -/

section ReformulationDef

/-- Explicit `CoupledOptimisticBilevel` reformulation of a `CoupledPessimisticBilevel` problem `P`
with augmented leader variable `(x, ȳ) : ι_x ⊕ ι_y → R` and replicated follower variable
`(y^i)_{i : μ_c} : μ_c × ι_y → R`. -/
@[expose] noncomputable def zengCoupledOptimistic {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l R) :
    CoupledOptimisticBilevel (ι_x ⊕ ι_y) (μ_c × ι_y) (μ_u ⊕ μ_l) μ_c ((μ_c × μ_l) ⊕ μ_c) R :=
  let _ := Classical.decEq μ_c
  { G := Matrix.of (Sum.elim (fun u ↦ Sum.elim (P.G u) 0) (fun l ↦ Sum.elim (P.C l) (P.D l))),
    g := Sum.elim P.g P.b, c := Sum.elim P.c 0, d := 0, f := fun p ↦ P.B p.1 p.2,
    A := Matrix.of fun i ↦ Sum.elim (P.A i) 0,
    B := Matrix.of fun i p ↦ if p.1 = i then P.B i p.2 else 0, a := P.a,
    C := Matrix.of (Sum.elim (fun r ↦ Sum.elim (P.C r.2) 0) (fun _ ↦ Sum.elim 0 P.f)),
    D := Matrix.of (Sum.elim (fun r p ↦ if p.1 = r.1 then P.D r.2 p.2 else 0)
      (fun i p ↦ if p.1 = i then -P.f p.2 else 0)),
    b := Sum.elim (fun r ↦ P.b r.2) 0 }

lemma zengCoupledOptimistic_def {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l R) :
    zengCoupledOptimistic P = let _ := Classical.decEq μ_c
      { G := Matrix.of (Sum.elim (fun u ↦ Sum.elim (P.G u) 0) (fun l ↦ Sum.elim (P.C l) (P.D l))),
        g := Sum.elim P.g P.b, c := Sum.elim P.c 0, d := 0, f := fun p ↦ P.B p.1 p.2,
        A := Matrix.of fun i ↦ Sum.elim (P.A i) 0,
        B := Matrix.of fun i p ↦ if p.1 = i then P.B i p.2 else 0, a := P.a,
        C := Matrix.of (Sum.elim (fun r ↦ Sum.elim (P.C r.2) 0) (fun _ ↦ Sum.elim 0 P.f)),
        D := Matrix.of (Sum.elim (fun r p ↦ if p.1 = r.1 then P.D r.2 p.2 else 0)
          (fun i p ↦ if p.1 = i then -P.f p.2 else 0)),
        b := Sum.elim (fun r ↦ P.b r.2) 0 } := rfl

@[simp] lemma zengCoupledOptimistic_c {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l R) :
    (zengCoupledOptimistic P).c = Sum.elim P.c 0 := rfl
@[simp] lemma zengCoupledOptimistic_d {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l R) : (zengCoupledOptimistic P).d = 0 := rfl
@[simp] lemma zengCoupledOptimistic_f_apply {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l R) (p : μ_c × ι_y) :
    (zengCoupledOptimistic P).f p = P.B p.1 p.2 := rfl
@[simp] lemma zengCoupledOptimistic_a {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l R) :
    (zengCoupledOptimistic P).a = P.a := rfl

/-- Casting `zengCoupledOptimistic P` from `ℚ` to `ℝ` commutes with `toReal`. -/
@[simp] theorem zengCoupledOptimistic_toReal {ι_x ι_y μ_u μ_c μ_l : Type*}
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    (zengCoupledOptimistic P).toReal = zengCoupledOptimistic P.toReal := by
  ext r w
  · rcases r with u | l <;> rcases w with j | k <;> simp [zengCoupledOptimistic_def]
  · rcases r with u | l <;> simp [zengCoupledOptimistic_def]
  · rcases r with j | k <;> simp [zengCoupledOptimistic_def]
  · simp [zengCoupledOptimistic_def]
  · simp [zengCoupledOptimistic_def]
  · rcases w with j | k <;> simp [zengCoupledOptimistic_def]
  · simp only [CoupledOptimisticBilevel.toReal_B, zengCoupledOptimistic_def, Matrix.map_apply,
      Matrix.of_apply, CoupledPessimisticBilevel.toReal_B]; split_ifs <;> simp
  · simp [zengCoupledOptimistic_def]
  · rcases r with ⟨i, l⟩ | i <;> rcases w with j | k <;> simp [zengCoupledOptimistic_def]
  · rcases r with ⟨i, l⟩ | i <;>
      simp only [CoupledOptimisticBilevel.toReal_D, zengCoupledOptimistic_def, Matrix.map_apply,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, CoupledPessimisticBilevel.toReal_D,
        CoupledPessimisticBilevel.toReal_f] <;> (split_ifs <;> simp)
  · rcases r with ⟨i, l⟩ | i <;> simp [zengCoupledOptimistic_def]
end ReformulationDef

/-! ### 3. Multi-follower separability, feasibility, and global optimality equivalence -/

section ReformulationUpper
variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x] [Fintype ι_y]
@[grind =] lemma mem_zengCoupledOptimistic_upperSet_iff
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {z : ι_x ⊕ ι_y → ℝ} :
    z ∈ (zengCoupledOptimistic P).upperSet ↔ (fun j ↦ z (.inl j)) ∈ P.upperSet ∧
      (fun k ↦ z (.inr k)) ∈ P.lowerFeasible (fun j ↦ z (.inl j)) := by
  rw [(zengCoupledOptimistic P).mem_upperSet_iff, P.mem_upperSet_iff, P.mem_lowerFeasible_iff]
  simp only [Pi.le_def, Pi.add_apply, Sum.forall, zengCoupledOptimistic_def, Sum.elim_inl,
    Sum.elim_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero]
end ReformulationUpper

section ReformulationEquivalence

private lemma sum_prod_ite_mul {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [Semiring R] (i : α) (v : β → R) (y : α × β → R) :
    (∑ p : α × β, (if p.1 = i then v p.2 else 0) * y p) = ∑ k : β, v k * y (i, k) := by
  rw [Fintype.sum_prod_type]
  have h : ∀ i' : α, (∑ k : β, (if i' = i then v k else 0) * y (i', k)) =
      if i' = i then ∑ k : β, v k * y (i', k) else 0 := fun _ ↦ by split_ifs <;> simp
  simp_rw [h]; simp

private lemma zengCoupledOptimistic_f_dotProduct {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_y] [Fintype μ_c]
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (y : μ_c × ι_y → ℝ) :
    (zengCoupledOptimistic P).f ⬝ᵥ y = ∑ i : μ_c, (P.B *ᵥ (fun j ↦ y (i, j))) i := by
  simp only [dotProduct, zengCoupledOptimistic_f_apply, Fintype.sum_prod_type, Matrix.mulVec]

variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype μ_c]

@[grind =] lemma mem_zengCoupledOptimistic_lowerFeasible_iff
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {z : ι_x ⊕ ι_y → ℝ}
    {y : μ_c × ι_y → ℝ} :
    y ∈ (zengCoupledOptimistic P).lowerFeasible z ↔ ∀ i : μ_c,
      (fun j ↦ y (i, j)) ∈ zengSubproblemFeasible P (fun j ↦ z (.inl j)) (fun j ↦ z (.inr j)) := by
  classical
  rw [(zengCoupledOptimistic P).mem_lowerFeasible_iff]
  simp only [Pi.le_def, Pi.add_apply, Sum.forall, Prod.forall, mem_zengSubproblemFeasible_iff,
    P.mem_lowerFeasible_iff, forall_and]
  refine and_congr (forall_congr' fun i ↦ forall_congr' fun l ↦ ?_) (forall_congr' fun i ↦ ?_)
  · simp only [zengCoupledOptimistic_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [sum_prod_ite_mul (v := fun k ↦ P.D l k)]
  · simp only [zengCoupledOptimistic_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add]
    rw [sum_prod_ite_mul (v := fun k ↦ -P.f k)]
    simp only [neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_nonneg]

/-- Multi-follower separability of the lower-level problem of `zengCoupledOptimistic P`: a joint
follower vector `y : μ_c × ι_y → ℝ` is lower-level optimal at `z = (x, ȳ)` if and only if each
block `j ↦ y (i, j)` belongs to `zengSubproblemArgmin P x ȳ i`. -/
@[grind =] theorem mem_zengCoupledOptimistic_lowerArgmin_iff
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {z : ι_x ⊕ ι_y → ℝ}
    {y : μ_c × ι_y → ℝ} :
    y ∈ (zengCoupledOptimistic P).lowerArgmin z ↔ ∀ i : μ_c,
      (fun j ↦ y (i, j)) ∈ zengSubproblemArgmin P (fun j ↦ z (.inl j)) (fun j ↦ z (.inr j)) i := by
  classical
  rw [(zengCoupledOptimistic P).mem_lowerArgmin_iff, mem_zengCoupledOptimistic_lowerFeasible_iff]
  constructor
  · rintro ⟨hyFeas, hyMin⟩ i
    refine mem_zengSubproblemArgmin_iff.mpr ⟨hyFeas i, fun w hw ↦ ?_⟩
    let y' : μ_c × ι_y → ℝ := fun p ↦ if p.1 = i then w p.2 else y p
    have hy'Feas : y' ∈ (zengCoupledOptimistic P).lowerFeasible z := by
      rw [mem_zengCoupledOptimistic_lowerFeasible_iff]; intro i'
      by_cases h : i' = i
      · subst h; simpa [y'] using hw
      · simpa [y', h] using hyFeas i'
    have hle := hyMin y' hy'Feas
    rw [zengCoupledOptimistic_f_dotProduct, zengCoupledOptimistic_f_dotProduct] at hle
    have hsum_y := (Finset.add_sum_erase Finset.univ
      (fun i' ↦ (P.B *ᵥ (fun j ↦ y (i', j))) i') (Finset.mem_univ i)).symm
    have hsum_y' := (Finset.add_sum_erase Finset.univ
      (fun i' ↦ (P.B *ᵥ (fun j ↦ y' (i', j))) i') (Finset.mem_univ i)).symm
    rw [hsum_y, hsum_y'] at hle
    have herase : (∑ i' ∈ Finset.univ.erase i, (P.B *ᵥ (fun j ↦ y' (i', j))) i') =
        ∑ i' ∈ Finset.univ.erase i, (P.B *ᵥ (fun j ↦ y (i', j))) i' :=
      Finset.sum_congr rfl fun _ hi' ↦ by simp [y', Finset.ne_of_mem_erase hi']
    have hhead : (P.B *ᵥ (fun j ↦ y' (i, j))) i = (P.B *ᵥ w) i := by simp [y']
    rw [herase, hhead] at hle; exact le_of_add_le_add_right hle
  · intro h
    refine ⟨fun i ↦ (mem_zengSubproblemArgmin_iff.mp (h i)).1, fun y' hy' ↦ ?_⟩
    rw [mem_zengCoupledOptimistic_lowerFeasible_iff] at hy'
    rw [zengCoupledOptimistic_f_dotProduct, zengCoupledOptimistic_f_dotProduct]
    exact Finset.sum_le_sum fun i _ ↦ (mem_zengSubproblemArgmin_iff.mp (h i)).2 _ (hy' i)

@[grind =] lemma mem_zengCoupledOptimistic_coupledLowerArgmin_iff
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {z : ι_x ⊕ ι_y → ℝ}
    {y : μ_c × ι_y → ℝ} :
    y ∈ (zengCoupledOptimistic P).coupledLowerArgmin z ↔ ∀ i : μ_c,
      (fun j ↦ y (i, j)) ∈ zengSubproblemArgmin P (fun j ↦ z (.inl j)) (fun j ↦ z (.inr j)) i ∧
      P.a i ≤ (P.A *ᵥ (fun j ↦ z (.inl j))) i + (P.B *ᵥ (fun j ↦ y (i, j))) i := by
  classical
  rw [(zengCoupledOptimistic P).mem_coupledLowerArgmin_iff,
    mem_zengCoupledOptimistic_lowerArgmin_iff, Pi.le_def, ← forall_and]
  refine forall_congr' fun i ↦ and_congr_right' ?_
  simp only [Pi.add_apply, zengCoupledOptimistic_def, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [sum_prod_ite_mul (v := fun k ↦ P.B i k)]

/-- Under nonempty compact lower-level feasible sets on `P.upperSet`, leader decision `x` is
feasible for the coupled pessimistic problem `P` if and only if there exists `yBar` such that
`Sum.elim x yBar` is feasible for `zengCoupledOptimistic P`. -/
theorem isFeasible_iff_exists_zengCoupledOptimistic
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    (hK : ∀ x ∈ P.upperSet, (P.lowerFeasible x).Nonempty ∧ IsCompact (P.lowerFeasible x))
    {x : ι_x → ℝ} :
    P.IsFeasible x ↔ ∃ yBar : ι_y → ℝ, (zengCoupledOptimistic P).IsFeasible (Sum.elim x yBar) := by
  rw [P.isFeasible_iff, P.mem_effectiveUpperSet_iff]; constructor
  · rintro ⟨⟨hx, _⟩, hCoupl⟩
    obtain ⟨yBar, hyBar, hAll⟩ :=
      (satisfiesAllCoupling_iff_exists_zengSubproblem (hK x hx).1 (hK x hx).2).mp hCoupl
    choose yi hyi hle using hAll
    refine ⟨yBar, (zengCoupledOptimistic P).isFeasible_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [mem_zengCoupledOptimistic_upperSet_iff]; exact ⟨hx, hyBar⟩
    · exact ⟨fun p ↦ yi p.1 p.2, mem_zengCoupledOptimistic_coupledLowerArgmin_iff.mpr fun i ↦
        ⟨hyi i, sub_le_iff_le_add'.mp (hle i)⟩⟩
    · refine ⟨0, ?_⟩; rintro _ ⟨_, _, rfl⟩; simp
  · rintro ⟨yBar, hFeas⟩
    rw [(zengCoupledOptimistic P).isFeasible_iff, mem_zengCoupledOptimistic_upperSet_iff] at hFeas
    rcases hFeas with ⟨⟨hx, hyBar⟩, ⟨y, hy⟩, _⟩
    simp only [Sum.elim_inl, Sum.elim_inr] at hx hyBar hy
    rw [mem_zengCoupledOptimistic_coupledLowerArgmin_iff] at hy
    exact ⟨⟨hx, lowerArgmin_nonempty_of_isCompact (hK x hx).1 (hK x hx).2⟩,
      (satisfiesAllCoupling_iff_exists_zengSubproblem (hK x hx).1 (hK x hx).2).mpr
        ⟨yBar, hyBar, fun i ↦ ⟨fun j ↦ y (i, j), (hy i).1, sub_le_iff_le_add'.mpr (hy i).2⟩⟩⟩

/-- Under nonempty compact lower-level feasible sets on `P.upperSet`, projecting any feasible point
`z` of `zengCoupledOptimistic P` to its `x`-component yields a feasible point of `P`. -/
theorem zengCoupledOptimistic_isFeasible_proj
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    (hK : ∀ x ∈ P.upperSet, (P.lowerFeasible x).Nonempty ∧ IsCompact (P.lowerFeasible x))
    {z : ι_x ⊕ ι_y → ℝ} (hz : (zengCoupledOptimistic P).IsFeasible z) :
    P.IsFeasible (fun j ↦ z (.inl j)) := by
  refine (isFeasible_iff_exists_zengCoupledOptimistic hK).mpr ⟨fun k ↦ z (.inr k), ?_⟩
  have hsum : Sum.elim (fun j ↦ z (.inl j)) (fun k ↦ z (.inr k)) = z := by ext (_ | _) <;> rfl
  rwa [hsum]

/-- At any feasible point `z` of `zengCoupledOptimistic P`, the optimistic upper-level objective
equals `P.objective` at the `x`-projection `fun j ↦ z (.inl j)`. -/
theorem zengCoupledOptimistic_objective_eq
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ} {z : ι_x ⊕ ι_y → ℝ}
    (hz : (zengCoupledOptimistic P).IsFeasible z) :
    (zengCoupledOptimistic P).objective z = P.objective (fun j ↦ z (.inl j)) := by
  obtain ⟨y, hy⟩ := ((zengCoupledOptimistic P).isFeasible_iff.mp hz).2.1
  rw [(zengCoupledOptimistic P).objective_eq_of_isMin hy (by simp), P.objective_apply]
  simp [dotProduct, Fintype.sum_sum_type]

/-- Under nonempty compact lower-level feasible sets on `P.upperSet`, the feasible objective image
sets of `zengCoupledOptimistic P` and `P` coincide. -/
theorem zengCoupledOptimistic_objective_image_eq
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    (hK : ∀ x ∈ P.upperSet, (P.lowerFeasible x).Nonempty ∧ IsCompact (P.lowerFeasible x)) :
    (zengCoupledOptimistic P).objective '' {z | (zengCoupledOptimistic P).IsFeasible z} =
      P.objective '' {x | P.IsFeasible x} := by
  ext v; constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun j ↦ z (.inl j), zengCoupledOptimistic_isFeasible_proj hK hz,
      (zengCoupledOptimistic_objective_eq hz).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨yBar, hz⟩ := (isFeasible_iff_exists_zengCoupledOptimistic hK).mp hx
    exact ⟨Sum.elim x yBar, hz, zengCoupledOptimistic_objective_eq hz⟩

/-- Under nonempty compact lower-level feasible sets on `P.upperSet`, the set of global optima of
the coupled pessimistic problem `P` equals the `x`-projection of the set of global optima of
`zengCoupledOptimistic P`. -/
theorem zengCoupledOptimistic_globalOptima_proj
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    (hK : ∀ x ∈ P.upperSet, (P.lowerFeasible x).Nonempty ∧ IsCompact (P.lowerFeasible x)) :
    P.globalOptima =
      (fun z : ι_x ⊕ ι_y → ℝ ↦ fun j ↦ z (.inl j)) '' (zengCoupledOptimistic P).globalOptima := by
  ext x; rw [P.mem_globalOptima_iff, P.isGloballyOptimal_iff]; constructor
  · rintro ⟨hx, hOpt⟩
    obtain ⟨yBar, hz⟩ := (isFeasible_iff_exists_zengCoupledOptimistic hK).mp hx
    refine ⟨Sum.elim x yBar, ?_, rfl⟩
    rw [(zengCoupledOptimistic P).mem_globalOptima_iff,
      (zengCoupledOptimistic P).isGloballyOptimal_iff]
    refine ⟨hz, fun z' hz' ↦ ?_⟩
    rw [zengCoupledOptimistic_objective_eq hz, zengCoupledOptimistic_objective_eq hz']
    exact hOpt _ (zengCoupledOptimistic_isFeasible_proj hK hz')
  · rintro ⟨z, hzOpt, rfl⟩
    rw [(zengCoupledOptimistic P).mem_globalOptima_iff,
      (zengCoupledOptimistic P).isGloballyOptimal_iff] at hzOpt
    refine ⟨zengCoupledOptimistic_isFeasible_proj hK hzOpt.1, fun x' hx' ↦ ?_⟩
    obtain ⟨yBar', hz'⟩ := (isFeasible_iff_exists_zengCoupledOptimistic hK).mp hx'
    have hle := hzOpt.2 (Sum.elim x' yBar') hz'
    rwa [zengCoupledOptimistic_objective_eq hzOpt.1, zengCoupledOptimistic_objective_eq hz'] at hle

/-- Under nonempty compact lower-level feasible sets on `P.upperSet`, the extended-real optimal
objective values of `P` and `zengCoupledOptimistic P` coincide. -/
theorem zengCoupledOptimistic_optValueEReal
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    (hK : ∀ x ∈ P.upperSet, (P.lowerFeasible x).Nonempty ∧ IsCompact (P.lowerFeasible x)) :
    P.optValueEReal = (zengCoupledOptimistic P).optValueEReal := by
  rw [P.optValueEReal_def, (zengCoupledOptimistic P).optValueEReal_def]
  change sInf (((fun r : ℝ ↦ (r : EReal)) ∘ P.objective) '' {x | P.IsFeasible x}) =
    sInf (((fun r : ℝ ↦ (r : EReal)) ∘ (zengCoupledOptimistic P).objective) ''
      {z | (zengCoupledOptimistic P).IsFeasible z})
  rw [Set.image_comp, Set.image_comp, zengCoupledOptimistic_objective_image_eq hK]

/-- Under nonempty compact lower-level feasible sets on `P.upperSet`, the real-valued optimal
objective values of `P` and `zengCoupledOptimistic P` coincide. -/
theorem zengCoupledOptimistic_optValue
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    (hK : ∀ x ∈ P.upperSet, (P.lowerFeasible x).Nonempty ∧ IsCompact (P.lowerFeasible x)) :
    P.optValue = (zengCoupledOptimistic P).optValue := by
  rw [P.optValue_def, (zengCoupledOptimistic P).optValue_def,
    zengCoupledOptimistic_objective_image_eq hK]

end ReformulationEquivalence

/-! ### 4. Rational specializations and preservation of standing assumptions -/

section StandingAssumptionsPreservation
variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype μ_c]

namespace CoupledPessimisticBilevel

/-- Under the rational standing assumptions on `P`, the global optima of `P.toReal` equal the
`x`-projection of the global optima of `(zengCoupledOptimistic P).toReal`. -/
theorem SatisfiesStandingAssumptions.zengCoupledOptimistic_globalOptima_proj
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ} (hP : P.SatisfiesStandingAssumptions) :
    P.toReal.globalOptima = (fun z : ι_x ⊕ ι_y → ℝ ↦ fun j ↦ z (.inl j)) ''
      (zengCoupledOptimistic P).toReal.globalOptima := by
  rw [zengCoupledOptimistic_toReal]
  exact Papers.arxiv_2503_01563.zengCoupledOptimistic_globalOptima_proj
    fun _ hx ↦ hP.lowerFeasible_nonempty_isCompact hx

/-- Under the rational standing assumptions on `P`, `P.toReal` and
`(zengCoupledOptimistic P).toReal` have identical extended-real optimal objective values. -/
theorem SatisfiesStandingAssumptions.zengCoupledOptimistic_optValueEReal
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ} (hP : P.SatisfiesStandingAssumptions) :
    P.toReal.optValueEReal = (zengCoupledOptimistic P).toReal.optValueEReal := by
  rw [zengCoupledOptimistic_toReal]
  exact Papers.arxiv_2503_01563.zengCoupledOptimistic_optValueEReal
    fun _ hx ↦ hP.lowerFeasible_nonempty_isCompact hx

/-- Under the rational standing assumptions on `P`, `P.toReal` and
`(zengCoupledOptimistic P).toReal` have identical real optimal objective values. -/
theorem SatisfiesStandingAssumptions.zengCoupledOptimistic_optValue
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ} (hP : P.SatisfiesStandingAssumptions) :
    P.toReal.optValue = (zengCoupledOptimistic P).toReal.optValue := by
  rw [zengCoupledOptimistic_toReal]
  exact Papers.arxiv_2503_01563.zengCoupledOptimistic_optValue
    fun _ hx ↦ hP.lowerFeasible_nonempty_isCompact hx

/-- If a rational `CoupledPessimisticBilevel` problem `P` satisfies standing assumptions (i)–(iii),
then its optimistic reformulation `zengCoupledOptimistic P` also satisfies standing assumptions
(i)–(iii). -/
theorem SatisfiesStandingAssumptions.zengCoupledOptimistic
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ} (hP : P.SatisfiesStandingAssumptions) :
    (Papers.arxiv_2503_01563.zengCoupledOptimistic P).SatisfiesStandingAssumptions := by
  rw [CoupledOptimisticBilevel.satisfiesStandingAssumptions_iff, zengCoupledOptimistic_toReal]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [mem_zengCoupledOptimistic_upperSet_iff] at hz
    have hKsub : IsCompact
        (zengSubproblemFeasible P.toReal (fun j ↦ z (.inl j)) (fun k ↦ z (.inr k))) :=
      isCompact_zengSubproblemFeasible (hP.lowerFeasible_nonempty_isCompact hz.1).2
    refine ⟨⟨fun p ↦ z (.inr p.2), mem_zengCoupledOptimistic_lowerFeasible_iff.mpr fun _ ↦
      mem_zengSubproblemFeasible_iff.mpr ⟨hz.2, le_rfl⟩⟩, ?_⟩
    let φ : (μ_c → ι_y → ℝ) → (μ_c × ι_y → ℝ) := fun g p ↦ g p.1 p.2
    have hφ : Continuous φ :=
      continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
    have himg : (Papers.arxiv_2503_01563.zengCoupledOptimistic P.toReal).lowerFeasible z =
        φ '' Set.univ.pi (fun _ : μ_c ↦
          zengSubproblemFeasible P.toReal (fun j ↦ z (.inl j)) (fun k ↦ z (.inr k))) := by
      ext y; rw [mem_zengCoupledOptimistic_lowerFeasible_iff, Set.mem_image]
      exact ⟨fun hy ↦ ⟨fun i j ↦ y (i, j), fun i _ ↦ hy i, rfl⟩,
        fun ⟨g, hg, hgy⟩ i ↦ hgy ▸ hg i (Set.mem_univ i)⟩
    rw [himg]; exact (isCompact_univ_pi fun _ ↦ hKsub).image hφ
  · obtain ⟨x₀, hx₀⟩ := hP.upperSet_nonempty
    obtain ⟨yBar₀, hyBar₀⟩ := (hP.lowerFeasible_nonempty_isCompact hx₀).1
    exact ⟨Sum.elim x₀ yBar₀, mem_zengCoupledOptimistic_upperSet_iff.mpr ⟨hx₀, hyBar₀⟩⟩
  · obtain ⟨M, hM⟩ := hP.bddBelow_objective
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hx := (zengCoupledOptimistic_isFeasible_proj
      (fun _ hx ↦ hP.lowerFeasible_nonempty_isCompact hx) hz).1.1
    rw [zengCoupledOptimistic_objective_eq hz, CoupledPessimisticBilevel.objective_apply]
    exact hM ⟨fun j ↦ z (.inl j), hx, rfl⟩

/-- Under the rational standing assumptions on `P`, the uncoupled objective
`c ⬝ᵥ z + d ⬝ᵥ y` of `(zengCoupledOptimistic P).toReal` is uniformly bounded below over
`z ∈ upperSet` and `y ∈ lowerArgmin z`. -/
theorem SatisfiesStandingAssumptions.zengCoupledOptimistic_uncoupled_bddBelow
    {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ} (hP : P.SatisfiesStandingAssumptions) :
    ∃ M : ℝ, ∀ z ∈ (Papers.arxiv_2503_01563.zengCoupledOptimistic P).toReal.upperSet,
      ∀ y ∈ (Papers.arxiv_2503_01563.zengCoupledOptimistic P).toReal.lowerArgmin z,
        M ≤ (Papers.arxiv_2503_01563.zengCoupledOptimistic P).toReal.c ⬝ᵥ z +
          (Papers.arxiv_2503_01563.zengCoupledOptimistic P).toReal.d ⬝ᵥ y := by
  rw [zengCoupledOptimistic_toReal]
  obtain ⟨M, hM⟩ := hP.bddBelow_objective
  refine ⟨M, fun z hz _ _ ↦ ?_⟩
  rw [mem_zengCoupledOptimistic_upperSet_iff] at hz
  simpa [dotProduct, Fintype.sum_sum_type] using hM ⟨fun j ↦ z (.inl j), hz.1, rfl⟩

end CoupledPessimisticBilevel
end StandingAssumptionsPreservation

/-! ### 5. Polynomial bit-encoding size bound -/

section BitSizeBound

private lemma ratEntryBitSize_zero : ratEntryBitSize 0 = 3 := by rw [ratEntryBitSize_def]; rfl
private lemma ratEntryBitSize_neg (q : ℚ) : ratEntryBitSize (-q) = ratEntryBitSize q := by
  rw [ratEntryBitSize_def, ratEntryBitSize_def, Rat.num_neg_eq_neg_num, Int.natAbs_neg,
    Rat.den_neg_eq_den]
private lemma ratVecBitSize_zero {ι : Type*} [Fintype ι] :
    ratVecBitSize (0 : ι → ℚ) = 3 * Fintype.card ι := by
  simp [ratVecBitSize_def, ratEntryBitSize_zero, mul_comm]
private lemma ratVecBitSize_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℚ) (v : β → ℚ) :
    ratVecBitSize (Sum.elim u v) = ratVecBitSize u + ratVecBitSize v := by
  simp [ratVecBitSize_def, Fintype.sum_sum_type]
private lemma three_mul_card_le_ratVecBitSize {ι : Type*} [Fintype ι] (v : ι → ℚ) :
    3 * Fintype.card ι ≤ ratVecBitSize v := by
  rw [ratVecBitSize_def]
  exact (show 3 * Fintype.card ι = ∑ _ : ι, 3 by simp [mul_comm]).trans_le
    (Finset.sum_le_sum fun i _ ↦ three_le_ratEntryBitSize (v i))
private lemma ratEntryBitSize_ite_zero_le {p : Prop} [Decidable p] (q : ℚ) :
    ratEntryBitSize (if p then q else 0) ≤ ratEntryBitSize q := by
  split_ifs; · exact le_rfl
  · rw [ratEntryBitSize_zero]; exact three_le_ratEntryBitSize q

private lemma le_cube_of_two_le {a L : ℕ} (h2 : 2 ≤ L) (ha : a ≤ L) : a ≤ L ^ 3 :=
  calc a ≤ L * 1 * 1 := by omega
    _ ≤ L * L * L := Nat.mul_le_mul (Nat.mul_le_mul_left L (by omega)) (by omega)
    _ = L ^ 3 := by ring
private lemma mul_le_cube_of_two_le {a b L : ℕ} (h2 : 2 ≤ L) (ha : a ≤ L) (hb : b ≤ L) :
    a * b ≤ L ^ 3 :=
  calc a * b ≤ L * L * 1 := by simpa using Nat.mul_le_mul ha hb
    _ ≤ L * L * L := Nat.mul_le_mul_left (L * L) (by omega)
    _ = L ^ 3 := by ring
private lemma mul3_le_cube {a b c L : ℕ} (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) :
    a * b * c ≤ L ^ 3 := by
  simpa [pow_three, mul_assoc] using Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)

/-- The bit-encoding size of the optimistic reformulation `zengCoupledOptimistic P` is bounded
cubically by `16 * P.bitSize ^ 3`. -/
theorem zengCoupledOptimistic_bitSize_le {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    (zengCoupledOptimistic P).bitSize ≤ 16 * P.bitSize ^ 3 := by
  classical
  have h2 : 2 ≤ P.bitSize := P.two_le_bitSize
  have hPdef := P.bitSize_def
  have hny3 := three_mul_card_le_ratVecBitSize P.f
  have hnx3 := three_mul_card_le_ratVecBitSize P.c
  have hmc3 := three_mul_card_le_ratVecBitSize P.a
  have hG : ratMatBitSize (zengCoupledOptimistic P).G = ratMatBitSize P.G +
      3 * Fintype.card μ_u * Fintype.card ι_y + ratMatBitSize P.C + ratMatBitSize P.D := by
    simp only [ratMatBitSize_def, zengCoupledOptimistic_def, Fintype.sum_sum_type, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ratEntryBitSize_zero, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hg := ratVecBitSize_sumElim P.g P.b
  have hc : ratVecBitSize (zengCoupledOptimistic P).c = ratVecBitSize P.c + 3 * Fintype.card ι_y :=
    by rw [zengCoupledOptimistic_c, ratVecBitSize_sumElim, ratVecBitSize_zero]
  have hd : ratVecBitSize (zengCoupledOptimistic P).d = 3 * Fintype.card μ_c * Fintype.card ι_y :=
    by rw [zengCoupledOptimistic_d, ratVecBitSize_zero, Fintype.card_prod]; ring
  have hf : ratVecBitSize (zengCoupledOptimistic P).f = ratMatBitSize P.B := by
    simp [ratVecBitSize_def, ratMatBitSize_def, Fintype.sum_prod_type]
  have hA : ratMatBitSize (zengCoupledOptimistic P).A =
      ratMatBitSize P.A + 3 * Fintype.card μ_c * Fintype.card ι_y := by
    simp only [ratMatBitSize_def, zengCoupledOptimistic_def, Fintype.sum_sum_type, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ratEntryBitSize_zero, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hB : ratMatBitSize (zengCoupledOptimistic P).B ≤ Fintype.card μ_c * ratMatBitSize P.B := by
    rw [ratMatBitSize_def, ratMatBitSize_def]
    calc (∑ i : μ_c, ∑ p : μ_c × ι_y, ratEntryBitSize ((zengCoupledOptimistic P).B i p))
        ≤ ∑ i : μ_c, ∑ p : μ_c × ι_y, ratEntryBitSize (P.B i p.2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p _ ↦ by
            simpa only [zengCoupledOptimistic_def, Matrix.of_apply] using
              ratEntryBitSize_ite_zero_le (P.B i p.2)
      _ = Fintype.card μ_c * ∑ i : μ_c, ∑ k : ι_y, ratEntryBitSize (P.B i k) := by
        simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Finset.mul_sum]
  have hC : ratMatBitSize (zengCoupledOptimistic P).C = Fintype.card μ_c * ratMatBitSize P.C +
      3 * Fintype.card μ_c * Fintype.card μ_l * Fintype.card ι_y +
      3 * Fintype.card μ_c * Fintype.card ι_x + Fintype.card μ_c * ratVecBitSize P.f := by
    simp only [ratMatBitSize_def, ratVecBitSize_def, zengCoupledOptimistic_def,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.card_prod, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ratEntryBitSize_zero, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hD : ratMatBitSize (zengCoupledOptimistic P).D ≤
      Fintype.card μ_c * Fintype.card μ_c * ratMatBitSize P.D +
        Fintype.card μ_c * Fintype.card μ_c * ratVecBitSize P.f := by
    rw [ratMatBitSize_def, ratMatBitSize_def, ratVecBitSize_def, Fintype.sum_sum_type]
    refine add_le_add ?_ ?_
    · calc (∑ r : μ_c × μ_l, ∑ p : μ_c × ι_y,
            ratEntryBitSize ((zengCoupledOptimistic P).D (.inl r) p))
          ≤ ∑ r : μ_c × μ_l, ∑ p : μ_c × ι_y, ratEntryBitSize (P.D r.2 p.2) :=
            Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun p _ ↦ by
              simpa only [zengCoupledOptimistic_def, Matrix.of_apply, Sum.elim_inl] using
                ratEntryBitSize_ite_zero_le (P.D r.2 p.2)
        _ = Fintype.card μ_c * Fintype.card μ_c *
              ∑ l : μ_l, ∑ k : ι_y, ratEntryBitSize (P.D l k) := by
          simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← Finset.mul_sum]; ring
    · calc (∑ i : μ_c, ∑ p : μ_c × ι_y,
            ratEntryBitSize ((zengCoupledOptimistic P).D (.inr i) p))
          ≤ ∑ _ : μ_c, ∑ p : μ_c × ι_y, ratEntryBitSize (P.f p.2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p _ ↦ by
              have hite := ratEntryBitSize_ite_zero_le (p := p.1 = i) (-P.f p.2)
              rw [ratEntryBitSize_neg] at hite
              simpa only [zengCoupledOptimistic_def, Matrix.of_apply, Sum.elim_inr] using hite
        _ = Fintype.card μ_c * Fintype.card μ_c * ∑ k : ι_y, ratEntryBitSize (P.f k) := by
          simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hb : ratVecBitSize (zengCoupledOptimistic P).b =
      Fintype.card μ_c * ratVecBitSize P.b + 3 * Fintype.card μ_c := by
    simp only [ratVecBitSize_def, zengCoupledOptimistic_def, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ratEntryBitSize_zero,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  rw [(zengCoupledOptimistic P).bitSize_def]
  simp only [Fintype.card_sum, Fintype.card_prod, zengCoupledOptimistic_a]
  have hg' : ratVecBitSize (zengCoupledOptimistic P).g = ratVecBitSize P.g + ratVecBitSize P.b := hg
  rw [hG, hg', hc, hd, hf, hA, hC, hb]
  have := le_cube_of_two_le h2 (a := Fintype.card ι_x + Fintype.card ι_y + Fintype.card μ_u +
    Fintype.card μ_c + Fintype.card μ_l + 2) (by omega)
  have := mul_le_cube_of_two_le h2 (a := Fintype.card μ_c)
    (b := Fintype.card ι_y + Fintype.card μ_l + 1) (by omega) (by omega)
  have := le_cube_of_two_le h2 (a := ratMatBitSize P.G + ratMatBitSize P.C + ratMatBitSize P.D +
    ratVecBitSize P.g + ratVecBitSize P.b + ratVecBitSize P.c + 3 * Fintype.card ι_y) (by omega)
  have := le_cube_of_two_le h2 (a := ratMatBitSize P.B + ratMatBitSize P.A + ratVecBitSize P.a)
    (by omega)
  have := le_cube_of_two_le h2 (a := 3 * Fintype.card μ_c) (by omega)
  have := mul_le_cube_of_two_le h2 (a := Fintype.card μ_u) (b := 3 * Fintype.card ι_y)
    (by omega) (by omega)
  have := mul_le_cube_of_two_le h2 (a := Fintype.card μ_c) (b := 3 * Fintype.card ι_y)
    (by omega) (by omega)
  have := mul_le_cube_of_two_le h2 (a := Fintype.card μ_c) (b := ratMatBitSize P.B)
    (by omega) (by omega)
  have := mul_le_cube_of_two_le h2 (a := Fintype.card μ_c)
    (b := ratMatBitSize P.C + ratVecBitSize P.f + ratVecBitSize P.b) (by omega) (by omega)
  have := mul3_le_cube (L := P.bitSize) (a := Fintype.card μ_c) (b := Fintype.card μ_l)
    (c := 3 * Fintype.card ι_y) (by omega) (by omega) (by omega)
  have := mul_le_cube_of_two_le h2 (a := Fintype.card μ_c) (b := 3 * Fintype.card ι_x)
    (by omega) (by omega)
  have := mul3_le_cube (L := P.bitSize) (a := Fintype.card μ_c) (b := Fintype.card μ_c)
    (c := ratMatBitSize P.D + ratVecBitSize P.f) (by omega) (by omega) (by omega)
  linarith

end BitSizeBound

end Papers.arxiv_2503_01563

end
