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
# Epigraph Reformulation and Intended-Domain Section 2 Witnesses

This module formalizes the epigraph reformulation for coupled pessimistic linear bilevel problems
whose upper-level objective depends on follower variables (reducing them without loss of generality
to `CoupledPessimisticBilevel`), together with concrete `Fin 2 × Fin 2` rational witnesses
exhibiting genuine follower multiplicity and satisfying standing assumptions (i)–(iii).

## Main declarations

- `Papers.arxiv_2503_01563.steinEpigraph`, `Papers.arxiv_2503_01563.steinEpigraph_toReal`,
  `Papers.arxiv_2503_01563.steinEpigraph_isFeasible_iff`,
  `Papers.arxiv_2503_01563.coupledPessimisticWithFollowerObj`,
  `Papers.arxiv_2503_01563.steinEpigraph_globalOptima_proj`,
  `Papers.arxiv_2503_01563.steinEpigraph_optValue`.
- `Papers.arxiv_2503_01563.fin2WitnessUncoupledOptimistic`,
  `Papers.arxiv_2503_01563.fin2WitnessCoupledOptimistic`,
  `Papers.arxiv_2503_01563.fin2WitnessUncoupledPessimistic`,
  `Papers.arxiv_2503_01563.fin2WitnessCoupledPessimistic`,
  `Papers.arxiv_2503_01563.fin2Witness_nontrivial_lowerArgmin`,
  `Papers.arxiv_2503_01563.fin2WitnessUncoupledOptimistic_satisfiesStandingAssumptions`,
  `Papers.arxiv_2503_01563.fin2WitnessCoupledOptimistic_satisfiesStandingAssumptions`,
  `Papers.arxiv_2503_01563.fin2WitnessUncoupledPessimistic_satisfiesStandingAssumptions`,
  `Papers.arxiv_2503_01563.fin2WitnessCoupledPessimistic_satisfiesStandingAssumptions`,
  `Papers.arxiv_2503_01563.fin2WitnessCoupledOptimistic_exists_isFeasible`,
  `Papers.arxiv_2503_01563.fin2WitnessCoupledPessimistic_exists_isFeasible`,
  `Papers.arxiv_2503_01563.fin2Witness_optimistic_not_pessimistic_at_zero`.

## Source correspondence

Anchored to `problem-statement.tex` (`arXiv:2503.01563v3`,
2026-05-07):
- `problem-statement.tex` lines 57–62: `steinEpigraph`, `steinEpigraph_toReal`,
  `steinEpigraph_globalOptima_proj`, `steinEpigraph_optValue`.
- `problem-statement.tex` lines 115–124: intended-domain `Fin 2 × Fin 2` witnesses for all four
  linear bilevel formulations under standing assumptions (i)–(iii), coupled bilevel feasibility,
  and optimistic-versus-pessimistic coupling separation.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_01563

open scoped Matrix

/-! ### Stein epigraph reformulation for coupled pessimistic problems with follower objective -/

section SteinEpigraph

/-- Epigraph reformulation of a coupled pessimistic linear bilevel problem moving $d^\top y$ into
an epigraph coupling constraint $\eta - d^\top y \ge 0$ for all $y \in S(x)$. -/
@[expose, simps -fullyApplied]
def steinEpigraph {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l R) (d : ι_y → R) :
    CoupledPessimisticBilevel (ι_x ⊕ Unit) ι_y μ_u (μ_c ⊕ Unit) μ_l R where
  G := Matrix.of fun i ↦ Sum.elim (P.G i) (fun _ ↦ 0)
  g := P.g
  c := Sum.elim P.c (fun _ ↦ 1)
  f := P.f
  A := Matrix.of fun k ↦ match k with
    | Sum.inl i => Sum.elim (P.A i) (fun _ ↦ 0)
    | Sum.inr () => Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  B := Matrix.of fun k ↦ match k with | Sum.inl i => P.B i | Sum.inr () => -d
  a := Sum.elim P.a (fun _ ↦ 0)
  C := Matrix.of fun i ↦ Sum.elim (P.C i) (fun _ ↦ 0)
  D := P.D
  b := P.b

lemma steinEpigraph_def {ι_x ι_y μ_u μ_c μ_l R : Type*} [Ring R]
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l R) (d : ι_y → R) :
    steinEpigraph P d =
      { G := Matrix.of fun i ↦ Sum.elim (P.G i) (fun _ ↦ 0)
        g := P.g
        c := Sum.elim P.c (fun _ ↦ 1)
        f := P.f
        A := Matrix.of fun k ↦ match k with
          | Sum.inl i => Sum.elim (P.A i) (fun _ ↦ 0)
          | Sum.inr () => Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
        B := Matrix.of fun k ↦ match k with | Sum.inl i => P.B i | Sum.inr () => -d
        a := Sum.elim P.a (fun _ ↦ 0)
        C := Matrix.of fun i ↦ Sum.elim (P.C i) (fun _ ↦ 0)
        D := P.D
        b := P.b } := rfl

/-- Casting `steinEpigraph P d` from `ℚ` to `ℝ` commutes with `CoupledPessimisticBilevel.toReal`. -/
@[simp, grind =]
theorem steinEpigraph_toReal {ι_x ι_y μ_u μ_c μ_l : Type*}
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) (d : ι_y → ℚ) :
    (steinEpigraph P d).toReal = steinEpigraph P.toReal (fun j ↦ (d j : ℝ)) := by
  ext
  · simp only [CoupledPessimisticBilevel.toReal_G, steinEpigraph_G, Matrix.map_apply,
      Matrix.of_apply]
    rename_i i j; cases j <;> simp
  · simp
  · rename_i j; cases j <;> simp
  · simp
  · simp only [CoupledPessimisticBilevel.toReal_A, steinEpigraph_A, Matrix.map_apply,
      Matrix.of_apply]
    rename_i k j; cases k <;> cases j <;> simp
  · simp only [CoupledPessimisticBilevel.toReal_B, steinEpigraph_B, Matrix.map_apply,
      Matrix.of_apply]
    rename_i k j; cases k <;> simp
  · rename_i k; cases k <;> simp
  · simp only [CoupledPessimisticBilevel.toReal_C, steinEpigraph_C, Matrix.map_apply,
      Matrix.of_apply]
    rename_i i j; cases j <;> simp
  · simp
  · simp

section SteinEpigraphX
variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x]

private lemma steinEpigraph_G_mulVec (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (d : ι_y → ℝ) (z : ι_x ⊕ Unit → ℝ) :
    (steinEpigraph P d).G *ᵥ z = P.G *ᵥ (fun j ↦ z (.inl j)) := by
  ext i; simp [steinEpigraph, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma steinEpigraph_C_mulVec (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (d : ι_y → ℝ) (z : ι_x ⊕ Unit → ℝ) :
    (steinEpigraph P d).C *ᵥ z = P.C *ᵥ (fun j ↦ z (.inl j)) := by
  ext i; simp [steinEpigraph, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma steinEpigraph_objective (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (d : ι_y → ℝ) (z : ι_x ⊕ Unit → ℝ) :
    (steinEpigraph P d).objective z = P.c ⬝ᵥ (fun j ↦ z (.inl j)) + z (.inr ()) := by
  simp [CoupledPessimisticBilevel.objective_apply, steinEpigraph, dotProduct, Fintype.sum_sum_type]

end SteinEpigraphX

section SteinEpigraphXY
variable {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype ι_x] [Fintype ι_y]

private lemma steinEpigraph_lowerFeasible (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (d : ι_y → ℝ) (z : ι_x ⊕ Unit → ℝ) :
    (steinEpigraph P d).lowerFeasible z = P.lowerFeasible (fun j ↦ z (.inl j)) := by
  ext y
  rw [CoupledPessimisticBilevel.mem_lowerFeasible_iff,
    CoupledPessimisticBilevel.mem_lowerFeasible_iff, steinEpigraph_C_mulVec]; rfl

private lemma steinEpigraph_lowerArgmin (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (d : ι_y → ℝ) (z : ι_x ⊕ Unit → ℝ) :
    (steinEpigraph P d).lowerArgmin z = P.lowerArgmin (fun j ↦ z (.inl j)) := by
  ext y
  rw [CoupledPessimisticBilevel.mem_lowerArgmin_iff, CoupledPessimisticBilevel.mem_lowerArgmin_iff,
    steinEpigraph_lowerFeasible]; rfl

/-- Feasibility characterization for `steinEpigraph P d`. -/
theorem steinEpigraph_isFeasible_iff (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (d : ι_y → ℝ) (z : ι_x ⊕ Unit → ℝ) :
    (steinEpigraph P d).IsFeasible z ↔
      P.IsFeasible (fun j ↦ z (.inl j)) ∧
        ∀ y ∈ P.lowerArgmin (fun j ↦ z (.inl j)), d ⬝ᵥ y ≤ z (.inr ()) := by
  rw [CoupledPessimisticBilevel.isFeasible_iff, CoupledPessimisticBilevel.isFeasible_iff,
    CoupledPessimisticBilevel.mem_effectiveUpperSet_iff,
    CoupledPessimisticBilevel.mem_effectiveUpperSet_iff,
    CoupledPessimisticBilevel.mem_upperSet_iff, CoupledPessimisticBilevel.mem_upperSet_iff,
    steinEpigraph_G_mulVec, steinEpigraph_lowerArgmin,
    CoupledPessimisticBilevel.satisfiesAllCoupling_iff_forall_satisfiesCouplingAt,
    CoupledPessimisticBilevel.satisfiesAllCoupling_iff_forall_satisfiesCouplingAt]
  have hG : (steinEpigraph P d).g = P.g := rfl; rw [hG]
  have hA_inr : ((steinEpigraph P d).A *ᵥ z) (.inr ()) = z (.inr ()) := by
    simp [steinEpigraph, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hB_inr (y : ι_y → ℝ) : ((steinEpigraph P d).B *ᵥ y) (.inr ()) = -(d ⬝ᵥ y) := by
    simp [steinEpigraph, Matrix.mulVec, dotProduct]
  have ha_inr : (steinEpigraph P d).a (.inr ()) = 0 := rfl
  refine ⟨fun ⟨⟨hx, hne⟩, hc⟩ ↦ ⟨⟨⟨hx, hne⟩, fun i y hy ↦ ?_⟩, fun y hy ↦ ?_⟩,
    fun ⟨⟨⟨hx, hne⟩, hc⟩, hη⟩ ↦ ⟨⟨hx, hne⟩, fun k y hy ↦ ?_⟩⟩
  · simpa [steinEpigraph, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
      hc (.inl i) y (by rwa [steinEpigraph_lowerArgmin])
  · have hr := hc (.inr ()) y (by rwa [steinEpigraph_lowerArgmin])
    rw [ha_inr, hA_inr, hB_inr] at hr; linarith
  · rw [steinEpigraph_lowerArgmin] at hy
    cases k with
    | inl i =>
      simpa [steinEpigraph, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hc i y hy
    | inr u => cases u; have hr := hη y hy; rw [ha_inr, hA_inr, hB_inr]; linarith

/-- Pessimistic objective $c^\top x + \sup_{y \in S(x)} d^\top y$ for a coupled pessimistic
problem whose upper-level objective also depends on follower variables via `d`. -/
@[expose] noncomputable def coupledPessimisticWithFollowerObj
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (d : ι_y → ℝ) (x : ι_x → ℝ) : ℝ :=
  P.c ⬝ᵥ x + sSup ((d ⬝ᵥ ·) '' P.lowerArgmin x)

lemma coupledPessimisticWithFollowerObj_def
    (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ) (d : ι_y → ℝ) (x : ι_x → ℝ) :
    coupledPessimisticWithFollowerObj P d x = P.c ⬝ᵥ x + sSup ((d ⬝ᵥ ·) '' P.lowerArgmin x) := rfl

private lemma steinEpigraph_lift_feasible {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {d : ι_y → ℝ} {x : ι_x → ℝ} (hxf : P.IsFeasible x)
    (hK : ∀ x ∈ P.upperSet, (P.lowerFeasible x).Nonempty ∧ IsCompact (P.lowerFeasible x)) :
    (steinEpigraph P d).IsFeasible (Sum.elim x (fun _ ↦ sSup ((d ⬝ᵥ ·) '' P.lowerArgmin x))) ∧
      (steinEpigraph P d).objective (Sum.elim x (fun _ ↦ sSup ((d ⬝ᵥ ·) '' P.lowerArgmin x))) =
        coupledPessimisticWithFollowerObj P d x := by
  have hS : (P.lowerArgmin x).Nonempty ∧ IsCompact (P.lowerArgmin x) :=
    lowerArgmin_nonempty_and_isCompact (f := P.f) (hK x hxf.1.1).1 (hK x hxf.1.1).2
  obtain ⟨_, _, hsup, hmax⟩ := exists_mem_dotProduct_eq_sSup_of_isCompact d hS.1 hS.2
  refine ⟨(steinEpigraph_isFeasible_iff P d _).mpr ⟨hxf, fun y hy ↦ ?_⟩, ?_⟩
  · simp only [Sum.elim_inr]; rw [← hsup]; exact hmax y hy
  · rw [steinEpigraph_objective, coupledPessimisticWithFollowerObj_def]; simp

private lemma steinEpigraph_proj_le {P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ}
    {d : ι_y → ℝ} {z : ι_x ⊕ Unit → ℝ} (hzf : (steinEpigraph P d).IsFeasible z)
    (hK : ∀ x ∈ P.upperSet, (P.lowerFeasible x).Nonempty ∧ IsCompact (P.lowerFeasible x)) :
    P.IsFeasible (fun j ↦ z (.inl j)) ∧
      coupledPessimisticWithFollowerObj P d (fun j ↦ z (.inl j)) ≤
        (steinEpigraph P d).objective z := by
  obtain ⟨hxf, hη⟩ := (steinEpigraph_isFeasible_iff P d z).mp hzf
  have hS : (P.lowerArgmin (fun j ↦ z (.inl j))).Nonempty ∧
      IsCompact (P.lowerArgmin (fun j ↦ z (.inl j))) :=
    lowerArgmin_nonempty_and_isCompact (f := P.f) (hK _ hxf.1.1).1 (hK _ hxf.1.1).2
  obtain ⟨y₀, hy₀, hsup, _⟩ := exists_mem_dotProduct_eq_sSup_of_isCompact d hS.1 hS.2
  refine ⟨hxf, ?_⟩
  rw [coupledPessimisticWithFollowerObj_def, ← hsup, steinEpigraph_objective]
  linarith [hη y₀ hy₀]

/-- Under nonempty compact lower-level feasible sets on `P.upperSet`, projecting onto `ι_x` maps
`(steinEpigraph P d).globalOptima` onto the global optima of minimizing
`coupledPessimisticWithFollowerObj P d` over `{x | P.IsFeasible x}`. -/
theorem steinEpigraph_globalOptima_proj (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (d : ι_y → ℝ)
    (hK : ∀ x ∈ P.upperSet, (P.lowerFeasible x).Nonempty ∧ IsCompact (P.lowerFeasible x)) :
    (fun z : ι_x ⊕ Unit → ℝ ↦ fun i ↦ z (.inl i)) '' (steinEpigraph P d).globalOptima =
      {x | P.IsFeasible x ∧ ∀ x', P.IsFeasible x' →
        coupledPessimisticWithFollowerObj P d x ≤ coupledPessimisticWithFollowerObj P d x'} := by
  ext x; constructor
  · rintro ⟨z, ⟨hzf, hzopt⟩, rfl⟩
    obtain ⟨hxf, hle_z⟩ := steinEpigraph_proj_le hzf hK
    refine ⟨hxf, fun x' hx' ↦ ?_⟩
    obtain ⟨hz'f, hobj'⟩ := steinEpigraph_lift_feasible (d := d) hx' hK
    linarith [hzopt _ hz'f]
  · rintro ⟨hxf, hxopt⟩
    obtain ⟨hzf, hobj⟩ := steinEpigraph_lift_feasible (d := d) hxf hK
    refine ⟨_, ⟨hzf, fun z' hz'f ↦ ?_⟩, by ext i; rfl⟩
    obtain ⟨hx'f, hle'⟩ := steinEpigraph_proj_le hz'f hK
    linarith [hxopt _ hx'f]

/-- Under nonempty compact lower-level feasible sets on `P.upperSet`, `(steinEpigraph P d).optValue`
equals the infimum of `coupledPessimisticWithFollowerObj P d` over `{x | P.IsFeasible x}`. -/
theorem steinEpigraph_optValue (P : CoupledPessimisticBilevel ι_x ι_y μ_u μ_c μ_l ℝ)
    (d : ι_y → ℝ)
    (hK : ∀ x ∈ P.upperSet, (P.lowerFeasible x).Nonempty ∧ IsCompact (P.lowerFeasible x))
    (hne : {x | P.IsFeasible x}.Nonempty)
    (hbdd : BddBelow (coupledPessimisticWithFollowerObj P d '' {x | P.IsFeasible x})) :
    (steinEpigraph P d).optValue =
      sInf (coupledPessimisticWithFollowerObj P d '' {x | P.IsFeasible x}) := by
  rw [CoupledPessimisticBilevel.optValue_def]
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_epi :
      BddBelow ((steinEpigraph P d).objective '' {z | (steinEpigraph P d).IsFeasible z}) := by
    refine ⟨M, ?_⟩; rintro _ ⟨z, hzf, rfl⟩
    obtain ⟨hxf, hle⟩ := steinEpigraph_proj_le hzf hK
    exact (hM ⟨_, hxf, rfl⟩).trans hle
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨hz₀f, _⟩ := steinEpigraph_lift_feasible (d := d) hx₀ hK
  apply le_antisymm
  · refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_; rintro _ ⟨x, hxf, rfl⟩
    obtain ⟨hzf, hobj⟩ := steinEpigraph_lift_feasible (d := d) hxf hK
    exact hobj ▸ csInf_le hbdd_epi ⟨_, hzf, rfl⟩
  · refine le_csInf ⟨_, _, hz₀f, rfl⟩ ?_; rintro _ ⟨z, hzf, rfl⟩
    obtain ⟨hxf, hle⟩ := steinEpigraph_proj_le hzf hK
    exact (csInf_le ⟨M, hM⟩ ⟨_, hxf, rfl⟩).trans hle

end SteinEpigraphXY
end SteinEpigraph

/-! ### Intended-domain `Fin 2 × Fin 2` witness with follower multiplicity -/

/-- Intended-domain `Fin 2 × Fin 2` rational witness for `CoupledOptimisticBilevel` on
$X = [0, 1]^2$ with lower-level optimal set $S(x) = \{x_0\} \times [0, 1]$ and coupling constraint
$x_0 + y_1 \ge 1 / 2$. -/
@[expose] def fin2WitnessCoupledOptimistic :
    CoupledOptimisticBilevel (Fin 2) (Fin 2) (Fin 4) (Fin 1) (Fin 4) ℚ where
  G := Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1 | _, _ => 0
  g := fun i ↦ match i.val with | 1 => -1 | 3 => -1 | _ => 0
  c := fun _ ↦ 1
  d := fun _ ↦ 1
  f := fun j ↦ match j.val with | 0 => 1 | _ => 0
  A := Matrix.of fun _ j ↦ match j.val with | 0 => 1 | _ => 0
  B := Matrix.of fun _ j ↦ match j.val with | 1 => 1 | _ => 0
  a := fun _ ↦ 1 / 2
  C := Matrix.of fun i j ↦ match i.val, j.val with | 0, 0 => -1 | _, _ => 0
  D := Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1 | _, _ => 0
  b := fun i ↦ match i.val with | 1 => -2 | 3 => -1 | _ => 0

lemma fin2WitnessCoupledOptimistic_def :
    fin2WitnessCoupledOptimistic =
      { G := Matrix.of fun i j ↦ match i.val, j.val with
          | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1 | _, _ => 0
        g := fun i ↦ match i.val with | 1 => -1 | 3 => -1 | _ => 0
        c := fun _ ↦ 1
        d := fun _ ↦ 1
        f := fun j ↦ match j.val with | 0 => 1 | _ => 0
        A := Matrix.of fun _ j ↦ match j.val with | 0 => 1 | _ => 0
        B := Matrix.of fun _ j ↦ match j.val with | 1 => 1 | _ => 0
        a := fun _ ↦ 1 / 2
        C := Matrix.of fun i j ↦ match i.val, j.val with | 0, 0 => -1 | _, _ => 0
        D := Matrix.of fun i j ↦ match i.val, j.val with
          | 0, 0 => 1 | 1, 0 => -1 | 2, 1 => 1 | 3, 1 => -1 | _, _ => 0
        b := fun i ↦ match i.val with | 1 => -2 | 3 => -1 | _ => 0 } := rfl

/-- Intended-domain `Fin 2 × Fin 2` rational witness for `UncoupledOptimisticBilevel` on
$X = [0, 1]^2$ whose lower-level optimal solution set $S(x) = \{x_0\} \times [0, 1]$ is a
non-singleton segment. -/
@[expose] def fin2WitnessUncoupledOptimistic :
    UncoupledOptimisticBilevel (Fin 2) (Fin 2) (Fin 4) (Fin 4) ℚ where
  G := fin2WitnessCoupledOptimistic.G
  g := fin2WitnessCoupledOptimistic.g
  c := fin2WitnessCoupledOptimistic.c
  d := fin2WitnessCoupledOptimistic.d
  f := fin2WitnessCoupledOptimistic.f
  C := fin2WitnessCoupledOptimistic.C
  D := fin2WitnessCoupledOptimistic.D
  b := fin2WitnessCoupledOptimistic.b

lemma fin2WitnessUncoupledOptimistic_def :
    fin2WitnessUncoupledOptimistic =
      { G := fin2WitnessCoupledOptimistic.G
        g := fin2WitnessCoupledOptimistic.g
        c := fin2WitnessCoupledOptimistic.c
        d := fin2WitnessCoupledOptimistic.d
        f := fin2WitnessCoupledOptimistic.f
        C := fin2WitnessCoupledOptimistic.C
        D := fin2WitnessCoupledOptimistic.D
        b := fin2WitnessCoupledOptimistic.b } := rfl

/-- Intended-domain `Fin 2 × Fin 2` rational witness for `UncoupledPessimisticBilevel` on
$X = [0, 1]^2$ with lower-level optimal set $S(x) = \{x_0\} \times [0, 1]$. -/
@[expose] def fin2WitnessUncoupledPessimistic :
    UncoupledPessimisticBilevel (Fin 2) (Fin 2) (Fin 4) (Fin 4) ℚ where
  G := fin2WitnessCoupledOptimistic.G
  g := fin2WitnessCoupledOptimistic.g
  c := fin2WitnessCoupledOptimistic.c
  d := fin2WitnessCoupledOptimistic.d
  f := fin2WitnessCoupledOptimistic.f
  C := fin2WitnessCoupledOptimistic.C
  D := fin2WitnessCoupledOptimistic.D
  b := fin2WitnessCoupledOptimistic.b

lemma fin2WitnessUncoupledPessimistic_def :
    fin2WitnessUncoupledPessimistic =
      { G := fin2WitnessCoupledOptimistic.G
        g := fin2WitnessCoupledOptimistic.g
        c := fin2WitnessCoupledOptimistic.c
        d := fin2WitnessCoupledOptimistic.d
        f := fin2WitnessCoupledOptimistic.f
        C := fin2WitnessCoupledOptimistic.C
        D := fin2WitnessCoupledOptimistic.D
        b := fin2WitnessCoupledOptimistic.b } := rfl

/-- Intended-domain `Fin 2 × Fin 2` rational witness for `CoupledPessimisticBilevel` on
$X = [0, 1]^2$ with lower-level optimal set $S(x) = \{x_0\} \times [0, 1]$ and coupling constraint
$x_0 + y_1 \ge 1 / 2$ for all $y \in S(x)$. -/
@[expose] def fin2WitnessCoupledPessimistic :
    CoupledPessimisticBilevel (Fin 2) (Fin 2) (Fin 4) (Fin 1) (Fin 4) ℚ where
  G := fin2WitnessCoupledOptimistic.G
  g := fin2WitnessCoupledOptimistic.g
  c := fin2WitnessCoupledOptimistic.c
  f := fin2WitnessCoupledOptimistic.f
  A := fin2WitnessCoupledOptimistic.A
  B := fin2WitnessCoupledOptimistic.B
  a := fin2WitnessCoupledOptimistic.a
  C := fin2WitnessCoupledOptimistic.C
  D := fin2WitnessCoupledOptimistic.D
  b := fin2WitnessCoupledOptimistic.b

lemma fin2WitnessCoupledPessimistic_def :
    fin2WitnessCoupledPessimistic =
      { G := fin2WitnessCoupledOptimistic.G
        g := fin2WitnessCoupledOptimistic.g
        c := fin2WitnessCoupledOptimistic.c
        f := fin2WitnessCoupledOptimistic.f
        A := fin2WitnessCoupledOptimistic.A
        B := fin2WitnessCoupledOptimistic.B
        a := fin2WitnessCoupledOptimistic.a
        C := fin2WitnessCoupledOptimistic.C
        D := fin2WitnessCoupledOptimistic.D
        b := fin2WitnessCoupledOptimistic.b } := rfl

private lemma fin2_upper_mem_iff (x : Fin 2 → ℝ) :
    (fun i ↦ (fin2WitnessCoupledOptimistic.g i : ℝ)) ≤
      fin2WitnessCoupledOptimistic.G.map (Rat.cast : ℚ → ℝ) *ᵥ x ↔
      (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) := by
  simp only [Pi.le_def, Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_two,
    fin2WitnessCoupledOptimistic, Matrix.of_apply]
  refine ⟨fun h ↦ ?_, fun ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    norm_num at h0 h1 h2 h3; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · fin_cases i <;> norm_num <;> linarith

private lemma fin2_lowerFeasible_eq (x : Fin 2 → ℝ) :
    lowerFeasibleSet (fin2WitnessCoupledOptimistic.C.map (Rat.cast : ℚ → ℝ))
      (fin2WitnessCoupledOptimistic.D.map (Rat.cast : ℚ → ℝ))
      (fun i ↦ (fin2WitnessCoupledOptimistic.b i : ℝ)) x =
      Set.pi Set.univ (fun j : Fin 2 ↦ if j = 0 then Set.Icc (x 0) 2 else Set.Icc 0 1) := by
  ext y; simp only [mem_lowerFeasibleSet_iff, Pi.le_def, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Fin.sum_univ_two, fin2WitnessCoupledOptimistic, Matrix.of_apply,
    Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_two, Set.mem_Icc, Fin.isValue,
    ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  refine ⟨fun h ↦ ?_, fun ⟨⟨hy0l, hy0u⟩, ⟨hy1l, hy1u⟩⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    norm_num at h0 h1 h2 h3; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · fin_cases i <;> norm_num <;> linarith

private lemma fin2_lowerFeasible_nonempty_isCompact {x : Fin 2 → ℝ}
    (hx : (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1)) :
    (lowerFeasibleSet (fin2WitnessCoupledOptimistic.C.map (Rat.cast : ℚ → ℝ))
      (fin2WitnessCoupledOptimistic.D.map (Rat.cast : ℚ → ℝ))
      (fun i ↦ (fin2WitnessCoupledOptimistic.b i : ℝ)) x).Nonempty ∧
    IsCompact (lowerFeasibleSet (fin2WitnessCoupledOptimistic.C.map (Rat.cast : ℚ → ℝ))
      (fin2WitnessCoupledOptimistic.D.map (Rat.cast : ℚ → ℝ))
      (fun i ↦ (fin2WitnessCoupledOptimistic.b i : ℝ)) x) := by
  rw [fin2_lowerFeasible_eq]
  refine ⟨⟨fun j ↦ if j = 0 then x 0 else 0, fun j _ ↦ ?_⟩,
    isCompact_univ_pi fun j ↦ by fin_cases j <;> simp [isCompact_Icc]⟩
  fin_cases j
  · simp only [Fin.zero_eta, ↓reduceIte, Set.mem_Icc, le_refl, true_and]; linarith [hx.1.2]
  · simp

private lemma fin2_lowerArgmin_eq {x : Fin 2 → ℝ}
    (hx : (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1)) :
    lowerArgmin (fun j ↦ (fin2WitnessCoupledOptimistic.f j : ℝ))
      (fin2WitnessCoupledOptimistic.C.map (Rat.cast : ℚ → ℝ))
      (fin2WitnessCoupledOptimistic.D.map (Rat.cast : ℚ → ℝ))
      (fun i ↦ (fin2WitnessCoupledOptimistic.b i : ℝ)) x =
      {y : Fin 2 → ℝ | y 0 = x 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1} := by
  ext y; rw [mem_lowerArgmin_iff, fin2_lowerFeasible_eq]
  have hdot (v : Fin 2 → ℝ) :
      (fun j ↦ (fin2WitnessCoupledOptimistic.f j : ℝ)) ⬝ᵥ v = v 0 := by
    simp [dotProduct, Fin.sum_univ_two, fin2WitnessCoupledOptimistic]
  simp only [hdot, Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_two, Set.mem_Icc,
    Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨⟨hy0l, _⟩, hy1⟩, hmin⟩ ↦ ?_,
    fun ⟨hy0, hy1⟩ ↦ ⟨⟨⟨hy0.ge, by linarith [hx.1.2]⟩, hy1⟩, fun y' hy' ↦ by linarith [hy'.1.1]⟩⟩
  have hle := hmin (fun j ↦ if j = 0 then x 0 else 0)
    (by simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]; exact
      ⟨⟨le_rfl, by linarith [hx.1.2]⟩, ⟨le_rfl, zero_le_one⟩⟩)
  simp only [↓reduceIte] at hle; exact ⟨le_antisymm hle hy0l, hy1⟩

private lemma fin2_obj_nonneg {x y : Fin 2 → ℝ}
    (hx : (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1))
    (hy : y ∈ lowerArgmin (fun j ↦ (fin2WitnessCoupledOptimistic.f j : ℝ))
      (fin2WitnessCoupledOptimistic.C.map (Rat.cast : ℚ → ℝ))
      (fin2WitnessCoupledOptimistic.D.map (Rat.cast : ℚ → ℝ))
      (fun i ↦ (fin2WitnessCoupledOptimistic.b i : ℝ)) x) :
    0 ≤ (fun j ↦ (fin2WitnessCoupledOptimistic.c j : ℝ)) ⬝ᵥ x +
      (fun j ↦ (fin2WitnessCoupledOptimistic.d j : ℝ)) ⬝ᵥ y := by
  rw [fin2_lowerArgmin_eq hx] at hy; simp only [Set.mem_ofPred_eq] at hy
  simp only [dotProduct, Fin.sum_univ_two, fin2WitnessCoupledOptimistic]
  norm_num; linarith [hx.1.1, hx.2.1, hy.1, hy.2.1]

private lemma fin2_coupling_iff (x y : Fin 2 → ℝ) :
    (fun i ↦ (fin2WitnessCoupledOptimistic.a i : ℝ)) ≤
      fin2WitnessCoupledOptimistic.A.map (Rat.cast : ℚ → ℝ) *ᵥ x +
        fin2WitnessCoupledOptimistic.B.map (Rat.cast : ℚ → ℝ) *ᵥ y ↔
      (1 / 2 : ℝ) ≤ x 0 + y 1 := by
  simp only [Pi.le_def, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Fin.sum_univ_two, fin2WitnessCoupledOptimistic, Matrix.of_apply, Fin.forall_fin_one,
    Fin.isValue]
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-- For every `x` in the upper-level unit square, the `Fin 2 × Fin 2` witness has genuine
multiplicity in its lower-level optimal solution set: both `(x 0, 0)` and `(x 0, 1)` lie in
`lowerArgmin x`. -/
theorem fin2Witness_nontrivial_lowerArgmin {x : Fin 2 → ℝ}
    (hx : x ∈ fin2WitnessCoupledPessimistic.toReal.upperSet) :
    (fun j : Fin 2 ↦ if j = 0 then x 0 else 0) ∈
      fin2WitnessCoupledPessimistic.toReal.lowerArgmin x ∧
    (fun j : Fin 2 ↦ if j = 0 then x 0 else 1) ∈
      fin2WitnessCoupledPessimistic.toReal.lowerArgmin x ∧
    (fun j : Fin 2 ↦ if j = 0 then x 0 else (0 : ℝ)) ≠
      (fun j : Fin 2 ↦ if j = 0 then x 0 else 1) := by
  rw [CoupledPessimisticBilevel.mem_upperSet_iff, CoupledPessimisticBilevel.toReal_g,
    CoupledPessimisticBilevel.toReal_G] at hx
  have heq : fin2WitnessCoupledPessimistic.toReal.lowerArgmin x =
      {y : Fin 2 → ℝ | y 0 = x 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1} := by
    rw [CoupledPessimisticBilevel.lowerArgmin_def, CoupledPessimisticBilevel.toReal_f,
      CoupledPessimisticBilevel.toReal_C, CoupledPessimisticBilevel.toReal_D,
      CoupledPessimisticBilevel.toReal_b]
    exact fin2_lowerArgmin_eq ((fin2_upper_mem_iff x).mp hx)
  rw [heq]; refine ⟨by simp, by simp, fun h ↦ ?_⟩
  have h1 := congrFun h 1; norm_num at h1

/-- `fin2WitnessUncoupledOptimistic` satisfies standing assumptions (i)–(iii). -/
theorem fin2WitnessUncoupledOptimistic_satisfiesStandingAssumptions :
    fin2WitnessUncoupledOptimistic.SatisfiesStandingAssumptions := by
  rw [UncoupledOptimisticBilevel.satisfiesStandingAssumptions_iff]
  have h1 : ∀ x ∈ fin2WitnessUncoupledOptimistic.toReal.upperSet,
      (fin2WitnessUncoupledOptimistic.toReal.lowerFeasible x).Nonempty ∧
        IsCompact (fin2WitnessUncoupledOptimistic.toReal.lowerFeasible x) := by
    intro x hx
    rw [UncoupledOptimisticBilevel.mem_upperSet_iff, UncoupledOptimisticBilevel.toReal_g,
      UncoupledOptimisticBilevel.toReal_G] at hx
    rw [UncoupledOptimisticBilevel.lowerFeasible_def, UncoupledOptimisticBilevel.toReal_C,
      UncoupledOptimisticBilevel.toReal_D, UncoupledOptimisticBilevel.toReal_b]
    exact fin2_lowerFeasible_nonempty_isCompact ((fin2_upper_mem_iff x).mp hx)
  have h0 : (0 : Fin 2 → ℝ) ∈ fin2WitnessUncoupledOptimistic.toReal.upperSet := by
    rw [UncoupledOptimisticBilevel.mem_upperSet_iff, UncoupledOptimisticBilevel.toReal_g,
      UncoupledOptimisticBilevel.toReal_G]
    exact (fin2_upper_mem_iff 0).mpr (by norm_num)
  refine ⟨h1, ⟨0, h0⟩, ?_⟩
  rw [UncoupledOptimisticBilevel.bddBelow_objective_iff_exists_lower_bound h1]
  refine ⟨0, fun x hx y hy ↦ ?_⟩
  rw [UncoupledOptimisticBilevel.mem_upperSet_iff, UncoupledOptimisticBilevel.toReal_g,
    UncoupledOptimisticBilevel.toReal_G] at hx
  rw [UncoupledOptimisticBilevel.lowerArgmin_def, UncoupledOptimisticBilevel.toReal_f,
    UncoupledOptimisticBilevel.toReal_C, UncoupledOptimisticBilevel.toReal_D,
    UncoupledOptimisticBilevel.toReal_b] at hy
  rw [UncoupledOptimisticBilevel.toReal_c, UncoupledOptimisticBilevel.toReal_d]
  exact fin2_obj_nonneg ((fin2_upper_mem_iff x).mp hx) hy

/-- `fin2WitnessCoupledOptimistic` satisfies standing assumptions (i)–(iii). -/
theorem fin2WitnessCoupledOptimistic_satisfiesStandingAssumptions :
    fin2WitnessCoupledOptimistic.SatisfiesStandingAssumptions := by
  rw [CoupledOptimisticBilevel.satisfiesStandingAssumptions_iff]
  have h1 : ∀ x ∈ fin2WitnessCoupledOptimistic.toReal.upperSet,
      (fin2WitnessCoupledOptimistic.toReal.lowerFeasible x).Nonempty ∧
        IsCompact (fin2WitnessCoupledOptimistic.toReal.lowerFeasible x) := by
    intro x hx
    rw [CoupledOptimisticBilevel.mem_upperSet_iff, CoupledOptimisticBilevel.toReal_g,
      CoupledOptimisticBilevel.toReal_G, fin2_upper_mem_iff] at hx
    rw [CoupledOptimisticBilevel.lowerFeasible_def, CoupledOptimisticBilevel.toReal_C,
      CoupledOptimisticBilevel.toReal_D, CoupledOptimisticBilevel.toReal_b]
    exact fin2_lowerFeasible_nonempty_isCompact hx
  have h0 : (0 : Fin 2 → ℝ) ∈ fin2WitnessCoupledOptimistic.toReal.upperSet := by
    rw [CoupledOptimisticBilevel.mem_upperSet_iff, CoupledOptimisticBilevel.toReal_g,
      CoupledOptimisticBilevel.toReal_G, fin2_upper_mem_iff]
    norm_num
  refine ⟨h1, ⟨0, h0⟩,
    CoupledOptimisticBilevel.bddBelow_objective_of_exists_uncoupled_lower_bound h1 ?_⟩
  refine ⟨0, fun x hx y hy ↦ ?_⟩
  rw [CoupledOptimisticBilevel.mem_upperSet_iff, CoupledOptimisticBilevel.toReal_g,
    CoupledOptimisticBilevel.toReal_G, fin2_upper_mem_iff] at hx
  rw [CoupledOptimisticBilevel.lowerArgmin_def, CoupledOptimisticBilevel.toReal_f,
    CoupledOptimisticBilevel.toReal_C, CoupledOptimisticBilevel.toReal_D,
    CoupledOptimisticBilevel.toReal_b] at hy
  rw [CoupledOptimisticBilevel.toReal_c, CoupledOptimisticBilevel.toReal_d]
  exact fin2_obj_nonneg hx hy

/-- `fin2WitnessUncoupledPessimistic` satisfies standing assumptions (i)–(iii). -/
theorem fin2WitnessUncoupledPessimistic_satisfiesStandingAssumptions :
    fin2WitnessUncoupledPessimistic.SatisfiesStandingAssumptions := by
  rw [UncoupledPessimisticBilevel.satisfiesStandingAssumptions_iff]
  have h1 : ∀ x ∈ fin2WitnessUncoupledPessimistic.toReal.upperSet,
      (fin2WitnessUncoupledPessimistic.toReal.lowerFeasible x).Nonempty ∧
        IsCompact (fin2WitnessUncoupledPessimistic.toReal.lowerFeasible x) := by
    intro x hx
    rw [UncoupledPessimisticBilevel.mem_upperSet_iff, UncoupledPessimisticBilevel.toReal_g,
      UncoupledPessimisticBilevel.toReal_G] at hx
    rw [UncoupledPessimisticBilevel.lowerFeasible_def, UncoupledPessimisticBilevel.toReal_C,
      UncoupledPessimisticBilevel.toReal_D, UncoupledPessimisticBilevel.toReal_b]
    exact fin2_lowerFeasible_nonempty_isCompact ((fin2_upper_mem_iff x).mp hx)
  have h0 : (0 : Fin 2 → ℝ) ∈ fin2WitnessUncoupledPessimistic.toReal.upperSet := by
    rw [UncoupledPessimisticBilevel.mem_upperSet_iff, UncoupledPessimisticBilevel.toReal_g,
      UncoupledPessimisticBilevel.toReal_G]
    exact (fin2_upper_mem_iff 0).mpr (by norm_num)
  refine ⟨h1, ⟨0, h0⟩, ⟨0, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨_, y, hy, hobj, _⟩ :=
    UncoupledPessimisticBilevel.isFeasible_and_exists_attains_of_isCompact
      hx (h1 x hx).1 (h1 x hx).2
  rw [hobj, UncoupledPessimisticBilevel.toReal_c, UncoupledPessimisticBilevel.toReal_d]
  rw [UncoupledPessimisticBilevel.mem_upperSet_iff, UncoupledPessimisticBilevel.toReal_g,
    UncoupledPessimisticBilevel.toReal_G] at hx
  rw [UncoupledPessimisticBilevel.lowerArgmin_def, UncoupledPessimisticBilevel.toReal_f,
    UncoupledPessimisticBilevel.toReal_C, UncoupledPessimisticBilevel.toReal_D,
    UncoupledPessimisticBilevel.toReal_b] at hy
  exact fin2_obj_nonneg ((fin2_upper_mem_iff x).mp hx) hy

/-- `fin2WitnessCoupledPessimistic` satisfies standing assumptions (i)–(iii). -/
theorem fin2WitnessCoupledPessimistic_satisfiesStandingAssumptions :
    fin2WitnessCoupledPessimistic.SatisfiesStandingAssumptions := by
  rw [CoupledPessimisticBilevel.satisfiesStandingAssumptions_iff]
  have h1 : ∀ x ∈ fin2WitnessCoupledPessimistic.toReal.upperSet,
      (fin2WitnessCoupledPessimistic.toReal.lowerFeasible x).Nonempty ∧
        IsCompact (fin2WitnessCoupledPessimistic.toReal.lowerFeasible x) := by
    intro x hx
    rw [CoupledPessimisticBilevel.mem_upperSet_iff, CoupledPessimisticBilevel.toReal_g,
      CoupledPessimisticBilevel.toReal_G] at hx
    rw [CoupledPessimisticBilevel.lowerFeasible_def, CoupledPessimisticBilevel.toReal_C,
      CoupledPessimisticBilevel.toReal_D, CoupledPessimisticBilevel.toReal_b]
    exact fin2_lowerFeasible_nonempty_isCompact ((fin2_upper_mem_iff x).mp hx)
  have h0 : (0 : Fin 2 → ℝ) ∈ fin2WitnessCoupledPessimistic.toReal.upperSet := by
    rw [CoupledPessimisticBilevel.mem_upperSet_iff, CoupledPessimisticBilevel.toReal_g,
      CoupledPessimisticBilevel.toReal_G]
    exact (fin2_upper_mem_iff 0).mpr (by norm_num)
  refine ⟨h1, ⟨0, h0⟩, ⟨0, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [CoupledPessimisticBilevel.mem_upperSet_iff, CoupledPessimisticBilevel.toReal_g,
    CoupledPessimisticBilevel.toReal_G] at hx
  have hx' := (fin2_upper_mem_iff x).mp hx
  simp only [CoupledPessimisticBilevel.toReal_c, dotProduct, Fin.sum_univ_two,
    fin2WitnessCoupledPessimistic, fin2WitnessCoupledOptimistic]
  norm_num; linarith [hx'.1.1, hx'.2.1]

/-- Optimistic versus pessimistic coupling separation at `0 : Fin 2 → ℝ`: leader decision `0` is
bilevel-feasible for `fin2WitnessCoupledOptimistic.toReal` (certified by optimal follower reaction
`(0, 1)`), whereas `0` is bilevel-infeasible for `fin2WitnessCoupledPessimistic.toReal` (violated
by optimal follower reaction `(0, 0)`). -/
theorem fin2Witness_optimistic_not_pessimistic_at_zero :
    fin2WitnessCoupledOptimistic.toReal.IsFeasible 0 ∧
      ¬ fin2WitnessCoupledPessimistic.toReal.IsFeasible 0 := by
  have hx0_box :
      (0 ≤ (0 : Fin 2 → ℝ) 0 ∧ (0 : Fin 2 → ℝ) 0 ≤ 1) ∧
        (0 ≤ (0 : Fin 2 → ℝ) 1 ∧ (0 : Fin 2 → ℝ) 1 ≤ 1) := by norm_num
  constructor
  · have hx0 : (0 : Fin 2 → ℝ) ∈ fin2WitnessCoupledOptimistic.toReal.upperSet := by
      rw [CoupledOptimisticBilevel.mem_upperSet_iff, CoupledOptimisticBilevel.toReal_g,
        CoupledOptimisticBilevel.toReal_G, fin2_upper_mem_iff]
      exact hx0_box
    have hLF :=
      fin2WitnessCoupledOptimistic_satisfiesStandingAssumptions.lowerFeasible_nonempty_isCompact
        hx0
    have hcne : (fin2WitnessCoupledOptimistic.toReal.coupledLowerArgmin 0).Nonempty := by
      refine ⟨fun j : Fin 2 ↦ if j = 0 then 0 else 1, ?_⟩
      rw [CoupledOptimisticBilevel.mem_coupledLowerArgmin_iff,
        CoupledOptimisticBilevel.lowerArgmin_def, CoupledOptimisticBilevel.toReal_f,
        CoupledOptimisticBilevel.toReal_C, CoupledOptimisticBilevel.toReal_D,
        CoupledOptimisticBilevel.toReal_b, fin2_lowerArgmin_eq hx0_box,
        CoupledOptimisticBilevel.toReal_a, CoupledOptimisticBilevel.toReal_A,
        CoupledOptimisticBilevel.toReal_B, fin2_coupling_iff]
      simp only [Set.mem_ofPred_eq, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, Pi.zero_apply]
      norm_num
    exact (CoupledOptimisticBilevel.isFeasible_and_exists_attains_of_isCompact
      hx0 hLF.1 hLF.2 hcne).1
  · intro hfeas
    have hall := (CoupledPessimisticBilevel.isFeasible_iff.mp hfeas).2
    rw [CoupledPessimisticBilevel.satisfiesAllCoupling_def] at hall
    have hx0_pess : (0 : Fin 2 → ℝ) ∈ fin2WitnessCoupledPessimistic.toReal.upperSet := by
      rw [CoupledPessimisticBilevel.mem_upperSet_iff, CoupledPessimisticBilevel.toReal_g,
        CoupledPessimisticBilevel.toReal_G]
      exact (fin2_upper_mem_iff 0).mpr hx0_box
    have h0_eq : (fun j : Fin 2 ↦ if j = 0 then (0 : Fin 2 → ℝ) 0 else 0) = 0 := by ext; simp
    have hy0 : (0 : Fin 2 → ℝ) ∈ fin2WitnessCoupledPessimistic.toReal.lowerArgmin 0 :=
      h0_eq ▸ (fin2Witness_nontrivial_lowerArgmin hx0_pess).1
    have hc0 := hall 0 hy0
    rw [CoupledPessimisticBilevel.toReal_a, CoupledPessimisticBilevel.toReal_A,
      CoupledPessimisticBilevel.toReal_B] at hc0
    have hc0' : (1 / 2 : ℝ) ≤ (0 : Fin 2 → ℝ) 0 + (0 : Fin 2 → ℝ) 1 :=
      (fin2_coupling_iff 0 0).mp hc0
    norm_num at hc0'

/-- `fin2WitnessCoupledOptimistic.toReal` admits a bilevel-feasible leader decision. -/
theorem fin2WitnessCoupledOptimistic_exists_isFeasible :
    ∃ x, fin2WitnessCoupledOptimistic.toReal.IsFeasible x :=
  ⟨0, fin2Witness_optimistic_not_pessimistic_at_zero.1⟩

/-- `fin2WitnessCoupledPessimistic.toReal` admits a bilevel-feasible leader decision, witnessed by
`(1, 0)`. -/
theorem fin2WitnessCoupledPessimistic_exists_isFeasible :
    ∃ x, fin2WitnessCoupledPessimistic.toReal.IsFeasible x := by
  let x : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  have hx_box : (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) := by simp [x]
  have hx_up : x ∈ fin2WitnessCoupledPessimistic.toReal.upperSet := by
    rw [CoupledPessimisticBilevel.mem_upperSet_iff, CoupledPessimisticBilevel.toReal_g,
      CoupledPessimisticBilevel.toReal_G]
    exact (fin2_upper_mem_iff x).mpr hx_box
  have hLF :=
    fin2WitnessCoupledPessimistic_satisfiesStandingAssumptions.lowerFeasible_nonempty_isCompact
      hx_up
  refine ⟨x, CoupledPessimisticBilevel.isFeasible_iff.mpr
    ⟨⟨hx_up, (lowerArgmin_nonempty_and_isCompact hLF.1 hLF.2).1⟩, ?_⟩⟩
  rw [CoupledPessimisticBilevel.satisfiesAllCoupling_def]
  intro y hy
  rw [CoupledPessimisticBilevel.lowerArgmin_def, CoupledPessimisticBilevel.toReal_f,
    CoupledPessimisticBilevel.toReal_C, CoupledPessimisticBilevel.toReal_D,
    CoupledPessimisticBilevel.toReal_b] at hy
  have hy_mem : y ∈ {y : Fin 2 → ℝ | y 0 = x 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1} :=
    fin2_lowerArgmin_eq hx_box ▸ hy
  rw [CoupledPessimisticBilevel.toReal_a, CoupledPessimisticBilevel.toReal_A,
    CoupledPessimisticBilevel.toReal_B]
  refine (fin2_coupling_iff x y).mpr ?_
  simp only [Set.mem_ofPred_eq] at hy_mem
  simp only [x, Fin.isValue, ↓reduceIte]
  linarith [hy_mem.2.1]

end Papers.arxiv_2503_01563

end
