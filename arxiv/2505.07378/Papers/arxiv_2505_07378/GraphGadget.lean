module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, "Undecidability of Polynomial
   Inequalities in Subset Densities and Additive Energies", arXiv:2505.07378 (v1),
   https://arxiv.org/abs/2505.07378, DOI: https://doi.org/10.1016/j.tcs.2026.115911. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DenseGraphLimits.BollobasClique
public import Papers.arxiv_2505_07378.LinearForms

/-!
# Auxiliary Graph Gadgets, Statement-Discrepancy Witnesses, and Polynomial Compilation

Formalization of Section 2.2 of Yaqiao Li, *Undecidability of Polynomial Inequalities in Subset
Densities and Additive Energies* (`arXiv:2505.07378`), connecting multivariate polynomial
nonnegativity over the Bollobás edge-triangle region to linear inequalities in unsigned linear-form
system densities over finite abelian groups. All declarations are proved unconditionally under
standard Lean axioms.

## Mathematical overview and construction notes

1. **Literal directed-graph gadget and compiling counterexamples**: Section 2.2 defines
   `𝒱_j(g, z) = M(g) ∪ L(g, j, z)` (`paperVertexSystem`), the vertex slice `B_j(g)`
   (`paperVertexSet`), the difference set `C_j(g) = (B_j(g) ∩ A) - g_j` (`paperDiffSet`), and the
   directed edge and triangle systems `ℰ_j` (`paperDirectedEdgeSystem`) and `𝒯_j`
   (`paperDirectedTriangleSystem`). Because `U_j(g)` on `B_j(g)` is directed and admits self-loops
   whenever `g_j ∈ B_j(g) ∩ A`, two concrete phenomena arise at `k = 6`:
   - On `G = ZMod 50` with `A = {0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16}` and
     `g = ![1, 2, 3, 4, 5, 6]`, `M(g) ∈ A` holds and `B_2(g) = {2, 4}`, giving directed edge ratio
     `3 / 4` and directed `3`-cycle ratio `1 / 4 < 3 / 8 = bollobasTriangleBound (3 / 4)`, outside
     `DenseGraphLimits.bollobasRegion` (`paperDirected_pair_notMem_bollobasRegion`).
   - On `G = ZMod 49 × ZMod 4` with `A = productPinpointSet (H \ {0})`, every anchor `g` with
     `M(g) ∈ A` has `(g_1)_2 = h ∈ ZMod 4 \ {0}`, shifting `C_1(g)` to `ZMod 4 \ {-h}` (`-h ≠ 0`)
     and giving directed triangle ratio `7 / 16 ≠ 3 / 8`
     (`exists_paperComplementWitness_triangle_ratio_ne`).

2. **Symmetrized loopless `SimpleGraph` gadget and exact polynomial equivalence**: Using negated
   symmetric difference pairs `{¬(g_j + z - z'), ¬(g_j + z' - z)}` (`symEdgeSystem`,
   `symTriangleSystem`) makes `auxSimpleGraph` on `B_j(g)` symmetric and loopless (since `M(g) ∈ A`
   forces `g_j ∈ A`) while ensuring `g_j ∈ B_j(g)` is nonempty. Homogenizing any
   `q ∈ ℤ[x_1, ..., x_k, y_1, ..., y_k]` at `d = max q.totalDegree 1` via
   `v_j = 3 * d - 2 * e_j - 3 * t_j` glues every monomial to arity `k + 3 * k * d`
   (`compileTermList`, `compileMvPoly`), yielding forward soundness
   (`sum_map_compileMvPoly_density_nonneg`) and backward Turán-subgroup realization
   (`sum_map_compileMvPoly_productPinpointSet_lt_zero`).

## Main declarations

* `SignedLinearFormSystem.paperVertexSystem`, `SignedLinearFormSystem.paperVertexSet`,
  `SignedLinearFormSystem.paperDiffSet`, `SignedLinearFormSystem.paperDirectedEdgeSystem`,
  `SignedLinearFormSystem.paperDirectedTriangleSystem`: literal Section 2.2 systems and sets.
* `SignedLinearFormSystem.bollobasCounterexampleSet`,
  `SignedLinearFormSystem.bollobasCounterexampleAnchor`,
  `SignedLinearFormSystem.paperVertexSet_bollobasCounterexample`,
  `SignedLinearFormSystem.paperDirectedEdge_ratio_bollobasCounterexample`,
  `SignedLinearFormSystem.paperDirectedTriangle_ratio_bollobasCounterexample`,
  `SignedLinearFormSystem.paperDirected_pair_notMem_bollobasRegion`: `ZMod 50` witness.
* `SignedLinearFormSystem.paperComplementWitnessSet`,
  `SignedLinearFormSystem.paperDirectedTriangle_ratio_paperComplementWitness`,
  `SignedLinearFormSystem.exists_paperComplementWitness_triangle_ratio_ne`: `ZMod 49 × ZMod 4`
  shifted-complement witness.
* `SignedLinearFormSystem.symVertexSystem`, `SignedLinearFormSystem.symVertexSet`,
  `SignedLinearFormSystem.symEdgeSystem`, `SignedLinearFormSystem.symTriangleSystem`,
  `SignedLinearFormSystem.auxSimpleGraph`,
  `SignedLinearFormSystem.sliceDensity_symEdgeSystem_eq_homDensityFin_mul`,
  `SignedLinearFormSystem.sliceDensity_symTriangleSystem_eq_homDensityFin_mul`: symmetrized
  loopless `SimpleGraph` gadget and homomorphism-density identities.
* `SignedLinearFormSystem.compileTermList`, `SignedLinearFormSystem.compileMvPoly`,
  `SignedLinearFormSystem.sum_map_compileMvPoly_density_eq`,
  `SignedLinearFormSystem.sum_map_compileMvPoly_density_nonneg`,
  `SignedLinearFormSystem.sum_map_compileMvPoly_productPinpointSet_lt_zero`,
  `SignedLinearFormSystem.exists_sum_map_compileMvPoly_density_lt_zero`: pure-list homogenized
  compiler and forward/backward Theorem 1 reduction.
* `goodman_homDensityFin_nonneg`, `bollobasTriangleBound_le_homDensityFin_top_fin_three`,
  `homDensityFin_pair_mem_bollobasRegion`: Goodman and Bollobás edge–triangle inequalities.

## Source correspondence

Corresponds to Section 2.2 of `main.tex` (`arXiv:2505.07378`),
in `namespace Papers.arxiv_2505_07378`:

* `eq:B_C`: `SignedLinearFormSystem.paperVertexSystem`, `SignedLinearFormSystem.paperVertexSet`,
  `SignedLinearFormSystem.paperDiffSet`, `SignedLinearFormSystem.symVertexSystem`,
  `SignedLinearFormSystem.symVertexSet`
* `eq:density_to_homdensity`: `SignedLinearFormSystem.symEdgeSystem`,
  `SignedLinearFormSystem.symTriangleSystem`, `SignedLinearFormSystem.auxSimpleGraph`,
  `SignedLinearFormSystem.sliceDensity_symEdgeSystem_eq_homDensityFin_mul`,
  `SignedLinearFormSystem.sliceDensity_symTriangleSystem_eq_homDensityFin_mul`
* `eq:compute_tqstar`: `SignedLinearFormSystem.compileTermList`,
  `SignedLinearFormSystem.compileMvPoly`, `SignedLinearFormSystem.sum_map_compileMvPoly_density_eq`
* `thm:general-undecidable` (polynomial-to-linear-forms reduction):
  `SignedLinearFormSystem.sum_map_compileMvPoly_density_nonneg`,
  `SignedLinearFormSystem.sum_map_compileMvPoly_productPinpointSet_lt_zero`,
  `SignedLinearFormSystem.exists_sum_map_compileMvPoly_density_lt_zero`
* Goodman's inequality (Sec. 1, main.tex line 159) and Bollobás's bound
  (eq:Bollobas, eq:R_for_tLA): `goodman_homDensityFin_nonneg`,
  `bollobasTriangleBound_le_homDensityFin_top_fin_three`, `homDensityFin_pair_mem_bollobasRegion`

## Formalization notes

* **Section 2.2 directed-graph Bollobás step (`main.tex` lines 319–342, 384–386)**: `U_j(g)` is a
  directed graph with self-loops when `g_j ∈ B_j(g) ∩ A`; at `k = 6` on `ZMod 50`
  (`paperDirected_pair_notMem_bollobasRegion`), its edge/triangle density pair is `(3 / 4, 1 / 4) ∉
  bollobasRegion`. Negated symmetric difference constraints (`symEdgeSystem`, `symTriangleSystem`)
  yield a genuine `SimpleGraph` (`auxSimpleGraph`) satisfying Bollobás's bound unconditionally.
* **Section 2.2 subgroup-complement triangle density (`main.tex` lines 408, 451–453)**: Using
  `H \ H_j` in `A` forces `(g_j)_2 = h ∉ H_j`, shifting `C_j(g)` to `(H \ H_j) - h` (`0 ∈ C_j(g)`,
  `-h ∉ C_j(g)`) and giving directed triangle density `7 / 16 ≠ 3 / 8` for `H = ZMod 4`, `H_1 = {0}`
  (`exists_paperComplementWitness_triangle_ratio_ne`). Using subgroups `H_j` directly with
  `symEdgeSystem` / `symTriangleSystem` fixes `(g_j)_2 ∈ H_j`, making `auxSimpleGraph` isomorphic
  to the balanced complete `n_j`-partite Turán graph with exact densities `(x*_j, y*_j)`.
-/

@[expose] public section

namespace Papers.arxiv_2505_07378

open scoped BigOperators Finset Pointwise
open TauCeti.DenseGraphLimits DenseGraphLimits

namespace SignedLinearFormSystem

/-! ### 1. Literal Section 2.2 Directed-Graph Systems and Compiling Counterexamples -/

section PaperDirected

/-- Linear form `(g, z) ↦ g_j + z_0 - z_1` on `k + 2` variables. -/
def diffFormTwo (k : ℕ) (j : Fin k) : LinearForm (k + 2) :=
  Pi.single (Fin.castAdd 2 j) 1 + Pi.single (Fin.natAdd k 0) 1 - Pi.single (Fin.natAdd k 1) 1

/-- Definitional unfolding of `SignedLinearFormSystem.diffFormTwo`. -/
theorem diffFormTwo_def (k : ℕ) (j : Fin k) : diffFormTwo k j =
    Pi.single (Fin.castAdd 2 j) 1 + Pi.single (Fin.natAdd k 0) 1 - Pi.single (Fin.natAdd k 1) 1 :=
  rfl

@[simp, grind =]
theorem eval_diffFormTwo {k : ℕ} {G : Type*} [AddCommGroup G] (j : Fin k) (g : Fin k → G)
    (z : Fin 2 → G) : (diffFormTwo k j).eval (Fin.append g z) = g j + z 0 - z 1 := by
  rw [diffFormTwo_def, LinearForm.eval_sub, LinearForm.eval_add]; simp

/-- Literal Section 2.2 vertex system `𝒱_j(g, z) = M(g) ∪ L(g, j, z)` on `k + 1` variables. -/
def paperVertexSystem (k : ℕ) (j : Fin k) : SignedLinearFormSystem (k + 1) :=
  ((pinpointSystemM k).reindex (Fin.castAdd 1)).union (pinpointSystemSubst k j)

/-- Definitional unfolding of `SignedLinearFormSystem.paperVertexSystem`. -/
theorem paperVertexSystem_def (k : ℕ) (j : Fin k) : paperVertexSystem k j =
    ((pinpointSystemM k).reindex (Fin.castAdd 1)).union (pinpointSystemSubst k j) := rfl

private theorem append_fin_one_eq_snoc {k : ℕ} {α : Type*} (g : Fin k → α) (z : Fin 1 → α) :
    Fin.append g z = Fin.snoc (α := fun _ ↦ α) g (z 0) := by
  ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · rw [Fin.snoc_last]; change Fin.append g z (Fin.natAdd k 0) = z 0; simp
  · rw [Fin.snoc_castSucc]; change Fin.append g z (Fin.castAdd 1 i) = g i; simp

/-- Characterization of `HoldsIn` for `paperVertexSystem` on `Fin.snoc g z`. -/
@[grind =]
theorem holdsIn_paperVertexSystem_snoc {k : ℕ} {G : Type*} [AddCommGroup G] (j : Fin k)
    (A : Finset G) (g : Fin k → G) (z : G) :
    (paperVertexSystem k j).HoldsIn A (Fin.snoc g z) ↔
      (pinpointSystemM k).HoldsIn A g ∧ (pinpointSystemSubst k j).HoldsIn A (Fin.snoc g z) := by
  rw [paperVertexSystem_def, holdsIn_union, holdsIn_reindex]
  have hcomp : Fin.snoc (α := fun _ ↦ G) g z ∘ Fin.castAdd 1 = g := by
    ext i; change Fin.snoc (α := fun _ ↦ G) g z i.castSucc = g i; rw [Fin.snoc_castSucc]
  rw [hcomp]

/-- Literal Section 2.2 vertex set `B_j(g) = {z ∈ G | 𝒱_j(g, z) ∈ A}`. -/
noncomputable def paperVertexSet {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G)
    (j : Fin k) (g : Fin k → G) : Finset G := by
  classical exact Finset.univ.filter fun z : G ↦ (paperVertexSystem k j).HoldsIn A (Fin.snoc g z)

/-- Definitional unfolding of `SignedLinearFormSystem.paperVertexSet`. -/
theorem paperVertexSet_def {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G)
    (j : Fin k) (g : Fin k → G) : paperVertexSet A j g =
      (by classical exact
        Finset.univ.filter fun z : G ↦ (paperVertexSystem k j).HoldsIn A (Fin.snoc g z)) := rfl

@[simp, grind =]
theorem mem_paperVertexSet_iff {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset G}
    {j : Fin k} {g : Fin k → G} {z : G} :
    z ∈ paperVertexSet A j g ↔ (paperVertexSystem k j).HoldsIn A (Fin.snoc g z) := by
  classical simp [paperVertexSet_def]

/-- Slice density of `paperVertexSystem` equals `#B_j(g) / |G|`. -/
theorem sliceDensity_paperVertexSystem {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (j : Fin k) (g : Fin k → G) :
    (paperVertexSystem k j).sliceDensity A g =
      (#(paperVertexSet A j g) : ℝ) / (Fintype.card G : ℝ) := by
  classical
  rw [sliceDensity_eq_card_filter_div, pow_one]; congr 2
  refine Finset.card_nbij' (fun z : Fin 1 → G ↦ z 0) (fun b _ ↦ b) ?_ ?_
    (fun z _ ↦ by ext i; rw [Fin.eq_zero i]) (fun _ _ ↦ rfl)
  · intro z hz; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      append_fin_one_eq_snoc] at hz; exact Finset.mem_coe.mpr (mem_paperVertexSet_iff.mpr hz)
  · intro b hb; have hb' := mem_paperVertexSet_iff.mp (Finset.mem_coe.mp hb)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rwa [append_fin_one_eq_snoc]⟩)

/-- Literal Section 2.2 difference set `C_j(g) = (B_j(g) ∩ A) - {g_j}`. -/
noncomputable def paperDiffSet {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (j : Fin k) (g : Fin k → G) : Finset G := (paperVertexSet A j g ∩ A) - {g j}

/-- Definitional unfolding of `SignedLinearFormSystem.paperDiffSet`. -/
theorem paperDiffSet_def {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (j : Fin k) (g : Fin k → G) :
    paperDiffSet A j g = (paperVertexSet A j g ∩ A) - {g j} := rfl

@[simp, grind =]
theorem mem_paperDiffSet_iff {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} {j : Fin k} {g : Fin k → G} {d : G} :
    d ∈ paperDiffSet A j g ↔ g j + d ∈ paperVertexSet A j g ∧ g j + d ∈ A := by
  rw [paperDiffSet_def, Finset.mem_sub]
  refine ⟨?_, fun ⟨hB, hA⟩ ↦ ⟨g j + d, Finset.mem_inter.mpr ⟨hB, hA⟩, g j,
    Finset.mem_singleton_self _, by abel⟩⟩
  rintro ⟨x, hx, y, hy, rfl⟩
  rw [Finset.mem_singleton.mp hy, add_sub_cancel]; exact Finset.mem_inter.mp hx

/-- Literal Section 2.2 directed edge system `ℰ_j(g, z, z')` on `k + 2` variables. -/
def paperDirectedEdgeSystem (k : ℕ) (j : Fin k) : SignedLinearFormSystem (k + 2) :=
  (((paperVertexSystem k j).reindex (Fin.addCases (Fin.castAdd 2) fun _ ↦ Fin.natAdd k 0)).union
    ((paperVertexSystem k j).reindex (Fin.addCases (Fin.castAdd 2) fun _ ↦ Fin.natAdd k 1))).union
    (((pinpointSystemL k).compForms fun i ↦
        if i = j then diffFormTwo k j else Pi.single (Fin.castAdd 2 i) 1).union
      ⟨{diffFormTwo k j}, ∅⟩)

/-- Definitional unfolding of `SignedLinearFormSystem.paperDirectedEdgeSystem`. -/
theorem paperDirectedEdgeSystem_def (k : ℕ) (j : Fin k) : paperDirectedEdgeSystem k j =
    (((paperVertexSystem k j).reindex (Fin.addCases (Fin.castAdd 2) fun _ ↦ Fin.natAdd k 0)).union
      ((paperVertexSystem k j).reindex (Fin.addCases (Fin.castAdd 2) fun _ ↦ Fin.natAdd k 1))).union
    (((pinpointSystemL k).compForms fun i ↦
        if i = j then diffFormTwo k j else Pi.single (Fin.castAdd 2 i) 1).union
      ⟨{diffFormTwo k j}, ∅⟩) := rfl

private theorem append_comp_aux_idx {k r : ℕ} {α : Type*} (g : Fin k → α) (z : Fin r → α)
    (u : Fin r) : Fin.append g z ∘ Fin.addCases (Fin.castAdd r) (fun _ : Fin 1 ↦ Fin.natAdd k u) =
      Fin.snoc (α := fun _ ↦ α) g (z u) := by
  ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · rw [Fin.snoc_last]; dsimp [Function.comp]
    change Fin.append g z (Fin.addCases (Fin.castAdd r) (fun _ ↦ Fin.natAdd k u) (Fin.natAdd k 0))
      = z u; simp
  · rw [Fin.snoc_castSucc]; dsimp [Function.comp]
    change Fin.append g z (Fin.addCases (Fin.castAdd r) (fun _ ↦ Fin.natAdd k u) (Fin.castAdd 1 i))
      = g i; simp

/-- Characterization of `HoldsIn` for `paperDirectedEdgeSystem` in terms of `paperVertexSet`. -/
theorem holdsIn_paperDirectedEdgeSystem_iff {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (j : Fin k) (A : Finset G) (g : Fin k → G) (z : Fin 2 → G) :
    (paperDirectedEdgeSystem k j).HoldsIn A (Fin.append g z) ↔
      z 0 ∈ paperVertexSet A j g ∧ z 1 ∈ paperVertexSet A j g ∧
        g j + z 0 - z 1 ∈ paperVertexSet A j g ∧ g j + z 0 - z 1 ∈ A := by
  rw [paperDirectedEdgeSystem_def, holdsIn_union, holdsIn_union, holdsIn_union, holdsIn_reindex,
    holdsIn_reindex, holdsIn_compForms, holdsIn_empty_neg, LinearFormSystem.holdsIn_singleton,
    append_comp_aux_idx, append_comp_aux_idx, eval_diffFormTwo]
  have hupd : (fun i : Fin k ↦ (if i = j then diffFormTwo k j else
      Pi.single (Fin.castAdd 2 i) 1).eval (Fin.append g z)) =
      Function.update g j (g j + z 0 - z 1) := by ext i; by_cases hij : i = j <;> simp [hij]
  rw [hupd, ← holdsIn_pinpointSystemSubst_snoc]
  simp only [mem_paperVertexSet_iff, holdsIn_paperVertexSystem_snoc]; tauto

/-- Literal Section 2.2 directed triangle system `𝒯_j(g, z, z', z'')` on `k + 3` variables. -/
def paperDirectedTriangleSystem (k : ℕ) (j : Fin k) : SignedLinearFormSystem (k + 3) :=
  (((paperDirectedEdgeSystem k j).reindex
      (Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k 0, Fin.natAdd k 1])).union
    ((paperDirectedEdgeSystem k j).reindex
      (Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k 1, Fin.natAdd k 2]))).union
    ((paperDirectedEdgeSystem k j).reindex
      (Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k 2, Fin.natAdd k 0]))

/-- Definitional unfolding of `SignedLinearFormSystem.paperDirectedTriangleSystem`. -/
theorem paperDirectedTriangleSystem_def (k : ℕ) (j : Fin k) : paperDirectedTriangleSystem k j =
    (((paperDirectedEdgeSystem k j).reindex
        (Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k 0, Fin.natAdd k 1])).union
      ((paperDirectedEdgeSystem k j).reindex
        (Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k 1, Fin.natAdd k 2]))).union
      ((paperDirectedEdgeSystem k j).reindex
        (Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k 2, Fin.natAdd k 0])) := rfl

private theorem append_comp_pair_idx {k : ℕ} {α : Type*} (g : Fin k → α) (z : Fin 3 → α)
    (u v : Fin 3) :
    Fin.append g z ∘ Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k u, Fin.natAdd k v] =
      Fin.append g ![z u, z v] := by
  ext x; refine Fin.addCases (fun i ↦ by simp) (fun s ↦ ?_) x; fin_cases s <;> simp

/-- Characterization of `HoldsIn` for `paperDirectedTriangleSystem` in terms of `paperVertexSet`. -/
theorem holdsIn_paperDirectedTriangleSystem_iff {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (j : Fin k) (A : Finset G) (g : Fin k → G) (z : Fin 3 → G) :
    (paperDirectedTriangleSystem k j).HoldsIn A (Fin.append g z) ↔
      z 0 ∈ paperVertexSet A j g ∧ z 1 ∈ paperVertexSet A j g ∧ z 2 ∈ paperVertexSet A j g ∧
        (g j + z 0 - z 1 ∈ paperVertexSet A j g ∧ g j + z 0 - z 1 ∈ A) ∧
        (g j + z 1 - z 2 ∈ paperVertexSet A j g ∧ g j + z 1 - z 2 ∈ A) ∧
        (g j + z 2 - z 0 ∈ paperVertexSet A j g ∧ g j + z 2 - z 0 ∈ A) := by
  rw [paperDirectedTriangleSystem_def, holdsIn_union, holdsIn_union, holdsIn_reindex,
    holdsIn_reindex, holdsIn_reindex, append_comp_pair_idx, append_comp_pair_idx,
    append_comp_pair_idx, holdsIn_paperDirectedEdgeSystem_iff,
    holdsIn_paperDirectedEdgeSystem_iff, holdsIn_paperDirectedEdgeSystem_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; tauto

/-- Slice density of `paperDirectedEdgeSystem` counted over `B_j(g) ×ˢ B_j(g)`. -/
theorem sliceDensity_paperDirectedEdgeSystem {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (j : Fin k) (g : Fin k → G) :
    (paperDirectedEdgeSystem k j).sliceDensity A g =
      (#((paperVertexSet A j g ×ˢ paperVertexSet A j g).filter fun p : G × G ↦
          g j + p.1 - p.2 ∈ paperVertexSet A j g ∧ g j + p.1 - p.2 ∈ A) : ℝ) /
        (Fintype.card G : ℝ) ^ 2 := by
  rw [sliceDensity_eq_card_filter_div]; congr 2
  refine Finset.card_nbij' (fun z : Fin 2 → G ↦ (z 0, z 1)) (fun p ↦ ![p.1, p.2]) ?_ ?_
    (fun z _ ↦ by ext s; fin_cases s <;> rfl) (fun ⟨_, _⟩ _ ↦ rfl)
  · intro z hz
    have hz' := (holdsIn_paperDirectedEdgeSystem_iff j A g z).mp
      (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hz'.1, hz'.2.1⟩, hz'.2.2⟩)
  · rintro ⟨a, b⟩ hp
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hab, hdiff⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (holdsIn_paperDirectedEdgeSystem_iff j A g ![a, b]).mpr ⟨ha, hb, hdiff⟩⟩)

/-- Slice density of `paperDirectedTriangleSystem` counted over `B_j(g) ×ˢ B_j(g) ×ˢ B_j(g)`. -/
theorem sliceDensity_paperDirectedTriangleSystem {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (j : Fin k) (g : Fin k → G) :
    (paperDirectedTriangleSystem k j).sliceDensity A g =
      (#((paperVertexSet A j g ×ˢ (paperVertexSet A j g ×ˢ paperVertexSet A j g)).filter
          fun p : G × G × G ↦
            (g j + p.1 - p.2.1 ∈ paperVertexSet A j g ∧ g j + p.1 - p.2.1 ∈ A) ∧
            (g j + p.2.1 - p.2.2 ∈ paperVertexSet A j g ∧ g j + p.2.1 - p.2.2 ∈ A) ∧
            (g j + p.2.2 - p.1 ∈ paperVertexSet A j g ∧ g j + p.2.2 - p.1 ∈ A)) : ℝ) /
        (Fintype.card G : ℝ) ^ 3 := by
  rw [sliceDensity_eq_card_filter_div]; congr 2
  refine Finset.card_nbij' (fun z : Fin 3 → G ↦ (z 0, z 1, z 2))
    (fun p ↦ ![p.1, p.2.1, p.2.2]) ?_ ?_
    (fun z _ ↦ by ext s; fin_cases s <;> rfl) (fun ⟨_, _, _⟩ _ ↦ rfl)
  · intro z hz
    have hz' := (holdsIn_paperDirectedTriangleSystem_iff j A g z).mp
      (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hz'.1, Finset.mem_product.mpr ⟨hz'.2.1, hz'.2.2.1⟩⟩, hz'.2.2.2⟩)
  · rintro ⟨a, b, c⟩ hp
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨habc, hdiff⟩
    rcases Finset.mem_product.mp habc with ⟨ha, hbc⟩
    rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (holdsIn_paperDirectedTriangleSystem_iff j A g ![a, b, c]).mpr ⟨ha, hb, hc, hdiff⟩⟩)

/-! #### Counterexample 1: Bollobás region failure for the literal directed graph on `ZMod 50` -/

/-- Subset `A ⊆ ZMod 50` witnessing that `U_2(g)` violates Bollobás's bound at `k = 6`. -/
def bollobasCounterexampleSet : Finset (ZMod 50) := {0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16}

/-- Anchor tuple `g = (1, 2, 3, 4, 5, 6) ∈ (ZMod 50) ^ 6` for the `ZMod 50` counterexample. -/
def bollobasCounterexampleAnchor : Fin 6 → ZMod 50 := ![1, 2, 3, 4, 5, 6]

/-- Anchor `g = (1, 2, 3, 4, 5, 6)` satisfies `M(g) ∈ bollobasCounterexampleSet` in `ZMod 50`. -/
theorem holdsIn_pinpointSystemM_bollobasCounterexample :
    (pinpointSystemM 6).HoldsIn bollobasCounterexampleSet bollobasCounterexampleAnchor := by
  have hg : ∀ i : Fin 6, bollobasCounterexampleAnchor i = ((i.1 + 1 : ℕ) : ZMod 50) := fun i ↦ by
    fin_cases i <;> rfl
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · change f ∈ (pinpointSystemL 6).pos ∪ Finset.univ.image (LinearForm.pinpointCoordForm 6) at hf
    rcases Finset.mem_union.mp hf with hfL | hfC
    · change f ∈ ((Finset.Icc 1 8) ×ˢ (Finset.univ.filter fun j : Fin 6 ↦ 1 ≤ j.1)).image
        (fun pj ↦ LinearForm.pinpointFormDiff 6 pj.1 pj.2) at hfL
      rcases Finset.mem_image.mp hfL with ⟨⟨p, i⟩, _, rfl⟩
      rw [LinearForm.eval_pinpointFormDiff, hg i, hg ⟨0, by omega⟩]
      simp [bollobasCounterexampleSet]
    · rcases Finset.mem_image.mp hfC with ⟨i, _, rfl⟩
      rw [LinearForm.eval_pinpointCoordForm]; fin_cases i <;> decide
  · change f ∈ (if 1 ≤ 6 then {LinearForm.pinpointFormNeg 6} else ∅) at hf
    simp only [Nat.reduceLeDiff, ↓reduceIte, Finset.mem_singleton] at hf; subst hf
    rw [LinearForm.eval_pinpointFormNeg (by omega)]
    change (7 : ℕ) • (1 : ZMod 50) ∉ bollobasCounterexampleSet; decide

/-- At `j = ⟨1, _⟩` (`j = 2` in 1-indexed notation), `B_2(g) = {2, 4} ⊆ ZMod 50`. -/
theorem paperVertexSet_bollobasCounterexample :
    paperVertexSet bollobasCounterexampleSet ⟨1, by omega⟩ bollobasCounterexampleAnchor =
      ({2, 4} : Finset (ZMod 50)) := by
  have hg : ∀ i : Fin 6, bollobasCounterexampleAnchor i = ((i.1 + 1 : ℕ) : ZMod 50) := fun i ↦ by
    fin_cases i <;> rfl
  have hmem : ∀ z : ZMod 50,
      z ∈ paperVertexSet bollobasCounterexampleSet ⟨1, by omega⟩ bollobasCounterexampleAnchor ↔
        ∀ p ∈ Finset.Icc 1 8, p • (z - 2) ∈ bollobasCounterexampleSet := fun z ↦ by
    rw [mem_paperVertexSet_iff, holdsIn_paperVertexSystem_snoc,
      and_iff_right holdsIn_pinpointSystemM_bollobasCounterexample,
      holdsIn_pinpointSystemSubst_snoc]
    set g' := Function.update bollobasCounterexampleAnchor ⟨1, by omega⟩ z
    have hg'0 : g' ⟨0, by omega⟩ = 1 := by simp [g', bollobasCounterexampleAnchor]
    refine ⟨fun hz p hp ↦ ?_, fun hz ↦ ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩⟩
    · have hf : LinearForm.pinpointFormDiff 6 p ⟨1, by omega⟩ ∈ (pinpointSystemL 6).pos := by
        change _ ∈ ((Finset.Icc 1 8) ×ˢ (Finset.univ.filter fun j : Fin 6 ↦ 1 ≤ j.1)).image _
        exact Finset.mem_image.mpr ⟨(p, ⟨1, by omega⟩), Finset.mem_product.mpr ⟨hp, by simp⟩, rfl⟩
      have hev := hz.1 _ hf; rw [LinearForm.eval_pinpointFormDiff, hg'0] at hev
      simpa [g'] using hev
    · change f ∈ ((Finset.Icc 1 8) ×ˢ (Finset.univ.filter fun j : Fin 6 ↦ 1 ≤ j.1)).image _ at hf
      rcases Finset.mem_image.mp hf with ⟨⟨p, i⟩, hpi, rfl⟩
      dsimp only; rw [LinearForm.eval_pinpointFormDiff, hg'0]
      by_cases hi1 : i = ⟨1, by omega⟩
      · subst hi1; simpa [g'] using hz p (Finset.mem_product.mp hpi).1
      · rw [show g' i = bollobasCounterexampleAnchor i from Function.update_of_ne hi1 _ _, hg i]
        simp [bollobasCounterexampleSet]
    · change f ∈ (if 1 ≤ 6 then {LinearForm.pinpointFormNeg 6} else ∅) at hf
      simp only [Nat.reduceLeDiff, ↓reduceIte, Finset.mem_singleton] at hf; subst hf
      rw [LinearForm.eval_pinpointFormNeg (by omega), hg'0]
      change (7 : ℕ) • (1 : ZMod 50) ∉ bollobasCounterexampleSet; decide
  have hfilter : (Finset.univ.filter fun z : ZMod 50 ↦
      ∀ p ∈ Finset.Icc 1 8, p • (z - 2) ∈ bollobasCounterexampleSet) = {2, 4} := by decide
  ext z; rw [hmem, ← hfilter, Finset.mem_filter, and_iff_right (Finset.mem_univ z)]

/-- Directed edge ratio `t(ℰ_2(g), A) / t(𝒱_2(g), A) ^ 2 = 3 / 4` on `ZMod 50`. -/
theorem paperDirectedEdge_ratio_bollobasCounterexample :
    (paperDirectedEdgeSystem 6 ⟨1, by omega⟩).sliceDensity
        bollobasCounterexampleSet bollobasCounterexampleAnchor /
      ((paperVertexSystem 6 ⟨1, by omega⟩).sliceDensity
        bollobasCounterexampleSet bollobasCounterexampleAnchor) ^ 2 = 3 / 4 := by
  rw [sliceDensity_paperDirectedEdgeSystem, sliceDensity_paperVertexSystem,
    paperVertexSet_bollobasCounterexample]
  have hv : #({2, 4} : Finset (ZMod 50)) = 2 := by decide
  have he : #((({2, 4} : Finset (ZMod 50)) ×ˢ ({2, 4} : Finset (ZMod 50))).filter
      fun p : ZMod 50 × ZMod 50 ↦
        bollobasCounterexampleAnchor ⟨1, by omega⟩ + p.1 - p.2 ∈ ({2, 4} : Finset (ZMod 50)) ∧
        bollobasCounterexampleAnchor ⟨1, by omega⟩ + p.1 - p.2 ∈ bollobasCounterexampleSet) = 3 :=
    by decide
  rw [hv, he, ZMod.card]; norm_num

/-- Directed triangle ratio `t(𝒯_2(g), A) / t(𝒱_2(g), A) ^ 3 = 1 / 4` on `ZMod 50`. -/
theorem paperDirectedTriangle_ratio_bollobasCounterexample :
    (paperDirectedTriangleSystem 6 ⟨1, by omega⟩).sliceDensity
        bollobasCounterexampleSet bollobasCounterexampleAnchor /
      ((paperVertexSystem 6 ⟨1, by omega⟩).sliceDensity
        bollobasCounterexampleSet bollobasCounterexampleAnchor) ^ 3 = 1 / 4 := by
  rw [sliceDensity_paperDirectedTriangleSystem, sliceDensity_paperVertexSystem,
    paperVertexSet_bollobasCounterexample]
  have hv : #({2, 4} : Finset (ZMod 50)) = 2 := by decide
  have ht : #((({2, 4} : Finset (ZMod 50)) ×ˢ
        (({2, 4} : Finset (ZMod 50)) ×ˢ ({2, 4} : Finset (ZMod 50)))).filter
      fun p : ZMod 50 × ZMod 50 × ZMod 50 ↦
        (bollobasCounterexampleAnchor ⟨1, by omega⟩ + p.1 - p.2.1 ∈ ({2, 4} : Finset (ZMod 50)) ∧
          bollobasCounterexampleAnchor ⟨1, by omega⟩ + p.1 - p.2.1 ∈ bollobasCounterexampleSet) ∧
        (bollobasCounterexampleAnchor ⟨1, by omega⟩ + p.2.1 - p.2.2 ∈ ({2, 4} : Finset (ZMod 50)) ∧
          bollobasCounterexampleAnchor ⟨1, by omega⟩ + p.2.1 - p.2.2 ∈ bollobasCounterexampleSet) ∧
        (bollobasCounterexampleAnchor ⟨1, by omega⟩ + p.2.2 - p.1 ∈ ({2, 4} : Finset (ZMod 50)) ∧
          bollobasCounterexampleAnchor ⟨1, by omega⟩ + p.2.2 - p.1 ∈ bollobasCounterexampleSet)) =
      2 := by decide
  rw [hv, ht, ZMod.card]; norm_num

/-- **Counterexample 1**: At `k = 6` on `ZMod 50`, `M(g) ∈ A` holds, yet the literal directed
edge/triangle density pair `(3 / 4, 1 / 4)` of `U_2(g)` lies outside `bollobasRegion`. -/
theorem paperDirected_pair_notMem_bollobasRegion :
    (pinpointSystemM 6).HoldsIn bollobasCounterexampleSet bollobasCounterexampleAnchor ∧
      ((paperDirectedEdgeSystem 6 ⟨1, by omega⟩).sliceDensity
          bollobasCounterexampleSet bollobasCounterexampleAnchor /
        ((paperVertexSystem 6 ⟨1, by omega⟩).sliceDensity
          bollobasCounterexampleSet bollobasCounterexampleAnchor) ^ 2,
      (paperDirectedTriangleSystem 6 ⟨1, by omega⟩).sliceDensity
          bollobasCounterexampleSet bollobasCounterexampleAnchor /
        ((paperVertexSystem 6 ⟨1, by omega⟩).sliceDensity
          bollobasCounterexampleSet bollobasCounterexampleAnchor) ^ 3) ∉ bollobasRegion := by
  refine ⟨holdsIn_pinpointSystemM_bollobasCounterexample, ?_⟩
  rw [paperDirectedEdge_ratio_bollobasCounterexample,
    paperDirectedTriangle_ratio_bollobasCounterexample, mem_bollobasRegion_iff,
    bollobasTriangleBound_three_fourths]; norm_num

/-! #### Counterexample 2: Shifted-complement triangle-density discrepancy on `ZMod 49 × ZMod 4` -/

private theorem coord_mk_mem_productPinpointSet {k : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (D : Fin k → Finset H) (j : Fin k) (y : H) :
    (((j.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2)), y) ∈ productPinpointSet D ↔ y ∈ D j := by
  have : NeZero ((k + 1) ^ 2) := ⟨by positivity⟩
  change (((j.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2)), y) ∈ ({0} ×ˢ Finset.univ) ∪
      Finset.univ.biUnion (fun i : Fin k ↦ {((i.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2))} ×ˢ D i) ↔ y ∈ D j
  rw [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_biUnion]
  have hne0 : ((j.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2)) ≠ 0 := fun h0 ↦ by
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by nlinarith [j.2]), ZMod.val_zero] at hv; omega
  refine ⟨?_, fun hy ↦ Or.inr ⟨j, Finset.mem_univ j,
    Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hy⟩⟩⟩
  rintro (⟨h0, _⟩ | ⟨i, _, hi⟩)
  · exact absurd h0 hne0
  · rw [Finset.mem_product, Finset.mem_singleton] at hi
    have hval := congrArg ZMod.val hi.1
    rw [ZMod.val_natCast_of_lt (by nlinarith [j.2]),
      ZMod.val_natCast_of_lt (by nlinarith [i.2])] at hval
    exact (Fin.ext (by omega) : j = i) ▸ hi.2

/-- Literal paper subgroup-complement set `A_paper ⊆ ZMod 49 × ZMod 4` (`k = 6`, `H_j = {0}`). -/
def paperComplementWitnessSet : Finset (ZMod ((6 + 1) ^ 2) × ZMod 4) :=
  productPinpointSet fun _ : Fin 6 ↦ Finset.univ \ {0}

/-- For **every** anchor `g` satisfying `M(g) ∈ paperComplementWitnessSet`, the literal directed
triangle ratio at `j = 0` equals `7 / 16` (rather than `2 * (3 / 4) ^ 2 - 3 / 4 = 3 / 8`). -/
theorem paperDirectedTriangle_ratio_paperComplementWitness
    {g : Fin 6 → ZMod ((6 + 1) ^ 2) × ZMod 4}
    (hg : (pinpointSystemM 6).HoldsIn paperComplementWitnessSet g) :
    (paperDirectedTriangleSystem 6 ⟨0, by omega⟩).sliceDensity paperComplementWitnessSet g /
      ((paperVertexSystem 6 ⟨0, by omega⟩).sliceDensity paperComplementWitnessSet g) ^ 3 =
        7 / 16 := by
  set j₀ : Fin 6 := ⟨0, by omega⟩
  have hgM := (holdsIn_pinpointSystemM_productPinpointSet_iff (by omega)
    (fun _ : Fin 6 ↦ (Finset.univ \ {0} : Finset (ZMod 4))) g).mp hg
  obtain ⟨hg1, hgh⟩ := hgM j₀
  have hh_ne : (g j₀).2 ≠ 0 := by simpa using hgh
  let B₀ : Finset (ZMod ((6 + 1) ^ 2) × ZMod 4) :=
    ({(1 : ZMod ((6 + 1) ^ 2))} : Finset (ZMod ((6 + 1) ^ 2))) ×ˢ (Finset.univ : Finset (ZMod 4))
  have hB : paperVertexSet paperComplementWitnessSet j₀ g = B₀ := by
    ext ⟨z1, z2⟩
    rw [mem_paperVertexSet_iff, holdsIn_paperVertexSystem_snoc, and_iff_right hg,
      paperComplementWitnessSet,
      holdsIn_pinpointSystemSubst_productPinpointSet_snoc_iff (by omega) _ hg j₀ (z1, z2)]
    simp [B₀, j₀, eq_comm]
  rw [sliceDensity_paperDirectedTriangleSystem, sliceDensity_paperVertexSystem, hB]
  have hcardB : #B₀ = 4 := by decide
  rw [hcardB]
  set S_tri := (B₀ ×ˢ (B₀ ×ˢ B₀)).filter fun p ↦
    (g j₀ + p.1 - p.2.1 ∈ B₀ ∧ g j₀ + p.1 - p.2.1 ∈ paperComplementWitnessSet) ∧
    (g j₀ + p.2.1 - p.2.2 ∈ B₀ ∧ g j₀ + p.2.1 - p.2.2 ∈ paperComplementWitnessSet) ∧
    (g j₀ + p.2.2 - p.1 ∈ B₀ ∧ g j₀ + p.2.2 - p.1 ∈ paperComplementWitnessSet)
  have hcardT : #S_tri = 28 := by
    have hgj : g j₀ = (1, (g j₀).2) := Prod.ext (by simpa [j₀] using hg1) rfl
    have hm : ∀ u v : ZMod 4, (g j₀ + (1, u) - (1, v)) ∈ paperComplementWitnessSet ↔
        (g j₀).2 + u - v ≠ 0 := fun u v ↦ by
      rw [hgj]
      simpa [j₀, paperComplementWitnessSet] using coord_mk_mem_productPinpointSet
        (fun _ : Fin 6 ↦ (Finset.univ \ {0} : Finset (ZMod 4))) j₀ ((g j₀).2 + u - v)
    have hbij : #S_tri = #(Finset.univ.filter fun q : ZMod 4 × ZMod 4 × ZMod 4 ↦
        (g j₀).2 + q.1 - q.2.1 ≠ 0 ∧ (g j₀).2 + q.2.1 - q.2.2 ≠ 0 ∧
          (g j₀).2 + q.2.2 - q.1 ≠ 0) := by
      refine Finset.card_nbij' (fun p ↦ (p.1.2, p.2.1.2, p.2.2.2))
        (fun q ↦ ((1, q.1), (1, q.2.1), (1, q.2.2))) ?_ ?_ ?_ (fun ⟨_, _, _⟩ _ ↦ rfl)
      · rintro ⟨⟨x1, a⟩, ⟨x2, b⟩, ⟨x3, c⟩⟩ hp
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hprod, hd1, hd2, hd3⟩
        simp only [B₀, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
          and_true] at hprod
        rcases hprod with ⟨rfl, rfl, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hm a b).mp hd1.2, (hm b c).mp hd2.2, (hm c a).mp hd3.2⟩)
      · rintro ⟨a, b, c⟩ hq
        have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
        have hfst1 : ∀ u v : ZMod 4, g j₀ + (1, u) - (1, v) ∈ B₀ := fun u v ↦ by
          rw [hgj]; simp [B₀]
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨by simp [B₀],
          ⟨hfst1 a b, (hm a b).mpr hq'.1⟩, ⟨hfst1 b c, (hm b c).mpr hq'.2.1⟩,
          ⟨hfst1 c a, (hm c a).mpr hq'.2.2⟩⟩)
      · rintro ⟨⟨x1, a⟩, ⟨x2, b⟩, ⟨x3, c⟩⟩ hp
        have hprod := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
        simp only [B₀, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
          and_true] at hprod
        rcases hprod with ⟨rfl, rfl, rfl⟩; rfl
    rw [hbij]; generalize (g j₀).2 = h at hh_ne
    fin_cases h
    · exact False.elim (hh_ne rfl)
    · decide
    · decide
    · decide
  rw [hcardT]
  have hG0 : (Fintype.card (ZMod ((6 + 1) ^ 2) × ZMod 4) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp; norm_num

/-- **Counterexample 2**: On `G = ZMod 49 × ZMod 4` (`k = 6`, `n_1 = 4`), there exists `g` with
`M(g) ∈ paperComplementWitnessSet`, and its directed triangle ratio is `7 / 16 ≠ 3 / 8`. -/
theorem exists_paperComplementWitness_triangle_ratio_ne :
    ∃ g : Fin 6 → ZMod ((6 + 1) ^ 2) × ZMod 4,
      (pinpointSystemM 6).HoldsIn paperComplementWitnessSet g ∧
      (paperDirectedTriangleSystem 6 ⟨0, by omega⟩).sliceDensity paperComplementWitnessSet g /
        ((paperVertexSystem 6 ⟨0, by omega⟩).sliceDensity paperComplementWitnessSet g) ^ 3 =
          7 / 16 ∧
      (paperDirectedTriangleSystem 6 ⟨0, by omega⟩).sliceDensity paperComplementWitnessSet g /
        ((paperVertexSystem 6 ⟨0, by omega⟩).sliceDensity paperComplementWitnessSet g) ^ 3 ≠
          2 * (1 - 1 / (4 : ℝ)) ^ 2 - (1 - 1 / (4 : ℝ)) := by
  let g₀ : Fin 6 → ZMod ((6 + 1) ^ 2) × ZMod 4 := fun i ↦ (((i.1 + 1 : ℕ) : ZMod 49), 1)
  have hg₀ : (pinpointSystemM 6).HoldsIn paperComplementWitnessSet g₀ :=
    (holdsIn_pinpointSystemM_productPinpointSet_iff (by omega)
      (fun _ : Fin 6 ↦ (Finset.univ \ {0} : Finset (ZMod 4))) g₀).mpr fun _ ↦
        ⟨rfl, by change (1 : ZMod 4) ∈ Finset.univ \ {0}; decide⟩
  have hrat := paperDirectedTriangle_ratio_paperComplementWitness hg₀
  exact ⟨g₀, hg₀, hrat, by rw [hrat]; norm_num⟩

end PaperDirected

/-! ### 2. Symmetrized Loopless `SimpleGraph` Gadget and Homomorphism-Density Identities -/

section SymGadget

/-- Linear form `(g, z) ↦ g_j + z_1 - z_0` (`g_j + z' - z`) on `k + 2` variables. -/
def diffFormTwoSwap (k : ℕ) (j : Fin k) : LinearForm (k + 2) :=
  Pi.single (Fin.castAdd 2 j) 1 + Pi.single (Fin.natAdd k 1) 1 - Pi.single (Fin.natAdd k 0) 1

/-- Definitional unfolding of `SignedLinearFormSystem.diffFormTwoSwap`. -/
theorem diffFormTwoSwap_def (k : ℕ) (j : Fin k) : diffFormTwoSwap k j =
    Pi.single (Fin.castAdd 2 j) 1 + Pi.single (Fin.natAdd k 1) 1 - Pi.single (Fin.natAdd k 0) 1 :=
  rfl

@[simp, grind =]
theorem eval_diffFormTwoSwap {k : ℕ} {G : Type*} [AddCommGroup G] (j : Fin k) (g : Fin k → G)
    (z : Fin 2 → G) : (diffFormTwoSwap k j).eval (Fin.append g z) = g j + z 1 - z 0 := by
  rw [diffFormTwoSwap_def, LinearForm.eval_sub, LinearForm.eval_add]; simp

/-- Symmetrized vertex system `M(g) ∪ L(g, j, z)` on `k + 1` variables. -/
def symVertexSystem (k : ℕ) (j : Fin k) : SignedLinearFormSystem (k + 1) :=
  ((pinpointSystemM k).reindex (Fin.castAdd 1)).union (pinpointSystemSubst k j)

/-- Definitional unfolding of `SignedLinearFormSystem.symVertexSystem`. -/
theorem symVertexSystem_def (k : ℕ) (j : Fin k) : symVertexSystem k j =
    ((pinpointSystemM k).reindex (Fin.castAdd 1)).union (pinpointSystemSubst k j) := rfl

/-- Characterization of `HoldsIn` for `symVertexSystem` on `Fin.snoc g z`. -/
@[grind =]
theorem holdsIn_symVertexSystem_snoc {k : ℕ} {G : Type*} [AddCommGroup G] (j : Fin k)
    (A : Finset G) (g : Fin k → G) (z : G) :
    (symVertexSystem k j).HoldsIn A (Fin.snoc g z) ↔
      (pinpointSystemM k).HoldsIn A g ∧ (pinpointSystemSubst k j).HoldsIn A (Fin.snoc g z) :=
  holdsIn_paperVertexSystem_snoc j A g z

/-- Vertex set `B_j(g) = {z : G | (symVertexSystem k j).HoldsIn A (Fin.snoc g z)}`. -/
noncomputable def symVertexSet {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G)
    (j : Fin k) (g : Fin k → G) : Finset G := by
  classical exact Finset.univ.filter fun z : G ↦ (symVertexSystem k j).HoldsIn A (Fin.snoc g z)

/-- Definitional unfolding of `SignedLinearFormSystem.symVertexSet`. -/
theorem symVertexSet_def {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G)
    (j : Fin k) (g : Fin k → G) : symVertexSet A j g =
      (by classical exact
        Finset.univ.filter fun z : G ↦ (symVertexSystem k j).HoldsIn A (Fin.snoc g z)) := rfl

@[simp, grind =]
theorem mem_symVertexSet_iff {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset G}
    {j : Fin k} {g : Fin k → G} {z : G} :
    z ∈ symVertexSet A j g ↔ (symVertexSystem k j).HoldsIn A (Fin.snoc g z) := by
  classical simp [symVertexSet_def]

/-- Slice density of `symVertexSystem` equals `#(symVertexSet A j g) / |G|`. -/
theorem sliceDensity_symVertexSystem {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (j : Fin k) (g : Fin k → G) :
    (symVertexSystem k j).sliceDensity A g =
      (#(symVertexSet A j g) : ℝ) / (Fintype.card G : ℝ) :=
  sliceDensity_paperVertexSystem A j g

/-- Whenever `M(g) ∈ A`, `g j ∈ A`. -/
theorem coord_mem_of_holdsIn_pinpointSystemM {k : ℕ} {G : Type*} [AddCommGroup G] {A : Finset G}
    {g : Fin k → G} (hg : (pinpointSystemM k).HoldsIn A g) (j : Fin k) : g j ∈ A :=
  by simpa using hg.1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

/-- Whenever `M(g) ∈ A`, `g j ∈ B_j(g)`, so `B_j(g)` is automatically nonempty. -/
theorem coord_mem_symVertexSet {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset G}
    {g : Fin k → G} (hg : (pinpointSystemM k).HoldsIn A g) (j : Fin k) :
    g j ∈ symVertexSet A j g := by
  classical
  rw [mem_symVertexSet_iff, holdsIn_symVertexSystem_snoc, and_iff_right hg,
    holdsIn_pinpointSystemSubst_snoc, Function.update_eq_self]
  exact ⟨fun f hf ↦ hg.1 f (Finset.mem_union_left _ hf), hg.2⟩

/-- Whenever `M(g) ∈ A`, `symVertexSet A j g` is nonempty. -/
theorem symVertexSet_nonempty {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset G}
    {g : Fin k → G} (hg : (pinpointSystemM k).HoldsIn A g) (j : Fin k) :
    (symVertexSet A j g).Nonempty := ⟨g j, coord_mem_symVertexSet hg j⟩

/-- Whenever `M(g) ∈ A`, `(symVertexSystem k j).sliceDensity A g > 0`. -/
theorem sliceDensity_symVertexSystem_pos {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} {g : Fin k → G} (hg : (pinpointSystemM k).HoldsIn A g) (j : Fin k) :
    0 < (symVertexSystem k j).sliceDensity A g := by
  rw [sliceDensity_symVertexSystem]
  have hcard : 0 < #(symVertexSet A j g) := (symVertexSet_nonempty hg j).card_pos
  have hG : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨g j⟩
  positivity

/-- When `¬ (pinpointSystemM k).HoldsIn A g`, `(symVertexSystem k j).sliceDensity A g = 0`. -/
theorem sliceDensity_symVertexSystem_eq_zero {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} {g : Fin k → G} (hg : ¬ (pinpointSystemM k).HoldsIn A g) (j : Fin k) :
    (symVertexSystem k j).sliceDensity A g = 0 := by
  rw [sliceDensity_symVertexSystem]
  have hempty : symVertexSet A j g = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
    hg ((holdsIn_symVertexSystem_snoc j A g z).mp (mem_symVertexSet_iff.mp hz)).1
  simp [hempty]

/-- Symmetrized loopless edge system on `k + 2` variables. -/
def symEdgeSystem (k : ℕ) (j : Fin k) : SignedLinearFormSystem (k + 2) :=
  (((symVertexSystem k j).reindex (Fin.addCases (Fin.castAdd 2) fun _ ↦ Fin.natAdd k 0)).union
    ((symVertexSystem k j).reindex (Fin.addCases (Fin.castAdd 2) fun _ ↦ Fin.natAdd k 1))).union
    ⟨∅, {diffFormTwo k j, diffFormTwoSwap k j}⟩

/-- Definitional unfolding of `SignedLinearFormSystem.symEdgeSystem`. -/
theorem symEdgeSystem_def (k : ℕ) (j : Fin k) : symEdgeSystem k j =
    (((symVertexSystem k j).reindex (Fin.addCases (Fin.castAdd 2) fun _ ↦ Fin.natAdd k 0)).union
      ((symVertexSystem k j).reindex (Fin.addCases (Fin.castAdd 2) fun _ ↦ Fin.natAdd k 1))).union
      ⟨∅, {diffFormTwo k j, diffFormTwoSwap k j}⟩ := rfl

/-- Characterization of `HoldsIn` for `symEdgeSystem`. -/
theorem holdsIn_symEdgeSystem_iff {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] (j : Fin k)
    (A : Finset G) (g : Fin k → G) (z : Fin 2 → G) :
    (symEdgeSystem k j).HoldsIn A (Fin.append g z) ↔
      z 0 ∈ symVertexSet A j g ∧ z 1 ∈ symVertexSet A j g ∧
        g j + z 0 - z 1 ∉ A ∧ g j + z 1 - z 0 ∉ A := by
  rw [symEdgeSystem_def, holdsIn_union, holdsIn_union, holdsIn_reindex, holdsIn_reindex,
    append_comp_aux_idx, append_comp_aux_idx, ← mem_symVertexSet_iff, ← mem_symVertexSet_iff]
  simp [holdsIn_iff, eval_diffFormTwo, eval_diffFormTwoSwap, and_assoc]

/-- Symmetrized loopless triangle system on `k + 3` variables. -/
def symTriangleSystem (k : ℕ) (j : Fin k) : SignedLinearFormSystem (k + 3) :=
  (((symEdgeSystem k j).reindex
      (Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k 0, Fin.natAdd k 1])).union
    ((symEdgeSystem k j).reindex
      (Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k 1, Fin.natAdd k 2]))).union
    ((symEdgeSystem k j).reindex
      (Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k 2, Fin.natAdd k 0]))

/-- Definitional unfolding of `SignedLinearFormSystem.symTriangleSystem`. -/
theorem symTriangleSystem_def (k : ℕ) (j : Fin k) : symTriangleSystem k j =
    (((symEdgeSystem k j).reindex
        (Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k 0, Fin.natAdd k 1])).union
      ((symEdgeSystem k j).reindex
        (Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k 1, Fin.natAdd k 2]))).union
      ((symEdgeSystem k j).reindex
        (Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k 2, Fin.natAdd k 0])) := rfl

/-- Characterization of `HoldsIn` for `symTriangleSystem`. -/
theorem holdsIn_symTriangleSystem_iff {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] (j : Fin k)
    (A : Finset G) (g : Fin k → G) (z : Fin 3 → G) :
    (symTriangleSystem k j).HoldsIn A (Fin.append g z) ↔
      z 0 ∈ symVertexSet A j g ∧ z 1 ∈ symVertexSet A j g ∧ z 2 ∈ symVertexSet A j g ∧
        (g j + z 0 - z 1 ∉ A ∧ g j + z 1 - z 0 ∉ A) ∧
        (g j + z 1 - z 2 ∉ A ∧ g j + z 2 - z 1 ∉ A) ∧
        (g j + z 2 - z 0 ∉ A ∧ g j + z 0 - z 2 ∉ A) := by
  rw [symTriangleSystem_def, holdsIn_union, holdsIn_union, holdsIn_reindex, holdsIn_reindex,
    holdsIn_reindex, append_comp_pair_idx, append_comp_pair_idx, append_comp_pair_idx,
    holdsIn_symEdgeSystem_iff, holdsIn_symEdgeSystem_iff, holdsIn_symEdgeSystem_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; tauto

/-- When `¬ (pinpointSystemM k).HoldsIn A g`, `(symEdgeSystem k j).sliceDensity A g = 0`. -/
theorem sliceDensity_symEdgeSystem_eq_zero {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} {g : Fin k → G} (hg : ¬ (pinpointSystemM k).HoldsIn A g) (j : Fin k) :
    (symEdgeSystem k j).sliceDensity A g = 0 := by
  classical
  rw [sliceDensity_eq_card_filter_div, div_eq_zero_iff]; left
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun z _ hz ↦ hg ((holdsIn_symVertexSystem_snoc j A g (z 0)).mp
    (mem_symVertexSet_iff.mp ((holdsIn_symEdgeSystem_iff j A g z).mp hz).1)).1

/-- When `¬ (pinpointSystemM k).HoldsIn A g`, `(symTriangleSystem k j).sliceDensity A g = 0`. -/
theorem sliceDensity_symTriangleSystem_eq_zero {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} {g : Fin k → G} (hg : ¬ (pinpointSystemM k).HoldsIn A g) (j : Fin k) :
    (symTriangleSystem k j).sliceDensity A g = 0 := by
  classical
  rw [sliceDensity_eq_card_filter_div, div_eq_zero_iff]; left
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun z _ hz ↦ hg ((holdsIn_symVertexSystem_snoc j A g (z 0)).mp
    (mem_symVertexSet_iff.mp ((holdsIn_symTriangleSystem_iff j A g z).mp hz).1)).1

/-- Genuine loopless symmetric `SimpleGraph` on `↥(symVertexSet A j g)`. -/
def auxSimpleGraph {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) (j : Fin k)
    (g : Fin k → G) : SimpleGraph ↥(symVertexSet A j g) where
  Adj u v := g j + u.1 - v.1 ∉ A ∧ g j + v.1 - u.1 ∉ A
  symm := ⟨fun _ _ h ↦ ⟨h.2, h.1⟩⟩
  loopless := ⟨fun u h ↦ by
    have hgM := ((holdsIn_symVertexSystem_snoc j A g u.1).mp (mem_symVertexSet_iff.mp u.2)).1
    exact h.1 (by simpa [add_sub_cancel_right] using coord_mem_of_holdsIn_pinpointSystemM hgM j)⟩

@[simp, grind =]
theorem auxSimpleGraph_adj {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G)
    (j : Fin k) (g : Fin k → G) (u v : ↥(symVertexSet A j g)) :
    (auxSimpleGraph A j g).Adj u v ↔ g j + u.1 - v.1 ∉ A ∧ g j + v.1 - u.1 ∉ A := Iff.rfl

/-- Exact edge homomorphism-density identity. -/
theorem sliceDensity_symEdgeSystem_eq_homDensityFin_mul {k : ℕ} {G : Type*} [AddCommGroup G]
    [Fintype G] (A : Finset G) (j : Fin k) (g : Fin k → G) :
    (symEdgeSystem k j).sliceDensity A g =
      homDensityFin (⊤ : SimpleGraph (Fin 2)) (auxSimpleGraph A j g) *
        ((symVertexSystem k j).sliceDensity A g) ^ 2 := by
  classical
  by_cases hg : (pinpointSystemM k).HoldsIn A g
  · rw [sliceDensity_eq_card_filter_div, homDensityFin_def, sliceDensity_symVertexSystem,
      Fintype.card_fin, Fintype.card_coe, div_pow, div_mul_div_comm]
    have hB0 : ((#(symVertexSet A j g) : ℝ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (symVertexSet_nonempty hg j).card_pos.ne')
    rw [mul_comm ((#(symVertexSet A j g) : ℝ) ^ 2), mul_div_mul_right _ _ hB0]; congr 1
    have hequiv : ((⊤ : SimpleGraph (Fin 2)) →g auxSimpleGraph A j g) ≃
        {z : Fin 2 → G // (symEdgeSystem k j).HoldsIn A (Fin.append g z)} :=
      { toFun := fun φ ↦ ⟨fun s ↦ (φ s).1, (holdsIn_symEdgeSystem_iff j A g _).mpr
          ⟨(φ 0).2, (φ 1).2, φ.map_rel (by simp : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)⟩⟩
        invFun := fun z ↦
          let hz := (holdsIn_symEdgeSystem_iff j A g z.1).mp z.2
          ⟨![⟨z.1 0, hz.1⟩, ⟨z.1 1, hz.2.1⟩], fun {a b} hab ↦ by
            fin_cases a <;> fin_cases b
            exacts [(hab rfl).elim, hz.2.2, ⟨hz.2.2.2, hz.2.2.1⟩, (hab rfl).elim]⟩
        left_inv := fun φ ↦ by ext s; fin_cases s <;> rfl
        right_inv := fun z ↦ by ext s; fin_cases s <;> rfl }
    rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rw [sliceDensity_symEdgeSystem_eq_zero hg, sliceDensity_symVertexSystem_eq_zero hg]; ring

/-- Exact triangle homomorphism-density identity. -/
theorem sliceDensity_symTriangleSystem_eq_homDensityFin_mul {k : ℕ} {G : Type*} [AddCommGroup G]
    [Fintype G] (A : Finset G) (j : Fin k) (g : Fin k → G) :
    (symTriangleSystem k j).sliceDensity A g =
      homDensityFin (⊤ : SimpleGraph (Fin 3)) (auxSimpleGraph A j g) *
        ((symVertexSystem k j).sliceDensity A g) ^ 3 := by
  classical
  by_cases hg : (pinpointSystemM k).HoldsIn A g
  · rw [sliceDensity_eq_card_filter_div, homDensityFin_def, sliceDensity_symVertexSystem,
      Fintype.card_fin, Fintype.card_coe, div_pow, div_mul_div_comm]
    have hB0 : ((#(symVertexSet A j g) : ℝ) ^ 3) ≠ 0 :=
      pow_ne_zero 3 (Nat.cast_ne_zero.mpr (symVertexSet_nonempty hg j).card_pos.ne')
    rw [mul_comm ((#(symVertexSet A j g) : ℝ) ^ 3), mul_div_mul_right _ _ hB0]; congr 1
    have hequiv : ((⊤ : SimpleGraph (Fin 3)) →g auxSimpleGraph A j g) ≃
        {z : Fin 3 → G // (symTriangleSystem k j).HoldsIn A (Fin.append g z)} :=
      { toFun := fun φ ↦ ⟨fun s ↦ (φ s).1, (holdsIn_symTriangleSystem_iff j A g _).mpr
          ⟨(φ 0).2, (φ 1).2, (φ 2).2,
            φ.map_rel (by simp : (⊤ : SimpleGraph (Fin 3)).Adj 0 1),
            φ.map_rel (by simp : (⊤ : SimpleGraph (Fin 3)).Adj 1 2),
            φ.map_rel (by simp : (⊤ : SimpleGraph (Fin 3)).Adj 2 0)⟩⟩
        invFun := fun z ↦
          let hz := (holdsIn_symTriangleSystem_iff j A g z.1).mp z.2
          ⟨![⟨z.1 0, hz.1⟩, ⟨z.1 1, hz.2.1⟩, ⟨z.1 2, hz.2.2.1⟩], fun {a b} hab ↦ by
            fin_cases a <;> fin_cases b
            exacts [(hab rfl).elim, hz.2.2.2.1, ⟨hz.2.2.2.2.2.2, hz.2.2.2.2.2.1⟩,
              ⟨hz.2.2.2.1.2, hz.2.2.2.1.1⟩, (hab rfl).elim, hz.2.2.2.2.1,
              hz.2.2.2.2.2, ⟨hz.2.2.2.2.1.2, hz.2.2.2.2.1.1⟩, (hab rfl).elim]⟩
        left_inv := fun φ ↦ by ext s; fin_cases s <;> rfl
        right_inv := fun z ↦ by ext s; fin_cases s <;> rfl }
    rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rw [sliceDensity_symTriangleSystem_eq_zero hg, sliceDensity_symVertexSystem_eq_zero hg]; ring

end SymGadget

/-! ### 3. Pure-List Homogenized Polynomial Compiler -/

section Compiler

/-- Computable list pair `(pos, neg)` representing `pinpointSystemL k`. -/
def pinpointListL (k : ℕ) : List (LinearForm k) × List (LinearForm k) :=
  (((List.range (k + 2)).map (· + 1)).flatMap fun p ↦
      ((List.finRange k).filter fun j ↦ decide (1 ≤ j.1)).map fun j ↦
        LinearForm.pinpointFormDiff k p j,
    if 1 ≤ k then [LinearForm.pinpointFormNeg k] else [])

/-- Computable list pair `(pos, neg)` representing `pinpointSystemM k`. -/
def pinpointListM (k : ℕ) : List (LinearForm k) × List (LinearForm k) :=
  ((pinpointListL k).1 ++ (List.finRange k).map (LinearForm.pinpointCoordForm k),
    (pinpointListL k).2)

/-- Reindexes a `(pos, neg)` form-list pair along `σ : Fin k → Fin m`. -/
def reindexPair {k m : ℕ} (σ : Fin k → Fin m) (p : List (LinearForm k) × List (LinearForm k)) :
    List (LinearForm m) × List (LinearForm m) := (p.1.map (·.reindex σ), p.2.map (·.reindex σ))

/-- Concatenates two `(pos, neg)` form-list pairs. -/
def unionPair {k : ℕ} (p₁ p₂ : List (LinearForm k) × List (LinearForm k)) :
    List (LinearForm k) × List (LinearForm k) := (p₁.1 ++ p₂.1, p₁.2 ++ p₂.2)

/-- List-level `glueAnchor` concatenating disjoint auxiliary blocks over shared `k` anchors. -/
def glueAnchorList {k r₁ r₂ : ℕ}
    (p₁ : List (LinearForm (k + r₁)) × List (LinearForm (k + r₁)))
    (p₂ : List (LinearForm (k + r₂)) × List (LinearForm (k + r₂))) :
    List (LinearForm (k + (r₁ + r₂))) × List (LinearForm (k + (r₁ + r₂))) :=
  unionPair
    (reindexPair (Fin.addCases (Fin.castAdd (r₁ + r₂)) fun u ↦ Fin.natAdd k (Fin.castAdd r₂ u)) p₁)
    (reindexPair (Fin.addCases (Fin.castAdd (r₁ + r₂)) fun v ↦ Fin.natAdd k (Fin.natAdd r₁ v)) p₂)

/-- Iterated `glueAnchorList` gluing `m` copies of a `(k + r)`-variable form-list pair. -/
def gluePowList {k r : ℕ} : (m : ℕ) →
    (List (LinearForm (k + r)) × List (LinearForm (k + r))) →
    List (LinearForm (k + r * m)) × List (LinearForm (k + r * m))
  | 0, _ => ([], [])
  | m + 1, p => glueAnchorList (gluePowList m p) p

/-- Casts the auxiliary block size of a form-list pair along `h : r₁ = r₂`. -/
def castAuxList {k r₁ r₂ : ℕ} (h : r₁ = r₂)
    (p : List (LinearForm (k + r₁)) × List (LinearForm (k + r₁))) :
    List (LinearForm (k + r₂)) × List (LinearForm (k + r₂)) :=
  reindexPair (Fin.cast (congrArg (k + ·) h)) p

/-- Computable list pair representing `symVertexSystem k j`. -/
def symVertexList (k : ℕ) (j : Fin k) : List (LinearForm (k + 1)) × List (LinearForm (k + 1)) :=
  unionPair (reindexPair (Fin.castAdd 1) (pinpointListM k))
    (reindexPair (fun i ↦ if i = j then Fin.last k else i.castSucc) (pinpointListL k))

/-- Computable list pair representing `symEdgeSystem k j`. -/
def symEdgeList (k : ℕ) (j : Fin k) : List (LinearForm (k + 2)) × List (LinearForm (k + 2)) :=
  unionPair (unionPair
      (reindexPair (Fin.addCases (Fin.castAdd 2) fun _ ↦ Fin.natAdd k 0) (symVertexList k j))
      (reindexPair (Fin.addCases (Fin.castAdd 2) fun _ ↦ Fin.natAdd k 1) (symVertexList k j)))
    ([], [diffFormTwo k j, diffFormTwoSwap k j])

/-- Computable list pair representing `symTriangleSystem k j`. -/
def symTriangleList (k : ℕ) (j : Fin k) : List (LinearForm (k + 3)) × List (LinearForm (k + 3)) :=
  unionPair (unionPair
      (reindexPair (Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k 0, Fin.natAdd k 1])
        (symEdgeList k j))
      (reindexPair (Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k 1, Fin.natAdd k 2])
        (symEdgeList k j)))
    (reindexPair (Fin.addCases (Fin.castAdd 3) ![Fin.natAdd k 2, Fin.natAdd k 0]) (symEdgeList k j))

/-- Computable coordinate-`j` homogenized form-list pair of arity `k + 3 * d`. -/
def coordSignedList (k d : ℕ) (j : Fin k) (ej tj : ℕ) :
    List (LinearForm (k + 3 * d)) × List (LinearForm (k + 3 * d)) :=
  let ej' := if ej + tj ≤ d then ej else 0
  let tj' := if ej + tj ≤ d then tj else 0
  let vj' := 3 * d - 2 * ej' - 3 * tj'
  castAuxList (by dsimp only [vj', ej', tj']; split_ifs <;> omega)
    (glueAnchorList
      (glueAnchorList (gluePowList vj' (symVertexList k j)) (gluePowList ej' (symEdgeList k j)))
      (gluePowList tj' (symTriangleList k j)))

/-- Iterated gluing across coordinates `0, ..., m - 1` into arity `k + (3 * d) * m`. -/
def glueCoordsListAux (k d : ℕ) (e t : Fin k → ℕ) : (m : ℕ) → m ≤ k →
    List (LinearForm (k + (3 * d) * m)) × List (LinearForm (k + (3 * d) * m))
  | 0, _ => ([], [])
  | m + 1, hm => glueAnchorList (glueCoordsListAux k d e t m (by omega))
      (coordSignedList k d ⟨m, hm⟩ (e ⟨m, hm⟩) (t ⟨m, hm⟩))

/-- Full homogenized monomial form-list pair of arity `k + 3 * k * d`. -/
def monomialSignedList (k d : ℕ) (e t : Fin k → ℕ) :
    List (LinearForm (k + 3 * k * d)) × List (LinearForm (k + 3 * k * d)) :=
  unionPair (reindexPair (Fin.castAdd (3 * k * d)) (pinpointListM k))
    (castAuxList (by ring : (3 * d) * k = 3 * k * d) (glueCoordsListAux k d e t k le_rfl))

/-- Pure-list computable compiler taking a monomial list `[(e, t, c), ...]` to a `ℤ`-weighted list
of unsigned linear-form lists on the common arity `k + 3 * k * d`. -/
def compileTermList (k d : ℕ) (terms : List ((Fin k → ℕ) × (Fin k → ℕ) × ℤ)) :
    List (ℤ × List (LinearForm (k + 3 * k * d))) :=
  terms.flatMap fun etc ↦
    let pn := monomialSignedList k d etc.1 etc.2.1
    (expandSignedList pn.1 pn.2).map fun p ↦ (etc.2.2 * p.1, p.2)

/-- Definitional unfolding of `SignedLinearFormSystem.compileTermList`. -/
theorem compileTermList_def (k d : ℕ) (terms : List ((Fin k → ℕ) × (Fin k → ℕ) × ℤ)) :
    compileTermList k d terms = terms.flatMap fun etc ↦
      let pn := monomialSignedList k d etc.1 etc.2.1
      (expandSignedList pn.1 pn.2).map fun p ↦ (etc.2.2 * p.1, p.2) := rfl

/-- Converts a `(pos, neg)` form-list pair into `⟨p.1.toFinset, p.2.toFinset⟩`. -/
def toSystem {m : ℕ} (p : List (LinearForm m) × List (LinearForm m)) : SignedLinearFormSystem m :=
  ⟨p.1.toFinset, p.2.toFinset⟩

private theorem toSystem_reindexPair {m₁ m₂ : ℕ} (σ : Fin m₁ → Fin m₂)
    (p : List (LinearForm m₁) × List (LinearForm m₁)) :
    toSystem (reindexPair σ p) = (toSystem p).reindex σ := by
  ext f <;> simp [toSystem, reindexPair, reindex_def, List.mem_toFinset]

private theorem toSystem_unionPair {m : ℕ} (p₁ p₂ : List (LinearForm m) × List (LinearForm m)) :
    toSystem (unionPair p₁ p₂) = (toSystem p₁).union (toSystem p₂) := by
  ext f <;> simp [toSystem, unionPair, union_def, List.mem_toFinset]

private theorem toSystem_glueAnchorList {k r₁ r₂ : ℕ}
    (p₁ : List (LinearForm (k + r₁)) × List (LinearForm (k + r₁)))
    (p₂ : List (LinearForm (k + r₂)) × List (LinearForm (k + r₂))) :
    toSystem (glueAnchorList p₁ p₂) = (toSystem p₁).glueAnchor (toSystem p₂) := by
  rw [glueAnchorList, toSystem_unionPair, toSystem_reindexPair, toSystem_reindexPair,
    glueAnchor_def]

private theorem sliceDensity_toSystem_gluePowList {k r : ℕ} {G : Type*} [AddCommGroup G]
    [Fintype G] (m : ℕ) (p : List (LinearForm (k + r)) × List (LinearForm (k + r))) (A : Finset G)
    (g : Fin k → G) :
    (toSystem (gluePowList m p)).sliceDensity A g = ((toSystem p).sliceDensity A g) ^ m := by
  induction m with
  | zero =>
    classical
    rw [gluePowList, sliceDensity_eq_card_filter_div, mul_zero, pow_zero, pow_zero, div_one]
    have hcard : #(Finset.univ.filter fun z : Fin 0 → G ↦
        (toSystem ([], [])).HoldsIn A (Fin.append g z)) = 1 := by
      rw [Finset.filter_true_of_mem fun _ _ ↦ ⟨by simp [toSystem], by simp [toSystem]⟩,
        Finset.card_univ, Fintype.card_pi]; simp
    exact_mod_cast hcard
  | succ m ih => rw [gluePowList, toSystem_glueAnchorList, sliceDensity_glueAnchor, ih, pow_succ]

private theorem sliceDensity_toSystem_castAuxList {k r₁ r₂ : ℕ} {G : Type*} [AddCommGroup G]
    [Fintype G] (h : r₁ = r₂) (p : List (LinearForm (k + r₁)) × List (LinearForm (k + r₁)))
    (A : Finset G) (g : Fin k → G) :
    (toSystem (castAuxList h p)).sliceDensity A g = (toSystem p).sliceDensity A g := by
  subst h; classical
  simp only [castAuxList, toSystem_reindexPair, Fin.cast_refl, sliceDensity_eq_card_filter_div,
    holdsIn_reindex]; rfl

private theorem toSystem_pinpointListL (k : ℕ) :
    toSystem (pinpointListL k) = pinpointSystemL k := by
  ext f
  · change f ∈ (pinpointListL k).1.toFinset ↔
      f ∈ ((Finset.Icc 1 (k + 2)) ×ˢ (Finset.univ.filter fun j : Fin k ↦ 1 ≤ j.1)).image
        (fun pj ↦ LinearForm.pinpointFormDiff k pj.1 pj.2)
    simp only [pinpointListL, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and, Finset.mem_image,
      Finset.mem_product, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨p, ⟨r, hr, rfl⟩, j, hj, rfl⟩
      exact ⟨(r + 1, j), ⟨⟨by omega, by omega⟩, hj⟩, rfl⟩
    · rintro ⟨⟨p, j⟩, ⟨hp, hj⟩, rfl⟩
      exact ⟨p, ⟨p - 1, by omega, by omega⟩, j, hj, rfl⟩
  · change f ∈ (pinpointListL k).2.toFinset ↔
      f ∈ (if 1 ≤ k then {LinearForm.pinpointFormNeg k} else ∅)
    dsimp only [pinpointListL]; split_ifs <;> simp

private theorem toSystem_pinpointListM (k : ℕ) :
    toSystem (pinpointListM k) = pinpointSystemM k := by
  have hL := toSystem_pinpointListL k
  ext f
  · change f ∈ (pinpointListM k).1.toFinset ↔
      f ∈ (pinpointSystemL k).pos ∪ Finset.univ.image (LinearForm.pinpointCoordForm k)
    have hpos : f ∈ (pinpointListL k).1.toFinset ↔ f ∈ (pinpointSystemL k).pos :=
      Finset.ext_iff.mp (congrArg SignedLinearFormSystem.pos hL) f
    rw [Finset.mem_union, ← hpos]; simp [pinpointListM, List.mem_toFinset]
  · exact Finset.ext_iff.mp (congrArg SignedLinearFormSystem.neg hL) f

private theorem toSystem_symGadgetLists (k : ℕ) (j : Fin k) :
    toSystem (symVertexList k j) = symVertexSystem k j ∧
      toSystem (symEdgeList k j) = symEdgeSystem k j ∧
      toSystem (symTriangleList k j) = symTriangleSystem k j := by
  have hV : toSystem (symVertexList k j) = symVertexSystem k j := by
    rw [symVertexList, toSystem_unionPair, toSystem_reindexPair, toSystem_reindexPair,
      toSystem_pinpointListM, toSystem_pinpointListL, symVertexSystem_def]; rfl
  have hE : toSystem (symEdgeList k j) = symEdgeSystem k j := by
    rw [symEdgeList, toSystem_unionPair, toSystem_unionPair, toSystem_reindexPair,
      toSystem_reindexPair, hV, symEdgeSystem_def]; congr 1; ext f <;> simp [toSystem]
  have hT : toSystem (symTriangleList k j) = symTriangleSystem k j := by
    rw [symTriangleList, toSystem_unionPair, toSystem_unionPair, toSystem_reindexPair,
      toSystem_reindexPair, toSystem_reindexPair, hE, symTriangleSystem_def]
  exact ⟨hV, hE, hT⟩

private theorem sliceDensity_unionPair_pinpointListM {k r : ℕ} {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (p : List (LinearForm (k + r)) × List (LinearForm (k + r)))
    (A : Finset G) (g : Fin k → G) :
    (toSystem (unionPair (reindexPair (Fin.castAdd r) (pinpointListM k)) p)).sliceDensity A g =
      if (pinpointSystemM k).HoldsIn A g then (toSystem p).sliceDensity A g else 0 := by
  rw [toSystem_unionPair, toSystem_reindexPair, toSystem_pinpointListM]
  split_ifs with hg
  · rw [sliceDensity_eq_card_filter_div, sliceDensity_eq_card_filter_div]
    have hflt : (Finset.univ.filter fun z : Fin r → G ↦
        (((pinpointSystemM k).reindex (Fin.castAdd r)).union (toSystem p)).HoldsIn A
          (Fin.append g z)) =
        Finset.univ.filter fun z : Fin r → G ↦ (toSystem p).HoldsIn A (Fin.append g z) :=
      Finset.filter_congr fun z _ ↦ by
        rw [holdsIn_union, holdsIn_reindex,
          show Fin.append g z ∘ Fin.castAdd r = g by ext i; simp, and_iff_right hg]
    rw [hflt]
  · rw [sliceDensity_eq_card_filter_div, div_eq_zero_iff]; left
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz; have h1 := ((holdsIn_union _ _ _ _).mp hz).1
    rw [holdsIn_reindex, show Fin.append g z ∘ Fin.castAdd r = g by ext i; simp] at h1
    exact hg h1

private theorem sliceDensity_monomialSignedList {k d : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (g : Fin k → G) {e t : Fin k → ℕ}
    (hdeg : ∀ j, e j + t j ≤ d) :
    (toSystem (monomialSignedList k d e t)).sliceDensity A g =
      if (pinpointSystemM k).HoldsIn A g then
        (∏ j : Fin k,
          (homDensityFin (⊤ : SimpleGraph (Fin 2)) (auxSimpleGraph A j g) ^ e j *
            homDensityFin (⊤ : SimpleGraph (Fin 3)) (auxSimpleGraph A j g) ^ t j)) *
          (∏ j : Fin k, ((symVertexSystem k j).sliceDensity A g) ^ (3 * d))
      else 0 := by
  rw [monomialSignedList, sliceDensity_unionPair_pinpointListM]
  split_ifs with hg
  · have hcoord : ∀ j : Fin k, (toSystem (coordSignedList k d j (e j) (t j))).sliceDensity A g =
        homDensityFin (⊤ : SimpleGraph (Fin 2)) (auxSimpleGraph A j g) ^ e j *
          homDensityFin (⊤ : SimpleGraph (Fin 3)) (auxSimpleGraph A j g) ^ t j *
          ((symVertexSystem k j).sliceDensity A g) ^ (3 * d) := fun j ↦ by
      obtain ⟨hV, hE, hT⟩ := toSystem_symGadgetLists k j
      dsimp only [coordSignedList]
      rw [sliceDensity_toSystem_castAuxList, toSystem_glueAnchorList, sliceDensity_glueAnchor,
        toSystem_glueAnchorList, sliceDensity_glueAnchor, sliceDensity_toSystem_gluePowList,
        sliceDensity_toSystem_gluePowList, sliceDensity_toSystem_gluePowList, hV, hE, hT,
        sliceDensity_symEdgeSystem_eq_homDensityFin_mul,
        sliceDensity_symTriangleSystem_eq_homDensityFin_mul]
      simp only [hdeg j, ↓reduceIte, mul_pow, ← pow_mul]
      set x := homDensityFin (⊤ : SimpleGraph (Fin 2)) (auxSimpleGraph A j g)
      set y := homDensityFin (⊤ : SimpleGraph (Fin 3)) (auxSimpleGraph A j g)
      set v := (symVertexSystem k j).sliceDensity A g
      have hexp : (3 * d - 2 * e j - 3 * t j) + 2 * e j + 3 * t j = 3 * d := by
        have := hdeg j; omega
      calc
        v ^ (3 * d - 2 * e j - 3 * t j) * (x ^ e j * v ^ (2 * e j)) * (y ^ t j * v ^ (3 * t j))
          = x ^ e j * y ^ t j * (v ^ (3 * d - 2 * e j - 3 * t j) * v ^ (2 * e j) * v ^ (3 * t j)) :=
            by ring
        _ = x ^ e j * y ^ t j * v ^ (3 * d) := by rw [← pow_add, ← pow_add, hexp]
    have hgc : ∀ (m : ℕ) (hm : m ≤ k),
        (toSystem (glueCoordsListAux k d e t m hm)).sliceDensity A g =
          ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m),
            (homDensityFin (⊤ : SimpleGraph (Fin 2)) (auxSimpleGraph A j g) ^ e j *
              homDensityFin (⊤ : SimpleGraph (Fin 3)) (auxSimpleGraph A j g) ^ t j *
              ((symVertexSystem k j).sliceDensity A g) ^ (3 * d)) := by
      intro m; induction m with
      | zero =>
        intro _; simp only [Nat.not_lt_zero, Finset.filter_false, Finset.prod_empty,
          glueCoordsListAux]
        simpa [gluePowList] using
          sliceDensity_toSystem_gluePowList (k := k) (r := 3 * d) 0 ([], []) A g
      | succ m ih =>
        intro hm; rw [glueCoordsListAux, toSystem_glueAnchorList, sliceDensity_glueAnchor,
          ih (by omega), hcoord ⟨m, hm⟩]
        have hsplit : Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1) =
            insert ⟨m, hm⟩ (Finset.univ.filter fun j : Fin k ↦ j.1 < m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hsplit, Finset.prod_insert (by simp), mul_comm]
    rw [sliceDensity_toSystem_castAuxList, hgc k le_rfl,
      Finset.filter_true_of_mem fun j _ ↦ j.2, Finset.prod_mul_distrib]
  · rfl

/-- Evaluating the weighted unsigned density sum of `compileTermList k d terms` recovers the linear
combination of homogenized signed monomial densities. -/
theorem sum_map_compileTermList_density {k d : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (terms : List ((Fin k → ℕ) × (Fin k → ℕ) × ℤ)) (A : Finset G) :
    ((compileTermList k d terms).map fun p ↦
      (p.1 : ℝ) * LinearFormSystem.density p.2.toFinset A).sum =
      (terms.map fun etc ↦
        (etc.2.2 : ℝ) * (toSystem (monomialSignedList k d etc.1 etc.2.1)).density A).sum := by
  rw [compileTermList_def]
  induction terms with
  | nil => simp
  | cons etc rest ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    congr 1; rw [List.map_map]
    have hmul : ((fun p : ℤ × List (LinearForm (k + 3 * k * d)) ↦
          (p.1 : ℝ) * LinearFormSystem.density p.2.toFinset A) ∘
        fun p : ℤ × List (LinearForm (k + 3 * k * d)) ↦ (etc.2.2 * p.1, p.2)) =
        (fun x : ℝ ↦ (etc.2.2 : ℝ) * x) ∘
          fun p ↦ (p.1 : ℝ) * LinearFormSystem.density p.2.toFinset A := by
      funext p; dsimp only [Function.comp_apply]; push_cast; ring
    rw [hmul, ← List.map_map, List.sum_map_mul_left, List.map_id', sum_map_expandSignedList_density]
    rfl

/-- Compiles `q : MvPolynomial (Fin k ⊕ Fin k) ℤ` into a finite `ℤ`-weighted list of unsigned
`LinearFormSystem (k + 3 * k * max q.totalDegree 1)` via `compileTermList`. -/
noncomputable def compileMvPoly (k : ℕ) (q : MvPolynomial (Fin k ⊕ Fin k) ℤ) :
    List (ℤ × LinearFormSystem (k + 3 * k * max q.totalDegree 1)) :=
  (compileTermList k (max q.totalDegree 1)
    (q.support.toList.map fun m ↦ (fun j ↦ m (Sum.inl j), fun j ↦ m (Sum.inr j), q.coeff m))).map
    fun p ↦ (p.1, p.2.toFinset)

/-- Definitional unfolding of `SignedLinearFormSystem.compileMvPoly`. -/
theorem compileMvPoly_def (k : ℕ) (q : MvPolynomial (Fin k ⊕ Fin k) ℤ) : compileMvPoly k q =
    (compileTermList k (max q.totalDegree 1)
      (q.support.toList.map fun m ↦ (fun j ↦ m (Sum.inl j), fun j ↦ m (Sum.inr j), q.coeff m))).map
      fun p ↦ (p.1, p.2.toFinset) := rfl

/-- Exact slice-averaged evaluation identity for `compileMvPoly`. -/
theorem sum_map_compileMvPoly_density_eq {k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (q : MvPolynomial (Fin k ⊕ Fin k) ℤ) (A : Finset G) :
    ((compileMvPoly k q).map fun p ↦ (p.1 : ℝ) * p.2.density A).sum =
      (∑ g : Fin k → G,
        if (pinpointSystemM k).HoldsIn A g then
          MvPolynomial.eval
            (Sum.elim (fun j ↦ homDensityFin (⊤ : SimpleGraph (Fin 2)) (auxSimpleGraph A j g))
              (fun j ↦ homDensityFin (⊤ : SimpleGraph (Fin 3)) (auxSimpleGraph A j g)))
            (q.map (Int.castRingHom ℝ)) *
          ∏ j : Fin k, ((symVertexSystem k j).sliceDensity A g) ^ (3 * max q.totalDegree 1)
        else 0) / (Fintype.card G : ℝ) ^ k := by
  let d := max q.totalDegree 1
  rw [compileMvPoly_def, List.map_map]
  change ((compileTermList k d _).map fun p ↦
    (p.1 : ℝ) * LinearFormSystem.density p.2.toFinset A).sum = _
  rw [sum_map_compileTermList_density, List.map_map, Finset.sum_map_toList]
  have hdeg : ∀ m ∈ q.support, ∀ j : Fin k, m (Sum.inl j) + m (Sum.inr j) ≤ d := fun m hm j ↦ by
    have htot := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype m _ (fun _ ↦ rfl), Fintype.sum_sum_type] at htot
    have h1 := Finset.single_le_sum (f := fun i : Fin k ↦ m (Sum.inl i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i : Fin k ↦ m (Sum.inr i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hd : q.totalDegree ≤ d := le_max_left _ _
    omega
  simp_rw [Function.comp_apply, density_eq_sum_sliceDensity_div, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  have hswap : (∑ m ∈ q.support, (q.coeff m : ℝ) * ∑ g : Fin k → G,
      (toSystem (monomialSignedList k d (fun j ↦ m (Sum.inl j))
        (fun j ↦ m (Sum.inr j)))).sliceDensity A g) =
      ∑ g : Fin k → G, ∑ m ∈ q.support, (q.coeff m : ℝ) *
        (toSystem (monomialSignedList k d (fun j ↦ m (Sum.inl j))
          (fun j ↦ m (Sum.inr j)))).sliceDensity A g := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap]; refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hcongr : (∑ m ∈ q.support, (q.coeff m : ℝ) *
      (toSystem (monomialSignedList k d (fun j ↦ m (Sum.inl j))
        (fun j ↦ m (Sum.inr j)))).sliceDensity A g) =
      ∑ m ∈ q.support, (q.coeff m : ℝ) *
        (if (pinpointSystemM k).HoldsIn A g then
          (∏ j : Fin k,
            (homDensityFin (⊤ : SimpleGraph (Fin 2)) (auxSimpleGraph A j g) ^ m (Sum.inl j) *
              homDensityFin (⊤ : SimpleGraph (Fin 3)) (auxSimpleGraph A j g) ^ m (Sum.inr j))) *
            (∏ j : Fin k, ((symVertexSystem k j).sliceDensity A g) ^ (3 * d))
        else 0) :=
    Finset.sum_congr rfl fun m hm ↦ by rw [sliceDensity_monomialSignedList A g (hdeg m hm)]
  rw [hcongr]
  split_ifs with hg
  · simp_rw [← mul_assoc, ← Finset.sum_mul]; congr 1
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Fintype.prod_sum_type, Finset.prod_mul_distrib]; rfl
  · simp

end Compiler

/-! ### 4. Forward Soundness and Backward Turán-Subgroup Realization -/

section Reduction

/-- **Forward soundness of the Section 2.2 reduction**: if `q(x, y) ≥ 0` on `(bollobasRegion)^k`,
then `0 ≤ ∑ (c_i : ℝ) * t(L_i, A)` holds for **every** finite abelian group `G` and **every**
subset `A ⊆ G`. -/
theorem sum_map_compileMvPoly_density_nonneg {k : ℕ} (q : MvPolynomial (Fin k ⊕ Fin k) ℤ)
    (hq : ∀ x y : Fin k → ℝ, (∀ j, (x j, y j) ∈ bollobasRegion) →
      0 ≤ MvPolynomial.eval (Sum.elim x y) (q.map (Int.castRingHom ℝ)))
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    0 ≤ ((compileMvPoly k q).map fun p ↦ (p.1 : ℝ) * p.2.density A).sum := by
  classical
  rw [sum_map_compileMvPoly_density_eq]
  refine div_nonneg (Finset.sum_nonneg fun g _ ↦ ?_) (by positivity)
  split_ifs with hg
  · exact mul_nonneg
      (hq _ _ fun j ↦ homDensityFin_pair_mem_bollobasRegion (auxSimpleGraph A j g))
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (sliceDensity_nonneg _ A g) _)
  · exact le_rfl

private theorem homDensityFin_top_auxSimpleGraph_productPinpointSet {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) [∀ i, NeZero (n i)]
    {g : Fin k → ZMod ((k + 1) ^ 2) × (∀ i : Fin k, ZMod (n i))}
    (hg : (pinpointSystemM k).HoldsIn
      (productPinpointSet fun j ↦ Finset.univ.filter fun h : ∀ i, ZMod (n i) ↦ h j = 0) g)
    (j : Fin k) (r : ℕ) :
    homDensityFin (⊤ : SimpleGraph (Fin r))
      (auxSimpleGraph
        (productPinpointSet fun j ↦ Finset.univ.filter fun h : ∀ i, ZMod (n i) ↦ h j = 0) j g) =
      homDensityFin (⊤ : SimpleGraph (Fin r)) (⊤ : SimpleGraph (ZMod (n j))) := by
  classical
  let H := ∀ i : Fin k, ZMod (n i)
  let D : Fin k → Finset H := fun i ↦ Finset.univ.filter fun h : H ↦ h i = 0
  let A := productPinpointSet D
  let Rest' := ∀ i : {i : Fin k // i ≠ j}, ZMod (n i.1)
  have hgM := (holdsIn_pinpointSystemM_productPinpointSet_iff (by omega) D g).mp hg
  have hgj0 : (g j).2 j = 0 := by simpa [D] using (hgM j).2
  have hmemB : ∀ z : ZMod ((k + 1) ^ 2) × H,
      z ∈ symVertexSet A j g ↔ z.1 = ((j.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2)) := fun z ↦ by
    rw [mem_symVertexSet_iff, holdsIn_symVertexSystem_snoc, and_iff_right hg,
      holdsIn_pinpointSystemSubst_productPinpointSet_snoc_iff hk D hg j z]
  let eB : ↥(symVertexSet A j g) ≃ ZMod (n j) × Rest' :=
    { toFun := fun u ↦ (u.1.2 j, fun i ↦ u.1.2 i.1)
      invFun := fun qr ↦ ⟨(((j.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2)),
        fun i ↦ if hij : i = j then hij ▸ qr.1 else qr.2 ⟨i, hij⟩), (hmemB _).mpr rfl⟩
      left_inv := fun ⟨⟨z1, z2⟩, hu⟩ ↦ by
        ext1; refine Prod.ext ((hmemB _).mp hu).symm ?_
        ext i; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      right_inv := fun ⟨q0, r0⟩ ↦ Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by simp [hi]) }
  have hadj : ∀ u v : ↥(symVertexSet A j g),
      (auxSimpleGraph A j g).Adj u v ↔ (eB u).1 ≠ (eB v).1 := fun u v ↦ by
    rw [auxSimpleGraph_adj]
    have hdiff : ∀ a b : ↥(symVertexSet A j g),
        g j + a.1 - b.1 ∈ A ↔ a.1.2 j = b.1.2 j := fun a b ↦ by
      have hf1 : (g j + a.1 - b.1).1 = ((j.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2)) := by
        change (g j).1 + a.1.1 - b.1.1 = _
        rw [(hgM j).1, (hmemB a.1).mp a.2, (hmemB b.1).mp b.2, add_sub_cancel_right]
      have hpair : g j + a.1 - b.1 =
          (((j.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2)), (g j).2 + a.1.2 - b.1.2) := Prod.ext hf1 rfl
      rw [hpair, coord_mk_mem_productPinpointSet D j]
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      change (g j).2 j + a.1.2 j - b.1.2 j = 0 ↔ a.1.2 j = b.1.2 j
      rw [hgj0, zero_add, sub_eq_zero]
    rw [hdiff u v, hdiff v u, eq_comm (a := v.1.2 j), and_self]; rfl
  let eHom : ((⊤ : SimpleGraph (Fin r)) →g auxSimpleGraph A j g) ≃
      (((⊤ : SimpleGraph (Fin r)) →g (⊤ : SimpleGraph (ZMod (n j)))) × (Fin r → Rest')) :=
    { toFun := fun φ ↦
        (⟨fun s ↦ (eB (φ s)).1, fun {a b} hab ↦ (hadj (φ a) (φ b)).mp (φ.map_rel hab)⟩,
         fun s ↦ (eB (φ s)).2)
      invFun := fun ψf ↦
        ⟨fun s ↦ eB.symm (ψf.1 s, ψf.2 s), fun {a b} hab ↦ by
          rw [hadj, eB.apply_symm_apply, eB.apply_symm_apply]; exact ψf.1.map_rel hab⟩
      left_inv := fun φ ↦ RelHom.ext fun s ↦ eB.symm_apply_apply (φ s)
      right_inv := fun ⟨ψ, f⟩ ↦ Prod.ext (by ext s; simp) (by ext s; simp) }
  rw [homDensityFin_def, homDensityFin_def, Nat.card_congr eHom, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Fin r → Rest'), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_congr eB, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul,
    mul_pow]
  have hR0 : ((Fintype.card Rest' : ℝ) ^ r) ≠ 0 :=
    pow_ne_zero r (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact mul_div_mul_right _ _ hR0

/-- **Backward Turán-subgroup realization of Section 2.2**: if `2 ≤ k` and `q(x*, y*) < 0` at a
Turán point `x* j = 1 - 1 / n j`, `y* j = 2 * (x* j) ^ 2 - x* j`, then on
`G = ZMod ((k + 1) ^ 2) × (∀ i : Fin k, ZMod (n i))` with
`A = productPinpointSet (fun j ↦ {h | h j = 0})`, the compiled density sum is strictly negative. -/
theorem sum_map_compileMvPoly_productPinpointSet_lt_zero {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) [∀ i, NeZero (n i)] (q : MvPolynomial (Fin k ⊕ Fin k) ℤ)
    (hq : MvPolynomial.eval
      (Sum.elim (fun j : Fin k ↦ 1 - 1 / (n j : ℝ))
        (fun j : Fin k ↦ 2 * (1 - 1 / (n j : ℝ)) ^ 2 - (1 - 1 / (n j : ℝ))))
      (q.map (Int.castRingHom ℝ)) < 0) :
    let A : Finset (ZMod ((k + 1) ^ 2) × (∀ i : Fin k, ZMod (n i))) :=
      productPinpointSet fun j ↦ Finset.univ.filter fun h : ∀ i, ZMod (n i) ↦ h j = 0
    ((compileMvPoly k q).map fun p ↦ (p.1 : ℝ) * p.2.density A).sum < 0 := by
  classical
  intro A; rw [sum_map_compileMvPoly_density_eq]
  have hG_pos : (0 : ℝ) < (Fintype.card (ZMod ((k + 1) ^ 2) × (∀ i, ZMod (n i))) : ℝ) ^ k := by
    have : NeZero ((k + 1) ^ 2) := ⟨by positivity⟩
    exact pow_pos (Nat.cast_pos.mpr Fintype.card_pos) k
  refine div_neg_of_neg_of_pos ?_ hG_pos
  let S_M := Finset.univ.filter fun g : Fin k → ZMod ((k + 1) ^ 2) × (∀ i, ZMod (n i)) ↦
    (pinpointSystemM k).HoldsIn A g
  rw [← Finset.sum_filter]
  have hS_ne : S_M.Nonempty := by
    let g₀ : Fin k → ZMod ((k + 1) ^ 2) × (∀ i, ZMod (n i)) :=
      fun j ↦ (((j.1 + 1 : ℕ) : ZMod ((k + 1) ^ 2)), 0)
    refine ⟨g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact (holdsIn_pinpointSystemM_productPinpointSet_iff (by omega) _ g₀).mpr
      fun j ↦ ⟨rfl, by simp [g₀]⟩
  refine Finset.sum_neg (fun g hgS ↦ ?_) hS_ne
  have hg : (pinpointSystemM k).HoldsIn A g := (Finset.mem_filter.mp hgS).2
  have hx : (fun j : Fin k ↦ homDensityFin (⊤ : SimpleGraph (Fin 2)) (auxSimpleGraph A j g)) =
      fun j ↦ 1 - 1 / (n j : ℝ) := funext fun j ↦
    (homDensityFin_top_auxSimpleGraph_productPinpointSet hk n hg j 2).trans
      (homDensityFin_top_fin_two_top_zmod (n j))
  have hy : (fun j : Fin k ↦ homDensityFin (⊤ : SimpleGraph (Fin 3)) (auxSimpleGraph A j g)) =
      fun j ↦ 2 * (1 - 1 / (n j : ℝ)) ^ 2 - (1 - 1 / (n j : ℝ)) := funext fun j ↦ by
    have hn1 : 1 ≤ n j := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (n j))
    have hn_pos : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast hn1
    have hIcc : 1 - 1 / (n j : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hn1) hn_pos.le),
        by linarith [show 0 ≤ 1 / (n j : ℝ) by positivity]⟩
    exact (homDensityFin_top_auxSimpleGraph_productPinpointSet hk n hg j 3).trans <|
      (homDensityFin_top_fin_three_top_zmod (n j)).trans <|
        (bollobasTriangleBound_eq_two_mul_sq_sub_iff hIcc).mpr (Or.inr ⟨n j, hn1, rfl⟩)
  rw [hx, hy]
  exact mul_neg_of_neg_of_pos hq (Finset.prod_pos fun j _ ↦
    pow_pos (sliceDensity_symVertexSystem_pos hg j) _)

/-- Packaging corollary in `Type 0`: if `2 ≤ k`, `∀ j, 1 ≤ n j`, and `q(x*, y*) < 0` at the
corresponding Turán point, then there exist a finite abelian group `G : Type` and `A : Finset G`
at which the compiled density sum is strictly negative. -/
theorem exists_sum_map_compileMvPoly_density_lt_zero {k : ℕ} (hk : 2 ≤ k) {n : Fin k → ℕ}
    (hn : ∀ j, 1 ≤ n j) (q : MvPolynomial (Fin k ⊕ Fin k) ℤ)
    (hq : MvPolynomial.eval
      (Sum.elim (fun j : Fin k ↦ 1 - 1 / (n j : ℝ))
        (fun j : Fin k ↦ 2 * (1 - 1 / (n j : ℝ)) ^ 2 - (1 - 1 / (n j : ℝ))))
      (q.map (Int.castRingHom ℝ)) < 0) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (A : Finset G),
      ((compileMvPoly k q).map fun p ↦ (p.1 : ℝ) * p.2.density A).sum < 0 := by
  have hnez : ∀ i, NeZero (n i) := fun i ↦ ⟨by have := hn i; omega⟩
  have : NeZero ((k + 1) ^ 2) := ⟨by positivity⟩
  exact ⟨ZMod ((k + 1) ^ 2) × (∀ i : Fin k, ZMod (n i)), inferInstance, inferInstance,
    productPinpointSet fun j ↦ Finset.univ.filter fun h : ∀ i, ZMod (n i) ↦ h j = 0,
    sum_map_compileMvPoly_productPinpointSet_lt_zero hk n q hq⟩

end Reduction

end SignedLinearFormSystem

/-- Bollobás's optimal edge-triangle inequality (`\label{eq:Bollobas}`, Section 2.1) for finite
simple graphs `G`. -/
theorem bollobasTriangleBound_le_homDensityFin_top_fin_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    bollobasTriangleBound (homDensityFin (⊤ : SimpleGraph (Fin 2)) G) ≤
      homDensityFin (⊤ : SimpleGraph (Fin 3)) G :=
  DenseGraphLimits.bollobasTriangleBound_le_homDensityFin_top_fin_three G

/-- Every finite simple graph `G` has edge-triangle homomorphism density pair in the Bollobás
region `bollobasRegion` (`\label{eq:R_for_tLA}`, Section 2.1). -/
theorem homDensityFin_pair_mem_bollobasRegion {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (homDensityFin (⊤ : SimpleGraph (Fin 2)) G, homDensityFin (⊤ : SimpleGraph (Fin 3)) G) ∈
      bollobasRegion :=
  DenseGraphLimits.homDensityFin_pair_mem_bollobasRegion G

/-- Goodman's theorem (`main.tex` line 159, Section 1): for every finite simple graph `G`,
`0 ≤ t(K_3, G) - 2 t(K_2, G) ^ 2 + t(K_2, G)`. -/
theorem goodman_homDensityFin_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ homDensityFin (⊤ : SimpleGraph (Fin 3)) G -
      2 * homDensityFin (⊤ : SimpleGraph (Fin 2)) G ^ 2 +
      homDensityFin (⊤ : SimpleGraph (Fin 2)) G := by
  have hmem := homDensityFin_pair_mem_bollobasRegion G
  rw [mem_bollobasRegion_iff] at hmem
  have hgood := two_mul_sq_sub_le_bollobasTriangleBound hmem.1
  linarith [hmem.2.2]

end Papers.arxiv_2505_07378

end
