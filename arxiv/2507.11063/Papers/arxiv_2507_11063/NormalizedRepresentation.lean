module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gwen Maudet, Grégoire Danoy, "A Distance
   Metric for Mixed Integer Programming Instances", arXiv:2507.11063 (v1),
   https://arxiv.org/abs/2507.11063v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.ArensEells
public import Papers.arxiv_2507_11063.MILPFormulation

/-!
# Normalized Representation of MILP Instances

This module formalizes the size-normalized representation `\eqref{MILP_compact}` of mixed-integer
linear programming (MILP) constraints and instances introduced in Section 3.3 of Gwen Maudet and
Grégoire Danoy, *A Distance Metric for Mixed Integer Programming Instances* (`arXiv:2507.11063v1`),
on top of the canonical finitely supported probability measure carrier
`OptimalTransport.FiniteProbMeasure`.

## Main declarations

- `Papers.arxiv_2507_11063.NormConstraint`: normalized representation
  $((p_c(\hat{w}, \hat{v}, i))_{(\hat{w}, \hat{v})}, t(b_i))$ of a linear constraint in
  `OptimalTransport.FiniteProbMeasure WeightVarPair × RhsClass`.
- `Papers.arxiv_2507_11063.NormMILPInstance`: normalized MILP instance `\eqref{MILP_compact}`
  consisting of the normalized objective distribution `objDist` and the normalized distribution
  `constraintDist` over structurally unique constraints $\mathbb{M}(\mathbf{P})$.
- `Papers.arxiv_2507_11063.uniformFinsetMeasure`: uniform finitely supported probability
  measure on a nonempty finite set, with exact pushforward mass formula.
- `Papers.arxiv_2507_11063.MILPConstraint.normalize`,
  `Papers.arxiv_2507_11063.MILPObjective.normalize`,
  `Papers.arxiv_2507_11063.MILPInstance.normalize`: normalization maps from raw MILP
  formulations `\eqref{MILP_def}` to `\eqref{MILP_compact}`, together with exact proportion
  formulas $p_c(\hat{w}, \hat{v}, i) = n(\hat{w}, \hat{v}, i) / n_i$ and
  $p_{\mathbf{P}}(\mathbf{P}, c_i) = m_i / m$.
- `Papers.arxiv_2507_11063.MILPConstraint.normalize_replicateVars`,
  `Papers.arxiv_2507_11063.MILPInstance.normalize_replicateConstraints`: invariance of the
  normalized representation under uniform replication of variables within a constraint and of
  constraints within an instance (Section 3.4(i)–(ii)).

## Source correspondence

- `main.tex` (`arXiv:2507.11063v1`):
  - Section 3.3 (`\eqref{MILP_compact}`, Table 1, lines 240–288): `NormConstraint`,
    `NormMILPInstance`, `MILPConstraint.normalize`, `MILPObjective.normalize`,
    `MILPInstance.normalize`.
  - Section 3.4(i)–(ii) (lines 293–295): `MILPConstraint.normalize_replicateVars`,
    `MILPInstance.normalize_replicateConstraints`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2507_11063

/-! ### 1. Normalized Constraint and Instance Structures (`\eqref{MILP_compact}`) -/

/-- Normalized representation of a single MILP constraint, consisting of its probability
distribution $(p_c(\hat{w}, \hat{v}, i))_{(\hat{w}, \hat{v})}$ over weight-variable feature pairs
and its discretized right-hand side class $t(b_i) \in \mathcal{C}(b)$. -/
@[ext]
structure NormConstraint where
  /-- Probability distribution of classified weight-variable pairs $(\hat{w}, \hat{v})$ in the
  constraint. -/
  pairDist : OptimalTransport.FiniteProbMeasure WeightVarPair
  /-- Discretized class $t(b_i)$ of the constraint's right-hand side. -/
  rhsClass : RhsClass

/-- Classical decidable equality on normalized constraints `NormConstraint`. -/
noncomputable instance NormConstraint.instDecidableEq : DecidableEq NormConstraint :=
  Classical.typeDecidableEq _

/-- Normalized representation `\eqref{MILP_compact}` of a MILP instance $\mathbf{P}$, storing
the normalized objective weight-variable distribution $p_c(\cdot, \cdot, 0)$ and the empirical
probability distribution $(p_{\mathbf{P}}(\mathbf{P}, c_i))_{i \in \mathbb{M}(\mathbf{P})}$ over
structurally unique normalized constraints. -/
@[ext]
structure NormMILPInstance where
  /-- Normalized distribution of classified weight-variable pairs in the objective $c_0$. -/
  objDist : OptimalTransport.FiniteProbMeasure WeightVarPair
  /-- Probability distribution over structurally unique normalized constraints
  $\mathbb{M}(\mathbf{P})$. -/
  constraintDist : OptimalTransport.FiniteProbMeasure NormConstraint

namespace NormMILPInstance

/-- The objective function $c_0(\mathbf{P})$ viewed as a normalized constraint with canonical
right-hand side class `RhsClass.zero` (so right-hand side differences vanish when comparing two
objectives via `constraintDist`). -/
def objNormConstraint (P : NormMILPInstance) : NormConstraint where
  pairDist := P.objDist
  rhsClass := .zero

/-- Definitional equation for `NormMILPInstance.objNormConstraint`. -/
theorem objNormConstraint_def (P : NormMILPInstance) :
    P.objNormConstraint = ⟨P.objDist, .zero⟩ := by
  unfold objNormConstraint; rfl

/-- The finite set $\mathbb{M}(\mathbf{P})$ of structurally unique normalized constraints in
`P`. -/
def uniqueConstraints (P : NormMILPInstance) : Finset NormConstraint :=
  P.constraintDist.support

/-- The proportional occurrence $p_{\mathbf{P}}(\mathbf{P}, c) = m_c / m$ of normalized
constraint `c` in `P`. -/
def constraintProp (P : NormMILPInstance) (c : NormConstraint) : ℝ :=
  P.constraintDist.toFun c

/-- The proportions of all structurally unique normalized constraints sum to `1`. -/
theorem sum_constraintProp_eq_one (P : NormMILPInstance) :
    ∑ c ∈ P.uniqueConstraints, P.constraintProp c = 1 :=
  P.constraintDist.sum_support_eq_one

end NormMILPInstance

/-! ### 2. Uniform Finite Distributions and Pushforward Proportions -/

/-- The uniform finitely supported probability measure on a nonempty finite set `s : Finset α`,
assigning mass `|s|⁻¹` to each element of `s`. -/
noncomputable def uniformFinsetMeasure {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    OptimalTransport.FiniteProbMeasure α where
  toFun := ∑ x ∈ s, Finsupp.single x ((s.card : ℝ)⁻¹)
  nonneg x := by
    classical
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun y _ ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact inv_nonneg.2 (Nat.cast_nonneg _)
    · exact le_rfl
  sum_eq_one := by
    classical
    have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hs)
    rw [← Finsupp.sum_finsetSum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    simp [Finsupp.sum_single_index, mul_inv_cancel₀ hcard]

/-- Pointwise evaluation of `uniformFinsetMeasure s hs`. -/
theorem uniformFinsetMeasure_apply {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty)
    (x : α) :
    (uniformFinsetMeasure s hs).toFun x = if x ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  unfold uniformFinsetMeasure
  rw [Finsupp.finsetSum_apply]
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx, Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · intro hns
      exact absurd hx hns
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
    simp [hyx]

/-- Pushforward of `uniformFinsetMeasure s hs` along `f : α → β` assigns to each `y : β` the
exact empirical proportion `|{x ∈ s | f x = y}| / |s|`. -/
theorem uniformFinsetMeasure_map_apply {α β : Type*} [DecidableEq β] (s : Finset α)
    (hs : s.Nonempty) (f : α → β) (y : β) :
    ((uniformFinsetMeasure s hs).map f).toFun y =
      ((s.filter (fun x ↦ f x = y)).card : ℝ) / (s.card : ℝ) := by
  classical
  rw [OptimalTransport.FiniteProbMeasure.map_toFun, Finsupp.mapDomain, Finsupp.sum]
  have hsupp : (uniformFinsetMeasure s hs).toFun.support = s := by
    ext x
    simp only [Finsupp.mem_support_iff, uniformFinsetMeasure_apply]
    have hinv : (s.card : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hs))
    by_cases hx : x ∈ s <;> simp [hx, hinv]
  rw [hsupp, Finsupp.finsetSum_apply]
  simp_rw [uniformFinsetMeasure_apply, Finsupp.single_apply]
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [ite_eq_left hx]
  by_cases hfx : f x = y <;> simp [hfx, div_eq_mul_inv]

/-- Support of the pushforward of `uniformFinsetMeasure s hs` along `f` is `s.image f`. -/
theorem uniformFinsetMeasure_map_support {α β : Type*} [DecidableEq β] (s : Finset α)
    (hs : s.Nonempty) (f : α → β) :
    ((uniformFinsetMeasure s hs).map f).support = s.image f := by
  ext y
  rw [OptimalTransport.FiniteProbMeasure.mem_support_iff, uniformFinsetMeasure_map_apply,
    Finset.mem_image]
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 hs)
  rw [div_ne_zero_iff]
  simp only [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_forall,
    not_not, hcard.ne', ne_eq, not_false_eq_true, and_true]
  exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x, hx, hfx⟩, fun ⟨x, hx, hfx⟩ ↦ ⟨x, hx, hfx⟩⟩

/-! ### 3. Normalization of Constraints, Objectives, and MILP Instances -/

/-- Feature pair `(t(w_j), t(v^j))` assigned to variable `j` with weight `w j`. -/
noncomputable def featurePair {n : ℕ} (varClass : Fin n → VarClass) (weight : Fin n → ℝ)
    (j : Fin n) : WeightVarPair :=
  (classifyWeight (weight j), varClass j)

/-- Definitional equation for `featurePair`. -/
@[simp]
theorem featurePair_def {n : ℕ} (varClass : Fin n → VarClass) (weight : Fin n → ℝ)
    (j : Fin n) :
    featurePair varClass weight j = (classifyWeight (weight j), varClass j) := by
  unfold featurePair; rfl

/-- Number $n(\hat{w}, \hat{v}, i)$ of active variables in `supp` having classified
weight-variable pair `p = (\hat{w}, \hat{v})`. -/
noncomputable def pairCount {n : ℕ} (varClass : Fin n → VarClass) (supp : Finset (Fin n))
    (weight : Fin n → ℝ) (p : WeightVarPair) : ℕ := by
  classical
  exact (supp.filter (fun j ↦ featurePair varClass weight j = p)).card

/-- Proportion $p_c(\hat{w}, \hat{v}, i) = n(\hat{w}, \hat{v}, i) / n_i$ of weight-variable
pair `p` within a nonempty variable support `supp`. -/
noncomputable def pairProp {n : ℕ} (varClass : Fin n → VarClass) (supp : Finset (Fin n))
    (weight : Fin n → ℝ) (p : WeightVarPair) : ℝ :=
  (pairCount varClass supp weight p : ℝ) / (supp.card : ℝ)

/-- Definitional equation for `pairCount`. -/
theorem pairCount_def {n : ℕ} (varClass : Fin n → VarClass) (supp : Finset (Fin n))
    (weight : Fin n → ℝ) (p : WeightVarPair) :
    pairCount varClass supp weight p =
      by classical exact (supp.filter (fun j ↦ featurePair varClass weight j = p)).card := by
  unfold pairCount; rfl

/-- Definitional equation for `pairProp`. -/
theorem pairProp_def {n : ℕ} (varClass : Fin n → VarClass) (supp : Finset (Fin n))
    (weight : Fin n → ℝ) (p : WeightVarPair) :
    pairProp varClass supp weight p =
      (pairCount varClass supp weight p : ℝ) / (supp.card : ℝ) := by
  unfold pairProp; rfl

namespace MILPConstraint

/-- Normalized constraint representation `c.normalize varClass : NormConstraint` associated to a
raw MILP constraint `c` and variable classification `varClass`. -/
noncomputable def normalize {n : ℕ} (c : MILPConstraint n) (varClass : Fin n → VarClass) :
    NormConstraint where
  pairDist :=
    (uniformFinsetMeasure c.support c.support_nonempty).map (featurePair varClass c.weight)
  rhsClass := classifyRhs c.rhs

/-- Pointwise mass formula $p_c(\hat{w}, \hat{v}, i) = n(\hat{w}, \hat{v}, i) / n_i$ for
`c.normalize varClass`. -/
theorem normalize_pairDist_apply {n : ℕ} (c : MILPConstraint n) (varClass : Fin n → VarClass)
    (p : WeightVarPair) :
    (c.normalize varClass).pairDist.toFun p = pairProp varClass c.support c.weight p := by
  classical
  unfold normalize pairProp pairCount
  simpa using uniformFinsetMeasure_map_apply c.support c.support_nonempty
    (featurePair varClass c.weight) p

/-- Right-hand side class of `c.normalize varClass` equals `classifyRhs c.rhs`. -/
@[simp]
theorem normalize_rhsClass {n : ℕ} (c : MILPConstraint n) (varClass : Fin n → VarClass) :
    (c.normalize varClass).rhsClass = classifyRhs c.rhs := by
  unfold normalize; rfl

end MILPConstraint

namespace MILPObjective

/-- Normalized objective weight-variable pair distribution `obj.normalize varClass`. -/
noncomputable def normalize {n : ℕ} (obj : MILPObjective n) (varClass : Fin n → VarClass) :
    OptimalTransport.FiniteProbMeasure WeightVarPair :=
  (uniformFinsetMeasure obj.support obj.support_nonempty).map (featurePair varClass obj.weight)

/-- Pointwise mass formula $p_c(\hat{w}, \hat{v}, 0) = n(\hat{w}, \hat{v}, 0) / n_0$ for
`obj.normalize varClass`. -/
theorem normalize_apply {n : ℕ} (obj : MILPObjective n) (varClass : Fin n → VarClass)
    (p : WeightVarPair) :
    (obj.normalize varClass).toFun p = pairProp varClass obj.support obj.weight p := by
  classical
  unfold normalize pairProp pairCount
  simpa using uniformFinsetMeasure_map_apply obj.support obj.support_nonempty
    (featurePair varClass obj.weight) p

end MILPObjective

namespace MILPInstance

/-- Normalized representation `P.normalize : NormMILPInstance` (`\eqref{MILP_compact}`) of a raw
MILP instance `P`. -/
noncomputable def normalize (P : MILPInstance) : NormMILPInstance :=
  have : Nonempty (Fin P.numConstraints) := ⟨⟨0, P.numConstraints_pos⟩⟩
  { objDist := P.objective.normalize P.varClass
    constraintDist :=
      (uniformFinsetMeasure (Finset.univ : Finset (Fin P.numConstraints)) Finset.univ_nonempty).map
        (fun i ↦ (P.constraints i).normalize P.varClass) }

/-- The normalized objective distribution of `P.normalize` equals
`P.objective.normalize P.varClass`. -/
@[simp]
theorem normalize_objDist (P : MILPInstance) :
    P.normalize.objDist = P.objective.normalize P.varClass := by
  unfold normalize; rfl

/-- Exact empirical proportion formula $p_{\mathbf{P}}(\mathbf{P}, c) = m_c / m$ for each
normalized constraint `c` in `P.normalize`. -/
theorem normalize_constraintProp_eq [DecidableEq NormConstraint] (P : MILPInstance)
    (c : NormConstraint) :
    P.normalize.constraintProp c =
      (((Finset.univ : Finset (Fin P.numConstraints)).filter
        (fun i ↦ (P.constraints i).normalize P.varClass = c)).card : ℝ) /
        (P.numConstraints : ℝ) := by
  have : Nonempty (Fin P.numConstraints) := ⟨⟨0, P.numConstraints_pos⟩⟩
  unfold NormMILPInstance.constraintProp normalize
  simpa using uniformFinsetMeasure_map_apply (Finset.univ : Finset (Fin P.numConstraints))
    Finset.univ_nonempty (fun i ↦ (P.constraints i).normalize P.varClass) c

/-- The unique constraint set $\mathbb{M}(\mathbf{P})$ of `P.normalize` equals the image of
`{0, ..., m - 1}` under constraint normalization. -/
theorem normalize_uniqueConstraints_eq [DecidableEq NormConstraint] (P : MILPInstance) :
    P.normalize.uniqueConstraints =
      (Finset.univ : Finset (Fin P.numConstraints)).image
        (fun i ↦ (P.constraints i).normalize P.varClass) := by
  have : Nonempty (Fin P.numConstraints) := ⟨⟨0, P.numConstraints_pos⟩⟩
  unfold NormMILPInstance.uniqueConstraints normalize
  exact uniformFinsetMeasure_map_support (Finset.univ : Finset (Fin P.numConstraints))
    Finset.univ_nonempty (fun i ↦ (P.constraints i).normalize P.varClass)

end MILPInstance

/-! ### 4. Scale-Invariance Under Variable and Constraint Replication (Section 3.4(i)–(ii)) -/

/-- Replicate each variable of an `n`-variable MILP constraint `k` times (`0 < k`), producing a
constraint on `n * k` variables with the same proportional weight-variable pair distribution. -/
def MILPConstraint.replicateVars {n : ℕ} (c : MILPConstraint n) (k : ℕ) (hk : 0 < k) :
    MILPConstraint (n * k) where
  support := (c.support ×ˢ (Finset.univ : Finset (Fin k))).image (fun p ↦ finProdFinEquiv p)
  support_nonempty := by
    obtain ⟨j, hj⟩ := c.support_nonempty
    exact ⟨finProdFinEquiv (j, ⟨0, hk⟩),
      Finset.mem_image.2 ⟨(j, ⟨0, hk⟩), Finset.mem_product.2 ⟨hj, Finset.mem_univ _⟩, rfl⟩⟩
  weight idx := c.weight (finProdFinEquiv.symm idx).1
  weight_ne_zero idx hidx := by
    rcases Finset.mem_image.1 hidx with ⟨⟨j, r⟩, hjr, rfl⟩
    simp only [Equiv.symm_apply_apply]
    exact c.weight_ne_zero j (Finset.mem_product.1 hjr).1
  rhs := c.rhs

/-- Section 3.4(i): replicating every variable of a constraint `k` times (`0 < k`) preserves its
normalized representation. -/
theorem MILPConstraint.normalize_replicateVars {n : ℕ} (c : MILPConstraint n)
    (varClass : Fin n → VarClass) (k : ℕ) (hk : 0 < k) :
    (c.replicateVars k hk).normalize (fun idx ↦ varClass (finProdFinEquiv.symm idx).1) =
      c.normalize varClass := by
  classical
  ext p
  · rw [normalize_pairDist_apply, normalize_pairDist_apply]
    unfold pairProp pairCount MILPConstraint.replicateVars featurePair
    have hcard_supp :
        ((c.support ×ˢ (Finset.univ : Finset (Fin k))).image finProdFinEquiv).card =
          c.support.card * k := by
      rw [Finset.card_image_of_injective _ finProdFinEquiv.injective, Finset.card_product,
        Finset.card_univ, Fintype.card_fin]
    have hfilter_eq :
        ((c.support ×ˢ (Finset.univ : Finset (Fin k))).image finProdFinEquiv).filter
            (fun idx ↦ (classifyWeight (c.weight (finProdFinEquiv.symm idx).1),
              varClass (finProdFinEquiv.symm idx).1) = p) =
          ((c.support.filter (fun j ↦ (classifyWeight (c.weight j), varClass j) = p)) ×ˢ
            (Finset.univ : Finset (Fin k))).image finProdFinEquiv := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        and_true]
      constructor
      · rintro ⟨⟨⟨j, r⟩, hj, rfl⟩, hp⟩
        simp only [Equiv.symm_apply_apply] at hp
        exact ⟨⟨j, r⟩, ⟨hj, hp⟩, rfl⟩
      · rintro ⟨⟨j, r⟩, ⟨hj, hp⟩, rfl⟩
        simp only [Equiv.symm_apply_apply]
        exact ⟨⟨⟨j, r⟩, hj, rfl⟩, hp⟩
    have hcard_filt :
        (((c.support ×ˢ (Finset.univ : Finset (Fin k))).image finProdFinEquiv).filter
            (fun idx ↦ (classifyWeight (c.weight (finProdFinEquiv.symm idx).1),
              varClass (finProdFinEquiv.symm idx).1) = p)).card =
          (c.support.filter (fun j ↦ (classifyWeight (c.weight j), varClass j) = p)).card * k := by
      rw [hfilter_eq, Finset.card_image_of_injective _ finProdFinEquiv.injective,
        Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hcard_filt, hcard_supp, Nat.cast_mul, Nat.cast_mul]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    exact mul_div_mul_right _ _ hk_ne
  · simp [MILPConstraint.replicateVars]

/-- Replicate each constraint of a MILP instance `P` `k` times (`0 < k`), producing an instance
with `P.numConstraints * k` constraints and the same normalized representation. -/
def MILPInstance.replicateConstraints (P : MILPInstance) (k : ℕ) (hk : 0 < k) : MILPInstance where
  numVars := P.numVars
  varClass := P.varClass
  objective := P.objective
  numConstraints := P.numConstraints * k
  numConstraints_pos := Nat.mul_pos P.numConstraints_pos hk
  constraints idx := P.constraints (finProdFinEquiv.symm idx).1

/-- Section 3.4(ii): replicating every constraint of a MILP instance `k` times (`0 < k`) preserves
its normalized representation `\eqref{MILP_compact}`. -/
theorem MILPInstance.normalize_replicateConstraints (P : MILPInstance) (k : ℕ) (hk : 0 < k) :
    (P.replicateConstraints k hk).normalize = P.normalize := by
  classical
  ext c
  · rfl
  · rw [← NormMILPInstance.constraintProp, ← NormMILPInstance.constraintProp,
      normalize_constraintProp_eq, normalize_constraintProp_eq]
    unfold MILPInstance.replicateConstraints
    have hbij :
        ((Finset.univ : Finset (Fin (P.numConstraints * k))).filter
          (fun idx ↦
            (P.constraints (finProdFinEquiv.symm idx).1).normalize P.varClass = c)).card =
        (((Finset.univ : Finset (Fin P.numConstraints)).filter
          (fun i ↦ (P.constraints i).normalize P.varClass = c)) ×ˢ
            (Finset.univ : Finset (Fin k))).card := by
      refine Finset.card_bij (fun idx _ ↦ finProdFinEquiv.symm idx) ?_ ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
        exact hidx
      · intro idx₁ _ idx₂ _ h
        exact finProdFinEquiv.symm.injective h
      · intro ⟨i, r⟩ hir
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true,
          true_and] at hir
        refine ⟨finProdFinEquiv (i, r), ?_, finProdFinEquiv.symm_apply_apply (i, r)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        exact hir
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    exact mul_div_mul_right _ _ hk_ne

end Papers.arxiv_2507_11063
