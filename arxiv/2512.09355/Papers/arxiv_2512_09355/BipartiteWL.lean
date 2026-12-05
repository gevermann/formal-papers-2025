module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Zhou, Yicheng Wang, Pan Li,
   "Branching Strategies Based on Subgraph GNNs: A Study on Theoretical Promise versus Practical
   Reality", arXiv:2512.09355 (v1), https://arxiv.org/abs/2512.09355. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09355.ArchitectureDefs

/-!
# Bipartite 1-WL Color Refinement and Anchored Stabilization

This module develops unanchored and variable-anchored weighted bipartite Weisfeiler–Leman (1-WL)
colorings for MILP instances represented via `ArchitectureDefs`:

1. **Unanchored bipartite 1-WL**: `BipartiteColor`, `bipartiteNodeColor`, `bipartiteConsColor`,
   `bipartiteVarColor`, `bipartiteColorTrunc`, `bipartiteConsMultiset`, `bipartiteVarMultiset`.
2. **Variable-anchored bipartite 1-WL**: `AnchoredBipartiteColor`, `anchoredNodeColor`,
   `anchoredConsColor`, `anchoredVarColor`, `forgetAnchorColor`, `anchoredColorTrunc`,
   `isAnchorColorAtZero`, `anchoredConsMultiset`, `anchoredVarMultiset`.
3. **Pigeonhole stabilization and branch-LP projection**: `pairBipartiteColor_stable_of_le`,
   `bipartiteNodeColor_stable_of_le`, `anchoredVarColor_anchor_eq_of_multiset_eq`, and
   `bipartiteMultiset_upBranchLP_eq_of_anchored_eq` /
   `bipartiteMultiset_downBranchLP_eq_of_anchored_eq`.

## Source correspondence

Supports the proofs of `thm:obj` (`main.tex:357-363`), `thm:sol` (`main.tex:365-374`),
repaired `lemma:bridging` (`main.tex:331-353`), and `thm:main` (`main.tex:321-327`).
-/

public section

namespace Papers.arxiv_2512_09355

/-! ### Unanchored Bipartite 1-WL Colorings -/

/-- Recursive color universe for unanchored weighted bipartite 1-WL refinement. -/
@[expose] def BipartiteColor : ℕ → Type
  | 0 => (Fin 1 → ℝ) ⊕ (Fin 6 → ℝ)
  | p + 1 => BipartiteColor p × Multiset (BipartiteColor p × ℝ)

/-- Decidable equality on `BipartiteColor p`. -/
noncomputable scoped instance instDecidableEqBipartiteColor (p : ℕ) :
    DecidableEq (BipartiteColor p) :=
  Classical.typeDecidableEq _

/-- Canonical predecessor projection `BipartiteColor (p + 1) → BipartiteColor p`. -/
def bipartiteColorPrev (p : ℕ) : BipartiteColor (p + 1) → BipartiteColor p
  | (c, _) => c

@[simp, grind =]
lemma bipartiteColorPrev_mk (p : ℕ) (c : BipartiteColor p)
    (m : Multiset (BipartiteColor p × ℝ)) :
    bipartiteColorPrev p (c, m) = c := by
  unfold bipartiteColorPrev; rfl

/-- Unanchored bipartite 1-WL color of node `v : Fin m ⊕ Fin n` at round `p`. -/
noncomputable def bipartiteNodeColor {m n : ℕ} (P : StandardMILP m n) :
    (p : ℕ) → Fin m ⊕ Fin n → BipartiteColor p
  | 0, .inl i => Sum.inl (consFeatureVec P i)
  | 0, .inr j => Sum.inr (varFeatureVec P j)
  | p + 1, .inl i =>
    (bipartiteNodeColor P p (.inl i),
      (P.varNeighbors i).val.map fun j ↦ (bipartiteNodeColor P p (.inr j), P.A i j))
  | p + 1, .inr j =>
    (bipartiteNodeColor P p (.inr j),
      (P.consNeighbors j).val.map fun i ↦ (bipartiteNodeColor P p (.inl i), P.A i j))

/-- Unanchored bipartite 1-WL color of constraint node `i : Fin m` at round `p`. -/
noncomputable def bipartiteConsColor {m n : ℕ} (P : StandardMILP m n) (p : ℕ) (i : Fin m) :
    BipartiteColor p :=
  bipartiteNodeColor P p (.inl i)

/-- Unanchored bipartite 1-WL color of variable node `j : Fin n` at round `p`. -/
noncomputable def bipartiteVarColor {m n : ℕ} (P : StandardMILP m n) (p : ℕ) (j : Fin n) :
    BipartiteColor p :=
  bipartiteNodeColor P p (.inr j)

@[simp, grind =]
lemma bipartiteConsColor_zero {m n : ℕ} (P : StandardMILP m n) (i : Fin m) :
    bipartiteConsColor P 0 i = Sum.inl (consFeatureVec P i) := by
  unfold bipartiteConsColor bipartiteNodeColor; rfl

@[simp, grind =]
lemma bipartiteVarColor_zero {m n : ℕ} (P : StandardMILP m n) (j : Fin n) :
    bipartiteVarColor P 0 j = Sum.inr (varFeatureVec P j) := by
  unfold bipartiteVarColor bipartiteNodeColor; rfl

@[simp, grind =]
lemma bipartiteConsColor_succ {m n : ℕ} (P : StandardMILP m n) (p : ℕ) (i : Fin m) :
    bipartiteConsColor P (p + 1) i =
      (bipartiteConsColor P p i,
        (P.varNeighbors i).val.map fun j ↦ (bipartiteVarColor P p j, P.A i j)) := by
  unfold bipartiteConsColor bipartiteVarColor
  rw [bipartiteNodeColor.eq_3]

@[simp, grind =]
lemma bipartiteVarColor_succ {m n : ℕ} (P : StandardMILP m n) (p : ℕ) (j : Fin n) :
    bipartiteVarColor P (p + 1) j =
      (bipartiteVarColor P p j,
        (P.consNeighbors j).val.map fun i ↦ (bipartiteConsColor P p i, P.A i j)) := by
  unfold bipartiteConsColor bipartiteVarColor
  rw [bipartiteNodeColor.eq_4]

lemma bipartiteColorPrev_cons {m n : ℕ} (P : StandardMILP m n) (p : ℕ) (i : Fin m) :
    bipartiteColorPrev p (bipartiteConsColor P (p + 1) i) = bipartiteConsColor P p i := by
  simp

lemma bipartiteColorPrev_var {m n : ℕ} (P : StandardMILP m n) (p : ℕ) (j : Fin n) :
    bipartiteColorPrev p (bipartiteVarColor P (p + 1) j) = bipartiteVarColor P p j := by
  simp

lemma bipartiteConsColor_ne_bipartiteVarColor {m₁ n₁ m₂ n₂ : ℕ}
    (P₁ : StandardMILP m₁ n₁) (P₂ : StandardMILP m₂ n₂) (p : ℕ) (i : Fin m₁) (j : Fin n₂) :
    bipartiteConsColor P₁ p i ≠ bipartiteVarColor P₂ p j := by
  induction p with
  | zero =>
    rw [bipartiteConsColor_zero, bipartiteVarColor_zero]
    exact Sum.inl_ne_inr
  | succ p ih =>
    intro h
    have hprev := congrArg (bipartiteColorPrev p) h
    rw [bipartiteColorPrev_cons, bipartiteColorPrev_var] at hprev
    exact ih hprev

/-- Truncate an unanchored bipartite 1-WL color from round `p` to an earlier round `q ≤ p`. -/
def bipartiteColorTrunc : {q p : ℕ} → q ≤ p → BipartiteColor p → BipartiteColor q
  | _q, 0, h, c => Nat.le_zero.mp h ▸ c
  | q, p + 1, h, c =>
    if hqp : q = p + 1 then hqp ▸ c
    else bipartiteColorTrunc (Nat.lt_succ_iff.mp (lt_of_le_of_ne h hqp)) (bipartiteColorPrev p c)

lemma bipartiteColorTrunc_refl (p : ℕ) (c : BipartiteColor p) :
    bipartiteColorTrunc le_rfl c = c := by
  cases p with
  | zero => rfl
  | succ p =>
    rw [bipartiteColorTrunc]
    exact dite_eq_left rfl

lemma bipartiteColorTrunc_succ {q p : ℕ} (h : q ≤ p) (c : BipartiteColor (p + 1)) :
    bipartiteColorTrunc (Nat.le_succ_of_le h) c =
      bipartiteColorTrunc h (bipartiteColorPrev p c) := by
  rw [bipartiteColorTrunc]
  exact dite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le h))

lemma bipartiteColorTrunc_cons {q p : ℕ} (h : q ≤ p) {m n : ℕ} (P : StandardMILP m n)
    (i : Fin m) :
    bipartiteColorTrunc h (bipartiteConsColor P p i) = bipartiteConsColor P q i := by
  induction p with
  | zero =>
    obtain rfl : q = 0 := Nat.le_zero.mp h
    exact bipartiteColorTrunc_refl 0 _
  | succ p ih =>
    by_cases hqp : q = p + 1
    · subst hqp; exact bipartiteColorTrunc_refl _ _
    · have hle : q ≤ p := Nat.lt_succ_iff.mp (lt_of_le_of_ne h hqp)
      change bipartiteColorTrunc (Nat.le_succ_of_le hle) (bipartiteConsColor P (p + 1) i) = _
      rw [bipartiteColorTrunc_succ hle, bipartiteColorPrev_cons]
      exact ih hle

lemma bipartiteColorTrunc_var {q p : ℕ} (h : q ≤ p) {m n : ℕ} (P : StandardMILP m n)
    (j : Fin n) :
    bipartiteColorTrunc h (bipartiteVarColor P p j) = bipartiteVarColor P q j := by
  induction p with
  | zero =>
    obtain rfl : q = 0 := Nat.le_zero.mp h
    exact bipartiteColorTrunc_refl 0 _
  | succ p ih =>
    by_cases hqp : q = p + 1
    · subst hqp; exact bipartiteColorTrunc_refl _ _
    · have hle : q ≤ p := Nat.lt_succ_iff.mp (lt_of_le_of_ne h hqp)
      change bipartiteColorTrunc (Nat.le_succ_of_le hle) (bipartiteVarColor P (p + 1) j) = _
      rw [bipartiteColorTrunc_succ hle, bipartiteColorPrev_var]
      exact ih hle

/-- Multiset of unanchored `p`-round constraint colors of `P`. -/
noncomputable def bipartiteConsMultiset {m n : ℕ} (P : StandardMILP m n) (p : ℕ) :
    Multiset (BipartiteColor p) :=
  Finset.univ.val.map (bipartiteConsColor P p)

/-- Multiset of unanchored `p`-round variable colors of `P`. -/
noncomputable def bipartiteVarMultiset {m n : ℕ} (P : StandardMILP m n) (p : ℕ) :
    Multiset (BipartiteColor p) :=
  Finset.univ.val.map (bipartiteVarColor P p)

lemma bipartiteConsMultiset_def {m n : ℕ} (P : StandardMILP m n) (p : ℕ) :
    bipartiteConsMultiset P p = Finset.univ.val.map (bipartiteConsColor P p) := by
  unfold bipartiteConsMultiset; rfl

lemma bipartiteVarMultiset_def {m n : ℕ} (P : StandardMILP m n) (p : ℕ) :
    bipartiteVarMultiset P p = Finset.univ.val.map (bipartiteVarColor P p) := by
  unfold bipartiteVarMultiset; rfl

lemma bipartiteConsMultiset_trunc {q p : ℕ} (h : q ≤ p) {m n : ℕ} (P : StandardMILP m n) :
    (bipartiteConsMultiset P p).map (bipartiteColorTrunc h) = bipartiteConsMultiset P q := by
  rw [bipartiteConsMultiset_def, bipartiteConsMultiset_def, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ bipartiteColorTrunc_cons h P i

lemma bipartiteVarMultiset_trunc {q p : ℕ} (h : q ≤ p) {m n : ℕ} (P : StandardMILP m n) :
    (bipartiteVarMultiset P p).map (bipartiteColorTrunc h) = bipartiteVarMultiset P q := by
  rw [bipartiteVarMultiset_def, bipartiteVarMultiset_def, Multiset.map_map]
  exact Multiset.map_congr rfl fun j _ ↦ bipartiteColorTrunc_var h P j

/-! ### Variable-Anchored Bipartite 1-WL Colorings -/

/-- Recursive color universe for node-anchored weighted bipartite 1-WL refinement. -/
@[expose] def AnchoredBipartiteColor : ℕ → Type
  | 0 => ((Fin 1 → ℝ) × (Fin 6 → ℝ)) ⊕ ((Fin 6 → ℝ) × (Fin 6 → ℝ) × Bool)
  | p + 1 => AnchoredBipartiteColor p × Multiset (AnchoredBipartiteColor p × ℝ)

/-- Decidable equality on `AnchoredBipartiteColor p`. -/
noncomputable scoped instance instDecidableEqAnchoredBipartiteColor (p : ℕ) :
    DecidableEq (AnchoredBipartiteColor p) :=
  Classical.typeDecidableEq _

/-- Canonical predecessor projection `AnchoredBipartiteColor (p + 1) → AnchoredBipartiteColor p`. -/
def anchoredColorPrev (p : ℕ) : AnchoredBipartiteColor (p + 1) → AnchoredBipartiteColor p
  | (c, _) => c

@[simp, grind =]
lemma anchoredColorPrev_mk (p : ℕ) (c : AnchoredBipartiteColor p)
    (m : Multiset (AnchoredBipartiteColor p × ℝ)) :
    anchoredColorPrev p (c, m) = c := by
  unfold anchoredColorPrev; rfl

/-- Variable-anchored bipartite 1-WL color of node `v : Fin m ⊕ Fin n` at round `p`. -/
noncomputable def anchoredNodeColor {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) :
    (p : ℕ) → Fin m ⊕ Fin n → AnchoredBipartiteColor p
  | 0, .inl i => Sum.inl (consFeatureVec P i, varFeatureVec P jAnchor)
  | 0, .inr j => Sum.inr (varFeatureVec P j, varFeatureVec P jAnchor, decide (j = jAnchor))
  | p + 1, .inl i =>
    (anchoredNodeColor P jAnchor p (.inl i),
      (P.varNeighbors i).val.map fun j ↦ (anchoredNodeColor P jAnchor p (.inr j), P.A i j))
  | p + 1, .inr j =>
    (anchoredNodeColor P jAnchor p (.inr j),
      (P.consNeighbors j).val.map fun i ↦ (anchoredNodeColor P jAnchor p (.inl i), P.A i j))

/-- Variable-anchored bipartite 1-WL color of constraint `i` anchored at `jAnchor` at round `p`. -/
noncomputable def anchoredConsColor {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n)
    (p : ℕ) (i : Fin m) : AnchoredBipartiteColor p :=
  anchoredNodeColor P jAnchor p (.inl i)

/-- Variable-anchored bipartite 1-WL color of variable `j` anchored at `jAnchor` at round `p`. -/
noncomputable def anchoredVarColor {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n)
    (p : ℕ) (j : Fin n) : AnchoredBipartiteColor p :=
  anchoredNodeColor P jAnchor p (.inr j)

@[simp, grind =]
lemma anchoredConsColor_zero {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) (i : Fin m) :
    anchoredConsColor P jAnchor 0 i = Sum.inl (consFeatureVec P i, varFeatureVec P jAnchor) := by
  unfold anchoredConsColor anchoredNodeColor; rfl

@[simp, grind =]
lemma anchoredVarColor_zero {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) (j : Fin n) :
    anchoredVarColor P jAnchor 0 j =
      Sum.inr (varFeatureVec P j, varFeatureVec P jAnchor, decide (j = jAnchor)) := by
  unfold anchoredVarColor anchoredNodeColor; rfl

@[simp, grind =]
lemma anchoredConsColor_succ {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n)
    (p : ℕ) (i : Fin m) :
    anchoredConsColor P jAnchor (p + 1) i =
      (anchoredConsColor P jAnchor p i,
        (P.varNeighbors i).val.map fun j ↦ (anchoredVarColor P jAnchor p j, P.A i j)) := by
  unfold anchoredConsColor anchoredVarColor
  rw [anchoredNodeColor.eq_3]

@[simp, grind =]
lemma anchoredVarColor_succ {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n)
    (p : ℕ) (j : Fin n) :
    anchoredVarColor P jAnchor (p + 1) j =
      (anchoredVarColor P jAnchor p j,
        (P.consNeighbors j).val.map fun i ↦ (anchoredConsColor P jAnchor p i, P.A i j)) := by
  unfold anchoredConsColor anchoredVarColor
  rw [anchoredNodeColor.eq_4]

lemma anchoredColorPrev_cons {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n)
    (p : ℕ) (i : Fin m) :
    anchoredColorPrev p (anchoredConsColor P jAnchor (p + 1) i) =
      anchoredConsColor P jAnchor p i := by
  simp

lemma anchoredColorPrev_var {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n)
    (p : ℕ) (j : Fin n) :
    anchoredColorPrev p (anchoredVarColor P jAnchor (p + 1) j) =
      anchoredVarColor P jAnchor p j := by
  simp

lemma anchoredConsColor_ne_anchoredVarColor {m₁ n₁ m₂ n₂ : ℕ}
    (P₁ : StandardMILP m₁ n₁) (P₂ : StandardMILP m₂ n₂) (j₁ : Fin n₁) (j₂ : Fin n₂)
    (p : ℕ) (i : Fin m₁) (j : Fin n₂) :
    anchoredConsColor P₁ j₁ p i ≠ anchoredVarColor P₂ j₂ p j := by
  induction p with
  | zero =>
    rw [anchoredConsColor_zero, anchoredVarColor_zero]
    exact Sum.inl_ne_inr
  | succ p ih =>
    intro h
    have hprev := congrArg (anchoredColorPrev p) h
    rw [anchoredColorPrev_cons, anchoredColorPrev_var] at hprev
    exact ih hprev

/-- Forget the anchor components, projecting an anchored color onto an unanchored color. -/
def forgetAnchorColor : (p : ℕ) → AnchoredBipartiteColor p → BipartiteColor p
  | 0, Sum.inl (fi, _) => Sum.inl fi
  | 0, Sum.inr (fj, _, _) => Sum.inr fj
  | p + 1, (c, ms) => (forgetAnchorColor p c, ms.map fun e ↦ (forgetAnchorColor p e.1, e.2))

lemma forgetAnchorColor_node {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n)
    (p : ℕ) (v : Fin m ⊕ Fin n) :
    forgetAnchorColor p (anchoredNodeColor P jAnchor p v) = bipartiteNodeColor P p v := by
  induction p generalizing v with
  | zero =>
    rcases v with i | j <;> rfl
  | succ p ih =>
    rcases v with i | j
    · simp only [anchoredNodeColor.eq_3, bipartiteNodeColor.eq_3, forgetAnchorColor,
        Multiset.map_map]
      refine Prod.ext (ih (.inl i)) (Multiset.map_congr rfl fun j _ ↦ ?_)
      exact Prod.ext (ih (.inr j)) rfl
    · simp only [anchoredNodeColor.eq_4, bipartiteNodeColor.eq_4, forgetAnchorColor,
        Multiset.map_map]
      refine Prod.ext (ih (.inr j)) (Multiset.map_congr rfl fun i _ ↦ ?_)
      exact Prod.ext (ih (.inl i)) rfl

lemma forgetAnchorColor_cons {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n)
    (p : ℕ) (i : Fin m) :
    forgetAnchorColor p (anchoredConsColor P jAnchor p i) = bipartiteConsColor P p i :=
  forgetAnchorColor_node P jAnchor p (.inl i)

lemma forgetAnchorColor_var {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n)
    (p : ℕ) (j : Fin n) :
    forgetAnchorColor p (anchoredVarColor P jAnchor p j) = bipartiteVarColor P p j :=
  forgetAnchorColor_node P jAnchor p (.inr j)

/-- Truncate an anchored bipartite 1-WL color from round `p` to an earlier round `q ≤ p`. -/
def anchoredColorTrunc : {q p : ℕ} → q ≤ p → AnchoredBipartiteColor p → AnchoredBipartiteColor q
  | _q, 0, h, c => Nat.le_zero.mp h ▸ c
  | q, p + 1, h, c =>
    if hqp : q = p + 1 then hqp ▸ c
    else anchoredColorTrunc (Nat.lt_succ_iff.mp (lt_of_le_of_ne h hqp)) (anchoredColorPrev p c)

lemma anchoredColorTrunc_refl (p : ℕ) (c : AnchoredBipartiteColor p) :
    anchoredColorTrunc le_rfl c = c := by
  cases p with
  | zero => rfl
  | succ p =>
    rw [anchoredColorTrunc]
    exact dite_eq_left rfl

lemma anchoredColorTrunc_succ {q p : ℕ} (h : q ≤ p) (c : AnchoredBipartiteColor (p + 1)) :
    anchoredColorTrunc (Nat.le_succ_of_le h) c =
      anchoredColorTrunc h (anchoredColorPrev p c) := by
  rw [anchoredColorTrunc]
  exact dite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le h))

lemma anchoredColorTrunc_cons {q p : ℕ} (h : q ≤ p) {m n : ℕ} (P : StandardMILP m n)
    (jAnchor : Fin n) (i : Fin m) :
    anchoredColorTrunc h (anchoredConsColor P jAnchor p i) = anchoredConsColor P jAnchor q i := by
  induction p with
  | zero =>
    obtain rfl : q = 0 := Nat.le_zero.mp h
    exact anchoredColorTrunc_refl 0 _
  | succ p ih =>
    by_cases hqp : q = p + 1
    · subst hqp; exact anchoredColorTrunc_refl _ _
    · have hle : q ≤ p := Nat.lt_succ_iff.mp (lt_of_le_of_ne h hqp)
      change anchoredColorTrunc (Nat.le_succ_of_le hle) (anchoredConsColor P jAnchor (p + 1) i) = _
      rw [anchoredColorTrunc_succ hle, anchoredColorPrev_cons]
      exact ih hle

lemma anchoredColorTrunc_var {q p : ℕ} (h : q ≤ p) {m n : ℕ} (P : StandardMILP m n)
    (jAnchor : Fin n) (j : Fin n) :
    anchoredColorTrunc h (anchoredVarColor P jAnchor p j) = anchoredVarColor P jAnchor q j := by
  induction p with
  | zero =>
    obtain rfl : q = 0 := Nat.le_zero.mp h
    exact anchoredColorTrunc_refl 0 _
  | succ p ih =>
    by_cases hqp : q = p + 1
    · subst hqp; exact anchoredColorTrunc_refl _ _
    · have hle : q ≤ p := Nat.lt_succ_iff.mp (lt_of_le_of_ne h hqp)
      change anchoredColorTrunc (Nat.le_succ_of_le hle) (anchoredVarColor P jAnchor (p + 1) j) = _
      rw [anchoredColorTrunc_succ hle, anchoredColorPrev_var]
      exact ih hle

/-- Predicate indicating whether an anchored color represents the anchor variable itself. -/
def isAnchorColorAtZero : AnchoredBipartiteColor 0 → Bool
  | Sum.inl _ => false
  | Sum.inr (_, _, b) => b

lemma isAnchorColorAtZero_var {m n : ℕ} (P : StandardMILP m n) (jAnchor j : Fin n)
    (p : ℕ) :
    isAnchorColorAtZero (anchoredColorTrunc (Nat.zero_le p) (anchoredVarColor P jAnchor p j)) =
      decide (j = jAnchor) := by
  rw [anchoredColorTrunc_var (Nat.zero_le p) P jAnchor j, anchoredVarColor_zero]
  rfl

/-- Multiset of anchored `p`-round constraint colors of `(P, jAnchor)`. -/
noncomputable def anchoredConsMultiset {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n)
    (p : ℕ) : Multiset (AnchoredBipartiteColor p) :=
  Finset.univ.val.map (anchoredConsColor P jAnchor p)

/-- Multiset of anchored `p`-round variable colors of `(P, jAnchor)`. -/
noncomputable def anchoredVarMultiset {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n)
    (p : ℕ) : Multiset (AnchoredBipartiteColor p) :=
  Finset.univ.val.map (anchoredVarColor P jAnchor p)

lemma anchoredConsMultiset_def {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) (p : ℕ) :
    anchoredConsMultiset P jAnchor p = Finset.univ.val.map (anchoredConsColor P jAnchor p) := by
  unfold anchoredConsMultiset; rfl

lemma anchoredVarMultiset_def {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) (p : ℕ) :
    anchoredVarMultiset P jAnchor p = Finset.univ.val.map (anchoredVarColor P jAnchor p) := by
  unfold anchoredVarMultiset; rfl

lemma anchoredConsMultiset_forget {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) (p : ℕ) :
    (anchoredConsMultiset P jAnchor p).map (forgetAnchorColor p) = bipartiteConsMultiset P p := by
  rw [anchoredConsMultiset_def, bipartiteConsMultiset_def, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ forgetAnchorColor_cons P jAnchor p i

lemma anchoredVarMultiset_forget {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) (p : ℕ) :
    (anchoredVarMultiset P jAnchor p).map (forgetAnchorColor p) = bipartiteVarMultiset P p := by
  rw [anchoredVarMultiset_def, bipartiteVarMultiset_def, Multiset.map_map]
  exact Multiset.map_congr rfl fun j _ ↦ forgetAnchorColor_var P jAnchor p j

lemma anchoredConsMultiset_trunc {q p : ℕ} (h : q ≤ p) {m n : ℕ} (P : StandardMILP m n)
    (jAnchor : Fin n) :
    (anchoredConsMultiset P jAnchor p).map (anchoredColorTrunc h) =
      anchoredConsMultiset P jAnchor q := by
  rw [anchoredConsMultiset_def, anchoredConsMultiset_def, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ anchoredColorTrunc_cons h P jAnchor i

lemma anchoredVarMultiset_trunc {q p : ℕ} (h : q ≤ p) {m n : ℕ} (P : StandardMILP m n)
    (jAnchor : Fin n) :
    (anchoredVarMultiset P jAnchor p).map (anchoredColorTrunc h) =
      anchoredVarMultiset P jAnchor q := by
  rw [anchoredVarMultiset_def, anchoredVarMultiset_def, Multiset.map_map]
  exact Multiset.map_congr rfl fun j _ ↦ anchoredColorTrunc_var h P jAnchor j

/-- If two anchored variable multisets agree at round `p`, the two anchor nodes themselves share
the same anchored color at round `p`. -/
lemma anchoredVarColor_anchor_eq_of_multiset_eq {m₁ n₁ m₂ n₂ p : ℕ}
    {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂}
    {j₁ : Fin n₁} {j₂ : Fin n₂}
    (hv : anchoredVarMultiset P₁ j₁ p = anchoredVarMultiset P₂ j₂ p) :
    anchoredVarColor P₁ j₁ p j₁ = anchoredVarColor P₂ j₂ p j₂ := by
  have hmem : anchoredVarColor P₁ j₁ p j₁ ∈ anchoredVarMultiset P₂ j₂ p := by
    rw [← hv, anchoredVarMultiset_def]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ j₁)
  rw [anchoredVarMultiset_def] at hmem
  obtain ⟨j', _, hj'⟩ := Multiset.mem_map.mp hmem
  have h0 := congrArg (fun c ↦ isAnchorColorAtZero (anchoredColorTrunc (Nat.zero_le p) c)) hj'
  rw [isAnchorColorAtZero_var, isAnchorColorAtZero_var] at h0
  simp only [decide_true, decide_eq_true_eq] at h0
  subst h0
  exact hj'.symm

/-! ### Projecting Anchored 1-WL Colors onto Branch-LP Unanchored Colors -/

private noncomputable def upBranchAnchoredLift (val : ℝ) :
    (p : ℕ) → AnchoredBipartiteColor p → BipartiteColor p
  | 0, Sum.inl (fi, _) => Sum.inl fi
  | 0, Sum.inr (fj, _, isAnc) =>
    let lBot : WithBot ℝ := if fj 1 = 1 then ((fj 2 : ℝ) : WithBot ℝ) else ⊥
    let uTop : WithTop ℝ := if fj 3 = 1 then ((fj 4 : ℝ) : WithTop ℝ) else ⊤
    let lNew := if isAnc then max lBot (((⌈val⌉ : ℤ) : ℝ) : WithBot ℝ) else lBot
    Sum.inr (varFeatureEncode (fj 0) lNew uTop false)
  | p + 1, (c, ms) =>
    (upBranchAnchoredLift val p c,
      ms.map fun e ↦ (upBranchAnchoredLift val p e.1, e.2))

private noncomputable def downBranchAnchoredLift (val : ℝ) :
    (p : ℕ) → AnchoredBipartiteColor p → BipartiteColor p
  | 0, Sum.inl (fi, _) => Sum.inl fi
  | 0, Sum.inr (fj, _, isAnc) =>
    let lBot : WithBot ℝ := if fj 1 = 1 then ((fj 2 : ℝ) : WithBot ℝ) else ⊥
    let uTop : WithTop ℝ := if fj 3 = 1 then ((fj 4 : ℝ) : WithTop ℝ) else ⊤
    let uNew := if isAnc then min uTop (((⌊val⌋ : ℤ) : ℝ) : WithTop ℝ) else uTop
    Sum.inr (varFeatureEncode (fj 0) lBot uNew false)
  | p + 1, (c, ms) =>
    (downBranchAnchoredLift val p c,
      ms.map fun e ↦ (downBranchAnchoredLift val p e.1, e.2))

private lemma varFeatureEncode_decode_l {c : ℝ} {l : WithBot ℝ} {u : WithTop ℝ} {b : Bool} :
    (if varFeatureEncode c l u b 1 = 1 then
      ((varFeatureEncode c l u b 2 : ℝ) : WithBot ℝ) else ⊥) = l := by
  cases l with
  | bot => simp [varFeatureEncode_apply_one]
  | coe r => simp [varFeatureEncode_apply_one, varFeatureEncode_apply_two]

private lemma varFeatureEncode_decode_u {c : ℝ} {l : WithBot ℝ} {u : WithTop ℝ} {b : Bool} :
    (if varFeatureEncode c l u b 3 = 1 then
      ((varFeatureEncode c l u b 4 : ℝ) : WithTop ℝ) else ⊤) = u := by
  cases u with
  | top => simp [varFeatureEncode_apply_three]
  | coe r => simp [varFeatureEncode_apply_three, varFeatureEncode_apply_four]

private lemma upBranchAnchoredLift_node {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n)
    (val : ℝ) (p : ℕ) (v : Fin m ⊕ Fin n) :
    upBranchAnchoredLift val p (anchoredNodeColor P jAnchor p v) =
      bipartiteNodeColor (P.upBranchLP jAnchor val) p v := by
  induction p generalizing v with
  | zero =>
    rcases v with i | j
    · simp only [anchoredNodeColor, bipartiteNodeColor, upBranchAnchoredLift, consFeatureVec_def,
        StandardMILP.upBranchLP_b]
      rfl
    · simp only [anchoredNodeColor, bipartiteNodeColor, upBranchAnchoredLift]
      congr 1
      rw [varFeatureVec_def, varFeatureVec_def, varFeatureEncode_apply_zero]
      simp only [StandardMILP.upBranchLP_c, StandardMILP.upBranchLP_u,
        StandardMILP.upBranchLP_r]
      rw [varFeatureEncode_decode_l, varFeatureEncode_decode_u]
      by_cases hj : j = jAnchor
      · subst hj
        simp [StandardMILP.upBranchLP_def]
      · simp [StandardMILP.upBranchLP_def, hj]
  | succ p ih =>
    rcases v with i | j
    · have hvn : (P.upBranchLP jAnchor val).varNeighbors i = P.varNeighbors i := by
        ext k; simp [StandardMILP.mem_varNeighbors_iff]
      simp only [anchoredNodeColor.eq_3, bipartiteNodeColor.eq_3, upBranchAnchoredLift,
        hvn, StandardMILP.upBranchLP_A, Multiset.map_map]
      refine Prod.ext (ih (.inl i)) (Multiset.map_congr rfl fun j _ ↦ ?_)
      exact Prod.ext (ih (.inr j)) rfl
    · have hcn : (P.upBranchLP jAnchor val).consNeighbors j = P.consNeighbors j := by
        ext k; simp [StandardMILP.mem_consNeighbors_iff]
      simp only [anchoredNodeColor.eq_4, bipartiteNodeColor.eq_4, upBranchAnchoredLift,
        hcn, StandardMILP.upBranchLP_A, Multiset.map_map]
      refine Prod.ext (ih (.inr j)) (Multiset.map_congr rfl fun i _ ↦ ?_)
      exact Prod.ext (ih (.inl i)) rfl

private lemma downBranchAnchoredLift_node {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n)
    (val : ℝ) (p : ℕ) (v : Fin m ⊕ Fin n) :
    downBranchAnchoredLift val p (anchoredNodeColor P jAnchor p v) =
      bipartiteNodeColor (P.downBranchLP jAnchor val) p v := by
  induction p generalizing v with
  | zero =>
    rcases v with i | j
    · simp only [anchoredNodeColor, bipartiteNodeColor, downBranchAnchoredLift,
        consFeatureVec_def, StandardMILP.downBranchLP_b]
      rfl
    · simp only [anchoredNodeColor, bipartiteNodeColor, downBranchAnchoredLift]
      congr 1
      rw [varFeatureVec_def, varFeatureVec_def, varFeatureEncode_apply_zero]
      simp only [StandardMILP.downBranchLP_c, StandardMILP.downBranchLP_l,
        StandardMILP.downBranchLP_r]
      rw [varFeatureEncode_decode_l, varFeatureEncode_decode_u]
      by_cases hj : j = jAnchor
      · subst hj
        simp [StandardMILP.downBranchLP_def]
      · simp [StandardMILP.downBranchLP_def, hj]
  | succ p ih =>
    rcases v with i | j
    · have hvn : (P.downBranchLP jAnchor val).varNeighbors i = P.varNeighbors i := by
        ext k; simp [StandardMILP.mem_varNeighbors_iff]
      simp only [anchoredNodeColor.eq_3, bipartiteNodeColor.eq_3, downBranchAnchoredLift,
        hvn, StandardMILP.downBranchLP_A, Multiset.map_map]
      refine Prod.ext (ih (.inl i)) (Multiset.map_congr rfl fun j _ ↦ ?_)
      exact Prod.ext (ih (.inr j)) rfl
    · have hcn : (P.downBranchLP jAnchor val).consNeighbors j = P.consNeighbors j := by
        ext k; simp [StandardMILP.mem_consNeighbors_iff]
      simp only [anchoredNodeColor.eq_4, bipartiteNodeColor.eq_4, downBranchAnchoredLift,
        hcn, StandardMILP.downBranchLP_A, Multiset.map_map]
      refine Prod.ext (ih (.inr j)) (Multiset.map_congr rfl fun i _ ↦ ?_)
      exact Prod.ext (ih (.inl i)) rfl

/-- Matching anchored 1-WL color multisets preserve the unanchored 1-WL color multisets of
the up-branch LP `P.upBranchLP j val`. -/
theorem bipartiteMultiset_upBranchLP_eq_of_anchored_eq {m₁ n₁ m₂ n₂ p : ℕ}
    {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂} {j₁ : Fin n₁} {j₂ : Fin n₂}
    (hc : anchoredConsMultiset P₁ j₁ p = anchoredConsMultiset P₂ j₂ p)
    (hv : anchoredVarMultiset P₁ j₁ p = anchoredVarMultiset P₂ j₂ p)
    (val : ℝ) :
    bipartiteConsMultiset (P₁.upBranchLP j₁ val) p =
        bipartiteConsMultiset (P₂.upBranchLP j₂ val) p ∧
      bipartiteVarMultiset (P₁.upBranchLP j₁ val) p =
        bipartiteVarMultiset (P₂.upBranchLP j₂ val) p := by
  have hmap_cons : ∀ {m n : ℕ} (P : StandardMILP m n) (j : Fin n),
      (anchoredConsMultiset P j p).map (upBranchAnchoredLift val p) =
        bipartiteConsMultiset (P.upBranchLP j val) p := fun P j ↦ by
    rw [anchoredConsMultiset_def, bipartiteConsMultiset_def, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ upBranchAnchoredLift_node P j val p (.inl i)
  have hmap_var : ∀ {m n : ℕ} (P : StandardMILP m n) (j : Fin n),
      (anchoredVarMultiset P j p).map (upBranchAnchoredLift val p) =
        bipartiteVarMultiset (P.upBranchLP j val) p := fun P j ↦ by
    rw [anchoredVarMultiset_def, bipartiteVarMultiset_def, Multiset.map_map]
    exact Multiset.map_congr rfl fun k _ ↦ upBranchAnchoredLift_node P j val p (.inr k)
  constructor
  · rw [← hmap_cons P₁ j₁, ← hmap_cons P₂ j₂, hc]
  · rw [← hmap_var P₁ j₁, ← hmap_var P₂ j₂, hv]

/-- Matching anchored 1-WL color multisets preserve the unanchored 1-WL color multisets of
the down-branch LP `P.downBranchLP j val`. -/
theorem bipartiteMultiset_downBranchLP_eq_of_anchored_eq {m₁ n₁ m₂ n₂ p : ℕ}
    {P₁ : StandardMILP m₁ n₁} {P₂ : StandardMILP m₂ n₂} {j₁ : Fin n₁} {j₂ : Fin n₂}
    (hc : anchoredConsMultiset P₁ j₁ p = anchoredConsMultiset P₂ j₂ p)
    (hv : anchoredVarMultiset P₁ j₁ p = anchoredVarMultiset P₂ j₂ p)
    (val : ℝ) :
    bipartiteConsMultiset (P₁.downBranchLP j₁ val) p =
        bipartiteConsMultiset (P₂.downBranchLP j₂ val) p ∧
      bipartiteVarMultiset (P₁.downBranchLP j₁ val) p =
        bipartiteVarMultiset (P₂.downBranchLP j₂ val) p := by
  have hmap_cons : ∀ {m n : ℕ} (P : StandardMILP m n) (j : Fin n),
      (anchoredConsMultiset P j p).map (downBranchAnchoredLift val p) =
        bipartiteConsMultiset (P.downBranchLP j val) p := fun P j ↦ by
    rw [anchoredConsMultiset_def, bipartiteConsMultiset_def, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ downBranchAnchoredLift_node P j val p (.inl i)
  have hmap_var : ∀ {m n : ℕ} (P : StandardMILP m n) (j : Fin n),
      (anchoredVarMultiset P j p).map (downBranchAnchoredLift val p) =
        bipartiteVarMultiset (P.downBranchLP j val) p := fun P j ↦ by
    rw [anchoredVarMultiset_def, bipartiteVarMultiset_def, Multiset.map_map]
    exact Multiset.map_congr rfl fun k _ ↦ downBranchAnchoredLift_node P j val p (.inr k)
  constructor
  · rw [← hmap_cons P₁ j₁, ← hmap_cons P₂ j₂, hc]
  · rw [← hmap_var P₁ j₁, ← hmap_var P₂ j₂, hv]

/-! ### Stabilization of Unanchored Bipartite 1-WL by Pigeonhole -/

private noncomputable def bipartiteNbrMultiset {m n : ℕ} (P : StandardMILP m n) (p : ℕ) :
    Fin m ⊕ Fin n → Multiset (BipartiteColor p × ℝ)
  | .inl i => (P.varNeighbors i).val.map fun j ↦ (bipartiteNodeColor P p (.inr j), P.A i j)
  | .inr j => (P.consNeighbors j).val.map fun i ↦ (bipartiteNodeColor P p (.inl i), P.A i j)

private lemma bipartiteNodeColor_succ_eq {m n : ℕ} (P : StandardMILP m n) (p : ℕ)
    (v : Fin m ⊕ Fin n) :
    bipartiteNodeColor P (p + 1) v = (bipartiteNodeColor P p v, bipartiteNbrMultiset P p v) := by
  rcases v with i | j <;> rfl

/-- Disjoint-union color assignment on a pair `(P₁, P₂)` of MILPs. -/
noncomputable def pairBipartiteColor {m₁ n₁ m₂ n₂ : ℕ}
    (P₁ : StandardMILP m₁ n₁) (P₂ : StandardMILP m₂ n₂) (p : ℕ) :
    (Fin m₁ ⊕ Fin n₁) ⊕ (Fin m₂ ⊕ Fin n₂) → BipartiteColor p
  | .inl v => bipartiteNodeColor P₁ p v
  | .inr v => bipartiteNodeColor P₂ p v

@[simp, grind =]
lemma pairBipartiteColor_inl_inl {m₁ n₁ m₂ n₂ : ℕ}
    (P₁ : StandardMILP m₁ n₁) (P₂ : StandardMILP m₂ n₂) (p : ℕ) (i : Fin m₁) :
    pairBipartiteColor P₁ P₂ p (.inl (.inl i)) = bipartiteConsColor P₁ p i := by
  unfold pairBipartiteColor bipartiteConsColor; rfl

@[simp, grind =]
lemma pairBipartiteColor_inl_inr {m₁ n₁ m₂ n₂ : ℕ}
    (P₁ : StandardMILP m₁ n₁) (P₂ : StandardMILP m₂ n₂) (p : ℕ) (j : Fin n₁) :
    pairBipartiteColor P₁ P₂ p (.inl (.inr j)) = bipartiteVarColor P₁ p j := by
  unfold pairBipartiteColor bipartiteVarColor; rfl

@[simp, grind =]
lemma pairBipartiteColor_inr_inl {m₁ n₁ m₂ n₂ : ℕ}
    (P₁ : StandardMILP m₁ n₁) (P₂ : StandardMILP m₂ n₂) (p : ℕ) (i : Fin m₂) :
    pairBipartiteColor P₁ P₂ p (.inr (.inl i)) = bipartiteConsColor P₂ p i := by
  unfold pairBipartiteColor bipartiteConsColor; rfl

@[simp, grind =]
lemma pairBipartiteColor_inr_inr {m₁ n₁ m₂ n₂ : ℕ}
    (P₁ : StandardMILP m₁ n₁) (P₂ : StandardMILP m₂ n₂) (p : ℕ) (j : Fin n₂) :
    pairBipartiteColor P₁ P₂ p (.inr (.inr j)) = bipartiteVarColor P₂ p j := by
  unfold pairBipartiteColor bipartiteVarColor; rfl

private lemma pairBipartiteColor_prev {m₁ n₁ m₂ n₂ : ℕ}
    (P₁ : StandardMILP m₁ n₁) (P₂ : StandardMILP m₂ n₂) (p : ℕ)
    (v : (Fin m₁ ⊕ Fin n₁) ⊕ (Fin m₂ ⊕ Fin n₂)) :
    bipartiteColorPrev p (pairBipartiteColor P₁ P₂ (p + 1) v) = pairBipartiteColor P₁ P₂ p v := by
  rcases v with (i | j) | (i | j)
  · exact bipartiteColorPrev_cons P₁ p i
  · exact bipartiteColorPrev_var P₁ p j
  · exact bipartiteColorPrev_cons P₂ p i
  · exact bipartiteColorPrev_var P₂ p j

private lemma pairBipartiteColor_stable_step {m₁ n₁ m₂ n₂ : ℕ}
    (P₁ : StandardMILP m₁ n₁) (P₂ : StandardMILP m₂ n₂) (p : ℕ)
    (hstab : ∀ u v, pairBipartiteColor P₁ P₂ p u = pairBipartiteColor P₁ P₂ p v →
      pairBipartiteColor P₁ P₂ (p + 1) u = pairBipartiteColor P₁ P₂ (p + 1) v) :
    ∀ u v, pairBipartiteColor P₁ P₂ (p + 1) u = pairBipartiteColor P₁ P₂ (p + 1) v →
      pairBipartiteColor P₁ P₂ (p + 2) u = pairBipartiteColor P₁ P₂ (p + 2) v := by
  classical
  intro u v huv
  let _ : Nonempty ((Fin m₁ ⊕ Fin n₁) ⊕ (Fin m₂ ⊕ Fin n₂)) := ⟨u⟩
  let lift : BipartiteColor p → BipartiteColor (p + 1) :=
    fun c ↦ pairBipartiteColor P₁ P₂ (p + 1) (Function.invFun (pairBipartiteColor P₁ P₂ p) c)
  have hlift : ∀ z, lift (pairBipartiteColor P₁ P₂ p z) =
      pairBipartiteColor P₁ P₂ (p + 1) z :=
    fun z ↦ hstab _ z (Function.invFun_eq ⟨z, rfl⟩)
  have map_nbr_lift : ∀ z : (Fin m₁ ⊕ Fin n₁) ⊕ (Fin m₂ ⊕ Fin n₂),
      (match z with
        | .inl v => bipartiteNbrMultiset P₁ (p + 1) v
        | .inr v => bipartiteNbrMultiset P₂ (p + 1) v) =
      (match z with
        | .inl v => bipartiteNbrMultiset P₁ p v
        | .inr v => bipartiteNbrMultiset P₂ p v).map
          (fun (e : BipartiteColor p × ℝ) ↦ (lift e.1, e.2)) := by
    rintro (v | v) <;> rcases v with i | j <;> simp only [bipartiteNbrMultiset, Multiset.map_map]
    · exact Multiset.map_congr rfl fun j _ ↦ Prod.ext (hlift (.inl (.inr j)) |>.symm) rfl
    · exact Multiset.map_congr rfl fun i _ ↦ Prod.ext (hlift (.inl (.inl i)) |>.symm) rfl
    · exact Multiset.map_congr rfl fun j _ ↦ Prod.ext (hlift (.inr (.inr j)) |>.symm) rfl
    · exact Multiset.map_congr rfl fun i _ ↦ Prod.ext (hlift (.inr (.inl i)) |>.symm) rfl
  have nbr_eq_of_eq : ∀ u' v',
      pairBipartiteColor P₁ P₂ (p + 1) u' = pairBipartiteColor P₁ P₂ (p + 1) v' →
      (match u' with
        | .inl w => bipartiteNbrMultiset P₁ p w
        | .inr w => bipartiteNbrMultiset P₂ p w) =
      (match v' with
        | .inl w => bipartiteNbrMultiset P₁ p w
        | .inr w => bipartiteNbrMultiset P₂ p w) := by
    intro u' v' huv'
    rcases u' with w₁ | w₁ <;> rcases v' with w₂ | w₂ <;>
      simpa only [pairBipartiteColor, bipartiteNodeColor_succ_eq] using congrArg Prod.snd huv'
  have h2 := congrArg (Multiset.map fun (e : BipartiteColor p × ℝ) ↦ (lift e.1, e.2))
    (nbr_eq_of_eq u v huv)
  rw [← map_nbr_lift u, ← map_nbr_lift v] at h2
  rcases u with w₁ | w₁ <;> rcases v with w₂ | w₂ <;>
    simp only [pairBipartiteColor, bipartiteNodeColor_succ_eq] at huv ⊢ <;>
    exact Prod.ext huv h2

/-- Stabilization on the disjoint union of `P₁` and `P₂`: every partition induced at round `L`
is already stable by round `L` whenever `m₁ + n₁ + m₂ + n₂ ≤ L`. -/
theorem pairBipartiteColor_stable_of_le {m₁ n₁ m₂ n₂ L : ℕ}
    (P₁ : StandardMILP m₁ n₁) (P₂ : StandardMILP m₂ n₂)
    (hL : m₁ + n₁ + m₂ + n₂ ≤ L) :
    ∀ u v, pairBipartiteColor P₁ P₂ L u = pairBipartiteColor P₁ P₂ L v →
      pairBipartiteColor P₁ P₂ (L + 1) u = pairBipartiteColor P₁ P₂ (L + 1) v := by
  classical
  let V := (Fin m₁ ⊕ Fin n₁) ⊕ (Fin m₂ ⊕ Fin n₂)
  let N := m₁ + n₁ + m₂ + n₂
  have hcardV : Fintype.card V = N := by
    simp only [V, N, Fintype.card_sum, Fintype.card_fin]
    omega
  let U : (p : ℕ) → Finset (BipartiteColor p) :=
    fun p ↦ Finset.univ.image (pairBipartiteColor P₁ P₂ p)
  have hU_le : ∀ p, (U p).card ≤ N := fun p ↦
    (Finset.card_image_le).trans (by rw [Finset.card_univ, hcardV])
  have hU_mono : ∀ p, (U p).card ≤ (U (p + 1)).card := by
    intro p
    have himg : (U (p + 1)).image (bipartiteColorPrev p) = U p := by
      ext c
      simp only [U, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        exact ⟨v, (pairBipartiteColor_prev P₁ P₂ p v).symm⟩
      · rintro ⟨v, rfl⟩
        exact ⟨_, ⟨v, rfl⟩, pairBipartiteColor_prev P₁ P₂ p v⟩
    rw [← himg]
    exact Finset.card_image_le
  have hstab_of_card_eq : ∀ p, (U p).card = (U (p + 1)).card →
      ∀ u v, pairBipartiteColor P₁ P₂ p u = pairBipartiteColor P₁ P₂ p v →
        pairBipartiteColor P₁ P₂ (p + 1) u = pairBipartiteColor P₁ P₂ (p + 1) v := by
    intro p heq u v hp
    by_contra hne
    let S := (U (p + 1)).erase (pairBipartiteColor P₁ P₂ (p + 1) u)
    have himgS : U p ⊆ S.image (bipartiteColorPrev p) := by
      intro c hc
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hc
      by_cases hwu : pairBipartiteColor P₁ P₂ (p + 1) w = pairBipartiteColor P₁ P₂ (p + 1) u
      · refine Finset.mem_image.mpr ⟨pairBipartiteColor P₁ P₂ (p + 1) v,
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩, ?_⟩
        rw [pairBipartiteColor_prev, ← hp, ← pairBipartiteColor_prev, ← hwu,
          pairBipartiteColor_prev]
      · refine Finset.mem_image.mpr ⟨pairBipartiteColor P₁ P₂ (p + 1) w,
          Finset.mem_erase.mpr ⟨hwu, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩,
          pairBipartiteColor_prev P₁ P₂ p w⟩
    have hcard_lt : (U p).card < (U (p + 1)).card := by
      calc (U p).card ≤ (S.image (bipartiteColorPrev p)).card := Finset.card_le_card himgS
        _ ≤ S.card := Finset.card_image_le
        _ < (U (p + 1)).card :=
          Finset.card_erase_lt_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    omega
  have hstab_exists : ∃ p ≤ N,
      ∀ u v, pairBipartiteColor P₁ P₂ p u = pairBipartiteColor P₁ P₂ p v →
        pairBipartiteColor P₁ P₂ (p + 1) u = pairBipartiteColor P₁ P₂ (p + 1) v := by
    by_cases hN : IsEmpty V
    · exact ⟨0, Nat.zero_le N, fun u ↦ (hN.false u).elim⟩
    · rw [not_isEmpty_iff] at hN
      obtain ⟨v₀⟩ := hN
      have hU0 : 1 ≤ (U 0).card :=
        Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ v₀)⟩
      by_contra hnone
      push Not at hnone
      have hinc : ∀ p ≤ N, (U p).card < (U (p + 1)).card := by
        intro p hp
        obtain ⟨u, v, hpuv, hne⟩ := hnone p hp
        exact lt_of_le_of_ne (hU_mono p) fun heq ↦ hne (hstab_of_card_eq p heq u v hpuv)
      have hgrow : ∀ p ≤ N, p + 1 ≤ (U p).card := by
        intro p
        induction p with
        | zero => intro _; omega
        | succ p ih =>
          intro hp
          have ih' := ih (Nat.le_of_succ_le hp)
          have hlt := hinc p (Nat.le_of_succ_le hp)
          omega
      have hbad := hgrow N le_rfl
      have hleN := hU_le N
      omega
  obtain ⟨p, hpN, hstab_p⟩ := hstab_exists
  have hpL : p ≤ L := hpN.trans hL
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpL
  clear hL hpL hpN
  induction k with
  | zero => simpa using hstab_p
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact pairBipartiteColor_stable_step P₁ P₂ (p + k) ih

/-- Single-MILP stabilization: `m + n ≤ L` suffices for `pairBipartiteColor P P` to be stable
at round `L`. -/
theorem pairBipartiteColor_self_stable_of_le {m n L : ℕ} (P : StandardMILP m n)
    (hL : m + n ≤ L) :
    ∀ u v, pairBipartiteColor P P L u = pairBipartiteColor P P L v →
      pairBipartiteColor P P (L + 1) u = pairBipartiteColor P P (L + 1) v := by
  classical
  let U : (p : ℕ) → Finset (BipartiteColor p) := fun p ↦ Finset.univ.image (bipartiteNodeColor P p)
  have hU_le : ∀ p, (U p).card ≤ m + n := fun p ↦
    (Finset.card_image_le).trans (by simp)
  have hU_mono : ∀ p, (U p).card ≤ (U (p + 1)).card := by
    intro p
    have himg : (U (p + 1)).image (bipartiteColorPrev p) = U p := by
      ext c
      simp only [U, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        exact ⟨v, (pairBipartiteColor_prev P P p (.inl v)).symm⟩
      · rintro ⟨v, rfl⟩
        exact ⟨_, ⟨v, rfl⟩, pairBipartiteColor_prev P P p (.inl v)⟩
    rw [← himg]
    exact Finset.card_image_le
  have hstab_of_card_eq : ∀ p, (U p).card = (U (p + 1)).card →
      ∀ u v, bipartiteNodeColor P p u = bipartiteNodeColor P p v →
        bipartiteNodeColor P (p + 1) u = bipartiteNodeColor P (p + 1) v := by
    intro p heq u v hp
    by_contra hne
    let S := (U (p + 1)).erase (bipartiteNodeColor P (p + 1) u)
    have himgS : U p ⊆ S.image (bipartiteColorPrev p) := by
      intro c hc
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hc
      have hprev : ∀ z, bipartiteColorPrev p (bipartiteNodeColor P (p + 1) z) =
          bipartiteNodeColor P p z := fun z ↦ pairBipartiteColor_prev P P p (.inl z)
      by_cases hwu : bipartiteNodeColor P (p + 1) w = bipartiteNodeColor P (p + 1) u
      · refine Finset.mem_image.mpr ⟨bipartiteNodeColor P (p + 1) v,
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩, ?_⟩
        rw [hprev, ← hp, ← hprev, ← hwu, hprev]
      · refine Finset.mem_image.mpr ⟨bipartiteNodeColor P (p + 1) w,
          Finset.mem_erase.mpr ⟨hwu, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩, hprev w⟩
    have hcard_lt : (U p).card < (U (p + 1)).card := by
      calc (U p).card ≤ (S.image (bipartiteColorPrev p)).card := Finset.card_le_card himgS
        _ ≤ S.card := Finset.card_image_le
        _ < (U (p + 1)).card :=
          Finset.card_erase_lt_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    omega
  have hstab_exists : ∃ p ≤ m + n,
      ∀ u v, pairBipartiteColor P P p u = pairBipartiteColor P P p v →
        pairBipartiteColor P P (p + 1) u = pairBipartiteColor P P (p + 1) v := by
    by_cases hV : IsEmpty (Fin m ⊕ Fin n)
    · exact ⟨0, Nat.zero_le _, fun u ↦ by rcases u with u | u <;> exact (hV.false u).elim⟩
    · rw [not_isEmpty_iff] at hV
      obtain ⟨v₀⟩ := hV
      have hU0 : 1 ≤ (U 0).card :=
        Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ v₀)⟩
      by_contra hnone
      push Not at hnone
      have hinc : ∀ p ≤ m + n, (U p).card < (U (p + 1)).card := by
        intro p hp
        obtain ⟨u, v, hpuv, hne⟩ := hnone p hp
        let u₀ : Fin m ⊕ Fin n := match u with | .inl x => x | .inr x => x
        let v₀ : Fin m ⊕ Fin n := match v with | .inl x => x | .inr x => x
        have hpuv' : bipartiteNodeColor P p u₀ = bipartiteNodeColor P p v₀ := by
          rcases u with x | x <;> rcases v with y | y <;> exact hpuv
        have hne' : bipartiteNodeColor P (p + 1) u₀ ≠ bipartiteNodeColor P (p + 1) v₀ := by
          rcases u with x | x <;> rcases v with y | y <;> exact hne
        exact lt_of_le_of_ne (hU_mono p) fun heq ↦ hne' (hstab_of_card_eq p heq u₀ v₀ hpuv')
      have hgrow : ∀ p ≤ m + n, p + 1 ≤ (U p).card := by
        intro p
        induction p with
        | zero => intro _; omega
        | succ p ih =>
          intro hp
          have ih' := ih (Nat.le_of_succ_le hp)
          have hlt := hinc p (Nat.le_of_succ_le hp)
          omega
      have hbad := hgrow (m + n) le_rfl
      have hleN := hU_le (m + n)
      omega
  obtain ⟨p, hpN, hstab_p⟩ := hstab_exists
  have hpL : p ≤ L := hpN.trans hL
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpL
  clear hL hpL hpN
  induction k with
  | zero => simpa using hstab_p
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact pairBipartiteColor_stable_step P P (p + k) ih

end Papers.arxiv_2512_09355
