module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Promies, Jasper Nalbach, Erika
   Ábrahám, Paul Wagner, "More is Less: Adding Polynomials for Faster Explanations in NLSAT",
   arXiv:2512.14269, https://arxiv.org/abs/2512.14269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14269.Defs
public import Papers.arxiv_2512_14269.LevelwiseSCC
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# NLSAT Transition System, Finite-Basis Termination, Lemma 1, and Fixed Threshold

This module formalizes the Jovanović–de Moura (2012) finite-basis NLSAT calculus, Lemma 1
(Termination, `lem:termination`, `main.tex:785-787`), and the fixed-threshold criterion
(`main.tex:789-790`) of Promies, Nalbach, Ábrahám, and Wagner, *More is Less: Adding Polynomials
for Faster Explanations in NLSAT* (`arXiv:2512.14269`).

## Main definitions

* `Papers.arxiv_2512_14269.NLSATLiteral`, `NLSATClause`, `cellNegationLiterals`: polynomial and
  extended-constraint literals, clauses, and cell-negation clauses `¬φ_S` (`main.tex:355`).
* `Papers.arxiv_2512_14269.FiniteBasisBackend`, `IsLevelwiseExtension`,
  `levelwiseFiniteBasisBackendOne`: finite-basis explanation backends (`main.tex:775-778`) and a
  concrete 1D witness extending `levelwiseSCC`.
* `Papers.arxiv_2512_14269.StatefulApxOracle`, `apxCriteriaFired`, `NLSATState`, `NLSATStep`,
  `NLSATRun`: state-dependent `apx-scc` oracle (parameterized by `n_cells`) and valid NLSAT runs
  using `apx-scc` with a finite-basis fallback on nullification.

## Main results

* `Papers.arxiv_2512_14269.finite_clauses_over_basis`: finitely many well-indexed clauses exist
  over any finite polynomial basis `B`.
* `Papers.arxiv_2512_14269.cellNegationLiterals_false_on_cell`: `¬φ_S` is falsified on the
  entire cell `S` (`main.tex:355`).
* `Papers.arxiv_2512_14269.nlsat_apxSCC_terminates_iff`: **Lemma 1 (Termination,
  `lem:termination`, `main.tex:785-787`)**: an NLSAT run using `apx-scc` terminates iff
  `apx-criteria` returns `true` only finitely many times during the run.
* `Papers.arxiv_2512_14269.terminates_of_fixedThreshold`: termination under a fixed cell count
  cap `n_cells < K` (`main.tex:790`).
-/

public section

open MvPolynomial Polynomial Set

namespace Papers.arxiv_2512_14269

/-! ### NLSAT Literals, Clauses, Cell Negation, and Finite-Basis Finiteness -/

/-- A literal in NLSAT (`main.tex:342-343, 355`): either a polynomial constraint `p ~ 0` in
`ℚ[x₁, …, xₙ]` or an extended constraint `x_{j+1} ~ ξ` at level `j + 1 ≤ n`. -/
inductive NLSATLiteral (n : ℕ) : Type
  | poly (c : Constraint n)
  | ext (j : Fin n) (ec : ExtendedConstraint j.val)

/-- Classical decidable equality on `NLSATLiteral n`, enabling `Finset` operations on clauses. -/
noncomputable instance instDecidableEqNLSATLiteral (n : ℕ) : DecidableEq (NLSATLiteral n) :=
  Classical.decEq _

/-- Semantics of an `NLSATLiteral n` at `r ∈ ℝⁿ`. -/
def NLSATLiteral.eval {n : ℕ} : NLSATLiteral n → (Fin n → ℝ) → Prop
  | .poly c, r => c.eval r
  | .ext j ec, r => ec.eval (prefixVec j.isLt r)

/-- The polynomial in `ℚ[x₁, …, xₙ]` underlying an `NLSATLiteral n`. -/
noncomputable def NLSATLiteral.polyOf {n : ℕ} : NLSATLiteral n → Poly n
  | .poly c => c.poly
  | .ext j ec => embedPoly j.isLt ec.rootExpr.poly

/-- Equation lemma for `(NLSATLiteral.poly c).polyOf`. -/
@[simp]
theorem NLSATLiteral.polyOf_poly {n : ℕ} (c : Constraint n) :
    (NLSATLiteral.poly c).polyOf = c.poly := (rfl)

/-- Equation lemma for `(NLSATLiteral.ext j ec).polyOf`. -/
@[simp]
theorem NLSATLiteral.polyOf_ext {n : ℕ} (j : Fin n) (ec : ExtendedConstraint j.val) :
    (NLSATLiteral.ext j ec).polyOf = embedPoly j.isLt ec.rootExpr.poly := (rfl)

/-- Well-indexedness of an `NLSATLiteral n`: every extended constraint `x_{j+1} ~ root[p, k]` has
root index `1 ≤ k ≤ deg_{x_{j+1}}[p]`. -/
def NLSATLiteral.WellIndexed {n : ℕ} : NLSATLiteral n → Prop
  | .poly _ => True
  | .ext _ ec => 1 ≤ ec.rootExpr.index ∧ ec.rootExpr.index ≤ degInLast ec.rootExpr.poly

/-- Polynomial constraints are always well-indexed. -/
@[simp]
theorem NLSATLiteral.wellIndexed_poly {n : ℕ} (c : Constraint n) :
    (NLSATLiteral.poly c).WellIndexed := trivial

/-- An NLSAT clause is a finite disjunction of literals (`main.tex:355`). -/
public abbrev NLSATClause (n : ℕ) : Type := Finset (NLSATLiteral n)

/-- Semantics of a clause: satisfied at `r` iff at least one literal holds at `r`. -/
def NLSATClause.eval {n : ℕ} (C : NLSATClause n) (r : Fin n → ℝ) : Prop :=
  ∃ l ∈ C, l.eval r

/-- All polynomials occurring in a finite clause database. -/
noncomputable def clausePolys {n : ℕ} (db : Finset (NLSATClause n)) : Finset (Poly n) := by
  classical
  exact db.biUnion fun C ↦ C.image NLSATLiteral.polyOf

/-- All literals occurring in a finite clause database. -/
noncomputable def clauseLiterals {n : ℕ} (db : Finset (NLSATClause n)) :
    Finset (NLSATLiteral n) := by
  classical
  exact db.biUnion id

/-- Membership characterization for `clausePolys`. -/
theorem mem_clausePolys_iff {n : ℕ} {db : Finset (NLSATClause n)} {p : Poly n} :
    p ∈ clausePolys db ↔ ∃ C ∈ db, ∃ l ∈ C, l.polyOf = p := by
  classical
  simp [clausePolys]

/-- Membership characterization for `clauseLiterals`. -/
theorem mem_clauseLiterals_iff {n : ℕ} {db : Finset (NLSATClause n)} {l : NLSATLiteral n} :
    l ∈ clauseLiterals db ↔ ∃ C ∈ db, l ∈ C := by
  classical
  simp [clauseLiterals]

private lemma finite_relOp : (Set.univ : Set RelOp).Finite := by
  have h : (Set.univ : Set RelOp) = {.lt, .gt, .eq, .le, .ge, .ne} := by
    ext op
    cases op <;> simp
  rw [h]
  exact Set.toFinite _

/-- Over any finite polynomial basis `B ⊆ ℚ[x₁, …, xₙ]`, there are only finitely many well-indexed
NLSAT literals using polynomials from `B` (Jovanović–de Moura 2012, `main.tex:776-778`). -/
theorem finite_literals_over_basis {n : ℕ} (B : Finset (Poly n)) :
    {l : NLSATLiteral n | l.WellIndexed ∧ l.polyOf ∈ B}.Finite := by
  classical
  have hpoly : {l : NLSATLiteral n | ∃ p ∈ B, ∃ op : RelOp, l = .poly ⟨p, op⟩}.Finite := by
    refine (B.finite_toSet.biUnion fun p _ ↦
      finite_relOp.image (fun op ↦ NLSATLiteral.poly ⟨p, op⟩)).subset ?_
    rintro l ⟨p, hp, op, rfl⟩
    exact Set.mem_biUnion hp ⟨op, Set.mem_univ op, rfl⟩
  have hext : {l : NLSATLiteral n | ∃ (j : Fin n) (q : Poly (j.val + 1)) (k : ℕ) (op : RelOp),
      embedPoly j.isLt q ∈ B ∧ 1 ≤ k ∧ k ≤ degInLast q ∧
      l = .ext j ⟨op, ⟨q, k⟩⟩}.Finite := by
    have hj_fin : (Set.univ : Set (Fin n)).Finite := Set.finite_univ
    refine Set.Finite.subset
      (hj_fin.biUnion fun j _ ↦
        ((B.preimage (embedPoly j.isLt) (fun _ _ _ _ h ↦ embedPoly_injective j.isLt h)).finite_toSet
          |>.biUnion fun q _ ↦
            (Finset.Icc 1 (degInLast q)).finite_toSet.biUnion fun k _ ↦
              finite_relOp.image fun op ↦ NLSATLiteral.ext j ⟨op, ⟨q, k⟩⟩)) ?_
    rintro l ⟨j, q, k, op, hqB, hk1, hk2, rfl⟩
    refine Set.mem_biUnion (Set.mem_univ j) ?_
    refine Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_preimage.mpr hqB)) ?_
    refine Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)) ?_
    exact ⟨op, Set.mem_univ op, rfl⟩
  refine (hpoly.union hext).subset ?_
  intro l ⟨hwi, hmem⟩
  cases l with
  | poly c =>
    left
    exact ⟨c.poly, hmem, c.op, by cases c; rfl⟩
  | ext j ec =>
    right
    cases ec with
    | mk op ξ =>
      cases ξ with
      | mk q k =>
        exact ⟨j, q, k, op, hmem, hwi.1, hwi.2, rfl⟩

/-- Over any finite polynomial basis `B`, there are only finitely many clauses built from
well-indexed literals with polynomials in `B`. -/
theorem finite_clauses_over_basis {n : ℕ} (B : Finset (Poly n)) :
    {C : NLSATClause n | ∀ l ∈ C, l.WellIndexed ∧ l.polyOf ∈ B}.Finite := by
  classical
  let L : Finset (NLSATLiteral n) := (finite_literals_over_basis B).toFinset
  refine L.powerset.finite_toSet.subset ?_
  intro C hC
  simp only [Finset.mem_coe, Finset.mem_powerset]
  intro l hl
  exact (Set.Finite.mem_toFinset _).mpr (hC l hl)

/-- Every defined indexed root expression `ξ` has index `1 ≤ ξ.index ≤ degInLast ξ.poly`. -/
theorem index_bounds_of_eval_ne_none_deg {j : ℕ} {ξ : IndexedRootExpr j} {r : Fin j → ℝ}
    (hdef : ξ.eval r ≠ none) :
    1 ≤ ξ.index ∧ ξ.index ≤ degInLast ξ.poly := by
  cases h : ξ.eval r with
  | none => exact absurd h hdef
  | some t =>
    obtain ⟨hnull, _⟩ := IndexedRootExpr.mem_realRoots_of_eval_eq_some h
    have hk0 : ξ.index ≠ 0 := by
      intro h0
      cases ξ with
      | mk p k =>
        dsimp only at h0 h
        subst h0
        rw [IndexedRootExpr.eval_eq_none_of_index_zero] at h
        cases h
    have hget := IndexedRootExpr.eval_eq_getElem?_of_not_isNullified (ξ := ξ) hnull hk0
    rw [hget] at hdef
    have hlt : ξ.index - 1 < (sortedRealRoots ξ.poly r).length := by
      simpa [List.getElem?_eq_none_iff] using hdef
    have hlen : (sortedRealRoots ξ.poly r).length ≤ degInLast ξ.poly := by
      have hne : substLower ξ.poly r ≠ 0 :=
        (isNullified_iff_substLower_eq_zero ξ.poly r).not.mp hnull
      have hsub : (sortedRealRoots ξ.poly r : Multiset ℝ) ≤ (substLower ξ.poly r).roots := by
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x ∈ sortedRealRoots ξ.poly r
        · have hcnt : Multiset.count x (sortedRealRoots ξ.poly r : Multiset ℝ) = 1 :=
            Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr (sortedRealRoots_nodup _ _)) hx
          rw [hcnt]
          have hrt : (substLower ξ.poly r).IsRoot x :=
            (mem_realRoots_iff_isRoot _ _ _).mp ((mem_sortedRealRoots_iff hnull).mp hx)
          exact Nat.succ_le_of_lt (Multiset.count_pos.mpr
            ((Polynomial.mem_roots hne).mpr hrt))
        · simp [List.count_eq_zero.mpr hx]
      have hcard : (sortedRealRoots ξ.poly r).length ≤ (substLower ξ.poly r).roots.card := by
        simpa using Multiset.card_le_card hsub
      have hdeg : (substLower ξ.poly r).roots.card ≤ degInLast ξ.poly := by
        rw [substLower_eq_map, ← natDegree_toUnivPoly]
        exact Polynomial.card_roots_map_le_natDegree (toUnivPoly j ξ.poly)
      exact hcard.trans hdeg
    omega

/-- Negation literals `¬I_{j+1}` for a symbolic interval at level `j + 1 ≤ n` (`main.tex:355`). -/
noncomputable def intervalNegationLiterals {n j : ℕ} (hj : j < n) :
    SymbolicInterval j → Finset (NLSATLiteral n)
  | .univ => ∅
  | .sec ξ => {.ext ⟨j, hj⟩ ⟨.ne, ξ⟩}
  | .lower ξ => {.ext ⟨j, hj⟩ ⟨.le, ξ⟩}
  | .upper ξ => {.ext ⟨j, hj⟩ ⟨.ge, ξ⟩}
  | .sector lo hi => by classical exact {.ext ⟨j, hj⟩ ⟨.le, lo⟩, .ext ⟨j, hj⟩ ⟨.ge, hi⟩}

/-- Equation lemma for `intervalNegationLiterals` on `.univ`. -/
@[simp]
theorem intervalNegationLiterals_univ {n j : ℕ} (hj : j < n) :
    intervalNegationLiterals hj .univ = ∅ := (rfl)

/-- Equation lemma for `intervalNegationLiterals` on `.sec ξ`. -/
@[simp]
theorem intervalNegationLiterals_sec {n j : ℕ} (hj : j < n) (ξ : IndexedRootExpr j) :
    intervalNegationLiterals hj (.sec ξ) = {.ext ⟨j, hj⟩ ⟨.ne, ξ⟩} := (rfl)

/-- Equation lemma for `intervalNegationLiterals` on `.lower ξ`. -/
@[simp]
theorem intervalNegationLiterals_lower {n j : ℕ} (hj : j < n) (ξ : IndexedRootExpr j) :
    intervalNegationLiterals hj (.lower ξ) = {.ext ⟨j, hj⟩ ⟨.le, ξ⟩} := (rfl)

/-- Equation lemma for `intervalNegationLiterals` on `.upper ξ`. -/
@[simp]
theorem intervalNegationLiterals_upper {n j : ℕ} (hj : j < n) (ξ : IndexedRootExpr j) :
    intervalNegationLiterals hj (.upper ξ) = {.ext ⟨j, hj⟩ ⟨.ge, ξ⟩} := (rfl)

/-- Membership lemma for `intervalNegationLiterals` on `.sector lo hi`. -/
@[simp]
theorem mem_intervalNegationLiterals_sector {n j : ℕ} (hj : j < n)
    (lo hi : IndexedRootExpr j) (l : NLSATLiteral n) :
    l ∈ intervalNegationLiterals hj (.sector lo hi) ↔
      l = .ext ⟨j, hj⟩ ⟨.le, lo⟩ ∨ l = .ext ⟨j, hj⟩ ⟨.ge, hi⟩ := by
  classical
  simp [intervalNegationLiterals]

/-- Cell-negation clause `¬φ_S` for a symbolic cell `S` of dimension `i ≤ n` (`main.tex:355`). -/
noncomputable def cellNegationLiterals {n : ℕ} :
    {i : ℕ} → (hi : i ≤ n) → SymbolicCell i → Finset (NLSATLiteral n)
  | 0, _, .nil => ∅
  | j + 1, hi, .snoc base top => by
      classical
      exact cellNegationLiterals (Nat.le_of_succ_le hi) base ∪
        intervalNegationLiterals (Nat.lt_of_succ_le hi) top

/-- Equation lemma for `cellNegationLiterals` on `.nil`. -/
@[simp]
theorem cellNegationLiterals_nil {n : ℕ} (hi : 0 ≤ n) :
    cellNegationLiterals hi .nil = ∅ := (rfl)

/-- Membership characterization for `cellNegationLiterals` on `.snoc base top`. -/
@[simp]
theorem mem_cellNegationLiterals_snoc {n j : ℕ} (hi : j + 1 ≤ n) (base : SymbolicCell j)
    (top : SymbolicInterval j) (l : NLSATLiteral n) :
    l ∈ cellNegationLiterals hi (base.snoc top) ↔
      l ∈ cellNegationLiterals (Nat.le_of_succ_le hi) base ∨
      l ∈ intervalNegationLiterals (Nat.lt_of_succ_le hi) top := by
  classical
  simp [cellNegationLiterals]

/-- Soundness of cell negation (`main.tex:355`): every point `r ∈ ℝⁿ` whose prefix lies in
`cell.toSet` falsifies every literal of `cellNegationLiterals hi cell`. -/
theorem cellNegationLiterals_false_on_cell {n : ℕ} :
    ∀ {i : ℕ} (hi : i ≤ n) (cell : SymbolicCell i) {r : Fin n → ℝ},
      prefixVec hi r ∈ cell.toSet → ¬ NLSATClause.eval (cellNegationLiterals hi cell) r
  | 0, _, .nil, _, _ => by
    rintro ⟨l, hl, _⟩
    simp at hl
  | j + 1, hi, .snoc base top, r, hr => by
    classical
    rw [SymbolicCell.toSet_snoc] at hr
    have hinit_eq : Fin.init (prefixVec hi r) = prefixVec (Nat.le_of_succ_le hi) r :=
      init_prefixVec_succ hi r
    have hbase : prefixVec (Nat.le_of_succ_le hi) r ∈ base.toSet := hinit_eq ▸ hr.1
    have htop : (prefixVec hi r) (Fin.last j) ∈ top.eval (Fin.init (prefixVec hi r)) := hr.2
    rintro ⟨l, hl, hleval⟩
    rw [mem_cellNegationLiterals_snoc] at hl
    rcases hl with hl_base | hl_top
    · exact cellNegationLiterals_false_on_cell (Nat.le_of_succ_le hi) base hbase
        ⟨l, hl_base, hleval⟩
    · cases top with
      | univ => simp at hl_top
      | sec ξ =>
        simp only [intervalNegationLiterals_sec, Finset.mem_singleton] at hl_top
        subst hl_top
        obtain ⟨v, hv, hne⟩ := (ExtendedConstraint.eval_iff _ _).mp hleval
        simp only [RelOp.eval_ne] at hne
        simp only [SymbolicInterval.eval_sec, Set.mem_ofPred_eq] at htop
        rw [htop] at hv
        exact hne (Option.some.inj hv)
      | lower ξ =>
        simp only [intervalNegationLiterals_lower, Finset.mem_singleton] at hl_top
        subst hl_top
        obtain ⟨v, hv, hle⟩ := (ExtendedConstraint.eval_iff _ _).mp hleval
        simp only [RelOp.eval_le] at hle
        simp only [SymbolicInterval.eval_lower, Set.mem_ofPred_eq] at htop
        obtain ⟨u, hu, hlt⟩ := htop
        rw [hu] at hv
        exact not_lt_of_ge hle (Option.some.inj hv ▸ hlt)
      | upper ξ =>
        simp only [intervalNegationLiterals_upper, Finset.mem_singleton] at hl_top
        subst hl_top
        obtain ⟨v, hv, hge⟩ := (ExtendedConstraint.eval_iff _ _).mp hleval
        simp only [RelOp.eval_ge] at hge
        simp only [SymbolicInterval.eval_upper, Set.mem_ofPred_eq] at htop
        obtain ⟨u, hu, hlt⟩ := htop
        rw [hu] at hv
        exact not_lt_of_ge hge (Option.some.inj hv ▸ hlt)
      | sector lo hi' =>
        rw [mem_intervalNegationLiterals_sector] at hl_top
        simp only [SymbolicInterval.eval_sector, Set.mem_ofPred_eq] at htop
        obtain ⟨u, w, hu, hw, hlt1, hlt2⟩ := htop
        rcases hl_top with rfl | rfl
        · obtain ⟨v, hv, hle⟩ := (ExtendedConstraint.eval_iff _ _).mp hleval
          simp only [RelOp.eval_le] at hle
          rw [hu] at hv
          exact not_lt_of_ge hle (Option.some.inj hv ▸ hlt1)
        · obtain ⟨v, hv, hge⟩ := (ExtendedConstraint.eval_iff _ _).mp hleval
          simp only [RelOp.eval_ge] at hge
          rw [hw] at hv
          exact not_lt_of_ge hge (Option.some.inj hv ▸ hlt2)

/-- Every literal in `cellNegationLiterals` of a cell produced by `levelwiseSCC` is `WellIndexed`.
-/
theorem wellIndexed_cellNegationLiterals_of_levelwiseSCC {n : ℕ} {sel : ResultantSelector} :
    ∀ {i : ℕ} (hi : i ≤ n) {P : Finset (Poly i)} {s : Fin i → ℝ} {cell : SymbolicCell i},
      levelwiseSCC sel P s = some cell →
      ∀ l ∈ cellNegationLiterals hi cell, l.WellIndexed
  | 0, _, _, _, .nil, _, l, hl => by simp at hl
  | j + 1, hi, P, s, cell, hres, l, hl => by
    classical
    by_cases hnull : ∃ p ∈ topPolys P, IsNullified p (Fin.init s)
    · rw [levelwiseSCC_succ_of_nullified sel P s hnull] at hres
      cases hres
    rw [levelwiseSCC_succ_of_not_nullified sel P s hnull] at hres
    dsimp only at hres
    set B := squarefreeBasis (topPolys P)
    set I := selectInterval B s
    set P_next := lowerPolys P ∪ levelwiseProjection sel (topPolys P) (Fin.init s) I
    cases hrec : levelwiseSCC sel P_next (Fin.init s) with
    | none => simp [hrec] at hres
    | some base =>
      simp only [hrec, Option.map_some, Option.some.injEq] at hres
      subst hres
      rw [mem_cellNegationLiterals_snoc] at hl
      rcases hl with hl_base | hl_top
      · exact wellIndexed_cellNegationLiterals_of_levelwiseSCC (Nat.le_of_succ_le hi) hrec l hl_base
      · have hbd := (selectInterval_spec B s).2.1
        cases hI : I with
        | univ => simp [hI] at hl_top
        | sec ξ =>
          simp only [hI, intervalNegationLiterals_sec, Finset.mem_singleton] at hl_top
          subst hl_top
          have hξ := hbd ξ (by change ξ ∈ I.bounds; rw [hI]; simp)
          exact index_bounds_of_eval_ne_none_deg (mem_irExp_iff.mp hξ).2
        | lower ξ =>
          simp only [hI, intervalNegationLiterals_lower, Finset.mem_singleton] at hl_top
          subst hl_top
          have hξ := hbd ξ (by change ξ ∈ I.bounds; rw [hI]; simp)
          exact index_bounds_of_eval_ne_none_deg (mem_irExp_iff.mp hξ).2
        | upper ξ =>
          simp only [hI, intervalNegationLiterals_upper, Finset.mem_singleton] at hl_top
          subst hl_top
          have hξ := hbd ξ (by change ξ ∈ I.bounds; rw [hI]; simp)
          exact index_bounds_of_eval_ne_none_deg (mem_irExp_iff.mp hξ).2
        | sector lo hi' =>
          simp only [hI, mem_intervalNegationLiterals_sector] at hl_top
          rcases hl_top with rfl | rfl
          · have hlo := hbd lo (by change lo ∈ I.bounds; rw [hI]; simp)
            exact index_bounds_of_eval_ne_none_deg (mem_irExp_iff.mp hlo).2
          · have hhi' := hbd hi' (by change hi' ∈ I.bounds; rw [hI]; simp)
            exact index_bounds_of_eval_ne_none_deg (mem_irExp_iff.mp hhi').2

/-- Every literal in `cellNegationLiterals` of a cell produced by `apxSCC` is `WellIndexed`. -/
theorem wellIndexed_cellNegationLiterals_of_apxSCC {n : ℕ} {sel : ResultantSelector}
    {oracle : ApxOracle} {i : ℕ} (hi : i ≤ n) {P : Finset (Poly i)} {s : Fin i → ℝ}
    {cell : SymbolicCell i} (hres : apxSCC sel oracle P s = some cell) :
    ∀ l ∈ cellNegationLiterals hi cell, l.WellIndexed :=
  wellIndexed_cellNegationLiterals_of_levelwiseSCC hi (apxSCC_eq_levelwiseSCC_union sel oracle hres)

/-! ### Stateful `apx-scc` Oracles, Criteria Firing, and Finite-Basis Backends -/

/-- A stateful `apx-scc` oracle parameterized by `n_cells`, the number of cells approximated so far
(`main.tex:789-794`). A stateless `ApxOracle` embeds as `fun _ ↦ oracle`. -/
public abbrev StatefulApxOracle : Type := ℕ → ApxOracle

/-- Returns `true` iff `oracle.criteria (topPolys P_j) s_{[j]}` returns `true` on at least one
level `j ∈ {i, …, 1}` during the execution of `apxSCC sel oracle P s`. -/
noncomputable def apxCriteriaFired (sel : ResultantSelector) (oracle : ApxOracle) :
    {i : ℕ} → Finset (Poly i) → (Fin i → ℝ) → Bool
  | 0, _, _ => false
  | j + 1, P, s => by
      classical
      let P_top := topPolys P
      exact if ∃ p ∈ P_top, IsNullified p (Fin.init s) then
        false
      else
        let firedTop := oracle.criteria P_top s
        let Q_top : Finset (Poly (j + 1)) := if firedTop then oracle.polys P_top s else ∅
        let P' := P ∪ Q_top
        let P'_top := topPolys P'
        if ∃ p ∈ P'_top, IsNullified p (Fin.init s) then
          firedTop
        else
          let B := squarefreeBasis P'_top
          let I := selectInterval B s
          let P_next := lowerPolys P' ∪ levelwiseProjection sel P'_top (Fin.init s) I
          firedTop || apxCriteriaFired sel oracle P_next (Fin.init s)

/-- Equation lemma for `apxCriteriaFired` at dimension `0`. -/
@[simp]
theorem apxCriteriaFired_zero (sel : ResultantSelector) (oracle : ApxOracle)
    (P : Finset (Poly 0)) (s : Fin 0 → ℝ) :
    apxCriteriaFired sel oracle P s = false := (rfl)

/-- Equation lemma for `apxCriteriaFired` at dimension `j + 1` when an input top-level polynomial
is nullified. -/
theorem apxCriteriaFired_succ_of_nullified (sel : ResultantSelector) (oracle : ApxOracle) {j : ℕ}
    (P : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ)
    (hnull : ∃ p ∈ topPolys P, IsNullified p (Fin.init s)) :
    apxCriteriaFired sel oracle P s = false := by
  classical
  conv_lhs => unfold apxCriteriaFired
  dsimp only
  simp only [hnull, ↓reduceIte]

/-- Equation lemma for `apxCriteriaFired` at dimension `j + 1` when no input top-level polynomial
is nullified. -/
theorem apxCriteriaFired_succ_of_not_nullified (sel : ResultantSelector) (oracle : ApxOracle)
    {j : ℕ} (P : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ)
    (hnull : ¬ ∃ p ∈ topPolys P, IsNullified p (Fin.init s)) :
    apxCriteriaFired sel oracle P s = by
      classical
      let firedTop := oracle.criteria (topPolys P) s
      let Q_top : Finset (Poly (j + 1)) := if firedTop then oracle.polys (topPolys P) s else ∅
      let P' := P ∪ Q_top
      exact if ∃ p ∈ topPolys P', IsNullified p (Fin.init s) then
        firedTop
      else
        let I := selectInterval (squarefreeBasis (topPolys P')) s
        let P_next := lowerPolys P' ∪ levelwiseProjection sel (topPolys P') (Fin.init s) I
        firedTop || apxCriteriaFired sel oracle P_next (Fin.init s) := by
  classical
  conv_lhs => unfold apxCriteriaFired
  dsimp only
  simp only [hnull, ↓reduceIte]

/-- Whenever `apxCriteriaFired sel oracle P s = false`, `apxSCC` adds no auxiliary polynomials and
produces the exact same result as `levelwiseSCC sel P s` (`main.tex:782`). -/
theorem apxSCC_eq_levelwiseSCC_of_not_fired (sel : ResultantSelector) (oracle : ApxOracle) :
    ∀ {i : ℕ} {P : Finset (Poly i)} {s : Fin i → ℝ},
      apxCriteriaFired sel oracle P s = false →
      apxSCC sel oracle P s = levelwiseSCC sel P s
  | 0, P, s, _ => by rw [apxSCC_zero, levelwiseSCC_zero]
  | j + 1, P, s, hnf => by
    classical
    unfold apxCriteriaFired at hnf
    dsimp only at hnf
    by_cases hnull1 : ∃ p ∈ topPolys P, IsNullified p (Fin.init s)
    · rw [apxSCC_succ_of_nullified sel oracle P s hnull1,
        levelwiseSCC_succ_of_nullified sel P s hnull1]
    simp only [hnull1, ↓reduceIte] at hnf
    by_cases hcrit : oracle.criteria (topPolys P) s = true
    · simp only [hcrit, ↓reduceIte] at hnf
      split_ifs at hnf; simp at hnf
    have hcrit_f : oracle.criteria (topPolys P) s = false := Bool.eq_false_iff.mpr hcrit
    simp only [hcrit_f, Bool.false_eq_true, ↓reduceIte, Finset.union_empty, hnull1,
      Bool.false_or] at hnf
    rw [apxSCC_succ_of_not_nullified sel oracle P s hnull1,
      levelwiseSCC_succ_of_not_nullified sel P s hnull1]
    dsimp only
    simp only [hcrit_f, Bool.false_eq_true, ↓reduceIte, Finset.union_empty, hnull1]
    rw [apxSCC_eq_levelwiseSCC_of_not_fired sel oracle hnf]

/-- A complete finite-basis SCC explanation backend in the sense of Jovanović–de Moura (2012)
(`main.tex:691-692, 775-783`): maps every finite conflict set `P ⊆ ℚ[x₁, …, xᵢ]` and sample
`s ∈ ℝⁱ` (`i ≤ n`) to a well-indexed cell containing `s`, with a finite polynomial basis `B(P₀)`
closed under all subsequent calls. -/
structure FiniteBasisBackend (n : ℕ) where
  /-- Explanation cell for `(P, s)` at level `i ≤ n`. -/
  explain : ∀ {i : ℕ}, i ≤ n → Finset (Poly i) → (Fin i → ℝ) → SymbolicCell i
  /-- Every generated boundary literal is well-indexed. -/
  wellIndexed : ∀ {i : ℕ} (hi : i ≤ n) (P : Finset (Poly i)) (s : Fin i → ℝ),
    ∀ l ∈ cellNegationLiterals hi (explain hi P s), l.WellIndexed
  /-- Every generated cell contains the sample point `s`. -/
  contains_sample : ∀ {i : ℕ} (hi : i ≤ n) (P : Finset (Poly i)) (s : Fin i → ℝ),
    s ∈ (explain hi P s).toSet
  /-- Finite-basis property (`main.tex:777`): every finite initial polynomial set
  `P₀ ⊆ ℚ[x₁, …, xₙ]` embeds into a finite basis `B ⊆ ℚ[x₁, …, xₙ]` closed under all calls to
  `explain`. -/
  finiteBasis : ∀ P₀ : Finset (Poly n), ∃ B : Finset (Poly n), P₀ ⊆ B ∧
    ∀ {i : ℕ} (hi : i ≤ n) (P : Finset (Poly i)) (s : Fin i → ℝ),
      (∀ p ∈ P, embedPoly hi p ∈ B) →
      ∀ l ∈ cellNegationLiterals hi (explain hi P s), l.polyOf ∈ B

/-- `fb` extends `levelwiseSCC sel` (using a complete fallback only on nullification,
`main.tex:691-692, 782-783`). -/
def IsLevelwiseExtension {n : ℕ} (sel : ResultantSelector) (fb : FiniteBasisBackend n) : Prop :=
  ∀ {i : ℕ} (hi : i ≤ n) (P : Finset (Poly i)) (s : Fin i → ℝ) (cell : SymbolicCell i),
    levelwiseSCC sel P s = some cell → fb.explain hi P s = cell

/-- Characterization of `IsLevelwiseExtension`. -/
theorem isLevelwiseExtension_iff {n : ℕ} {sel : ResultantSelector} {fb : FiniteBasisBackend n} :
    IsLevelwiseExtension sel fb ↔
      ∀ {i : ℕ} (hi : i ≤ n) (P : Finset (Poly i)) (s : Fin i → ℝ) (cell : SymbolicCell i),
        levelwiseSCC sel P s = some cell → fb.explain hi P s = cell :=
  Iff.rfl

/-- Concrete non-vacuity witness for `FiniteBasisBackend 1` and `IsLevelwiseExtension`: in
dimension `1`, `levelwiseSCC sel` never fails (`levelwiseSCC_one_eq_some`) and its canonical
irreducible basis `P₀ ∪ squarefreeBasis (topPolys P₀)` is a finite basis. -/
noncomputable def levelwiseFiniteBasisBackendOne (sel : ResultantSelector)
    (hsel : sel.IsSound) : FiniteBasisBackend 1 where
  explain := fun {i} hi P s ↦
    match i, hi, P, s with
    | 0, _, _, _ => .nil
    | 1, _, P, s => SymbolicCell.nil.snoc (selectInterval (squarefreeBasis (topPolys P)) s)
  wellIndexed := fun {i} hi P s ↦ by
    match i, hi, P, s with
    | 0, _, _, _ => intro l hl; simp at hl
    | 1, hi, P, s =>
      exact wellIndexed_cellNegationLiterals_of_levelwiseSCC hi (levelwiseSCC_one_eq_some sel P s)
  contains_sample := fun {i} hi P s ↦ by
    match i, hi, P, s with
    | 0, _, _, _ => simp
    | 1, _, P, s =>
      exact (levelwiseSCC_correct_aux hsel (levelwiseSCC_one_eq_some sel P s)).1
  finiteBasis := fun P₀ ↦ by
    classical
    refine ⟨P₀ ∪ squarefreeBasis (topPolys P₀), Finset.subset_union_left, ?_⟩
    intro i hi P s hP l hl
    match i, hi, P, s with
    | 0, _, _, _ => simp at hl
    | 1, hi, P, s =>
      have hPsub : P ⊆ P₀ ∪ squarefreeBasis (topPolys P₀) := by
        intro p hp
        have h := hP p hp
        rwa [embedPoly_refl] at h
      have hBsub : squarefreeBasis (topPolys P) ⊆ squarefreeBasis (topPolys P₀) := by
        have htop_sub : topPolys P ⊆ topPolys P₀ ∪ squarefreeBasis (topPolys P₀) := by
          intro p hp
          obtain ⟨hpP, htop⟩ := mem_topPolys_iff.mp hp
          rcases Finset.mem_union.mp (hPsub hpP) with h1 | h2
          · exact Finset.mem_union_left _ (mem_topPolys_iff.mpr ⟨h1, htop⟩)
          · exact Finset.mem_union_right _ h2
        have hunion : squarefreeBasis (topPolys P₀ ∪ squarefreeBasis (topPolys P₀)) ⊆
            squarefreeBasis (topPolys P₀) := by
          intro b hb
          let : NormalizedGCDMonoid (Poly 0) := polyNormalizedGCDMonoid 0
          have hIrrU := isIrreducibleBasis_squarefreeBasis
            (topPolys P₀ ∪ squarefreeBasis (topPolys P₀))
          have hIrr0 := isIrreducibleBasis_squarefreeBasis (topPolys P₀)
          have hb' := Finset.mem_image_of_mem (toUnivPoly 0) hb
          obtain ⟨g', hg', hg'0, hbg⟩ := hIrrU.exists_dvd _ hb'
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
          have hdvd0 : ∃ f' ∈ (topPolys P₀).image (toUnivPoly 0),
              f' ≠ 0 ∧ toUnivPoly 0 b ∣ f' := by
            rcases Finset.mem_union.mp hg with h1 | h2
            · exact ⟨toUnivPoly 0 g, Finset.mem_image_of_mem _ h1, hg'0, hbg⟩
            · obtain ⟨f', hf', hf'0, hgf⟩ := hIrr0.exists_dvd _ (Finset.mem_image_of_mem _ h2)
              exact ⟨f', hf', hf'0, hbg.trans hgf⟩
          obtain ⟨b'', hb'', hass⟩ :=
            (hIrr0.exists_associated_iff (hIrrU.irreducible _ hb') (hIrrU.natDegree_pos _ hb')).mpr
              hdvd0
          obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb''
          have hsub1 : squarefreeBasis (topPolys P₀) ⊆
              squarefreeBasis (topPolys P₀ ∪ squarefreeBasis (topPolys P₀)) :=
            squarefreeBasis_mono Finset.subset_union_left
          have heq := hIrrU.eq_of_associated _ hb' _ (Finset.mem_image_of_mem _ (hsub1 hb₀)) hass
          exact (toUnivPoly 0).injective heq ▸ hb₀
        exact (squarefreeBasis_mono htop_sub).trans hunion
      rw [mem_cellNegationLiterals_snoc] at hl
      rcases hl with hl0 | hl
      · simp at hl0
      have hbd := (selectInterval_spec (squarefreeBasis (topPolys P)) s).2.1
      set I := selectInterval (squarefreeBasis (topPolys P)) s
      have hmem_of_bd : ∀ ξ ∈ I.bounds, embedPoly (le_refl 1) ξ.poly ∈
          P₀ ∪ squarefreeBasis (topPolys P₀) := by
        intro ξ hξ
        have h1 : ξ.poly ∈ squarefreeBasis (topPolys P) := (mem_irExp_iff.mp (hbd ξ hξ)).1
        rw [embedPoly_refl]
        exact Finset.mem_union_right _ (hBsub h1)
      cases hI : I with
      | univ => simp [hI] at hl
      | sec ξ =>
        simp only [hI, intervalNegationLiterals_sec, Finset.mem_singleton] at hl
        subst hl
        exact hmem_of_bd ξ (by rw [hI]; simp)
      | lower ξ =>
        simp only [hI, intervalNegationLiterals_lower, Finset.mem_singleton] at hl
        subst hl
        exact hmem_of_bd ξ (by rw [hI]; simp)
      | upper ξ =>
        simp only [hI, intervalNegationLiterals_upper, Finset.mem_singleton] at hl
        subst hl
        exact hmem_of_bd ξ (by rw [hI]; simp)
      | sector lo hi' =>
        simp only [hI, mem_intervalNegationLiterals_sector] at hl
        rcases hl with rfl | rfl
        · exact hmem_of_bd lo (by rw [hI]; simp)
        · exact hmem_of_bd hi' (by rw [hI]; simp)

/-- `levelwiseFiniteBasisBackendOne sel hsel` is a genuine `IsLevelwiseExtension` in dimension `1`.
-/
theorem isLevelwiseExtension_backendOne (sel : ResultantSelector) (hsel : sel.IsSound) :
    IsLevelwiseExtension sel (levelwiseFiniteBasisBackendOne sel hsel) := by
  intro i hi P s cell hres
  match i, hi, P, s, cell, hres with
  | 0, _, _, _, .nil, _ => rfl
  | 1, _, P, s, cell, hres =>
    rw [levelwiseSCC_one_eq_some] at hres
    dsimp only [levelwiseFiniteBasisBackendOne]
    exact Option.some.inj hres

/-- The combined `apx-scc` + finite-basis fallback explanation procedure (`main.tex:691-692`). -/
noncomputable def apxExplainWithFallback {n : ℕ} (sel : ResultantSelector)
    (fb : FiniteBasisBackend n) (oracle : ApxOracle) {i : ℕ} (hi : i ≤ n)
    (P : Finset (Poly i)) (s : Fin i → ℝ) : SymbolicCell i :=
  match apxSCC sel oracle P s with
  | some cell => cell
  | none => fb.explain hi P s

/-- Whenever `apxSCC` returns `some cell`, `apxExplainWithFallback` returns `cell`. -/
theorem apxExplainWithFallback_of_some {n : ℕ} {sel : ResultantSelector}
    {fb : FiniteBasisBackend n} {oracle : ApxOracle} {i : ℕ} (hi : i ≤ n)
    {P : Finset (Poly i)} {s : Fin i → ℝ} {cell : SymbolicCell i}
    (h : apxSCC sel oracle P s = some cell) :
    apxExplainWithFallback sel fb oracle hi P s = cell := by
  simp [apxExplainWithFallback, h]

/-- Whenever `apxSCC` returns `none`, `apxExplainWithFallback` falls back to `fb.explain`. -/
theorem apxExplainWithFallback_of_none {n : ℕ} {sel : ResultantSelector}
    {fb : FiniteBasisBackend n} {oracle : ApxOracle} {i : ℕ} (hi : i ≤ n)
    {P : Finset (Poly i)} {s : Fin i → ℝ}
    (h : apxSCC sel oracle P s = none) :
    apxExplainWithFallback sel fb oracle hi P s = fb.explain hi P s := by
  simp [apxExplainWithFallback, h]

/-- Whenever `apxCriteriaFired = false` and `fb` extends `levelwiseSCC sel`, the combined
`apx-scc` explanation equals `fb.explain` (`main.tex:782`). -/
theorem apxExplainWithFallback_eq_fb_of_not_fired {n : ℕ} {sel : ResultantSelector}
    {fb : FiniteBasisBackend n} (hext : IsLevelwiseExtension sel fb) (oracle : ApxOracle)
    {i : ℕ} (hi : i ≤ n) (P : Finset (Poly i)) (s : Fin i → ℝ)
    (hnf : apxCriteriaFired sel oracle P s = false) :
    apxExplainWithFallback sel fb oracle hi P s = fb.explain hi P s := by
  unfold apxExplainWithFallback
  rw [apxSCC_eq_levelwiseSCC_of_not_fired sel oracle hnf]
  cases h : levelwiseSCC sel P s with
  | none => rfl
  | some cell => exact (hext hi P s cell h).symm

/-- Every literal produced by `apxExplainWithFallback` is `WellIndexed`. -/
theorem wellIndexed_apxExplainWithFallback {n : ℕ} {sel : ResultantSelector}
    {fb : FiniteBasisBackend n} (oracle : ApxOracle) {i : ℕ} (hi : i ≤ n)
    (P : Finset (Poly i)) (s : Fin i → ℝ) :
    ∀ l ∈ cellNegationLiterals hi (apxExplainWithFallback sel fb oracle hi P s), l.WellIndexed := by
  unfold apxExplainWithFallback
  cases h : apxSCC sel oracle P s with
  | none => exact fb.wellIndexed hi P s
  | some cell => exact wellIndexed_cellNegationLiterals_of_apxSCC hi h

/-! ### NLSAT Transition System and Lemma 1 (Termination, `lem:termination`, `main.tex:785-787`) -/

/-- Configuration of an NLSAT solver run on `n` arithmetic variables. -/
@[ext]
structure NLSATState (n : ℕ) where
  /-- Whether the solver has reached a terminal state (`SAT` or `UNSAT`). -/
  halted : Bool
  /-- Current clause database (initial clauses plus learned explanation clauses). -/
  clauses : Finset (NLSATClause n)
  /-- Number `n_cells` of cells approximated using `apx-polys` so far (`main.tex:789`). -/
  nCells : ℕ
  /-- Size of the current partial assignment trail (assigned arithmetic variables and Boolean
  literals), bounded between conflicts by `n + (clauseLiterals clauses).card`. -/
  trailSize : ℕ

/-- Maximum trail size possible over a fixed clause database before either halting or encountering
a conflict. -/
noncomputable def maxTrailSize {n : ℕ} (db : Finset (NLSATClause n)) : ℕ :=
  n + (clauseLiterals db).card

/-- A single valid transition of NLSAT using `apx-scc` (`main.tex:353-355, 691-692, 785-789`),
recording whether `apx-criteria` fired (`fired = true`) on this step. -/
inductive NLSATStep {n : ℕ} (sel : ResultantSelector) (fb : FiniteBasisBackend n)
    (oracle : StatefulApxOracle) :
    NLSATState n → NLSATState n → Bool → Prop
  | stutter (st : NLSATState n) (h : st.halted = true) :
      NLSATStep sel fb oracle st st false
  | halt (st : NLSATState n) (h : st.halted = false) :
      NLSATStep sel fb oracle st { st with halted := true } false
  | decideOrPropagate (st : NLSATState n) (h : st.halted = false) (k : ℕ)
      (hinc : st.trailSize < k) (hbd : k ≤ maxTrailSize st.clauses) :
      NLSATStep sel fb oracle st { st with trailSize := k } false
  | conflictExplain (st : NLSATState n) (h : st.halted = false)
      {i : ℕ} (hi : i ≤ n) (P : Finset (Poly i)) (s : Fin i → ℝ)
      (hP : ∀ p ∈ P, embedPoly hi p ∈ clausePolys st.clauses)
      (C_base : NLSATClause n) (hC_base : ∀ l ∈ C_base, l ∈ clauseLiterals st.clauses)
      (newTrail : ℕ) (hnewTrail : newTrail ≤ maxTrailSize st.clauses)
      (hnew : (C_base ∪ cellNegationLiterals hi
          (apxExplainWithFallback sel fb (oracle st.nCells) hi P s)) ∉ st.clauses) :
      NLSATStep sel fb oracle st
        { halted := false
          clauses := insert (C_base ∪ cellNegationLiterals hi
            (apxExplainWithFallback sel fb (oracle st.nCells) hi P s)) st.clauses
          nCells := if apxCriteriaFired sel (oracle st.nCells) P s
            then st.nCells + 1 else st.nCells
          trailSize := newTrail }
        (apxCriteriaFired sel (oracle st.nCells) P s)

/-- A valid execution trace of NLSAT starting from an initial well-indexed clause set `F₀`. -/
structure NLSATRun {n : ℕ} (sel : ResultantSelector) (fb : FiniteBasisBackend n)
    (oracle : StatefulApxOracle) (F₀ : Finset (NLSATClause n)) where
  /-- Solver configuration at step `t`. -/
  state : ℕ → NLSATState n
  /-- Whether `apx-criteria` returned `true` at step `t`. -/
  firedAt : ℕ → Bool
  /-- Initial state starts at `F₀`, `nCells = 0`, `trailSize = 0`. -/
  init : state 0 = { halted := false, clauses := F₀, nCells := 0, trailSize := 0 }
  /-- Every initial clause is well-indexed. -/
  init_wellIndexed : ∀ C ∈ F₀, ∀ l ∈ C, l.WellIndexed
  /-- Every step follows a valid `NLSATStep`. -/
  step : ∀ t, NLSATStep sel fb oracle (state t) (state (t + 1)) (firedAt t)

/-- A run terminates iff it reaches a halted (`SAT`/`UNSAT`) state at some finite step `T`. -/
def NLSATRun.Terminates {n : ℕ} {sel : ResultantSelector} {fb : FiniteBasisBackend n}
    {oracle : StatefulApxOracle} {F₀ : Finset (NLSATClause n)}
    (run : NLSATRun sel fb oracle F₀) : Prop :=
  ∃ T : ℕ, (run.state T).halted = true

/-- Characterization of `NLSATRun.Terminates`. -/
theorem NLSATRun.terminates_iff {n : ℕ} {sel : ResultantSelector} {fb : FiniteBasisBackend n}
    {oracle : StatefulApxOracle} {F₀ : Finset (NLSATClause n)}
    (run : NLSATRun sel fb oracle F₀) :
    run.Terminates ↔ ∃ T : ℕ, (run.state T).halted = true := Iff.rfl

private lemma halted_mono_and_not_fired {n : ℕ} {sel : ResultantSelector}
    {fb : FiniteBasisBackend n} {oracle : StatefulApxOracle} {F₀ : Finset (NLSATClause n)}
    (run : NLSATRun sel fb oracle F₀) {T : ℕ} (hT : (run.state T).halted = true) :
    ∀ k : ℕ, (run.state (T + k)).halted = true ∧ run.firedAt (T + k) = false := by
  intro k
  induction k with
  | zero =>
    have hstep := run.step T
    generalize hs1 : run.state T = s1, hs2 : run.state (T + 1) = s2,
      hf : run.firedAt T = fl at hstep
    cases hstep with
    | stutter h => exact ⟨h, rfl⟩
    | halt h => rw [hs1] at hT; simp [hT] at h
    | decideOrPropagate h _ _ _ => rw [hs1] at hT; simp [hT] at h
    | conflictExplain h _ _ _ _ _ _ _ _ _ => rw [hs1] at hT; simp [hT] at h
  | succ k ih =>
    have hstep := run.step (T + k)
    have hprev := ih.1
    generalize hs1 : run.state (T + k) = s1, hs2 : run.state (T + k + 1) = s2,
      hf : run.firedAt (T + k) = fl at hstep
    cases hstep with
    | stutter h_outer =>
      have hnext : (run.state (T + (k + 1))).halted = true := by
        rw [← Nat.add_assoc, hs2]; exact h_outer
      have hstep' := run.step (T + (k + 1))
      generalize hs1' : run.state (T + (k + 1)) = s1',
        hs2' : run.state (T + (k + 1) + 1) = s2',
        hf' : run.firedAt (T + (k + 1)) = fl' at hstep'
      cases hstep' with
      | stutter _ => exact ⟨h_outer, rfl⟩
      | halt h => rw [hs1'] at hnext; simp [hnext] at h
      | decideOrPropagate h _ _ _ => rw [hs1'] at hnext; simp [hnext] at h
      | conflictExplain h _ _ _ _ _ _ _ _ _ => rw [hs1'] at hnext; simp [hnext] at h
    | halt h => rw [hs1] at hprev; simp [hprev] at h
    | decideOrPropagate h _ _ _ => rw [hs1] at hprev; simp [hprev] at h
    | conflictExplain h _ _ _ _ _ _ _ _ _ => rw [hs1] at hprev; simp [hprev] at h

private lemma wellIndexed_of_run {n : ℕ} {sel : ResultantSelector} {fb : FiniteBasisBackend n}
    {oracle : StatefulApxOracle} {F₀ : Finset (NLSATClause n)}
    (run : NLSATRun sel fb oracle F₀) :
    ∀ t, ∀ C ∈ (run.state t).clauses, ∀ l ∈ C, l.WellIndexed := by
  classical
  intro t
  induction t with
  | zero =>
    rw [run.init]
    exact run.init_wellIndexed
  | succ t ih =>
    have hstep := run.step t
    generalize hs1 : run.state t = s1, hs2 : run.state (t + 1) = s2,
      hf : run.firedAt t = fl at hstep
    cases hstep with
    | stutter _ => rw [← hs1]; exact ih
    | halt _ => dsimp only; rw [← hs1]; exact ih
    | decideOrPropagate _ _ _ _ => dsimp only; rw [← hs1]; exact ih
    | conflictExplain _ hi P s _ C_base hC_base _ _ _ =>
      dsimp only
      intro C hC l hl
      rcases Finset.mem_insert.mp hC with rfl | hC_old
      · rcases Finset.mem_union.mp hl with hl_base | hl_cell
        · obtain ⟨C', hC', hl'⟩ := mem_clauseLiterals_iff.mp (hC_base l hl_base)
          rw [← hs1] at hC'
          exact ih C' hC' l hl'
        · exact wellIndexed_apxExplainWithFallback (oracle s1.nCells) hi P s l hl_cell
      · rw [← hs1] at hC_old
        exact ih C hC_old l hl

private lemma clauses_subset_succ {n : ℕ} {sel : ResultantSelector} {fb : FiniteBasisBackend n}
    {oracle : StatefulApxOracle} {F₀ : Finset (NLSATClause n)}
    (run : NLSATRun sel fb oracle F₀) (t : ℕ) :
    (run.state t).clauses ⊆ (run.state (t + 1)).clauses := by
  classical
  have hstep := run.step t
  generalize hs1 : run.state t = s1, hs2 : run.state (t + 1) = s2,
    hf : run.firedAt t = fl at hstep
  cases hstep with
  | stutter _ => exact Finset.Subset.refl _
  | halt _ => exact Finset.Subset.refl _
  | decideOrPropagate _ _ _ _ => exact Finset.Subset.refl _
  | conflictExplain _ _ _ _ _ _ _ _ _ _ => exact Finset.subset_insert _ _

/-- **Lemma 1 (Termination, `lem:termination`, `main.tex:785-787`)**: Let `fb` be a finite-basis
extension of `levelwiseSCC sel`. A run of NLSAT using `apx-scc` (with fallback `fb` on
nullification) terminates if and only if `apx-criteria(P_j, s_{[j]})` returns `true` only finitely
many times during that run. -/
theorem nlsat_apxSCC_terminates_iff {n : ℕ} {sel : ResultantSelector}
    {fb : FiniteBasisBackend n} (hext : IsLevelwiseExtension sel fb)
    {oracle : StatefulApxOracle} {F₀ : Finset (NLSATClause n)}
    (run : NLSATRun sel fb oracle F₀) :
    run.Terminates ↔ {t : ℕ | run.firedAt t = true}.Finite := by
  classical
  constructor
  · rintro ⟨T, hT⟩
    refine (Set.finite_lt_nat T).subset fun t ht ↦ ?_
    by_contra hlt
    have hge : T ≤ t := Nat.le_of_not_lt hlt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hnf := (halted_mono_and_not_fired run hT k).2
    rw [Set.mem_ofPred_eq, hnf] at ht
    cases ht
  · intro hfin
    obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℕ, ∀ t ≥ T₀, run.firedAt t = false := by
      rcases Set.eq_empty_or_nonempty {t : ℕ | run.firedAt t = true} with hempty | _
      · refine ⟨0, fun t _ ↦ Bool.eq_false_iff.mpr fun ht ↦ ?_⟩
        have : t ∈ ({t : ℕ | run.firedAt t = true} : Set ℕ) := ht
        rw [hempty] at this
        exact this
      · obtain ⟨M, hM⟩ := hfin.bddAbove
        refine ⟨M + 1, fun t ht ↦ Bool.eq_false_iff.mpr fun hf ↦ ?_⟩
        have hle : t ≤ M := hM hf
        omega
    obtain ⟨B, hP₀B, hB_closed⟩ := fb.finiteBasis (clausePolys (run.state T₀).clauses)
    have hpolys_in_B : ∀ k : ℕ, clausePolys (run.state (T₀ + k)).clauses ⊆ B := by
      intro k
      induction k with
      | zero => exact hP₀B
      | succ k ih =>
        have hnf : run.firedAt (T₀ + k) = false := hT₀ (T₀ + k) (Nat.le_add_right T₀ k)
        have hstep := run.step (T₀ + k)
        rw [← Nat.add_assoc]
        generalize hs1 : run.state (T₀ + k) = s1, hs2 : run.state (T₀ + k + 1) = s2,
          hf : run.firedAt (T₀ + k) = fl at hstep
        cases hstep with
        | stutter _ => rw [← hs1]; exact ih
        | halt _ => dsimp only; rw [← hs1]; exact ih
        | decideOrPropagate _ _ _ _ => dsimp only; rw [← hs1]; exact ih
        | conflictExplain _ hi P s hP C_base hC_base _ _ _ =>
          have hnf_fired : apxCriteriaFired sel (oracle s1.nCells) P s = false :=
            hf.symm.trans hnf
          have heq_fb := apxExplainWithFallback_eq_fb_of_not_fired hext
            (oracle s1.nCells) hi P s hnf_fired
          dsimp only
          intro p hp
          obtain ⟨C, hC, l, hl, rfl⟩ := mem_clausePolys_iff.mp hp
          rcases Finset.mem_insert.mp hC with rfl | hC_old
          · rcases Finset.mem_union.mp hl with hl_base | hl_cell
            · obtain ⟨C', hC', hl'⟩ := mem_clauseLiterals_iff.mp (hC_base l hl_base)
              rw [← hs1] at hC'
              exact ih (mem_clausePolys_iff.mpr ⟨C', hC', l, hl', rfl⟩)
            · rw [heq_fb] at hl_cell
              exact hB_closed hi P s (fun q hq ↦ ih (hs1 ▸ hP q hq)) l hl_cell
          · rw [← hs1] at hC_old
            exact ih (mem_clausePolys_iff.mpr ⟨C, hC_old, l, hl, rfl⟩)
    let allB : Finset (NLSATClause n) := (finite_clauses_over_basis B).toFinset
    have hclauses_sub : ∀ k : ℕ, (run.state (T₀ + k)).clauses ⊆ allB := by
      intro k C hC
      rw [Set.Finite.mem_toFinset]
      intro l hl
      exact ⟨wellIndexed_of_run run (T₀ + k) C hC l hl,
        hpolys_in_B k (mem_clausePolys_iff.mpr ⟨C, hC, l, hl, rfl⟩)⟩
    have hcard_le : ∀ k : ℕ, (run.state (T₀ + k)).clauses.card ≤ allB.card :=
      fun k ↦ Finset.card_le_card (hclauses_sub k)
    have hstab : ∃ k₁ : ℕ, ∀ k ≥ k₁,
        (run.state (T₀ + k)).clauses = (run.state (T₀ + k₁)).clauses := by
      let S : Set ℕ := Set.range fun k ↦ (run.state (T₀ + k)).clauses.card
      have hSne : S.Nonempty := ⟨_, 0, rfl⟩
      have hSbdd : BddAbove S := ⟨allB.card, by rintro _ ⟨k, rfl⟩; exact hcard_le k⟩
      obtain ⟨k₁, hk₁⟩ := Nat.sSup_mem hSne hSbdd
      dsimp only at hk₁
      refine ⟨k₁, fun k hk ↦ ?_⟩
      have hsub : (run.state (T₀ + k₁)).clauses ⊆ (run.state (T₀ + k)).clauses := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        clear hk hk₁
        induction m with
        | zero => exact Finset.Subset.refl _
        | succ m ih =>
          rw [show T₀ + (k₁ + (m + 1)) = (T₀ + (k₁ + m)) + 1 by omega]
          exact ih.trans (clauses_subset_succ run _)
      have hle : (run.state (T₀ + k)).clauses.card ≤ (run.state (T₀ + k₁)).clauses.card := by
        rw [hk₁]
        exact le_csSup hSbdd ⟨k, rfl⟩
      exact (Finset.eq_of_subset_of_card_le hsub hle).symm
    obtain ⟨k₁, hk₁⟩ := hstab
    let T₁ := T₀ + k₁
    let M := maxTrailSize (run.state T₁).clauses
    have hno_conflict : ∀ m : ℕ, (run.state (T₁ + m)).halted = false →
        (run.state (T₁ + m + 1)).halted = true ∨
        ((run.state (T₁ + m)).trailSize < (run.state (T₁ + m + 1)).trailSize ∧
          (run.state (T₁ + m + 1)).trailSize ≤ M) := by
      intro m hnh
      have hstep := run.step (T₁ + m)
      have hcl_eq : (run.state (T₁ + m)).clauses = (run.state T₁).clauses := by
        simpa [T₁, Nat.add_assoc] using hk₁ (k₁ + m) (Nat.le_add_right k₁ m)
      have hcl_next : (run.state (T₁ + m + 1)).clauses = (run.state T₁).clauses := by
        simpa [T₁, Nat.add_assoc] using hk₁ (k₁ + m + 1) (by omega)
      generalize hs1 : run.state (T₁ + m) = s1, hs2 : run.state (T₁ + m + 1) = s2,
        hf : run.firedAt (T₁ + m) = fl at hstep
      cases hstep with
      | stutter h => rw [hs1] at hnh; simp [hnh] at h
      | halt _ => exact Or.inl rfl
      | decideOrPropagate _ k hinc hbd =>
        right
        exact ⟨hinc, by dsimp only; rw [← hs1, hcl_eq] at hbd; exact hbd⟩
      | conflictExplain _ hi P s _ C_base _ _ _ hnew =>
        exfalso
        have hmem : (C_base ∪ cellNegationLiterals hi
            (apxExplainWithFallback sel fb (oracle s1.nCells) hi P s)) ∈ s1.clauses := by
          have h1 : (insert (C_base ∪ cellNegationLiterals hi
                (apxExplainWithFallback sel fb (oracle s1.nCells) hi P s)) s1.clauses) =
              s1.clauses := by
            have hcl := hcl_next.trans hcl_eq.symm
            rw [hs1, hs2] at hcl
            exact hcl
          have h2 : (C_base ∪ cellNegationLiterals hi
              (apxExplainWithFallback sel fb (oracle s1.nCells) hi P s)) ∈
              insert (C_base ∪ cellNegationLiterals hi
                (apxExplainWithFallback sel fb (oracle s1.nCells) hi P s))
                s1.clauses := Finset.mem_insert_self _ _
          exact h1 ▸ h2
        exact hnew hmem
    by_contra hnot_term
    have hnever : ∀ t : ℕ, (run.state t).halted = false := fun t ↦
      Bool.eq_false_iff.mpr fun ht ↦ hnot_term ⟨t, ht⟩
    have hgrow : ∀ m : ℕ, m ≤ (run.state (T₁ + m)).trailSize := by
      intro m
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        rcases hno_conflict m (hnever (T₁ + m)) with hhalt | ⟨hlt, _⟩
        · exact absurd hhalt (by rw [hnever]; decide)
        · rw [← Nat.add_assoc]; omega
    rcases hno_conflict M (hnever (T₁ + M)) with hhalt | ⟨hlt, hle⟩
    · exact absurd hhalt (by rw [hnever]; decide)
    · have hM := hgrow M
      omega

/-! ### Fixed-Threshold Termination Criterion (`main.tex:789-790`) -/

/-- `nCells` increases by `1` on steps where `firedAt t = true` and stays unchanged otherwise. -/
theorem nCells_succ_eq {n : ℕ} {sel : ResultantSelector} {fb : FiniteBasisBackend n}
    {oracle : StatefulApxOracle} {F₀ : Finset (NLSATClause n)}
    (run : NLSATRun sel fb oracle F₀) (t : ℕ) :
    (run.state (t + 1)).nCells =
      if run.firedAt t then (run.state t).nCells + 1 else (run.state t).nCells := by
  have hstep := run.step t
  generalize hs1 : run.state t = s1, hs2 : run.state (t + 1) = s2,
    hf : run.firedAt t = fl at hstep
  cases hstep with
  | stutter _ => rfl
  | halt _ => rfl
  | decideOrPropagate _ _ _ _ => rfl
  | conflictExplain _ _ _ _ _ _ _ _ _ _ => rfl

/-- `nCells` is monotone non-decreasing along a run. -/
theorem nCells_mono {n : ℕ} {sel : ResultantSelector} {fb : FiniteBasisBackend n}
    {oracle : StatefulApxOracle} {F₀ : Finset (NLSATClause n)}
    (run : NLSATRun sel fb oracle F₀) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (run.state t₁).nCells ≤ (run.state t₂).nCells := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep := nCells_succ_eq run (t₁ + k)
    rw [← Nat.add_assoc]
    split_ifs at hstep <;> omega

/-- If `nCells` is uniformly bounded by `K`, then `apx-criteria` fires at most `K` times. -/
theorem finite_firedAt_of_nCells_bounded {n : ℕ} {sel : ResultantSelector}
    {fb : FiniteBasisBackend n} {oracle : StatefulApxOracle} {F₀ : Finset (NLSATClause n)}
    (run : NLSATRun sel fb oracle F₀) {K : ℕ} (hK : ∀ t, (run.state t).nCells ≤ K) :
    {t : ℕ | run.firedAt t = true}.Finite := by
  have hinj : Set.InjOn (fun t ↦ (run.state t).nCells) {t : ℕ | run.firedAt t = true} := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have h1 : (run.state t₁).nCells + 1 = (run.state (t₁ + 1)).nCells := by
        rw [nCells_succ_eq, ht₁]; simp
      have h2 := nCells_mono run (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_eq_add_one] at h2
      omega
    · rfl
    · have h1 : (run.state t₂).nCells + 1 = (run.state (t₂ + 1)).nCells := by
        rw [nCells_succ_eq, ht₂]; simp
      have h2 := nCells_mono run (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_eq_add_one] at h2
      omega
  refine Set.Finite.of_finite_image ?_ hinj
  refine (Set.finite_le_nat K).subset ?_
  rintro _ ⟨t, _, rfl⟩
  exact hK t

/-- **Fixed-threshold termination criterion (`main.tex:789-790`)**: if `apx-criteria` always returns
`false` once `n_cells ≥ K`, then every NLSAT run using `apx-scc` terminates. -/
theorem terminates_of_fixedThreshold {n : ℕ} {sel : ResultantSelector}
    {fb : FiniteBasisBackend n} (hext : IsLevelwiseExtension sel fb)
    {oracle : StatefulApxOracle} {K : ℕ}
    (hcap : ∀ k ≥ K, ∀ {j : ℕ} (P : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ),
      (oracle k).criteria P s = false)
    {F₀ : Finset (NLSATClause n)} (run : NLSATRun sel fb oracle F₀) :
    run.Terminates := by
  have hnot_fired_ge : ∀ k ≥ K, ∀ {i : ℕ} (P : Finset (Poly i)) (s : Fin i → ℝ),
      apxCriteriaFired sel (oracle k) P s = false := by
    intro k hk i
    induction i with
    | zero => intro _ _; rfl
    | succ j ih =>
      intro P s
      unfold apxCriteriaFired
      dsimp only
      by_cases hnull : ∃ p ∈ topPolys P, IsNullified p (Fin.init s)
      · simp [hnull]
      · simp only [hnull, ↓reduceIte, hcap k hk, Bool.false_eq_true, Finset.union_empty,
          Bool.false_or]
        exact ih _ _
  have hle : ∀ t, (run.state t).nCells ≤ K := by
    intro t
    induction t with
    | zero =>
      rw [run.init]
      exact Nat.zero_le K
    | succ t ih =>
      rw [nCells_succ_eq]
      by_cases hlt : (run.state t).nCells < K
      · split_ifs <;> omega
      · have hge : K ≤ (run.state t).nCells := Nat.le_of_not_lt hlt
        have hnf : run.firedAt t = false := by
          have hstep := run.step t
          generalize hs1 : run.state t = s1, hs2 : run.state (t + 1) = s2,
            hf : run.firedAt t = fl at hstep
          cases hstep with
          | stutter _ => rfl
          | halt _ => rfl
          | decideOrPropagate _ _ _ _ => rfl
          | conflictExplain _ hi P s _ _ _ _ _ _ =>
            rw [hs1] at hge
            exact hnot_fired_ge s1.nCells hge P s
        simp [hnf, ih]
  exact (nlsat_apxSCC_terminates_iff hext run).mpr (finite_firedAt_of_nCells_bounded run hle)

end Papers.arxiv_2512_14269
