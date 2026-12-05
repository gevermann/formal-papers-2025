module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Erika Ábrahám, "A Variant
   of Non-uniform Cylindrical Algebraic Decomposition for Real Quantifier Elimination",
   arXiv:2508.00505, https://arxiv.org/abs/2508.00505. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00505.Semialgebraic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Maximal Sign-Invariant Cells, Implicants, Algorithm 4, and Covering Minimality

This module formalizes:
* Properties of the inclusion-maximal `P`-sign-invariant cell `maxSignInvariantCell` (`C(P, s)`).
* **Definition 2.1 (`IsImplicant`)** and **Algorithm 4 (`choose_enclosing_cell`)** unconditionally
  realized via `chooseEnclosingCell` and `chooseEnclosingCell_spec`.
* Concrete verified instances of **Example 2.1** (`main.tex:430-434`).
* Formalization Note disproof `not_isMinimalCoveringLiteral` for Definition 2.3 (`main.tex:500`),
  paired with non-vacuity witnesses for the repaired proper-subset `IsMinimalCovering`.
-/

public section

open Set Function Polynomial MvPolynomial

namespace Papers.arxiv_2508_00505

/-! ### Inclusion-maximal `P`-sign-invariant cell `C(P, s)` (`main.tex:583`) -/

/-- The sample point `s` belongs to `signEqSet P s`. -/
@[simp]
theorem mem_signEqSet_self {i : ℕ} (P : Finset (MvPolynomial (Fin i) ℚ)) (s : Fin i → ℝ) :
    s ∈ signEqSet P s :=
  fun _ _ ↦ rfl

/-- The sample point `s` belongs to `maxSignInvariantCell P s`. -/
@[simp]
theorem mem_maxSignInvariantCell_self {i : ℕ} (P : Finset (MvPolynomial (Fin i) ℚ))
    (s : Fin i → ℝ) : s ∈ maxSignInvariantCell P s :=
  mem_connectedComponentIn (mem_signEqSet_self P s)

/-- `maxSignInvariantCell P s` is a subset of `signEqSet P s`. -/
theorem maxSignInvariantCell_subset_signEqSet {i : ℕ} (P : Finset (MvPolynomial (Fin i) ℚ))
    (s : Fin i → ℝ) : maxSignInvariantCell P s ⊆ signEqSet P s :=
  connectedComponentIn_subset (signEqSet P s) s

/-- `maxSignInvariantCell P s` is a cell (nonempty and connected). -/
theorem isCell_maxSignInvariantCell {i : ℕ} (P : Finset (MvPolynomial (Fin i) ℚ))
    (s : Fin i → ℝ) : IsCell (maxSignInvariantCell P s) :=
  ⟨⟨s, mem_maxSignInvariantCell_self P s⟩, isPreconnected_connectedComponentIn⟩

/-- Every `p ∈ P` is sign-invariant on `maxSignInvariantCell P s`. -/
theorem signInvariantPoly_maxSignInvariantCell {i : ℕ} {P : Finset (MvPolynomial (Fin i) ℚ)}
    {s : Fin i → ℝ} {p : MvPolynomial (Fin i) ℚ} (hp : p ∈ P) :
    SignInvariantPoly p (maxSignInvariantCell P s) := by
  rw [signInvariantPoly_iff, TauCeti.signInvariant_def]
  intro x hx y hy
  have hx' := maxSignInvariantCell_subset_signEqSet P s hx p hp
  have hy' := maxSignInvariantCell_subset_signEqSet P s hy p hp
  exact hx'.trans hy'.symm

/-- Inclusion-maximality of `C(P, s)`: every preconnected `P`-sign-invariant set containing `s` is
contained in `maxSignInvariantCell P s`. -/
theorem subset_maxSignInvariantCell {i : ℕ} {P : Finset (MvPolynomial (Fin i) ℚ)}
    {s : Fin i → ℝ} {R : Set (Fin i → ℝ)} (hconn : IsPreconnected R) (hs : s ∈ R)
    (hsign : ∀ p ∈ P, SignInvariantPoly p R) :
    R ⊆ maxSignInvariantCell P s :=
  hconn.subset_connectedComponentIn hs fun x hx p hp ↦
    (TauCeti.signInvariant_def.1 (hsign p hp)) x hx s hs

/-- Monotonicity of `C(P, s)` (antitone in `P`): adding polynomials shrinks the cell. -/
theorem maxSignInvariantCell_mono {i : ℕ} {P₁ P₂ : Finset (MvPolynomial (Fin i) ℚ)}
    (hP : P₁ ⊆ P₂) (s : Fin i → ℝ) :
    maxSignInvariantCell P₂ s ⊆ maxSignInvariantCell P₁ s :=
  connectedComponentIn_mono s fun _ hx p hp ↦ hx p (hP hp)

/-- `C(P₁ ∪ P₂, s) ⊆ C(P₁, s) ∩ C(P₂, s)`. -/
theorem maxSignInvariantCell_union_subset {i : ℕ}
    (P₁ P₂ : Finset (MvPolynomial (Fin i) ℚ)) (s : Fin i → ℝ) :
    maxSignInvariantCell (P₁ ∪ P₂) s ⊆
      maxSignInvariantCell P₁ s ∩ maxSignInvariantCell P₂ s :=
  subset_inter
    (maxSignInvariantCell_mono Finset.subset_union_left s)
    (maxSignInvariantCell_mono Finset.subset_union_right s)

/-- With no polynomials, `C(∅, s) = ℝⁱ`. -/
@[simp]
theorem maxSignInvariantCell_empty {i : ℕ} (s : Fin i → ℝ) :
    maxSignInvariantCell (∅ : Finset (MvPolynomial (Fin i) ℚ)) s = Set.univ := by
  have h : signEqSet (∅ : Finset (MvPolynomial (Fin i) ℚ)) s = Set.univ := by
    ext x; simp [mem_signEqSet_iff]
  rw [maxSignInvariantCell_eq, h]
  exact isPreconnected_univ.connectedComponentIn (mem_univ s)

/-! ### Implicants (Definition 2.1) and Algorithm 4 (`choose_enclosing_cell`) -/

/-- Constraints with equal signs on `R` are truth-invariant on `R`. -/
theorem Constraint.eval_iff_of_sign_eq {n : ℕ} (c : Constraint n) {s t : Fin n → ℝ}
    (h : SignType.sign (evalQ s c.poly) = SignType.sign (evalQ t c.poly)) :
    c.eval s ↔ c.eval t := by
  rcases c with ⟨p, op⟩
  dsimp only at h
  have hz : evalQ s p = 0 ↔ evalQ t p = 0 := by
    rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]
  have hlt : evalQ s p < 0 ↔ evalQ t p < 0 := by
    rw [← sign_eq_neg_one_iff, h, sign_eq_neg_one_iff]
  have hgt : 0 < evalQ s p ↔ 0 < evalQ t p := by
    rw [← sign_eq_one_iff, h, sign_eq_one_iff]
  cases op with
  | eq => exact hz
  | ne => exact not_congr hz
  | lt => exact hlt
  | gt => exact hgt
  | le =>
    change evalQ s p ≤ 0 ↔ evalQ t p ≤ 0
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hlt, hz]
  | ge =>
    change 0 ≤ evalQ s p ↔ 0 ≤ evalQ t p
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hgt, eq_comm, eq_comm (a := (0 : ℝ)), hz]

/-- If every polynomial in `φ.polys` has the same sign at `s` and `t`, then `φ.eval s ↔ φ.eval t`.
-/
theorem QFFormula.eval_iff_of_sign_eq {n : ℕ} (φ : QFFormula n) {s t : Fin n → ℝ}
    (h : ∀ p ∈ φ.polys, SignType.sign (evalQ s p) = SignType.sign (evalQ t p)) :
    φ.eval s ↔ φ.eval t := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | atom c =>
    exact c.eval_iff_of_sign_eq
      (h c.poly ((QFFormula.mem_polys_iff (.atom c) c.poly).2 ⟨c, by simp, rfl⟩))
  | not φ ih =>
    simp only [QFFormula.eval_not]
    exact not_congr (ih fun p hp ↦ h p (by
      rw [QFFormula.mem_polys_iff] at hp ⊢
      simpa using hp))
  | and φ ψ ihφ ihψ =>
    simp only [QFFormula.eval_and]
    refine and_congr
      (ihφ fun p hp ↦ h p ?_)
      (ihψ fun p hp ↦ h p ?_)
    · rw [QFFormula.mem_polys_iff] at hp ⊢
      obtain ⟨c, hc, rfl⟩ := hp
      exact ⟨c, (QFFormula.mem_constraints_and φ ψ c).2 (Or.inl hc), rfl⟩
    · rw [QFFormula.mem_polys_iff] at hp ⊢
      obtain ⟨c, hc, rfl⟩ := hp
      exact ⟨c, (QFFormula.mem_constraints_and φ ψ c).2 (Or.inr hc), rfl⟩
  | or φ ψ ihφ ihψ =>
    simp only [QFFormula.eval_or]
    refine or_congr
      (ihφ fun p hp ↦ h p ?_)
      (ihψ fun p hp ↦ h p ?_)
    · rw [QFFormula.mem_polys_iff] at hp ⊢
      obtain ⟨c, hc, rfl⟩ := hp
      exact ⟨c, (QFFormula.mem_constraints_or φ ψ c).2 (Or.inl hc), rfl⟩
    · rw [QFFormula.mem_polys_iff] at hp ⊢
      obtain ⟨c, hc, rfl⟩ := hp
      exact ⟨c, (QFFormula.mem_constraints_or φ ψ c).2 (Or.inr hc), rfl⟩

/-- An implicant `ψ` of `φ` at `s ∈ ℝᵏ` certifies that `φ` is truth-invariant on `C(ψ.polys, s)`.
-/
theorem IsImplicant.truthInvariant_maxSignInvariantCell {k : ℕ} {s : Fin k → ℝ}
    {φ : PrenexFormula k} {ψ : QFFormula k} (himp : IsImplicant le_rfl s φ ψ) :
    ∃ t : Bool, ∀ s' ∈ maxSignInvariantCell ψ.polys s, (φ.eval s' ↔ t = true) := by
  rcases isImplicant_iff.1 himp with ⟨_, hψs, hpos | hneg⟩
  · refine ⟨true, fun s' hs' ↦ ?_⟩
    have hψ' : ψ.eval s' :=
      (ψ.eval_iff_of_sign_eq fun p hp ↦
        (maxSignInvariantCell_subset_signEqSet ψ.polys s hs' p hp)).2 hψs
    exact ⟨fun _ ↦ rfl, fun _ ↦ hpos s' (by simpa using hψ')⟩
  · refine ⟨false, fun s' hs' ↦ ?_⟩
    have hψ' : ψ.eval s' :=
      (ψ.eval_iff_of_sign_eq fun p hp ↦
        (maxSignInvariantCell_subset_signEqSet ψ.polys s hs' p hp)).2 hψs
    exact ⟨fun hφ ↦ (hneg s' (by simpa using hψ') hφ).elim, fun h ↦ by cases h⟩

/-- Restrict a rational polynomial `p ∈ ℚ[x₁, …, xₙ]` to `ℚ[x₁, …, xⱼ]` (`j ≤ n`) by substituting
`0` for variables with index `≥ j`. -/
noncomputable def restrictPoly {j n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    MvPolynomial (Fin j) ℚ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun k : Fin n ↦ if hk : k.val < j then MvPolynomial.X ⟨k.val, hk⟩ else 0) p

/-- Embedding a restricted polynomial of level `≤ j` recovers the original polynomial. -/
theorem embedPoly_restrictPoly_of_polyLevel_le {j n : ℕ} (h : j ≤ n)
    {p : MvPolynomial (Fin n) ℚ} (hp : polyLevel p ≤ j) :
    embedPoly h (restrictPoly p) = p := by
  rw [embedPoly_eq_rename]
  unfold restrictPoly
  have hmap : ∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename (Fin.castLE h)
        (MvPolynomial.eval₂ MvPolynomial.C
          (fun k : Fin n ↦ if hk : k.val < j then MvPolynomial.X ⟨k.val, hk⟩ else 0) q) =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun k : Fin n ↦ if hk : k.val < j then MvPolynomial.X k else 0) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a k ha =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, ha]
      congr 1
      split_ifs with hk
      · simp [MvPolynomial.rename_X]
      · simp
  rw [hmap p]
  calc MvPolynomial.eval₂ MvPolynomial.C
        (fun k : Fin n ↦ if hk : k.val < j then MvPolynomial.X k else 0) p
      = MvPolynomial.eval₂ MvPolynomial.C MvPolynomial.X p := by
        refine MvPolynomial.eval₂_congr MvPolynomial.C _ _ fun {k c} hkc hc ↦ ?_
        have hk : k ∈ p.vars := by
          rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
          exact ⟨c, hc, hkc⟩
        have hkj : k.val < j := polyLevel_le_iff.1 hp k hk
        simp [hkj]
    _ = p := by simp

/-- Evaluating `restrictPoly p` at `s ∈ ℝʲ` agrees with evaluating `p` at `padZero s` whenever
`polyLevel p ≤ j`. -/
theorem evalQ_restrictPoly {j n : ℕ} (h : j ≤ n) {p : MvPolynomial (Fin n) ℚ}
    (hp : polyLevel p ≤ j) (s : Fin j → ℝ) :
    evalQ s (restrictPoly p) = evalQ (padZero s) p := by
  have h1 : evalQ (padZero s) (embedPoly h (restrictPoly p)) = evalQ (padZero s) p := by
    rw [embedPoly_restrictPoly_of_polyLevel_le h hp]
  rw [evalQ_embedPoly] at h1
  have hproj : projPrefix j h (padZero s) = s := by
    ext k
    simp [projPrefix_apply, padZero_apply, k.isLt]
  rwa [hproj] at h1

/-- If `x : Fin n → ℝ` extends `s : Fin j → ℝ`, then `(φ.partialEval s).eval x ↔ φ.eval x`. -/
theorem QFFormula.eval_partialEval_of_projPrefix {j n : ℕ} (h : j ≤ n) (s : Fin j → ℝ)
    (φ : QFFormula n) (x : Fin n → ℝ) (hx : projPrefix j h x = s) :
    (φ.partialEval s).eval x ↔ φ.eval x := by
  induction φ with
  | tt => simp
  | ff => simp
  | atom c =>
    by_cases hlev : polyLevel c.poly ≤ j
    · have heq : evalQ x c.poly = evalQ (padZero s) c.poly :=
        evalQ_eq_of_polyLevel_le hlev fun k hk ↦ by
          have := congrFun hx ⟨k.val, hk⟩
          simpa [projPrefix_apply, padZero_apply, hk] using this
      by_cases hev : c.eval (padZero s)
      · rw [QFFormula.partialEval_atom_of_le_pos s c hlev hev]
        simp only [QFFormula.eval_tt, QFFormula.eval_atom, Constraint.eval_iff] at hev ⊢
        rw [heq]
        exact ⟨fun _ ↦ hev, fun _ ↦ trivial⟩
      · rw [QFFormula.partialEval_atom_of_le_neg s c hlev hev]
        simp only [QFFormula.eval_ff, QFFormula.eval_atom, Constraint.eval_iff] at hev ⊢
        rw [heq]
        exact ⟨False.elim, hev⟩
    · rw [QFFormula.partialEval_atom_of_gt s c hlev]
  | not φ ih =>
    rw [QFFormula.partialEval_not]
    simp only [QFFormula.eval_not, ih]
  | and φ ψ ihφ ihψ =>
    rw [QFFormula.partialEval_and]
    simp only [QFFormula.eval_and, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    rw [QFFormula.partialEval_or]
    simp only [QFFormula.eval_or, ihφ, ihψ]

/-- Extending to prenex formulas: if `x : Fin k → ℝ` satisfies `projPrefix j h x = s`, then
`(φ.partialEval s).eval x ↔ φ.eval x`. -/
theorem PrenexFormula.eval_partialEval_of_projPrefix {j k : ℕ} (h : j ≤ k) (s : Fin j → ℝ)
    (φ : PrenexFormula k) (x : Fin k → ℝ) (hx : projPrefix j h x = s) :
    (φ.partialEval s).eval x ↔ φ.eval x := by
  induction φ with
  | qf m =>
    rw [PrenexFormula.partialEval_qf]
    exact m.eval_partialEval_of_projPrefix h s x hx
  | quant q body ih =>
    have hsnoc (r : ℝ) : projPrefix j (Nat.le_succ_of_le h) (Fin.snoc x r) = s := by
      ext m
      have hm := congrFun hx m
      have hcast : Fin.castLE (Nat.le_succ_of_le h) m = (Fin.castLE h m).castSucc := rfl
      simp only [projPrefix_apply] at hm ⊢
      rw [hcast, Fin.snoc_castSucc]
      exact hm
    rw [PrenexFormula.partialEval_quant]
    cases q with
    | existsQ =>
      simp only [PrenexFormula.eval_quant_exists]
      exact exists_congr fun r ↦ ih (Nat.le_succ_of_le h) (Fin.snoc x r) (hsnoc r)
    | forallQ =>
      simp only [PrenexFormula.eval_quant_forall]
      exact forall_congr' fun r ↦ ih (Nat.le_succ_of_le h) (Fin.snoc x r) (hsnoc r)

/-- If two points `s, s' ∈ ℝʲ` agree on all constraints of `φ` with `polyLevel ≤ j`, then
`φ.partialEval s = φ.partialEval s'`. -/
theorem QFFormula.partialEval_eq_of_constraints_eq {j n : ℕ} {s s' : Fin j → ℝ}
    (φ : QFFormula n)
    (h : ∀ c ∈ φ.constraints, polyLevel c.poly ≤ j →
      (c.eval (padZero s) ↔ c.eval (padZero s'))) :
    φ.partialEval s = φ.partialEval s' := by
  induction φ with
  | tt => simp
  | ff => simp
  | atom c =>
    by_cases hlev : polyLevel c.poly ≤ j
    · have hiff := h c (by simp) hlev
      by_cases hs : c.eval (padZero s)
      · rw [QFFormula.partialEval_atom_of_le_pos s c hlev hs,
          QFFormula.partialEval_atom_of_le_pos s' c hlev (hiff.1 hs)]
      · rw [QFFormula.partialEval_atom_of_le_neg s c hlev hs,
          QFFormula.partialEval_atom_of_le_neg s' c hlev (mt hiff.2 hs)]
    · rw [QFFormula.partialEval_atom_of_gt s c hlev, QFFormula.partialEval_atom_of_gt s' c hlev]
  | not φ ih =>
    rw [QFFormula.partialEval_not, QFFormula.partialEval_not]
    exact congrArg QFFormula.not (ih fun c hc ↦ h c (by simpa using hc))
  | and φ ψ ihφ ihψ =>
    rw [QFFormula.partialEval_and, QFFormula.partialEval_and]
    exact congrArg₂ QFFormula.and
      (ihφ fun c hc ↦ h c ((QFFormula.mem_constraints_and φ ψ c).2 (Or.inl hc)))
      (ihψ fun c hc ↦ h c ((QFFormula.mem_constraints_and φ ψ c).2 (Or.inr hc)))
  | or φ ψ ihφ ihψ =>
    rw [QFFormula.partialEval_or, QFFormula.partialEval_or]
    exact congrArg₂ QFFormula.or
      (ihφ fun c hc ↦ h c ((QFFormula.mem_constraints_or φ ψ c).2 (Or.inl hc)))
      (ihψ fun c hc ↦ h c ((QFFormula.mem_constraints_or φ ψ c).2 (Or.inr hc)))

/-- Extending `partialEval_eq_of_constraints_eq` to prenex formulas. -/
theorem PrenexFormula.partialEval_eq_of_constraints_eq {j k : ℕ} {s s' : Fin j → ℝ}
    (φ : PrenexFormula k)
    (h : ∀ c ∈ φ.matrix.constraints, polyLevel c.poly ≤ j →
      (c.eval (padZero s) ↔ c.eval (padZero s'))) :
    φ.partialEval s = φ.partialEval s' := by
  induction φ with
  | qf m =>
    rw [PrenexFormula.partialEval_qf, PrenexFormula.partialEval_qf]
    exact congrArg PrenexFormula.qf (m.partialEval_eq_of_constraints_eq h)
  | quant q body ih =>
    rw [PrenexFormula.partialEval_quant, PrenexFormula.partialEval_quant]
    exact congrArg (PrenexFormula.quant q) (ih h)

/-- Conjunction of a list of quantifier-free formulas. -/
@[expose]
def QFFormula.conjList {n : ℕ} : List (QFFormula n) → QFFormula n
  | [] => .tt
  | φ :: rest => .and φ (conjList rest)

/-- Evaluating a conjunction list holds iff every formula in the list holds. -/
theorem QFFormula.eval_conjList {n : ℕ} (L : List (QFFormula n)) (s : Fin n → ℝ) :
    (QFFormula.conjList L).eval s ↔ ∀ φ ∈ L, φ.eval s := by
  induction L with
  | nil => simp [conjList]
  | cons φ rest ih => simp [conjList, QFFormula.eval_and, ih]

/-- Constraints occurring in `conjList L` are the union of constraints of members of `L`. -/
theorem QFFormula.mem_constraints_conjList {n : ℕ} (L : List (QFFormula n)) (c : Constraint n) :
    c ∈ (QFFormula.conjList L).constraints ↔ ∃ φ ∈ L, c ∈ φ.constraints := by
  induction L with
  | nil => simp [conjList]
  | cons φ rest ih =>
    simp only [conjList, QFFormula.mem_constraints_and, ih, List.mem_cons, exists_eq_or_imp]

/-- Canonical implicant of `φ : PrenexFormula k` at `s : Fin j → ℝ` (`j ≤ k`): conjunction of all
polarized constraints in `φ.matrix` having `polyLevel ≤ j`. -/
noncomputable def canonicalImplicant {j k : ℕ} (s : Fin j → ℝ) (φ : PrenexFormula k) :
    QFFormula j := by
  classical
  let cs : List (Constraint φ.totalVars) :=
    (φ.matrix.constraints.filter fun c ↦ polyLevel c.poly ≤ j).toList
  exact QFFormula.conjList (cs.map fun c ↦
    let c' : Constraint j := ⟨restrictPoly c.poly, c.op⟩
    if c'.eval s then .atom c' else .not (.atom c'))

/-- Whenever `φ[s] ≡ true` or `φ[s] ≡ false`, `canonicalImplicant s φ` is an honest implicant of
`φ` w.r.t. `s` (Definition 2.1, `main.tex:422-428`). -/
theorem isImplicant_canonicalImplicant {j k : ℕ} (h : j ≤ k) (s : Fin j → ℝ)
    (φ : PrenexFormula k) (hdec : (φ.partialEval s).IsValid ∨ (φ.partialEval s).IsUnsat) :
    IsImplicant h s φ (canonicalImplicant s φ) := by
  classical
  set cs := (φ.matrix.constraints.filter fun c ↦ polyLevel c.poly ≤ j).toList
  have hcs_mem (c : Constraint φ.totalVars) :
      c ∈ cs ↔ c ∈ φ.matrix.constraints ∧ polyLevel c.poly ≤ j := by
    simp [cs]
  refine isImplicant_iff.2 ⟨?_, ?_, ?_⟩
  · intro c hc
    unfold canonicalImplicant at hc
    rw [QFFormula.mem_constraints_conjList] at hc
    obtain ⟨ψ, hψ, hcψ⟩ := hc
    rw [List.mem_map] at hψ
    obtain ⟨d, hd, rfl⟩ := hψ
    have hd' := (hcs_mem d).1 hd
    have hceq : c = ⟨restrictPoly d.poly, d.op⟩ := by
      dsimp only at hcψ
      split_ifs at hcψ <;> simpa using hcψ
    subst hceq
    have hemb : Constraint.embed (h.trans φ.le_totalVars) ⟨restrictPoly d.poly, d.op⟩ = d := by
      cases d
      simp only [Constraint.embed_mk,
        embedPoly_restrictPoly_of_polyLevel_le (h.trans φ.le_totalVars) hd'.2]
    rw [hemb]
    exact hd'.1
  · unfold canonicalImplicant
    rw [QFFormula.eval_conjList]
    intro ψ hψ
    rw [List.mem_map] at hψ
    obtain ⟨d, _, rfl⟩ := hψ
    dsimp only
    split_ifs with hev
    · exact hev
    · exact hev
  · have hpeq (x : Fin k → ℝ) (hx : (canonicalImplicant s φ).eval (projPrefix j h x)) :
        φ.partialEval s = φ.partialEval (projPrefix j h x) := by
      refine φ.partialEval_eq_of_constraints_eq fun d hd hlev ↦ ?_
      have hdcs : d ∈ cs := (hcs_mem d).2 ⟨hd, hlev⟩
      unfold canonicalImplicant at hx
      rw [QFFormula.eval_conjList] at hx
      have hψ := hx _ (List.mem_map_of_mem hdcs)
      have hev_s : (⟨restrictPoly d.poly, d.op⟩ : Constraint j).eval s ↔ d.eval (padZero s) := by
        simp [evalQ_restrictPoly (h.trans φ.le_totalVars) hlev s]
      have hev_x : (⟨restrictPoly d.poly, d.op⟩ : Constraint j).eval (projPrefix j h x) ↔
          d.eval (padZero (projPrefix j h x)) := by
        simp [evalQ_restrictPoly (h.trans φ.le_totalVars) hlev (projPrefix j h x)]
      dsimp only at hψ
      split_ifs at hψ with hs
      · exact ⟨fun _ ↦ hev_x.1 hψ, fun _ ↦ hev_s.1 hs⟩
      · simp only [QFFormula.eval_not, QFFormula.eval_atom] at hψ
        exact ⟨fun h1 ↦ (hs (hev_s.2 h1)).elim, fun h2 ↦ (hψ (hev_x.2 h2)).elim⟩
    rcases hdec with hval | hunsat
    · refine Or.inl fun x hx ↦ ?_
      rw [← φ.eval_partialEval_of_projPrefix h (projPrefix j h x) x rfl, ← hpeq x hx]
      exact hval x
    · refine Or.inr fun x hx ↦ ?_
      rw [← φ.eval_partialEval_of_projPrefix h (projPrefix j h x) x rfl, ← hpeq x hx]
      exact hunsat x

/-- **Algorithm 4 (`choose_enclosing_cell`, `main.tex:787-792`)**: unconditionally realized via
`canonicalImplicant`. Given `φ : PrenexFormula i` and `s ∈ ℝⁱ` with `φ[s] ≡ true` or
`φ[s] ≡ false`, returns `(P, t)` where `P ⊆ ℚ[x₁, …, xᵢ]` is the polynomial set of the implicant
and `t` is the truth value of `φ` on `C(P, s)`. -/
noncomputable def chooseEnclosingCell {i : ℕ} (φ : PrenexFormula i) (s : Fin i → ℝ) :
    Finset (MvPolynomial (Fin i) ℚ) × Bool := by
  classical
  exact ((canonicalImplicant s φ).polys, decide (φ.eval s))

/-- **Soundness of Algorithm 4 (`choose_enclosing_cell`)**: whenever `φ[s] ≡ true` or
`φ[s] ≡ false`, `(P, t) := chooseEnclosingCell φ s` satisfies `φ(s') ↔ t = true` for all
`s' ∈ C(P, s)`, and every `p ∈ P` (embedded into `φ.totalVars`) belongs to `φ.matrix.polys`. -/
theorem chooseEnclosingCell_spec {i : ℕ} (φ : PrenexFormula i) (s : Fin i → ℝ)
    (hdec : (φ.partialEval s).IsValid ∨ (φ.partialEval s).IsUnsat) :
    let res := chooseEnclosingCell φ s
    (∀ s' ∈ maxSignInvariantCell res.1 s, (φ.eval s' ↔ res.2 = true)) ∧
    (∀ p ∈ res.1, embedPoly φ.le_totalVars p ∈ φ.matrix.polys) := by
  classical
  have himp := isImplicant_canonicalImplicant le_rfl s φ hdec
  obtain ⟨t, ht⟩ := himp.truthInvariant_maxSignInvariantCell
  have hts : (φ.eval s ↔ t = true) := ht s (mem_maxSignInvariantCell_self _ s)
  have hbeq : decide (φ.eval s) = t := by
    cases t <;> simp_all
  refine ⟨fun s' hs' ↦ ?_, fun p hp ↦ ?_⟩
  · simpa only [chooseEnclosingCell, hbeq] using ht s' hs'
  · simp only [chooseEnclosingCell] at hp
    rw [QFFormula.mem_polys_iff] at hp ⊢
    obtain ⟨c, hc, rfl⟩ := hp
    exact ⟨c.embed φ.le_totalVars, (isImplicant_iff.1 himp).1 c hc, rfl⟩

/-- When `φ = .qf m` is quantifier-free, `φ[s]` is automatically valid or unsatisfiable for every
`s ∈ ℝⁿ`. -/
theorem qf_partialEval_valid_or_unsat {n : ℕ} (m : QFFormula n) (s : Fin n → ℝ) :
    ((PrenexFormula.qf m).partialEval s).IsValid ∨
    ((PrenexFormula.qf m).partialEval s).IsUnsat := by
  have hconst (x : Fin n → ℝ) :
      ((PrenexFormula.qf m).partialEval s).eval x ↔ m.eval s := by
    rw [PrenexFormula.partialEval_qf]
    have h1 : (m.partialEval s).eval x ↔ (m.partialEval s).eval s := by
      induction m with
      | tt => simp
      | ff => simp
      | atom c =>
        have hlev : polyLevel c.poly ≤ n := polyLevel_le_iff.2 fun k _ ↦ k.isLt
        by_cases hev : c.eval (padZero s)
        · rw [QFFormula.partialEval_atom_of_le_pos s c hlev hev]; simp
        · rw [QFFormula.partialEval_atom_of_le_neg s c hlev hev]; simp
      | not φ ih =>
        rw [QFFormula.partialEval_not]
        simp only [QFFormula.eval_not, ih]
      | and φ ψ ihφ ihψ =>
        rw [QFFormula.partialEval_and]
        simp only [QFFormula.eval_and, ihφ, ihψ]
      | or φ ψ ihφ ihψ =>
        rw [QFFormula.partialEval_or]
        simp only [QFFormula.eval_or, ihφ, ihψ]
    have h2 : (m.partialEval s).eval s ↔ m.eval s :=
      m.eval_partialEval_of_projPrefix le_rfl s s (projPrefix_self s)
    exact h1.trans h2
  by_cases hs : m.eval s
  · exact Or.inl fun x ↦ (hconst x).2 hs
  · exact Or.inr fun x hx ↦ hs ((hconst x).1 hx)

/-! ### Example 2.1 (`main.tex:430-434`) verified instances -/

/-- Verified univariate implicant from **Example 2.1** (`main.tex:431`): for
`φ = x₁² > 0 ∧ (x₁ < 2 ∨ x₁ > 4)`, the formula `x₁² > 0 ∧ x₁ < 2` is an implicant w.r.t. `s = 1`.
-/
theorem example_2_1_univariate :
    let x₁ : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0
    let c₁ : Constraint 1 := ⟨x₁ ^ 2, .gt⟩
    let c₂ : Constraint 1 := ⟨x₁ - MvPolynomial.C 2, .lt⟩
    let c₃ : Constraint 1 := ⟨x₁ - MvPolynomial.C 4, .gt⟩
    let φ : PrenexFormula 1 := .qf (.and (.atom c₁) (.or (.atom c₂) (.atom c₃)))
    let ψ : QFFormula 1 := .and (.atom c₁) (.atom c₂)
    IsImplicant le_rfl (fun _ ↦ (1 : ℝ)) φ ψ := by
  dsimp only
  refine isImplicant_iff.2 ⟨?_, ?_, Or.inl ?_⟩
  · intro c hc
    change c.embed le_rfl ∈
      ((QFFormula.atom { poly := MvPolynomial.X 0 ^ 2, op := RelOp.gt }).and
        ((QFFormula.atom { poly := MvPolynomial.X 0 - MvPolynomial.C 2, op := RelOp.lt }).or
          (QFFormula.atom
            { poly := MvPolynomial.X 0 - MvPolynomial.C 4, op := RelOp.gt }))).constraints
    have hemb (d : Constraint 1) : d.embed le_rfl = d := by
      cases d
      simp [embedPoly_eq_rename]
    rw [hemb]
    simp only [QFFormula.mem_constraints_and, QFFormula.mem_constraints_or,
      QFFormula.constraints_atom, Finset.mem_singleton] at hc ⊢
    tauto
  · have hsub (s : Fin 1 → ℝ) (p q : MvPolynomial (Fin 1) ℚ) :
        evalQ s (p - q) = evalQ s p - evalQ s q :=
      map_sub (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s) p q
    simp only [QFFormula.eval_and, QFFormula.eval_atom, Constraint.eval_iff, RelOp.eval_gt,
      RelOp.eval_lt, hsub]
    simp [evalQ_eq_eval₂]
  · intro x hx
    simp only [PrenexFormula.eval_qf, QFFormula.eval_and, QFFormula.eval_or, QFFormula.eval_atom,
      Constraint.eval_iff, RelOp.eval_gt, RelOp.eval_lt, projPrefix_self] at hx ⊢
    exact ⟨hx.1, Or.inl hx.2⟩

/-- Verified bivariate implicant from **Example 2.1** (`main.tex:433`): for
`φ' = (x₁ < 0 ∨ x₂ ≤ 4) ∧ (x₁ > 2 ∨ x₂ > 4)`, the formula `¬(x₁ < 0) ∧ ¬(x₁ > 2)` is an implicant
w.r.t. `s = 1 ∈ ℝ¹`. -/
theorem example_2_1_bivariate :
    let x₁ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let x₂ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let u₁ : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0
    let c₁ : Constraint 2 := ⟨x₁, .lt⟩
    let c₂ : Constraint 2 := ⟨x₂ - MvPolynomial.C 4, .le⟩
    let c₃ : Constraint 2 := ⟨x₁ - MvPolynomial.C 2, .gt⟩
    let c₄ : Constraint 2 := ⟨x₂ - MvPolynomial.C 4, .gt⟩
    let φ' : PrenexFormula 2 := .qf (.and (.or (.atom c₁) (.atom c₂)) (.or (.atom c₃) (.atom c₄)))
    let ψ : QFFormula 1 := .and (.not (.atom ⟨u₁, .lt⟩)) (.not (.atom ⟨u₁ - MvPolynomial.C 2, .gt⟩))
    IsImplicant (by omega : 1 ≤ 2) (fun _ ↦ (1 : ℝ)) φ' ψ := by
  dsimp only
  have hsub {m : ℕ} (s : Fin m → ℝ) (p q : MvPolynomial (Fin m) ℚ) :
      evalQ s (p - q) = evalQ s p - evalQ s q :=
    map_sub (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s) p q
  refine isImplicant_iff.2 ⟨?_, ?_, Or.inr ?_⟩
  · intro c hc
    change c.embed (by omega : 1 ≤ 2) ∈
      (((QFFormula.atom { poly := MvPolynomial.X 0, op := RelOp.lt }).or
          (QFFormula.atom { poly := MvPolynomial.X 1 - MvPolynomial.C 4, op := RelOp.le })).and
        ((QFFormula.atom { poly := MvPolynomial.X 0 - MvPolynomial.C 2, op := RelOp.gt }).or
          (QFFormula.atom
            { poly := MvPolynomial.X 1 - MvPolynomial.C 4, op := RelOp.gt }))).constraints
    simp only [QFFormula.mem_constraints_and, QFFormula.mem_constraints_or,
      QFFormula.constraints_not, QFFormula.constraints_atom, Finset.mem_singleton] at hc ⊢
    rcases hc with rfl | rfl
    · left; left
      simp [embedPoly_eq_rename]
    · right; left
      simp [embedPoly_eq_rename]
  · simp only [QFFormula.eval_and, QFFormula.eval_not, QFFormula.eval_atom, Constraint.eval_iff,
      RelOp.eval_lt, RelOp.eval_gt, hsub]
    simp [evalQ_eq_eval₂]
  · intro x hx hφ
    have hx' : 0 ≤ x 0 ∧ x 0 ≤ 2 := by
      simp only [QFFormula.eval_and, QFFormula.eval_not, QFFormula.eval_atom, Constraint.eval_iff,
        RelOp.eval_lt, RelOp.eval_gt, hsub] at hx
      simpa [evalQ_eq_eval₂, projPrefix_apply] using hx
    have hφ' : (x 0 < 0 ∨ x 1 - 4 ≤ 0) ∧ (x 0 - 2 > 0 ∨ x 1 - 4 > 0) := by
      simp only [PrenexFormula.eval_qf, QFFormula.eval_and, QFFormula.eval_or, QFFormula.eval_atom,
        Constraint.eval_iff, RelOp.eval_lt, RelOp.eval_le, RelOp.eval_gt, hsub] at hφ
      simpa [evalQ_eq_eval₂] using hφ
    rcases hφ' with ⟨h1 | h2, h3 | h4⟩ <;> linarith

/-! ### Source Note #1: Definition 2.3 literal minimal covering (`main.tex:500`) -/

/-- **Formalization Note disproof (Definition 2.3, `main.tex:500`)**: under the literal subset
wording ("there does not exist a covering `D'ᵢ ⊆ Dᵢ` of `ℝⁱ`"), NO covering is minimal because
every covering satisfies `D ⊆ D`. The repaired definition `IsMinimalCovering` replaces `⊆` with
proper subset `⊂`. -/
theorem not_isMinimalCoveringLiteral {i : ℕ} (D : Set (Set (Fin i → ℝ))) :
    ¬ IsMinimalCoveringLiteral D := by
  intro h
  rcases isMinimalCoveringLiteral_iff.1 h with ⟨hcov, hnot⟩
  exact hnot ⟨D, Subset.rfl, hcov⟩

/-- Non-vacuity witness for the repaired minimal covering `IsMinimalCovering`: the trivial 1-cell
covering `{ℝⁱ}` is minimal. -/
theorem isMinimalCovering_singleton_univ (i : ℕ) :
    IsMinimalCovering ({Set.univ} : Set (Set (Fin i → ℝ))) := by
  refine isMinimalCovering_iff.2 ⟨isCovering_iff.2 ⟨finite_singleton _, fun C hC ↦ ?_, by simp⟩,
    ?_⟩
  · rw [mem_singleton_iff.1 hC]
    exact ⟨⟨0, mem_univ _⟩, isPreconnected_univ⟩
  · rintro ⟨D', hss, hcov'⟩
    rcases isCovering_iff.1 hcov' with ⟨-, -, hunion⟩
    have hD' : D' = ∅ := by
      ext C
      simp only [mem_empty_iff_false, iff_false]
      intro hC
      have hCeq : C = Set.univ := mem_singleton_iff.1 (hss.1 hC)
      apply hss.2
      intro X hX
      rw [mem_singleton_iff.1 hX, ← hCeq]
      exact hC
    rw [hD', sUnion_empty] at hunion
    exact empty_ne_univ hunion

/-- Non-degenerate 3-cell witness for repaired Definition 2.3 (`IsCAlC` + `IsMinimalCovering`):
`{(-∞, 0), {0}, (0, ∞)}` is a minimal CAlC of `ℝ¹`. -/
theorem isMinimalCovering_three_cells_real :
    let c₁ : Set (Fin 1 → ℝ) := {x | x 0 < 0}
    let c₂ : Set (Fin 1 → ℝ) := {x | x 0 = 0}
    let c₃ : Set (Fin 1 → ℝ) := {x | 0 < x 0}
    IsMinimalCovering ({c₁, c₂, c₃} : Set (Set (Fin 1 → ℝ))) ∧ IsCAlC {c₁, c₂, c₃} := by
  dsimp only
  set c₁ : Set (Fin 1 → ℝ) := {x | x 0 < 0}
  set c₂ : Set (Fin 1 → ℝ) := {x | x 0 = 0}
  set c₃ : Set (Fin 1 → ℝ) := {x | 0 < x 0}
  let hhomeo : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
  have hc₁ : IsCell c₁ := by
    have : c₁ = hhomeo.symm '' Iio (0 : ℝ) := by
      ext x; simp [c₁, hhomeo, funext_iff, Fin.forall_fin_one]
    rw [this]
    exact isConnected_Iio.image _ hhomeo.symm.continuous.continuousOn
  have hc₂ : IsCell c₂ := by
    have : c₂ = {fun _ ↦ (0 : ℝ)} := by
      ext x; simp [c₂, funext_iff, Fin.forall_fin_one]
    rw [this]
    exact isConnected_singleton
  have hc₃ : IsCell c₃ := by
    have : c₃ = hhomeo.symm '' Ioi (0 : ℝ) := by
      ext x; simp [c₃, hhomeo, funext_iff, Fin.forall_fin_one]
    rw [this]
    exact isConnected_Ioi.image _ hhomeo.symm.continuous.continuousOn
  have hunion : ⋃₀ ({c₁, c₂, c₃} : Set (Set (Fin 1 → ℝ))) = Set.univ := by
    ext x
    simp only [mem_sUnion, mem_insert_iff, mem_singleton_iff, mem_univ, iff_true]
    rcases lt_trichotomy (x 0) 0 with h | h | h
    · exact ⟨c₁, Or.inl rfl, h⟩
    · exact ⟨c₂, Or.inr (Or.inl rfl), h⟩
    · exact ⟨c₃, Or.inr (Or.inr rfl), h⟩
  have hcov : IsCovering ({c₁, c₂, c₃} : Set (Set (Fin 1 → ℝ))) := by
    refine isCovering_iff.2 ⟨(finite_singleton c₃).insert c₂ |>.insert c₁, ?_, hunion⟩
    rintro C (rfl | rfl | rfl)
    exacts [hc₁, hc₂, hc₃]
  have hmin : IsMinimalCovering ({c₁, c₂, c₃} : Set (Set (Fin 1 → ℝ))) := by
    refine isMinimalCovering_iff.2 ⟨hcov, ?_⟩
    rintro ⟨D', hss, hcov'⟩
    rcases isCovering_iff.1 hcov' with ⟨-, -, hD'u⟩
    have hmem1 : c₁ ∈ D' := by
      obtain ⟨C, hCD', hxC⟩ := mem_sUnion.1 (hD'u ▸ mem_univ (fun _ ↦ (-1 : ℝ)))
      rcases hss.1 hCD' with rfl | rfl | rfl
      · exact hCD'
      · norm_num [c₂] at hxC
      · norm_num [c₃] at hxC
    have hmem2 : c₂ ∈ D' := by
      obtain ⟨C, hCD', hxC⟩ := mem_sUnion.1 (hD'u ▸ mem_univ (fun _ ↦ (0 : ℝ)))
      rcases hss.1 hCD' with rfl | rfl | rfl
      · norm_num [c₁] at hxC
      · exact hCD'
      · norm_num [c₃] at hxC
    have hmem3 : c₃ ∈ D' := by
      obtain ⟨C, hCD', hxC⟩ := mem_sUnion.1 (hD'u ▸ mem_univ (fun _ ↦ (1 : ℝ)))
      rcases hss.1 hCD' with rfl | rfl | rfl
      · norm_num [c₁] at hxC
      · norm_num [c₂] at hxC
      · exact hCD'
    apply hss.2
    rintro C (rfl | rfl | rfl)
    exacts [hmem1, hmem2, hmem3]
  refine ⟨hmin, isCAlC_iff.2 ⟨isCylindricalCovering_one.2 hcov, ?_⟩⟩
  rintro C (rfl | rfl | rfl)
  · simpa [c₁] using isQSemialgebraic_evalQ_neg (MvPolynomial.X (0 : Fin 1))
  · simpa [c₂] using isQSemialgebraic_evalQ_eq_zero (MvPolynomial.X (0 : Fin 1))
  · simpa [c₃] using isQSemialgebraic_evalQ_pos (MvPolynomial.X (0 : Fin 1))

end Papers.arxiv_2508_00505
