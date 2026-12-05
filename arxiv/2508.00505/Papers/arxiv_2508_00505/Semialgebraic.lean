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


public import Papers.arxiv_2508_00505.Defs
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Algebra.Polynomial.RealClosed.RootsBelow
import TauCeti.RingTheory.Polynomial.Reductum
import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex

/-!
# Rational-Semialgebraic Sets and Indexed Root Bounds

This module proves Boolean and sign-pattern closure for rational-semialgebraic sets
`IsQSemialgebraic`, bridges `IsQSemialgebraic` to `TauCeti.IsSemialgebraic`, and establishes
rational-semialgebraicity of indexed root comparisons, symbolic interval extensions, and symbolic
boxes (`isQSemialgebraic_extSet`, `isQSemialgebraic_boxSet`) using `TauCeti` signed subresultant
root counting.
-/

public section

open Set Function Polynomial MvPolynomial

namespace Papers.arxiv_2508_00505

/-! ### Rational-semialgebraic closure and bridge to `TauCeti.IsSemialgebraic` -/

/-- `evalQ s p` equals `MvPolynomial.eval s` on the real-mapped polynomial `p.map (Rat.castHom ℝ)`.
-/
theorem evalQ_eq_eval_map {n : ℕ} (s : Fin n → ℝ) (p : MvPolynomial (Fin n) ℚ) :
    evalQ s p = MvPolynomial.eval s (MvPolynomial.map (Rat.castHom ℝ) p) := by
  rw [evalQ_eq_eval₂, MvPolynomial.eval_map]

/-- The empty set is rational-semialgebraic. -/
theorem isQSemialgebraic_empty {n : ℕ} : IsQSemialgebraic (∅ : Set (Fin n → ℝ)) :=
  isQSemialgebraic_iff.2 ⟨.ff, by ext x; simp⟩

/-- The universe `ℝⁿ` is rational-semialgebraic. -/
theorem isQSemialgebraic_univ {n : ℕ} : IsQSemialgebraic (Set.univ : Set (Fin n → ℝ)) :=
  isQSemialgebraic_iff.2 ⟨.tt, by ext x; simp⟩

/-- Complement preserves rational-semialgebraicity. -/
theorem IsQSemialgebraic.compl {n : ℕ} {R : Set (Fin n → ℝ)} (hR : IsQSemialgebraic R) :
    IsQSemialgebraic Rᶜ := by
  obtain ⟨φ, rfl⟩ := isQSemialgebraic_iff.1 hR
  exact isQSemialgebraic_iff.2 ⟨.not φ, by ext x; simp⟩

/-- Intersection preserves rational-semialgebraicity. -/
theorem IsQSemialgebraic.inter {n : ℕ} {R S : Set (Fin n → ℝ)} (hR : IsQSemialgebraic R)
    (hS : IsQSemialgebraic S) : IsQSemialgebraic (R ∩ S) := by
  obtain ⟨φ, rfl⟩ := isQSemialgebraic_iff.1 hR
  obtain ⟨ψ, rfl⟩ := isQSemialgebraic_iff.1 hS
  exact isQSemialgebraic_iff.2 ⟨.and φ ψ, by ext x; simp [QFFormula.eval_and]⟩

/-- Union preserves rational-semialgebraicity. -/
theorem IsQSemialgebraic.union {n : ℕ} {R S : Set (Fin n → ℝ)} (hR : IsQSemialgebraic R)
    (hS : IsQSemialgebraic S) : IsQSemialgebraic (R ∪ S) := by
  obtain ⟨φ, rfl⟩ := isQSemialgebraic_iff.1 hR
  obtain ⟨ψ, rfl⟩ := isQSemialgebraic_iff.1 hS
  exact isQSemialgebraic_iff.2 ⟨.or φ ψ, by ext x; simp [QFFormula.eval_or]⟩

/-- Set difference preserves rational-semialgebraicity. -/
theorem IsQSemialgebraic.sdiff {n : ℕ} {R S : Set (Fin n → ℝ)} (hR : IsQSemialgebraic R)
    (hS : IsQSemialgebraic S) : IsQSemialgebraic (R \ S) :=
  hR.inter hS.compl

/-- Finite unions preserve rational-semialgebraicity. -/
theorem IsQSemialgebraic.biUnion {n : ℕ} {ι : Type*} {s : Set ι} (hs : s.Finite)
    {f : ι → Set (Fin n → ℝ)} (hf : ∀ i ∈ s, IsQSemialgebraic (f i)) :
    IsQSemialgebraic (⋃ i ∈ s, f i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using isQSemialgebraic_empty
  | @insert a t _ _ ih =>
    rw [Set.biUnion_insert]
    exact (hf a (Set.mem_insert a t)).union (ih fun i hi ↦ hf i (Set.mem_insert_of_mem a hi))

/-- Finite intersections preserve rational-semialgebraicity. -/
theorem IsQSemialgebraic.biInter {n : ℕ} {ι : Type*} {s : Set ι} (hs : s.Finite)
    {f : ι → Set (Fin n → ℝ)} (hf : ∀ i ∈ s, IsQSemialgebraic (f i)) :
    IsQSemialgebraic (⋂ i ∈ s, f i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using isQSemialgebraic_univ
  | @insert a t _ _ ih =>
    rw [Set.biInter_insert]
    exact (hf a (Set.mem_insert a t)).inter (ih fun i hi ↦ hf i (Set.mem_insert_of_mem a hi))

/-- Indexed intersection over a finite type preserves rational-semialgebraicity. -/
theorem IsQSemialgebraic.iInter {n : ℕ} {ι : Type*} [Finite ι]
    {f : ι → Set (Fin n → ℝ)} (hf : ∀ i, IsQSemialgebraic (f i)) :
    IsQSemialgebraic (⋂ i, f i) := by
  simpa using IsQSemialgebraic.biInter (Set.finite_univ (α := ι)) (fun i _ ↦ hf i)

/-- Every atomic constraint `p ~ 0` defines a rational-semialgebraic set. -/
theorem isQSemialgebraic_constraint {n : ℕ} (c : Constraint n) :
    IsQSemialgebraic {s : Fin n → ℝ | c.eval s} :=
  isQSemialgebraic_iff.2 ⟨.atom c, rfl⟩

/-- The zero locus `{s | evalQ s p = 0}` is rational-semialgebraic. -/
theorem isQSemialgebraic_evalQ_eq_zero {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    IsQSemialgebraic {s : Fin n → ℝ | evalQ s p = 0} :=
  isQSemialgebraic_constraint ⟨p, .eq⟩

/-- The non-vanishing locus `{s | evalQ s p ≠ 0}` is rational-semialgebraic. -/
theorem isQSemialgebraic_evalQ_ne_zero {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    IsQSemialgebraic {s : Fin n → ℝ | evalQ s p ≠ 0} :=
  isQSemialgebraic_constraint ⟨p, .ne⟩

/-- The positivity locus `{s | 0 < evalQ s p}` is rational-semialgebraic. -/
theorem isQSemialgebraic_evalQ_pos {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    IsQSemialgebraic {s : Fin n → ℝ | 0 < evalQ s p} :=
  isQSemialgebraic_constraint ⟨p, .gt⟩

/-- The negativity locus `{s | evalQ s p < 0}` is rational-semialgebraic. -/
theorem isQSemialgebraic_evalQ_neg {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    IsQSemialgebraic {s : Fin n → ℝ | evalQ s p < 0} :=
  isQSemialgebraic_constraint ⟨p, .lt⟩

/-- The set where `evalQ s p` has a prescribed sign is rational-semialgebraic. -/
theorem isQSemialgebraic_sign_evalQ_eq {n : ℕ} (p : MvPolynomial (Fin n) ℚ) (ε : SignType) :
    IsQSemialgebraic {s : Fin n → ℝ | SignType.sign (evalQ s p) = ε} := by
  cases ε with
  | zero =>
    simpa only [SignType.zero_eq_zero, sign_eq_zero_iff] using isQSemialgebraic_evalQ_eq_zero p
  | neg =>
    simpa only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff] using isQSemialgebraic_evalQ_neg p
  | pos =>
    simpa only [SignType.pos_eq_one, sign_eq_one_iff] using isQSemialgebraic_evalQ_pos p

/-- Any predicate on the signs of finitely many rational polynomials defines a
rational-semialgebraic set. -/
theorem isQSemialgebraic_of_signCondition {n : ℕ} {ι : Type*} [Finite ι]
    (p : ι → MvPolynomial (Fin n) ℚ) (Φ : (ι → SignType) → Prop) :
    IsQSemialgebraic {s : Fin n → ℝ | Φ fun k ↦ SignType.sign (evalQ s (p k))} := by
  have h : {s : Fin n → ℝ | Φ fun k ↦ SignType.sign (evalQ s (p k))} =
      ⋃ ε ∈ {ε : ι → SignType | Φ ε}, ⋂ k : ι, {s | SignType.sign (evalQ s (p k)) = ε k} := by
    ext s
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    exact ⟨fun hΦ ↦ ⟨_, hΦ, fun _ ↦ rfl⟩, fun ⟨ε, hε, hEq⟩ ↦ by
      have : (fun k ↦ SignType.sign (evalQ s (p k))) = ε := funext hEq
      rwa [this]⟩
  rw [h]
  exact IsQSemialgebraic.biUnion (Set.toFinite _) fun ε _ ↦
    IsQSemialgebraic.iInter fun k ↦ isQSemialgebraic_sign_evalQ_eq (p k) (ε k)

/-- Evaluating an embedded quantifier-free formula agrees with evaluating at the projected point.
-/
theorem QFFormula.eval_embed {i j : ℕ} (h : i ≤ j) (φ : QFFormula i) (s : Fin j → ℝ) :
    (φ.embed h).eval s ↔ φ.eval (projPrefix i h s) := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | atom c =>
    simp only [QFFormula.embed_atom, QFFormula.eval_atom, Constraint.eval_iff,
      Constraint.embed_op, Constraint.embed_poly, evalQ_embedPoly]
  | not φ ih => simp only [QFFormula.embed_not, QFFormula.eval_not, ih]
  | and φ ψ ihφ ihψ => simp only [QFFormula.embed_and, QFFormula.eval_and, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [QFFormula.embed_or, QFFormula.eval_or, ihφ, ihψ]

/-- Preimage under `projPrefix` preserves rational-semialgebraicity. -/
theorem IsQSemialgebraic.preimage_projPrefix {i j : ℕ} (h : i ≤ j) {R : Set (Fin i → ℝ)}
    (hR : IsQSemialgebraic R) : IsQSemialgebraic (projPrefix i h ⁻¹' R) := by
  obtain ⟨φ, rfl⟩ := isQSemialgebraic_iff.1 hR
  refine isQSemialgebraic_iff.2 ⟨φ.embed h, ?_⟩
  ext s
  simp only [QFFormula.mem_solutionSet_iff, mem_preimage, QFFormula.eval_embed]

/-- Preimage under `Fin.init` preserves rational-semialgebraicity. -/
theorem IsQSemialgebraic.preimage_init {i : ℕ} {R : Set (Fin i → ℝ)} (hR : IsQSemialgebraic R) :
    IsQSemialgebraic (Fin.init ⁻¹' R) := by
  have h : (Fin.init : (Fin (i + 1) → ℝ) → Fin i → ℝ) = projPrefix i (Nat.le_succ i) :=
    funext fun s ↦ (projPrefix_eq_init s).symm
  rw [h]
  exact hR.preimage_projPrefix (Nat.le_succ i)

/-- Every rational-semialgebraic set is semialgebraic in the sense of `TauCeti.IsSemialgebraic`. -/
theorem IsQSemialgebraic.toTauCeti {n : ℕ} {R : Set (Fin n → ℝ)} (hR : IsQSemialgebraic R) :
    TauCeti.IsSemialgebraic R := by
  obtain ⟨φ, rfl⟩ := isQSemialgebraic_iff.1 hR
  induction φ with
  | tt => exact TauCeti.isSemialgebraic_univ
  | ff => exact TauCeti.isSemialgebraic_empty
  | atom c =>
    rcases c with ⟨p, op⟩
    let pR : MvPolynomial (Fin n) ℝ := MvPolynomial.map (Rat.castHom ℝ) p
    have hev : ∀ s : Fin n → ℝ, evalQ s p = MvPolynomial.eval s pR := fun s ↦ evalQ_eq_eval_map s p
    have hset : (QFFormula.atom ⟨p, op⟩).solutionSet =
        {s : Fin n → ℝ | op.eval (MvPolynomial.eval s pR)} := by
      ext s; simp [hev]
    rw [hset]
    cases op with
    | eq => simpa using TauCeti.isSemialgebraic_eval_eq_zero pR
    | ne => simpa using TauCeti.isSemialgebraic_eval_ne_zero pR
    | lt => simpa using TauCeti.isSemialgebraic_eval_neg pR
    | gt => simpa using TauCeti.isSemialgebraic_eval_pos pR
    | le =>
      have h : {s : Fin n → ℝ | MvPolynomial.eval s pR ≤ 0} =
          {s : Fin n → ℝ | 0 < MvPolynomial.eval s pR}ᶜ := by
        ext s; simp
      simpa [h] using (TauCeti.isSemialgebraic_eval_pos pR).compl
    | ge => simpa using TauCeti.isSemialgebraic_eval_nonneg pR
  | not φ ih => exact (ih (isQSemialgebraic_iff.2 ⟨φ, rfl⟩)).compl
  | and φ ψ ihφ ihψ =>
    exact (ihφ (isQSemialgebraic_iff.2 ⟨φ, rfl⟩)).inter (ihψ (isQSemialgebraic_iff.2 ⟨ψ, rfl⟩))
  | or φ ψ ihφ ihψ =>
    exact (ihφ (isQSemialgebraic_iff.2 ⟨φ, rfl⟩)).union (ihψ (isQSemialgebraic_iff.2 ⟨ψ, rfl⟩))

/-! ### Rational-semialgebraicity of indexed root comparisons and symbolic intervals -/

/-- A condition on `permanencesMinusVariations` of a list of rational polynomials is
rational-semialgebraic. -/
private theorem isQSemialgebraic_setOf_permanencesMinusVariations {n : ℕ}
    (l : List (MvPolynomial (Fin n) ℚ)) (c : ℤ) :
    IsQSemialgebraic {s : Fin n → ℝ | (l.map (evalQ s)).permanencesMinusVariations = c} := by
  have h (s : Fin n → ℝ) : (l.map (evalQ s)).permanencesMinusVariations =
      (List.ofFn fun i : Fin l.length ↦
        SignType.sign (evalQ s l[i])).permanencesMinusVariations := by
    rw [← List.permanencesMinusVariations_map_sign, List.map_map]
    exact congrArg List.permanencesMinusVariations (List.ofFn_getElem_eq_map l _).symm
  simpa only [h] using isQSemialgebraic_of_signCondition (fun i : Fin l.length ↦ l[i])
    fun ε ↦ (List.ofFn ε).permanencesMinusVariations = c

/-- The parameters at which all coefficients of `P` with index in `I` vanish form a
rational-semialgebraic set. -/
private theorem isQSemialgebraic_setOf_forall_coeff_eq_zero {n : ℕ}
    (P : (MvPolynomial (Fin n) ℚ)[X]) (I : Set ℕ) :
    IsQSemialgebraic {s : Fin n → ℝ | ∀ d ∈ I, evalQ s (P.coeff d) = 0} := by
  have h : {s : Fin n → ℝ | ∀ d ∈ I, evalQ s (P.coeff d) = 0} =
      ⋂ d ∈ I ∩ (P.support : Set ℕ), {s | evalQ s (P.coeff d) = 0} := by
    ext s
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, Finset.mem_coe]
    refine ⟨fun h d hd ↦ h d hd.1, fun h d hd ↦ ?_⟩
    by_cases hmem : d ∈ P.support
    · exact h d ⟨hd, hmem⟩
    · simp [Polynomial.notMem_support_iff.1 hmem, evalQ_eq_eval₂]
  rw [h]
  exact IsQSemialgebraic.biInter (P.support.finite_toSet.subset inter_subset_right)
    fun d _ ↦ isQSemialgebraic_evalQ_eq_zero (P.coeff d)

/-- The parameters where `P.map (eval₂Hom (Rat.castHom ℝ) s) = 0` form a rational-semialgebraic
set. -/
private theorem isQSemialgebraic_setOf_map_evalQ_eq_zero {n : ℕ}
    (P : (MvPolynomial (Fin n) ℚ)[X]) :
    IsQSemialgebraic {s : Fin n → ℝ | P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s) = 0} := by
  have h : {s : Fin n → ℝ | P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s) = 0} =
      {s : Fin n → ℝ | ∀ d ∈ (Set.univ : Set ℕ), evalQ s (P.coeff d) = 0} := by
    ext s
    simp only [mem_ofPred_eq, mem_univ, forall_const, AddMonoidAlgebra.ext_iff, Finsupp.ext_iff,
      Polynomial.coeff_zero]
    constructor
    · intro h0 d
      have := h0 d
      simpa [Polynomial.coeff_map, evalQ_eq_eval₂] using this
    · intro h0 d
      simpa [Polynomial.coeff_map, evalQ_eq_eval₂] using h0 d
  rw [h]
  exact isQSemialgebraic_setOf_forall_coeff_eq_zero P Set.univ

/-- The parameters where `P.map (eval₂Hom (Rat.castHom ℝ) s)` has degree `d` form a
rational-semialgebraic set. -/
private theorem isQSemialgebraic_setOf_natDegree_map_evalQ_eq {n : ℕ}
    (P : (MvPolynomial (Fin n) ℚ)[X]) (d : ℕ) :
    IsQSemialgebraic
      {s : Fin n → ℝ | (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s)).natDegree = d} := by
  have hle (m : ℕ) : IsQSemialgebraic
      {s : Fin n → ℝ | (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s)).natDegree ≤ m} := by
    have heq : {s : Fin n → ℝ | (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s)).natDegree ≤ m} =
        {s : Fin n → ℝ | ∀ k ∈ Set.Ioi m, evalQ s (P.coeff k) = 0} := by
      ext s
      simp only [mem_ofPred_eq, Polynomial.natDegree_le_iff_coeff_eq_zero,
        Polynomial.coeff_map, mem_Ioi]
      rfl
    rw [heq]
    exact isQSemialgebraic_setOf_forall_coeff_eq_zero P (Set.Ioi m)
  cases d with
  | zero => simpa using hle 0
  | succ d =>
    have heq : {s : Fin n → ℝ |
        (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s)).natDegree = d + 1} =
        {s : Fin n → ℝ | (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s)).natDegree ≤ d + 1} \
        {s : Fin n → ℝ | (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s)).natDegree ≤ d} := by
      ext s
      simp only [mem_ofPred_eq, mem_sdiff]
      omega
    rw [heq]
    exact (hle (d + 1)).sdiff (hle d)

/-- The parameters where `P.map (eval₂Hom (Rat.castHom ℝ) s)` has exactly `k` distinct real roots
form a rational-semialgebraic set. -/
theorem isQSemialgebraic_setOf_card_roots_map_evalQ {n : ℕ}
    (P : (MvPolynomial (Fin n) ℚ)[X]) (k : ℕ) :
    IsQSemialgebraic
      {s : Fin n → ℝ | (realRoots (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s))).card = k} :=
  by
  classical
  set sc : ℕ → ℕ → MvPolynomial (Fin n) ℚ := fun d ↦
    Polynomial.signedPsc (P.reductum (d + 1)) (Polynomial.derivative (P.reductum (d + 1))) d (d - 1)
  have hcount (s : Fin n → ℝ) {d : ℕ}
      (hd : (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s)).natDegree = d) :
      ((realRoots (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s))).card : ℤ) =
        (((List.range (d + 1)).reverse.map (sc d)).map (evalQ s)).permanencesMinusVariations := by
    have hP : P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s) =
        (P.reductum (d + 1)).map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s) := by
      rw [← hd, Polynomial.map_reductum_natDegree_map_add_one]
    have hsc : Polynomial.signedPsc
        ((P.reductum (d + 1)).map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s))
        ((Polynomial.derivative (P.reductum (d + 1))).map
          (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s)) d (d - 1) =
        fun j ↦ evalQ s (sc d j) :=
      funext fun j ↦ Polynomial.signedPsc_map_map _ _ _ _ _ _
    rw [realRoots_eq_toFinset,
      Polynomial.card_roots_toFinset_eq_permanencesMinusVariations_signedPsc,
      Polynomial.natDegree_derivative, hd, hP, Polynomial.derivative_map, hsc, List.map_map]
    rfl
  have heq : {s : Fin n → ℝ |
      (realRoots (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s))).card = k} =
      ⋃ d ∈ Set.Iic P.natDegree,
        {s | (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s)).natDegree = d} ∩
        {s | (((List.range (d + 1)).reverse.map (sc d)).map (evalQ s)).permanencesMinusVariations =
          (k : ℤ)} := by
    ext s
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_Iic, exists_prop]
    constructor
    · intro h
      refine ⟨_, Polynomial.natDegree_map_le, rfl, ?_⟩
      rw [← hcount s rfl, h]
    · rintro ⟨d, -, hd, h⟩
      exact_mod_cast (hcount s hd).trans h
  rw [heq]
  exact IsQSemialgebraic.biUnion (Set.finite_Iic _) fun d _ ↦
    (isQSemialgebraic_setOf_natDegree_map_evalQ_eq P d).inter
      (isQSemialgebraic_setOf_permanencesMinusVariations _ _)

/-- The parameters where `P.map (eval₂Hom (Rat.castHom ℝ) s)` has exactly `k` distinct real roots
strictly below `evalQ s T` form a rational-semialgebraic set. -/
theorem isQSemialgebraic_setOf_card_roots_map_evalQ_lt {n : ℕ}
    (P : (MvPolynomial (Fin n) ℚ)[X]) (T : MvPolynomial (Fin n) ℚ) (k : ℕ) :
    IsQSemialgebraic {s : Fin n → ℝ |
      {r ∈ realRoots (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s)) |
        r < evalQ s T}.card = k} := by
  classical
  set Q := P.comp (Polynomial.C T - Polynomial.X ^ 2)
  have hQ (s : Fin n → ℝ) :
      Q.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s) =
        (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s)).comp
          (Polynomial.C (evalQ s T) - Polynomial.X ^ 2) := by
    simp [Q, Polynomial.map_comp, evalQ_eq_eval₂]
  have heq : {s : Fin n → ℝ |
      {r ∈ realRoots (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s)) |
        r < evalQ s T}.card = k} =
      {s | P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s) = 0 ∧ k = 0} ∪
      {s | P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s) = 0}ᶜ ∩
        ({s | evalQ s (P.eval T) = 0} ∩
          {s | (realRoots (Q.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s))).card = 2 * k + 1} ∪
         {s | evalQ s (P.eval T) ≠ 0} ∩
          {s | (realRoots (Q.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s))).card = 2 * k}) := by
    ext s
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases h0 : P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s) = 0
    · simp [h0, eq_comm]
    have hroot : (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s)).IsRoot (evalQ s T) ↔
        evalQ s (P.eval T) = 0 := by
      have h1 : (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s)).eval
          ((MvPolynomial.eval₂Hom (Rat.castHom ℝ) s) T) =
          (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s) (P.eval T) :=
        Polynomial.eval_map_apply (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s) T
      rw [Polynomial.IsRoot.def]
      exact (congrArg (· = 0) h1).to_iff
    have hcard := Polynomial.card_roots_toFinset_comp_C_sub_X_sq (t := evalQ s T) h0
    simp only [realRoots_eq_toFinset, hQ]
    rw [hcard]
    by_cases hr : evalQ s (P.eval T) = 0
    · simp only [h0, hr, hroot.mpr hr, ↓reduceIte, false_and, false_or, not_false_eq_true,
        true_and, ne_eq, not_true_eq_false, or_false]
      omega
    · simp only [h0, hr, mt hroot.mp hr, ↓reduceIte, false_and, false_or, not_false_eq_true,
        true_and, ne_eq]
      omega
  have hZ := isQSemialgebraic_setOf_map_evalQ_eq_zero P
  rw [heq]
  refine IsQSemialgebraic.union ?_ (hZ.compl.inter
    (((isQSemialgebraic_evalQ_eq_zero _).inter
      (isQSemialgebraic_setOf_card_roots_map_evalQ Q _)).union
      ((isQSemialgebraic_evalQ_ne_zero _).inter
        (isQSemialgebraic_setOf_card_roots_map_evalQ Q _))))
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hZ
  · have : {s : Fin n → ℝ | P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s) = 0 ∧ k = 0} = ∅ := by
      ext s; simp [hk]
    rw [this]
    exact isQSemialgebraic_empty

/-- Characterization of the `i`-th entry of `sortedRealRoots q` (0-based): `r` is the `i`-th
smallest real root of `q` iff `r ∈ realRoots q` and exactly `i` elements of `realRoots q` are
strictly less than `r`. -/
theorem sortedRealRoots_getElem?_eq_some_iff (q : ℝ[X]) (i : ℕ) (r : ℝ) :
    (sortedRealRoots q)[i]? = some r ↔
      r ∈ realRoots q ∧ {z ∈ realRoots q | z < r}.card = i := by
  classical
  set l := sortedRealRoots q
  have hnodup : l.Nodup := sortedRealRoots_nodup q
  have hsorted : l.Pairwise (· < ·) := sortedRealRoots_pairwise_lt q
  have hmem (x : ℝ) : x ∈ l ↔ x ∈ realRoots q := mem_sortedRealRoots_iff
  have hcard_lt (a : ℕ) (ha : a < l.length) :
      {z ∈ realRoots q | z < l[a]}.card = a := by
    have hfilt : {z ∈ realRoots q | z < l[a]} =
        (Finset.range a).image (fun j ↦ l.getD j 0) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hz, hzlt⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem z).2 hz)
        have hja : j < a := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact lt_irrefl _ hzlt
          · exact (List.pairwise_iff_getElem.1 hsorted a j ha hj hlt).not_gt hzlt
        exact ⟨j, hja, by simp [List.getD_eq_getElem?_getD, hj]⟩
      · rintro ⟨j, hj, rfl⟩
        have hjl : j < l.length := hj.trans ha
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
        exact ⟨(hmem _).1 (List.getElem_mem hjl),
          List.pairwise_iff_getElem.1 hsorted j a hjl ha hj⟩
    rw [hfilt, Finset.card_image_of_injOn]
    · exact Finset.card_range a
    · intro x hx y hy hxy
      simp only [Finset.coe_range, mem_Iio] at hx hy
      have hxl : x < l.length := hx.trans ha
      have hyl : y < l.length := hy.trans ha
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxl,
        List.getElem?_eq_getElem hyl, Option.getD_some] at hxy
      have := List.nodup_iff_injective_getElem.1 hnodup (a₁ := ⟨x, hxl⟩) (a₂ := ⟨y, hyl⟩) hxy
      exact congrArg Fin.val this
  constructor
  · intro h
    rw [List.getElem?_eq_some_iff] at h
    obtain ⟨hi, rfl⟩ := h
    exact ⟨(hmem _).1 (List.getElem_mem hi), hcard_lt i hi⟩
  · rintro ⟨hr, hcard⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem r).2 hr)
    have hji : j = i := (hcard_lt j hj).symm.trans hcard
    subst hji
    exact List.getElem?_eq_getElem hj

/-- Comparing `r` against the `idx`-th root of `q` (`q ≠ 0` and `q` has at least `idx` roots) via
root-counting:
`e.eval s = some l ∧ l < r` iff `idx ≤ #{z ∈ realRoots q | z < r}`. -/
theorem indexedRootExpr_eval_lt_iff {k : ℕ} (e : IndexedRootExpr k) (s : Fin k → ℝ) (r : ℝ) :
    (∃ l : ℝ, e.eval s = some l ∧ l < r) ↔
      e.idx ≤ {z ∈ realRoots (specializeLast s e.poly) | z < r}.card := by
  classical
  set q := specializeLast s e.poly
  set l := sortedRealRoots q
  have hlen : l.length = (realRoots q).card := sortedRealRoots_length q
  have hpos := e.idx_pos
  constructor
  · rintro ⟨v, hv, hvr⟩
    rw [indexedRootExpr_eval_eq] at hv
    have hv' := (sortedRealRoots_getElem?_eq_some_iff q (e.idx - 1) v).1 hv
    have hsub : insert v {z ∈ realRoots q | z < v} ⊆ {z ∈ realRoots q | z < r} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_filter] at hz ⊢
      rcases hz with rfl | ⟨hzq, hzv⟩
      · exact ⟨hv'.1, hvr⟩
      · exact ⟨hzq, hzv.trans hvr⟩
    have hnot : v ∉ {z ∈ realRoots q | z < v} := by simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, hv'.2] at hcard
    omega
  · intro hle
    have hcard_le : {z ∈ realRoots q | z < r}.card ≤ (realRoots q).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hilt : e.idx - 1 < l.length := by omega
    refine ⟨l[e.idx - 1], ?_, ?_⟩
    · rw [indexedRootExpr_eval_eq]
      exact List.getElem?_eq_getElem hilt
    · by_contra hge
      push Not at hge
      have hsub : {z ∈ realRoots q | z < r} ⊆ {z ∈ realRoots q | z < l[e.idx - 1]} := by
        intro z hz
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, hz.2.trans_le hge⟩
      have hcard := Finset.card_le_card hsub
      have hspec := (sortedRealRoots_getElem?_eq_some_iff q (e.idx - 1) l[e.idx - 1]).1
        (List.getElem?_eq_getElem hilt)
      rw [hspec.2] at hcard
      omega

/-- Upper-bound characterization `∃ u, e.eval s = some u ∧ r < u` via root-counting. -/
theorem indexedRootExpr_eval_gt_iff {k : ℕ} (e : IndexedRootExpr k) (s : Fin k → ℝ) (r : ℝ) :
    (∃ u : ℝ, e.eval s = some u ∧ r < u) ↔
      e.idx ≤ (realRoots (specializeLast s e.poly)).card ∧
      {z ∈ realRoots (specializeLast s e.poly) | z < r}.card < e.idx ∧
      (r ∈ realRoots (specializeLast s e.poly) →
        {z ∈ realRoots (specializeLast s e.poly) | z < r}.card + 1 < e.idx) := by
  classical
  set q := specializeLast s e.poly
  set l := sortedRealRoots q
  have hlen : l.length = (realRoots q).card := sortedRealRoots_length q
  have hpos := e.idx_pos
  constructor
  · rintro ⟨u, hu, hru⟩
    rw [indexedRootExpr_eval_eq] at hu
    change l[e.idx - 1]? = some u at hu
    have hu' := (sortedRealRoots_getElem?_eq_some_iff q (e.idx - 1) u).1 hu
    have hidx_le : e.idx ≤ (realRoots q).card := by
      rw [← hlen]
      have := (List.getElem?_eq_some_iff.1 hu).1
      omega
    have hsub : {z ∈ realRoots q | z < r} ⊆ {z ∈ realRoots q | z < u} := by
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hru⟩
    have hlt1 : {z ∈ realRoots q | z < r}.card < e.idx := by
      have := Finset.card_le_card hsub
      rw [hu'.2] at this
      omega
    refine ⟨hidx_le, hlt1, fun hr ↦ ?_⟩
    have hsub2 : insert r {z ∈ realRoots q | z < r} ⊆ {z ∈ realRoots q | z < u} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_filter] at hz ⊢
      rcases hz with rfl | ⟨hzq, hzr⟩
      · exact ⟨hr, hru⟩
      · exact ⟨hzq, hzr.trans hru⟩
    have hnot : r ∉ {z ∈ realRoots q | z < r} := by simp
    have hcard := Finset.card_le_card hsub2
    rw [Finset.card_insert_of_notMem hnot, hu'.2] at hcard
    omega
  · rintro ⟨hidx_le, hlt1, hlt2⟩
    have hilt : e.idx - 1 < l.length := by omega
    refine ⟨l[e.idx - 1], ?_, ?_⟩
    · rw [indexedRootExpr_eval_eq]
      exact List.getElem?_eq_getElem hilt
    · have hspec := (sortedRealRoots_getElem?_eq_some_iff q (e.idx - 1) l[e.idx - 1]).1
        (List.getElem?_eq_getElem hilt)
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have := hlt2 hspec.1
        rw [hspec.2] at this
        omega
      · have hsub : insert l[e.idx - 1] {z ∈ realRoots q | z < l[e.idx - 1]} ⊆
            {z ∈ realRoots q | z < r} := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_filter] at hz ⊢
          rcases hz with rfl | ⟨hzq, hzv⟩
          · exact ⟨hspec.1, hlt⟩
          · exact ⟨hzq, hzv.trans hlt⟩
        have hnot : l[e.idx - 1] ∉ {z ∈ realRoots q | z < l[e.idx - 1]} := by simp
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot, hspec.2] at hcard
        omega

/-- Every lower-bound constraint `{y | lb.satisfies (Fin.init y) (y (Fin.last k))}` is
rational-semialgebraic. -/
theorem isQSemialgebraic_lowerBound {k : ℕ} (lb : LowerBound k) :
    IsQSemialgebraic {y : Fin (k + 1) → ℝ | lb.satisfies (Fin.init y) (y (Fin.last k))} := by
  classical
  cases lb with
  | negInf => simpa using isQSemialgebraic_univ
  | finite e closed =>
    set P : (MvPolynomial (Fin (k + 1)) ℚ)[X] :=
      (toLastPoly e.poly).map (MvPolynomial.rename Fin.castSucc).toRingHom
    have hP (y : Fin (k + 1) → ℝ) :
        P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) y) =
          specializeLast (Fin.init y) e.poly := by
      simp only [P, specializeLast_eq, Polynomial.map_map]
      congr 1
      ext j <;> simp [Fin.init]
    have hcard_lt (m : ℕ) : IsQSemialgebraic {y : Fin (k + 1) → ℝ |
        {z ∈ realRoots (specializeLast (Fin.init y) e.poly) | z < y (Fin.last k)}.card = m} := by
      have heq : {y : Fin (k + 1) → ℝ |
          {z ∈ realRoots (specializeLast (Fin.init y) e.poly) | z < y (Fin.last k)}.card = m} =
          {y : Fin (k + 1) → ℝ |
            {z ∈ realRoots (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) y)) |
              z < evalQ y (MvPolynomial.X (Fin.last k))}.card = m} := by
        ext y
        simp only [mem_ofPred_eq, hP, evalQ_X]
      rw [heq]
      exact isQSemialgebraic_setOf_card_roots_map_evalQ_lt P (MvPolynomial.X (Fin.last k)) m
    have hlt_set : IsQSemialgebraic {y : Fin (k + 1) → ℝ |
        ∃ l : ℝ, e.eval (Fin.init y) = some l ∧ l < y (Fin.last k)} := by
      have hdeg_bound (y : Fin (k + 1) → ℝ) :
          {z ∈ realRoots (specializeLast (Fin.init y) e.poly) | z < y (Fin.last k)}.card ≤
            (toLastPoly e.poly).natDegree := by
        calc {z ∈ realRoots (specializeLast (Fin.init y) e.poly) | z < y (Fin.last k)}.card
            ≤ (realRoots (specializeLast (Fin.init y) e.poly)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ ≤ (specializeLast (Fin.init y) e.poly).roots.card := by
              rw [realRoots_eq_toFinset]; exact Multiset.toFinset_card_le _
          _ ≤ (specializeLast (Fin.init y) e.poly).natDegree := Polynomial.card_roots' _
          _ ≤ (toLastPoly e.poly).natDegree := Polynomial.natDegree_map_le
      have heq : {y : Fin (k + 1) → ℝ |
          ∃ l : ℝ, e.eval (Fin.init y) = some l ∧ l < y (Fin.last k)} =
          ⋃ m ∈ Set.Icc e.idx (toLastPoly e.poly).natDegree,
            {y | {z ∈ realRoots (specializeLast (Fin.init y) e.poly) |
              z < y (Fin.last k)}.card = m} := by
        ext y
        simp only [mem_ofPred_eq, indexedRootExpr_eval_lt_iff, mem_iUnion, mem_Icc, exists_prop]
        exact ⟨fun h ↦ ⟨_, ⟨h, hdeg_bound y⟩, rfl⟩, fun ⟨_, hm, hEq⟩ ↦ hEq ▸ hm.1⟩
      rw [heq]
      exact IsQSemialgebraic.biUnion (Set.finite_Icc _ _) fun m _ ↦ hcard_lt m
    have heq_set : IsQSemialgebraic {y : Fin (k + 1) → ℝ |
        e.eval (Fin.init y) = some (y (Fin.last k))} := by
      have h1 : {y : Fin (k + 1) → ℝ | e.eval (Fin.init y) = some (y (Fin.last k))} =
          {y | P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) y) = 0}ᶜ ∩
          {y | evalQ y e.poly = 0} ∩
          {y | {z ∈ realRoots (specializeLast (Fin.init y) e.poly) |
            z < y (Fin.last k)}.card = e.idx - 1} := by
        ext y
        simp only [mem_ofPred_eq, indexedRootExpr_eval_eq, sortedRealRoots_getElem?_eq_some_iff,
          mem_inter_iff, mem_compl_iff, hP, mem_realRoots_iff, Polynomial.IsRoot.def]
        rw [show (specializeLast (Fin.init y) e.poly).eval (y (Fin.last k)) = evalQ y e.poly by
          rw [eval_specializeLast, Fin.snoc_init_self]]
      rw [h1]
      exact ((isQSemialgebraic_setOf_map_evalQ_eq_zero P).compl.inter
        (isQSemialgebraic_evalQ_eq_zero e.poly)).inter (hcard_lt (e.idx - 1))
    cases closed with
    | false =>
      have hset : {y : Fin (k + 1) → ℝ |
          (LowerBound.finite e false).satisfies (Fin.init y) (y (Fin.last k))} =
          {y : Fin (k + 1) → ℝ | ∃ l : ℝ, e.eval (Fin.init y) = some l ∧ l < y (Fin.last k)} := by
        ext y; simp [lowerBound_satisfies_finite_iff]
      rw [hset]
      exact hlt_set
    | true =>
      have hle_set : {y : Fin (k + 1) → ℝ |
          (LowerBound.finite e true).satisfies (Fin.init y) (y (Fin.last k))} =
          {y | e.eval (Fin.init y) = some (y (Fin.last k))} ∪
          {y | ∃ l : ℝ, e.eval (Fin.init y) = some l ∧ l < y (Fin.last k)} := by
        ext y
        simp only [mem_ofPred_eq, lowerBound_satisfies_finite_iff, ↓reduceIte, mem_union]
        constructor
        · rintro ⟨l, hl, hle⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl hl
          · exact Or.inr ⟨l, hl, hlt⟩
        · rintro (heq | ⟨l, hl, hlt⟩)
          · exact ⟨y (Fin.last k), heq, le_rfl⟩
          · exact ⟨l, hl, hlt.le⟩
      rw [hle_set]
      exact heq_set.union hlt_set

/-- Every upper-bound constraint `{y | ub.satisfies (Fin.init y) (y (Fin.last k))}` is
rational-semialgebraic. -/
theorem isQSemialgebraic_upperBound {k : ℕ} (ub : UpperBound k) :
    IsQSemialgebraic {y : Fin (k + 1) → ℝ | ub.satisfies (Fin.init y) (y (Fin.last k))} := by
  classical
  cases ub with
  | posInf => simpa using isQSemialgebraic_univ
  | finite e closed =>
    set P : (MvPolynomial (Fin (k + 1)) ℚ)[X] :=
      (toLastPoly e.poly).map (MvPolynomial.rename Fin.castSucc).toRingHom
    have hP (y : Fin (k + 1) → ℝ) :
        P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) y) =
          specializeLast (Fin.init y) e.poly := by
      simp only [P, specializeLast_eq, Polynomial.map_map]
      congr 1
      ext j <;> simp [Fin.init]
    have hcard_lt (m : ℕ) : IsQSemialgebraic {y : Fin (k + 1) → ℝ |
        {z ∈ realRoots (specializeLast (Fin.init y) e.poly) | z < y (Fin.last k)}.card = m} := by
      have heq : {y : Fin (k + 1) → ℝ |
          {z ∈ realRoots (specializeLast (Fin.init y) e.poly) | z < y (Fin.last k)}.card = m} =
          {y : Fin (k + 1) → ℝ |
            {z ∈ realRoots (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) y)) |
              z < evalQ y (MvPolynomial.X (Fin.last k))}.card = m} := by
        ext y
        simp only [mem_ofPred_eq, hP, evalQ_X]
      rw [heq]
      exact isQSemialgebraic_setOf_card_roots_map_evalQ_lt P (MvPolynomial.X (Fin.last k)) m
    have hdeg_total (y : Fin (k + 1) → ℝ) :
        (realRoots (specializeLast (Fin.init y) e.poly)).card ≤
          (toLastPoly e.poly).natDegree := by
      calc (realRoots (specializeLast (Fin.init y) e.poly)).card
          ≤ (specializeLast (Fin.init y) e.poly).roots.card := by
            rw [realRoots_eq_toFinset]; exact Multiset.toFinset_card_le _
        _ ≤ (specializeLast (Fin.init y) e.poly).natDegree := Polynomial.card_roots' _
        _ ≤ (toLastPoly e.poly).natDegree := Polynomial.natDegree_map_le
    have htotal : IsQSemialgebraic {y : Fin (k + 1) → ℝ |
        e.idx ≤ (realRoots (specializeLast (Fin.init y) e.poly)).card} := by
      have heq : {y : Fin (k + 1) → ℝ |
          e.idx ≤ (realRoots (specializeLast (Fin.init y) e.poly)).card} =
          ⋃ m ∈ Set.Icc e.idx (toLastPoly e.poly).natDegree,
            {y | (realRoots (P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) y))).card = m} := by
        ext y
        simp only [mem_ofPred_eq, mem_iUnion, mem_Icc, exists_prop, hP]
        exact ⟨fun h ↦ ⟨_, ⟨h, hdeg_total y⟩, rfl⟩, fun ⟨_, hm, hEq⟩ ↦ hEq ▸ hm.1⟩
      rw [heq]
      exact IsQSemialgebraic.biUnion (Set.finite_Icc _ _) fun m _ ↦
        isQSemialgebraic_setOf_card_roots_map_evalQ P m
    have hlt_c (c : ℕ) : IsQSemialgebraic {y : Fin (k + 1) → ℝ |
        {z ∈ realRoots (specializeLast (Fin.init y) e.poly) | z < y (Fin.last k)}.card < c} := by
      have heq : {y : Fin (k + 1) → ℝ |
          {z ∈ realRoots (specializeLast (Fin.init y) e.poly) | z < y (Fin.last k)}.card < c} =
          ⋃ m ∈ Set.Iio c,
            {y | {z ∈ realRoots (specializeLast (Fin.init y) e.poly) |
              z < y (Fin.last k)}.card = m} := by
        ext y
        simp only [mem_ofPred_eq, mem_iUnion, mem_Iio, exists_prop]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hm, hEq⟩ ↦ hEq ▸ hm⟩
      rw [heq]
      exact IsQSemialgebraic.biUnion (Set.finite_Iio c) fun m _ ↦ hcard_lt m
    have hisroot : IsQSemialgebraic {y : Fin (k + 1) → ℝ |
        y (Fin.last k) ∈ realRoots (specializeLast (Fin.init y) e.poly)} := by
      have heq : {y : Fin (k + 1) → ℝ |
          y (Fin.last k) ∈ realRoots (specializeLast (Fin.init y) e.poly)} =
          {y | P.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) y) = 0}ᶜ ∩
          {y | evalQ y e.poly = 0} := by
        ext y
        simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, hP, mem_realRoots_iff,
          Polynomial.IsRoot.def]
        rw [show (specializeLast (Fin.init y) e.poly).eval (y (Fin.last k)) = evalQ y e.poly by
          rw [eval_specializeLast, Fin.snoc_init_self]]
      rw [heq]
      exact (isQSemialgebraic_setOf_map_evalQ_eq_zero P).compl.inter
        (isQSemialgebraic_evalQ_eq_zero e.poly)
    have hgt_set : IsQSemialgebraic {y : Fin (k + 1) → ℝ |
        ∃ u : ℝ, e.eval (Fin.init y) = some u ∧ y (Fin.last k) < u} := by
      have heq : {y : Fin (k + 1) → ℝ |
          ∃ u : ℝ, e.eval (Fin.init y) = some u ∧ y (Fin.last k) < u} =
          {y : Fin (k + 1) → ℝ | e.idx ≤ (realRoots (specializeLast (Fin.init y) e.poly)).card} ∩
          {y : Fin (k + 1) → ℝ | {z ∈ realRoots (specializeLast (Fin.init y) e.poly) |
            z < y (Fin.last k)}.card < e.idx} ∩
          ({y : Fin (k + 1) → ℝ |
            y (Fin.last k) ∈ realRoots (specializeLast (Fin.init y) e.poly)}ᶜ ∪
           {y : Fin (k + 1) → ℝ | {z ∈ realRoots (specializeLast (Fin.init y) e.poly) |
            z < y (Fin.last k)}.card < e.idx - 1}) := by
        have hpos := e.idx_pos
        ext y
        simp only [mem_ofPred_eq, indexedRootExpr_eval_gt_iff, mem_inter_iff, mem_union,
          mem_compl_iff]
        have hlt_iff :
            {z ∈ realRoots (specializeLast (Fin.init y) e.poly) | z < y (Fin.last k)}.card + 1 <
              e.idx ↔
            {z ∈ realRoots (specializeLast (Fin.init y) e.poly) | z < y (Fin.last k)}.card <
              e.idx - 1 := by
          omega
        rw [hlt_iff]
        tauto
      rw [heq]
      exact (htotal.inter (hlt_c e.idx)).inter (hisroot.compl.union (hlt_c (e.idx - 1)))
    have heq_set : IsQSemialgebraic {y : Fin (k + 1) → ℝ |
        e.eval (Fin.init y) = some (y (Fin.last k))} := by
      have h1 : {y : Fin (k + 1) → ℝ | e.eval (Fin.init y) = some (y (Fin.last k))} =
          {y : Fin (k + 1) → ℝ |
            y (Fin.last k) ∈ realRoots (specializeLast (Fin.init y) e.poly)} ∩
          {y : Fin (k + 1) → ℝ | {z ∈ realRoots (specializeLast (Fin.init y) e.poly) |
            z < y (Fin.last k)}.card = e.idx - 1} := by
        ext y
        simp only [mem_ofPred_eq, indexedRootExpr_eval_eq, sortedRealRoots_getElem?_eq_some_iff,
          mem_inter_iff]
      rw [h1]
      exact hisroot.inter (hcard_lt (e.idx - 1))
    cases closed with
    | false =>
      have hset : {y : Fin (k + 1) → ℝ |
          (UpperBound.finite e false).satisfies (Fin.init y) (y (Fin.last k))} =
          {y : Fin (k + 1) → ℝ | ∃ u : ℝ, e.eval (Fin.init y) = some u ∧ y (Fin.last k) < u} := by
        ext y; simp [upperBound_satisfies_finite_iff]
      rw [hset]
      exact hgt_set
    | true =>
      have hle_set : {y : Fin (k + 1) → ℝ |
          (UpperBound.finite e true).satisfies (Fin.init y) (y (Fin.last k))} =
          {y | e.eval (Fin.init y) = some (y (Fin.last k))} ∪
          {y | ∃ u : ℝ, e.eval (Fin.init y) = some u ∧ y (Fin.last k) < u} := by
        ext y
        simp only [mem_ofPred_eq, upperBound_satisfies_finite_iff, ↓reduceIte, mem_union]
        constructor
        · rintro ⟨u, hu, hle⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl hu
          · exact Or.inr ⟨u, hu, hlt⟩
        · rintro (heq | ⟨u, hu, hlt⟩)
          · exact ⟨y (Fin.last k), heq, le_rfl⟩
          · exact ⟨u, hu, hlt.le⟩
      rw [hle_set]
      exact heq_set.union hgt_set

/-- Extending a rational-semialgebraic base by any symbolic interval yields a
rational-semialgebraic set. -/
theorem isQSemialgebraic_extSet {k : ℕ} {B : Set (Fin k → ℝ)} (hB : IsQSemialgebraic B)
    (I : SymbolicInterval k) : IsQSemialgebraic (extSet B I) := by
  have heq : extSet B I =
      (Fin.init ⁻¹' B) ∩
      ({y : Fin (k + 1) → ℝ | I.lower.satisfies (Fin.init y) (y (Fin.last k))} ∩
       {y : Fin (k + 1) → ℝ | I.upper.satisfies (Fin.init y) (y (Fin.last k))}) := by
    ext y
    simp only [mem_extSet_iff, mem_fiber_iff, mem_ofPred_eq, mem_inter_iff, mem_preimage]
  rw [heq]
  exact hB.preimage_init.inter
    ((isQSemialgebraic_lowerBound I.lower).inter (isQSemialgebraic_upperBound I.upper))

/-- Extending a rational-semialgebraic base by any symbolic box yields a rational-semialgebraic
set. -/
theorem isQSemialgebraic_boxSet {base top : ℕ} {B : Set (Fin base → ℝ)} (hB : IsQSemialgebraic B)
    (box : SymbolicBox base top) : IsQSemialgebraic (box.boxSet B) := by
  induction box with
  | nil => simpa using hB
  | snoc init last ih =>
    rw [SymbolicBox.boxSet_snoc]
    exact isQSemialgebraic_extSet ih last


end Papers.arxiv_2508_00505
