module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev, Dima Grigoriev, and Edward
   A. Hirsch, "Tropical Proof Systems: Between R(CP) and Resolution", lipics-stacs-2025-8, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.8. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2025_8.MPPC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MP-PC Structural Bounds and Tropical Products (Lemma 18)

This module provides explicit structural bounds (nodes, terms, tropical degree, and rational
coefficient intervals) for derived `TreeMPPC` operations (`treeWeakenLeft`, `treeWeakenRight`,
`treeSubstLeft`, `treeSubstRight`, `treeSubstLeftFirst`, `treeZeroLeVar`, `treeVarLeOne`) and
formalizes **Lemma 18** (`lemma18_treeProd`, `lemma18_prefixProd`, `lemma18_treeProd_bounds`) from
Section 5 of *Tropical Proof Systems: Between R(CP) and Resolution* (`lipics-stacs-2025-8`):
treelike `MP-PC` derivations of tropical products of term inequalities with `O(k)` nodes/terms and
`O(k · b)` coefficient/exponent growth.
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section HelperBounds

theorem trop_add_self {V : Type*} (p : TropPoly V) : p + p = p := by
  ext m
  rw [trop_coeff_add]
  exact min_self _

theorem support_subset_add_left {V : Type*} (p q : TropPoly V) :
    p.support ⊆ (p + q).support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm ⊢
  rw [trop_coeff_add]
  intro h0
  apply hm
  exact le_antisymm (MinTropical.le_zero _) (h0 ▸ min_le_left (p.coeff m) (q.coeff m))

theorem support_subset_add_right {V : Type*} (p q : TropPoly V) :
    q.support ⊆ (p + q).support := by
  rw [add_comm]
  exact support_subset_add_left q p

theorem degTr_le_add_left {V : Type*} (p q : TropPoly V) : degTr p ≤ degTr (p + q) := by
  rw [degTr_def, degTr_def, MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  exact Finset.sup_mono (support_subset_add_left p q)

theorem degTr_le_add_right {V : Type*} (p q : TropPoly V) : degTr q ≤ degTr (p + q) := by
  rw [degTr_def, degTr_def, MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  exact Finset.sup_mono (support_subset_add_right p q)

theorem monomPow_toPoly {V : Type*} (v : V) (k : ℕ) :
    (⟨0, Finsupp.single v k⟩ : TropTerm V).toPoly = X v ^ k := by
  induction k with
  | zero => simp [TropTerm.toPoly_def]
  | succ m ihm =>
    rw [pow_succ]
    have hmul : (⟨0, Finsupp.single v (m + 1)⟩ : TropTerm V).toPoly =
        (⟨0, Finsupp.single v m⟩ : TropTerm V).toPoly * X v := by
      simp only [TropTerm.toPoly_def, MvPolynomial.X, monomial_mul_monomial, mul_one]
      congr 1; ext w; simp
    rw [hmul, ihm]

theorem treeWeakenLeft_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q : TropPoly V} (τ : TreeMPPC useRes S (p, q)) (r : TropPoly V)
    {lo hi : ℚ} (hτ : τ.CoeffsIn lo hi)
    (hr : ∀ m ∈ r.support, ∃ q' : ℚ, r.coeff m = ofRat q' ∧ lo ≤ q' ∧ q' ≤ hi) :
    (treeWeakenLeft τ r).numNodes = τ.numNodes + 2 ∧
    (treeWeakenLeft τ r).totalTerms ≤ numTerms (p + r) + numTerms q + numTerms r + τ.totalTerms ∧
    (treeWeakenLeft τ r).maxDeg ≤ max (degTr (p + r)) (max (degTr r) (max (degTr q) τ.maxDeg)) ∧
    (treeWeakenLeft τ r).CoeffsIn lo hi := by
  rw [treeWeakenLeft_def]
  simp only [TreeMPPC.numNodes_cast, TreeMPPC.totalTerms_cast, TreeMPPC.maxDeg_cast,
    TreeMPPC.coeffsIn_cast]
  have hp : ∀ m ∈ p.support, ∃ q' : ℚ, p.coeff m = ofRat q' ∧ lo ≤ q' ∧ q' ≤ hi :=
    (TreeMPPC.coeffsIn_conclusion hτ).1
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [TreeMPPC.totalTerms_add, TreeMPPC.totalTerms_weak, add_zero, numTerms_def]; omega
  · simp only [TreeMPPC.maxDeg_add, TreeMPPC.maxDeg_weak, add_zero, degTr_def]
    have hdτ := τ.deg_conclusion
    dsimp only at hdτ
    omega
  · simp only [TreeMPPC.coeffsIn_add, TreeMPPC.coeffsIn_weak, add_zero]
    exact ⟨add_coeff_bounds hp hr, (TreeMPPC.coeffsIn_conclusion hτ).2, hτ, hr⟩

theorem treeWeakenRight_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q r : TropPoly V} (τ : TreeMPPC useRes S (p, q + r))
    {lo hi : ℚ} (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi) (hτ : τ.CoeffsIn lo hi)
    (hq : ∀ m ∈ q.support, ∃ q' : ℚ, q.coeff m = ofRat q' ∧ lo ≤ q' ∧ q' ≤ hi)
    (hr : ∀ m ∈ r.support, ∃ q' : ℚ, r.coeff m = ofRat q' ∧ lo ≤ q' ∧ q' ≤ hi) :
    (treeWeakenRight τ).numNodes ≤ τ.numNodes + 3 * numTerms q + 4 ∧
    (treeWeakenRight τ).totalTerms ≤
      τ.totalTerms + numTerms p + 2 * numTerms q + numTerms (q + r) +
        numTerms r + (2 * numTerms q * numTerms q + 4 * numTerms q) ∧
    (treeWeakenRight τ).maxDeg ≤
      max (max (degTr p) (degTr q)) (max (degTr (q + r)) (max (degTr r) τ.maxDeg)) ∧
    (treeWeakenRight τ).CoeffsIn lo hi := by
  rw [treeWeakenRight_def]
  have hpoly := treePolyLeSelf_bounds (useRes := useRes) (S := S) q hlo0 hhi0 hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [TreeMPPC.numNodes_trans, TreeMPPC.numNodes_add, TreeMPPC.numNodes_weak,
    TreeMPPC.numNodes_cast]
    omega
  · simp only [TreeMPPC.totalTerms_trans, TreeMPPC.totalTerms_add, TreeMPPC.totalTerms_weak,
    TreeMPPC.totalTerms_cast, add_zero]
    omega
  · simp only [TreeMPPC.maxDeg_trans, TreeMPPC.maxDeg_add, TreeMPPC.maxDeg_weak,
    TreeMPPC.maxDeg_cast, add_zero]
    have hdτ := τ.deg_conclusion
    dsimp only at hdτ
    have hdq := hpoly.2.2.1
    omega
  · simp only [TreeMPPC.coeffsIn_trans, TreeMPPC.coeffsIn_add, TreeMPPC.coeffsIn_weak,
    TreeMPPC.coeffsIn_cast, add_zero]
    refine ⟨(TreeMPPC.coeffsIn_conclusion hτ).1, hq, hτ, add_coeff_bounds hq hr, hq, hpoly.2.2.2,
      hr⟩

theorem treeSubstLeft_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q h r : TropPoly V} (τ₁ : TreeMPPC useRes S (p + h, q))
    (τ₂ : TreeMPPC useRes S (r, h)) {lo hi : ℚ} (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi)
    (hτ₁ : τ₁.CoeffsIn lo hi) (hτ₂ : τ₂.CoeffsIn lo hi)
    (hp : ∀ m ∈ p.support, ∃ q' : ℚ, p.coeff m = ofRat q' ∧ lo ≤ q' ∧ q' ≤ hi) :
    (treeSubstLeft τ₁ τ₂).numNodes ≤ τ₁.numNodes + τ₂.numNodes + 3 * numTerms p + 3 ∧
    (treeSubstLeft τ₁ τ₂).totalTerms ≤
      τ₁.totalTerms + τ₂.totalTerms + 2 * numTerms (p + r) + numTerms q + numTerms (p + h) +
        (2 * numTerms p * numTerms p + 4 * numTerms p) ∧
    (treeSubstLeft τ₁ τ₂).maxDeg ≤ max (degTr (p + r)) (max τ₁.maxDeg τ₂.maxDeg) ∧
    (treeSubstLeft τ₁ τ₂).CoeffsIn lo hi := by
  rw [treeSubstLeft_def]
  have hpoly := treePolyLeSelf_bounds (useRes := useRes) (S := S) p hlo0 hhi0 hp
  have hr := (TreeMPPC.coeffsIn_conclusion hτ₂).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [TreeMPPC.numNodes_trans, TreeMPPC.numNodes_add]; omega
  · simp only [TreeMPPC.totalTerms_trans, TreeMPPC.totalTerms_add]; omega
  · simp only [TreeMPPC.maxDeg_trans, TreeMPPC.maxDeg_add]
    have hd1 := τ₁.deg_conclusion
    have hd2 := τ₂.deg_conclusion
    dsimp only at hd1 hd2
    have hdp := hpoly.2.2.1
    have hd_le := degTr_le_add_left p h
    omega
  · simp only [TreeMPPC.coeffsIn_trans, TreeMPPC.coeffsIn_add]
    exact ⟨add_coeff_bounds hp hr, (TreeMPPC.coeffsIn_conclusion hτ₁).2,
      ⟨add_coeff_bounds hp hr, (TreeMPPC.coeffsIn_conclusion hτ₁).1, hpoly.2.2.2, hτ₂⟩, hτ₁⟩

theorem treeSubstLeftFirst_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q h r : TropPoly V} (τ₁ : TreeMPPC useRes S (h + p, q))
    (τ₂ : TreeMPPC useRes S (r, h)) {lo hi : ℚ} (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi)
    (hτ₁ : τ₁.CoeffsIn lo hi) (hτ₂ : τ₂.CoeffsIn lo hi)
    (hp : ∀ m ∈ p.support, ∃ q' : ℚ, p.coeff m = ofRat q' ∧ lo ≤ q' ∧ q' ≤ hi) :
    (treeSubstLeftFirst τ₁ τ₂).numNodes ≤ τ₁.numNodes + τ₂.numNodes + 3 * numTerms p + 3 ∧
    (treeSubstLeftFirst τ₁ τ₂).totalTerms ≤
      τ₁.totalTerms + τ₂.totalTerms + 2 * numTerms (r + p) + numTerms q + numTerms (h + p) +
        (2 * numTerms p * numTerms p + 4 * numTerms p) ∧
    (treeSubstLeftFirst τ₁ τ₂).maxDeg ≤ max (degTr (r + p)) (max τ₁.maxDeg τ₂.maxDeg) ∧
    (treeSubstLeftFirst τ₁ τ₂).CoeffsIn lo hi := by
  rw [treeSubstLeftFirst_def]
  have hpoly := treePolyLeSelf_bounds (useRes := useRes) (S := S) p hlo0 hhi0 hp
  have hr := (TreeMPPC.coeffsIn_conclusion hτ₂).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [TreeMPPC.numNodes_trans, TreeMPPC.numNodes_add]; omega
  · simp only [TreeMPPC.totalTerms_trans, TreeMPPC.totalTerms_add]; omega
  · simp only [TreeMPPC.maxDeg_trans, TreeMPPC.maxDeg_add]
    have hd1 := τ₁.deg_conclusion
    have hd2 := τ₂.deg_conclusion
    dsimp only at hd1 hd2
    have hdp := hpoly.2.2.1
    have hd_le := degTr_le_add_right h p
    omega
  · simp only [TreeMPPC.coeffsIn_trans, TreeMPPC.coeffsIn_add]
    exact ⟨add_coeff_bounds hr hp, (TreeMPPC.coeffsIn_conclusion hτ₁).2,
      ⟨add_coeff_bounds hr hp, (TreeMPPC.coeffsIn_conclusion hτ₁).1, hτ₂, hpoly.2.2.2⟩, hτ₁⟩

theorem treeSubstRight_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q h r : TropPoly V} (τ₁ : TreeMPPC useRes S (p, q + h))
    (τ₂ : TreeMPPC useRes S (h, r)) {lo hi : ℚ} (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi)
    (hτ₁ : τ₁.CoeffsIn lo hi) (hτ₂ : τ₂.CoeffsIn lo hi)
    (hq : ∀ m ∈ q.support, ∃ q' : ℚ, q.coeff m = ofRat q' ∧ lo ≤ q' ∧ q' ≤ hi) :
    (treeSubstRight τ₁ τ₂).numNodes ≤ τ₁.numNodes + τ₂.numNodes + 3 * numTerms q + 3 ∧
    (treeSubstRight τ₁ τ₂).totalTerms ≤
      τ₁.totalTerms + τ₂.totalTerms + numTerms p + 2 * numTerms (q + r) + numTerms (q + h) +
        (2 * numTerms q * numTerms q + 4 * numTerms q) ∧
    (treeSubstRight τ₁ τ₂).maxDeg ≤ max (degTr (q + r)) (max τ₁.maxDeg τ₂.maxDeg) ∧
    (treeSubstRight τ₁ τ₂).CoeffsIn lo hi := by
  rw [treeSubstRight_def]
  have hpoly := treePolyLeSelf_bounds (useRes := useRes) (S := S) q hlo0 hhi0 hq
  have hr := (TreeMPPC.coeffsIn_conclusion hτ₂).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [TreeMPPC.numNodes_trans, TreeMPPC.numNodes_add]; omega
  · simp only [TreeMPPC.totalTerms_trans, TreeMPPC.totalTerms_add]; omega
  · simp only [TreeMPPC.maxDeg_trans, TreeMPPC.maxDeg_add]
    have hd1 := τ₁.deg_conclusion
    have hd2 := τ₂.deg_conclusion
    dsimp only at hd1 hd2
    have hdq := hpoly.2.2.1
    have hd_le := degTr_le_add_left q h
    omega
  · simp only [TreeMPPC.coeffsIn_trans, TreeMPPC.coeffsIn_add]
    exact ⟨(TreeMPPC.coeffsIn_conclusion hτ₁).1, add_coeff_bounds hq hr, hτ₁,
      ⟨(TreeMPPC.coeffsIn_conclusion hτ₁).2, add_coeff_bounds hq hr, hpoly.2.2.2, hτ₂⟩⟩

theorem poly_mul_term_numTerms_le {V : Type*} (t : TropTerm V) (p : TropPoly V) :
    numTerms (t.toPoly * p) ≤ numTerms p := by
  classical
  rw [numTerms_def, numTerms_def, TropTerm.toPoly_def]
  refine (Finset.card_le_card (α := (V →₀ ℕ)) (s := (monomial t.monom _ * p).support)
    (t := p.support.image (t.monom + ·)) ?_).trans Finset.card_image_le
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_monomial_mul'] at hm
  split_ifs at hm with hle
  · simp only [Finset.mem_image, MvPolynomial.mem_support_iff]
    exact ⟨m - t.monom, fun hz => hm (by simp [hz]), add_tsub_cancel_of_le hle⟩
  · exact absurd rfl hm

theorem poly_mul_term_degTr_le {V : Type*} (t : TropTerm V) (p : TropPoly V) :
    degTr (t.toPoly * p) ≤ t.degTr + degTr p := by
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ le_rfl)
  rw [TropTerm.toPoly_def]
  exact MvPolynomial.totalDegree_monomial_le _ _

theorem poly_mul_term_coeffsIn {V : Type*} (t : TropTerm V) (p : TropPoly V)
    {c lo hi lo' hi' : ℚ} (ht : t.coeff = (c : WithTop ℚ))
    (hp : ∀ m ∈ p.support, ∃ q : ℚ, p.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi)
    (hlo : lo' ≤ c + lo) (hhi : c + hi ≤ hi') :
    ∀ m ∈ (t.toPoly * p).support,
      ∃ q : ℚ, (t.toPoly * p).coeff m = ofRat q ∧ lo' ≤ q ∧ q ≤ hi' := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, t.coeff_toPoly_mul'] at hm
  split_ifs at hm with hle
  · have hpm : m - t.monom ∈ p.support := by
      rw [MvPolynomial.mem_support_iff]; intro hz; apply hm; simp [hz]
    obtain ⟨q, hq, h1, h2⟩ := hp (m - t.monom) hpm
    refine ⟨c + q, ?_, hlo.trans (by linarith), (by linarith : c + q ≤ c + hi).trans hhi⟩
    rw [t.coeff_toPoly_mul']
    simp only [hle, ↓reduceIte, ht, hq]
    exact (ofRat_add c q).symm
  · exact absurd rfl hm

theorem term_toPoly_coeffsIn {V : Type*} (t : TropTerm V) {lo hi : ℚ}
    (ht : ∀ q : ℚ, t.coeff = (q : WithTop ℚ) → lo ≤ q ∧ q ≤ hi) :
    ∀ m ∈ t.toPoly.support, ∃ q : ℚ, t.toPoly.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi := by
  intro m hm
  rw [TropTerm.toPoly_def] at hm ⊢
  have hdm : m = t.monom := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
  subst hdm
  have hne : t.coeff ≠ ⊤ := by
    intro htop; rw [htop] at hm; simp at hm
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 hne
  obtain ⟨h1, h2⟩ := ht q hq.symm
  classical
  refine ⟨q, ?_, h1, h2⟩
  simp [← hq, ofRat_def]

theorem poly_prod_coeffsIn_zero {V : Type*} (l : List (TropPoly V))
    (hl : ∀ p ∈ l, ∃ v : V, p = X v) :
    ∀ m ∈ l.prod.support, ∃ q : ℚ, l.prod.coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 0 := by
  induction l with
  | nil =>
    intro m hm
    exact ⟨0, by simpa using coeff_one_eq_ofRat m hm, le_rfl, le_rfl⟩
  | cons p t ih =>
    obtain ⟨v, rfl⟩ := hl p List.mem_cons_self
    have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hmul := poly_mul_term_coeffsIn (TropTerm.var v) t.prod (c := 0) (lo := 0) (hi := 0)
      (lo' := 0) (hi' := 0) rfl ih' (by norm_num) (by norm_num)
    simpa [TropTerm.toPoly_var] using hmul

theorem poly_prod_degTr_le {V : Type*} (l : List (TropPoly V))
    (hl : ∀ p ∈ l, ∃ v : V, p = X v) :
    degTr l.prod ≤ l.length := by
  induction l with
  | nil => simp [degTr_def]
  | cons p t ih =>
    obtain ⟨v, rfl⟩ := hl p List.mem_cons_self
    have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons, List.length_cons]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hv : (X v : TropPoly V).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ (1 : TropVal)).trans_eq (by simp)
    exact (Nat.add_le_add hv ih').trans (by omega)

theorem poly_prod_numTerms_le_one {V : Type*} (l : List (TropPoly V))
    (hl : ∀ p ∈ l, ∃ v : V, p = X v) :
    numTerms l.prod ≤ 1 := by
  induction l with
  | nil =>
    rw [List.prod_nil, numTerms_def, ← MvPolynomial.C_1, MvPolynomial.C_apply]
    exact card_support_monomial_le_one _ _
  | cons p t ih =>
    obtain ⟨v, rfl⟩ := hl p List.mem_cons_self
    have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons, ← TropTerm.toPoly_var]
    exact (poly_mul_term_numTerms_le (TropTerm.var v) t.prod).trans ih'

theorem treeZeroLeVar_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq (Literal V))}
    (hbool : bool01Axioms V ⊆ S) (l : Literal V) :
    (treeZeroLeVar (useRes := useRes) hbool l).numNodes ≤ 8 ∧
    (treeZeroLeVar (useRes := useRes) hbool l).totalTerms ≤ 19 ∧
    (treeZeroLeVar (useRes := useRes) hbool l).maxDeg ≤ 1 ∧
    (treeZeroLeVar (useRes := useRes) hbool l).CoeffsIn 0 0 := by
  rw [treeZeroLeVar_def]
  have h1C : ∀ m ∈ (1 : TropPoly (Literal V)).support,
      ∃ q : ℚ, (1 : TropPoly (Literal V)).coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 0 :=
    fun m hm => ⟨0, coeff_one_eq_ofRat m hm, le_rfl, le_rfl⟩
  have hxC : ∀ u : Literal V, ∀ m ∈ (X u : TropPoly (Literal V)).support,
      ∃ q : ℚ, (X u : TropPoly (Literal V)).coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 0 := by
    intro u m hm
    rw [← TropTerm.toPoly_var] at hm ⊢
    exact term_toPoly_coeffsIn (TropTerm.var u) (fun q hq => by
      have : q = 0 := WithTop.coe_inj.1 hq.symm
      subst this; exact ⟨le_rfl, le_rfl⟩) m hm
  have hax : (TreeMPPC.ax (useRes := useRes) (hbool (mem_bool01Axioms_le_add l))).CoeffsIn 0 0 :=
    ⟨h1C, add_coeff_bounds (hxC l) (hxC l.negate)⟩
  have hwr := treeWeakenRight_bounds (TreeMPPC.ax (useRes :=
    useRes) (hbool (mem_bool01Axioms_le_add l)))
    le_rfl le_rfl hax (hxC l) (hxC l.negate)
  have hnum1 : numTerms (1 : TropPoly (Literal V)) ≤ 1 := by
    rw [numTerms_def, ← MvPolynomial.C_1, MvPolynomial.C_apply]
    exact card_support_monomial_le_one _ _
  have hnumx : ∀ u : Literal V, numTerms (X u : TropPoly (Literal V)) ≤ 1 := fun u => by
    rw [numTerms_def, MvPolynomial.X]; exact card_support_monomial_le_one _ _
  have hnum_add : numTerms (X l + X l.negate : TropPoly (Literal V)) ≤ 2 := by
    classical
    refine (Finset.card_le_card MvPolynomial.support_add).trans
      ((Finset.card_union_le _ _).trans ?_)
    have h1 := hnumx l
    have h2 := hnumx l.negate
    rw [numTerms_def] at h1 h2; omega
  have hdeg1 : degTr (1 : TropPoly (Literal V)) = 0 := by simp [degTr_def]
  have hdegx : ∀ u : Literal V, degTr (X u : TropPoly (Literal V)) ≤ 1 := fun u => by
    rw [degTr_def, MvPolynomial.X]
    exact (MvPolynomial.totalDegree_monomial_le _ (1 : TropVal)).trans_eq (by simp)
  have hdeg_add : degTr (X l + X l.negate : TropPoly (Literal V)) ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (hdegx l) (hdegx l.negate))
  refine ⟨?_, ?_, ?_, hwr.2.2.2⟩
  · have hN := hwr.1
    simp only [TreeMPPC.numNodes_ax] at hN
    have hq := hnumx l
    omega
  · have hT := hwr.2.1
    simp only [TreeMPPC.totalTerms_ax] at hT
    have hq := hnumx l
    have hr := hnumx l.negate
    nlinarith
  · have hD := hwr.2.2.1
    simp only [TreeMPPC.maxDeg_ax] at hD
    have h1 := hdeg1
    have hq := hdegx l
    have hr := hdegx l.negate
    omega

theorem treeVarLeOne_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq (Literal V))}
    (hbool : bool01Axioms V ⊆ S) (l : Literal V) :
    (treeVarLeOne (useRes := useRes) hbool l).numNodes ≤ 11 ∧
    (treeVarLeOne (useRes := useRes) hbool l).totalTerms ≤ 27 ∧
    (treeVarLeOne (useRes := useRes) hbool l).maxDeg ≤ 2 ∧
    (treeVarLeOne (useRes := useRes) hbool l).CoeffsIn 0 1 := by
  rw [treeVarLeOne_def]
  obtain ⟨hzN, hzT, hzD, hzC⟩ := treeZeroLeVar_bounds (useRes := useRes) hbool l.negate
  have hz1 : (treeZeroLeVar (useRes := useRes) hbool l.negate).CoeffsIn 0 1 :=
    TreeMPPC.coeffsIn_mono (le_refl (0 : ℚ)) (by norm_num : (0 : ℚ) ≤ 1) hzC
  have hxC : ∀ u : Literal V, ∀ m ∈ (X u : TropPoly (Literal V)).support,
      ∃ q : ℚ, (X u : TropPoly (Literal V)).coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 1 := by
    intro u m hm
    rw [← TropTerm.toPoly_var] at hm ⊢
    exact term_toPoly_coeffsIn (TropTerm.var u) (fun q hq => by
      have : q = 0 := WithTop.coe_inj.1 hq.symm
      subst this; exact ⟨le_rfl, by norm_num⟩) m hm
  have hc1C : ∀ m ∈ (C (ofRat 1) : TropPoly (Literal V)).support,
      ∃ q : ℚ, (C (ofRat 1) : TropPoly (Literal V)).coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 1 := by
    intro m hm
    rw [MvPolynomial.C_apply] at hm ⊢
    have hdm : m = 0 := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
    subst hdm
    classical
    simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
    exact ⟨1, rfl, by norm_num, le_rfl⟩
  have hmulC : ∀ m ∈ (X l * X l.negate : TropPoly (Literal V)).support,
      ∃ q : ℚ, (X l * X l.negate : TropPoly (Literal V)).coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 1 := by
    simpa [TropTerm.toPoly_var] using poly_mul_term_coeffsIn (TropTerm.var l) (X l.negate)
      rfl (hxC l.negate) le_rfl le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [TreeMPPC.numNodes_trans, TreeMPPC.numNodes_mulTerm, TreeMPPC.numNodes_ax,
    TreeMPPC.numNodes_cast]; omega
  · simp only [TreeMPPC.totalTerms_trans, TreeMPPC.totalTerms_mulTerm, TreeMPPC.totalTerms_ax,
    TreeMPPC.totalTerms_cast, TropTerm.toPoly_var, mul_one]
    have h1 : numTerms (X l : TropPoly (Literal V)) ≤ 1 := by
      rw [numTerms_def, MvPolynomial.X]; exact card_support_monomial_le_one _ _
    have h2 : numTerms (X l * X l.negate : TropPoly (Literal V)) ≤ 1 := by
      rw [← TropTerm.toPoly_var]
      exact (poly_mul_term_numTerms_le _ _).trans (by
        rw [numTerms_def, MvPolynomial.X]; exact card_support_monomial_le_one _ _)
    have h3 : numTerms (C (ofRat 1) : TropPoly (Literal V)) ≤ 1 := by
      rw [numTerms_def, MvPolynomial.C_apply]; exact card_support_monomial_le_one _ _
    omega
  · simp only [TreeMPPC.maxDeg_trans, TreeMPPC.maxDeg_mulTerm, TreeMPPC.maxDeg_ax,
    TreeMPPC.maxDeg_cast, TropTerm.toPoly_var, mul_one]
    have h1 : degTr (X l : TropPoly (Literal V)) ≤ 1 := by
      rw [degTr_def, MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ (1 : TropVal)).trans_eq (by simp)
    have h2 : degTr (X l * X l.negate : TropPoly (Literal V)) ≤ 2 := by
      rw [degTr_def]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by
        have ha : (X l : TropPoly (Literal V)).totalDegree ≤ 1 := h1
        have hb : (X l.negate : TropPoly (Literal V)).totalDegree ≤ 1 := by
          rw [MvPolynomial.X]
          exact (MvPolynomial.totalDegree_monomial_le _ (1 : TropVal)).trans_eq (by simp)
        omega)
    have h3 : degTr (C (ofRat 1) : TropPoly (Literal V)) = 0 := by simp [degTr_def]
    have h4 : (TropTerm.var l : TropTerm (Literal V)).degTr = 1 := by
      simp [TropTerm.degTr_def, TropTerm.var_def]
    omega
  · refine ⟨hxC l, hc1C, ?_, ⟨hmulC, hc1C⟩⟩
    rw [TreeMPPC.coeffsIn_cast]
    refine ⟨fun q hq => by
      have : q = 0 := WithTop.coe_inj.1 hq.symm
      subst this; exact ⟨le_rfl, by norm_num⟩, ?_, ?_, hz1⟩
    · simpa [TropTerm.toPoly_var] using hxC l
    · simpa [TropTerm.toPoly_var] using poly_mul_term_coeffsIn (TropTerm.var l) (X l.negate)
        rfl (hxC l.negate) le_rfl le_rfl

end HelperBounds

section Lemma18

/-- Right-folded tropical product of a list of tropical terms. -/
@[expose] noncomputable def prodTerm {V : Type*} : List (TropTerm V) → TropTerm V
  | [] => TropTerm.const 0
  | t :: ts => t.mul (prodTerm ts)

@[simp] theorem prodTerm_toPoly {V : Type*} (ts : List (TropTerm V)) :
    (prodTerm ts).toPoly = (ts.map TropTerm.toPoly).prod := by
  induction ts with
  | nil => exact TropTerm.toPoly_const_zero
  | cons t ts ih => simp [prodTerm, TropTerm.toPoly_mul, ih]

theorem prodTerm_map_eq {V : Type*} (ps : List (TropTerm V × TropTerm V)) :
    ((prodTerm (ps.map Prod.fst)).toPoly, (prodTerm (ps.map Prod.snd)).toPoly) =
      ((ps.map fun p => p.1.toPoly).prod, (ps.map fun p => p.2.toPoly).prod) := by
  simp [prodTerm_toPoly, List.map_map, Function.comp_def]

theorem toPoly_mul_pair {V : Type*} (X Y Z : TropTerm V) :
    (X.toPoly * Y.toPoly, X.toPoly * Z.toPoly) = ((X.mul Y).toPoly, (X.mul Z).toPoly) := by
  rw [TropTerm.toPoly_mul, TropTerm.toPoly_mul]

theorem toPoly_mul_comm_pair {V : Type*} (X Y Z : TropTerm V) :
    (Z.toPoly * X.toPoly, Z.toPoly * Y.toPoly) = ((X.mul Z).toPoly, (Y.mul Z).toPoly) := by
  rw [mul_comm Z.toPoly X.toPoly, mul_comm Z.toPoly Y.toPoly,
    TropTerm.toPoly_mul, TropTerm.toPoly_mul]

theorem zero_le_zero_const {V : Type*} :
    ((1 : TropPoly V), (1 : TropPoly V)) =
      ((TropTerm.const (0 : ℚ)).toPoly, (TropTerm.const (0 : ℚ)).toPoly) :=
  Prod.ext (@TropTerm.toPoly_const_zero V).symm (@TropTerm.toPoly_const_zero V).symm

/-- Auxiliary product step for Lemma 18 on pairs `(A, B)` of tropical terms: from `C ≤ D`
and `A ≤ B`, derive `A * C ≤ B * D` in 2 new nodes using `mulTerm` and `trans`. -/
@[expose] noncomputable def lemma18_step {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (A B C D : TropTerm V)
    (τ_prev : TreeMPPC useRes S (C.toPoly, D.toPoly))
    (τ_curr : TreeMPPC useRes S (A.toPoly, B.toPoly)) :
    TreeMPPC useRes S ((A.mul C).toPoly, (B.mul D).toPoly) :=
  let τ_left := (TreeMPPC.mulTerm A τ_prev).cast (toPoly_mul_pair A C D)
  let τ_right := (TreeMPPC.mulTerm D τ_curr).cast (toPoly_mul_comm_pair A B D)
  TreeMPPC.trans τ_left τ_right

/-- Fold a list of term pairs `[(A₁, B₁), ..., (Aₖ, Bₖ)]` into a single `TreeMPPC` derivation of
`(∏ Aᵢ) ≤ (∏ Bᵢ)`. -/
@[expose] noncomputable def lemma18_listProd {V : Type*} {useRes : Bool} {S : Set (TropIneq V)} :
    (ps : List (TropTerm V × TropTerm V)) →
    (∀ ab ∈ ps, (ab.1.toPoly, ab.2.toPoly) ∈ S) →
    TreeMPPC useRes S ((prodTerm (ps.map Prod.fst)).toPoly, (prodTerm (ps.map Prod.snd)).toPoly)
  | [], _ => (TreeMPPC.zero_le_zero).cast zero_le_zero_const
  | ab :: rest, hs =>
    lemma18_step ab.1 ab.2 (prodTerm (rest.map Prod.fst)) (prodTerm (rest.map Prod.snd))
      (lemma18_listProd rest (fun p hp => hs p (List.mem_cons_of_mem _ hp)))
      (TreeMPPC.ax (hs ab List.mem_cons_self))

/-- **Lemma 18 (tropical product, treelike, no axioms needed)**: for finite terms `Aᵢ, Bᵢ` with
`Aᵢ ≤ Bᵢ` in `S`, `lemma18_treeProd` derives `∏ Aᵢ ≤ ∏ Bᵢ` in `O(k)` nodes and terms, with every
exponent/coefficient bounded by `O(k · b)`. -/
@[expose] noncomputable def lemma18_treeProd {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (ps : List (TropTerm V × TropTerm V))
    (hs : ∀ ab ∈ ps, (ab.1.toPoly, ab.2.toPoly) ∈ S) :
    TreeMPPC useRes S ((ps.map fun p => p.1.toPoly).prod, (ps.map fun p => p.2.toPoly).prod) :=
  (lemma18_listProd ps hs).cast (prodTerm_map_eq ps)

/-- **Lemma 18 (prefix family)**: simultaneously provides treelike `MP-PC` derivations for every
prefix `j ≤ k`. -/
theorem lemma18_prefixProd {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (ps : List (TropTerm V × TropTerm V))
    (hs : ∀ ab ∈ ps, (ab.1.toPoly, ab.2.toPoly) ∈ S) :
    ∀ j ≤ ps.length, Nonempty (TreeMPPC useRes S
      (((ps.take j).map fun p => p.1.toPoly).prod,
       ((ps.take j).map fun p => p.2.toPoly).prod)) :=
  fun j _ => ⟨lemma18_treeProd (ps.take j) fun ab hab => hs ab (List.mem_of_mem_take hab)⟩

theorem tropTerm_mul_degTr {V : Type*} (X Y : TropTerm V) :
    (X.mul Y).degTr = X.degTr + Y.degTr := by
  classical
  simp only [TropTerm.degTr_def, TropTerm.mul_def, Finsupp.sum]
  rw [Finset.sum_subset Finsupp.support_add fun _ _ hv => by
    simp [Finsupp.notMem_support_iff.1 hv]]
  rw [Finset.sum_subset
      (Finset.subset_union_left : X.monom.support ⊆ X.monom.support ∪ Y.monom.support)
      fun _ _ hv => by simp [Finsupp.notMem_support_iff.1 hv]]
  rw [Finset.sum_subset
      (Finset.subset_union_right : Y.monom.support ⊆ X.monom.support ∪ Y.monom.support)
      fun _ _ hv => by simp [Finsupp.notMem_support_iff.1 hv]]
  rw [← Finset.sum_add_distrib]
  rfl

private theorem prodTerm_degTr {V : Type*} (ts : List (TropTerm V)) {d : ℕ}
    (hts : ∀ t ∈ ts, t.degTr ≤ d) :
    (prodTerm ts).degTr ≤ ts.length * d := by
  induction ts with
  | nil => simp [prodTerm, TropTerm.degTr_def, TropTerm.const_def]
  | cons t ts ih =>
    simp only [prodTerm, List.length_cons, tropTerm_mul_degTr]
    have ht : t.degTr ≤ d := hts t List.mem_cons_self
    have ih' := ih fun x hx => hts x (List.mem_cons_of_mem _ hx)
    nlinarith

private theorem prodTerm_coeff {V : Type*} (ts : List (TropTerm V)) {lo hi : ℚ}
    (hts : ∀ t ∈ ts, ∃ q : ℚ, t.coeff = (q : WithTop ℚ) ∧ lo ≤ q ∧ q ≤ hi) :
    ∃ q : ℚ, (prodTerm ts).coeff = (q : WithTop ℚ) ∧
      ts.length * lo ≤ q ∧ q ≤ ts.length * hi := by
  induction ts with
  | nil =>
    exact ⟨0, by simp [prodTerm, TropTerm.const_def], by simp, by simp⟩
  | cons t ts ih =>
    obtain ⟨qt, hqt, ht1, ht2⟩ := hts t List.mem_cons_self
    obtain ⟨qr, hqr, hr1, hr2⟩ := ih fun x hx => hts x (List.mem_cons_of_mem _ hx)
    refine ⟨qt + qr, by simp [prodTerm, TropTerm.mul_def, hqt, hqr, WithTop.coe_add], ?_, ?_⟩
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; nlinarith
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; nlinarith

theorem lemma18_step_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (A B C D : TropTerm V)
    (τ_prev : TreeMPPC useRes S (C.toPoly, D.toPoly))
    (τ_curr : TreeMPPC useRes S (A.toPoly, B.toPoly))
    {lo hi : ℚ}
    (hτ₁ : τ_prev.CoeffsIn lo hi) (hτ₂ : τ_curr.CoeffsIn lo hi)
    (hA : ∀ q : ℚ, A.coeff = (q : WithTop ℚ) → lo ≤ q ∧ q ≤ hi)
    (hD : ∀ q : ℚ, D.coeff = (q : WithTop ℚ) → lo ≤ q ∧ q ≤ hi)
    (hAC : ∀ q : ℚ, (A.mul C).coeff = (q : WithTop ℚ) → lo ≤ q ∧ q ≤ hi)
    (hAD : ∀ q : ℚ, (A.mul D).coeff = (q : WithTop ℚ) → lo ≤ q ∧ q ≤ hi)
    (hBD : ∀ q : ℚ, (B.mul D).coeff = (q : WithTop ℚ) → lo ≤ q ∧ q ≤ hi) :
    (lemma18_step A B C D τ_prev τ_curr).numNodes = τ_prev.numNodes + τ_curr.numNodes + 3 ∧
    (lemma18_step A B C D τ_prev τ_curr).totalTerms ≤
      τ_prev.totalTerms + τ_curr.totalTerms + 6 ∧
    (lemma18_step A B C D τ_prev τ_curr).maxDeg ≤
      max τ_prev.maxDeg (max τ_curr.maxDeg
        (max (A.mul C).degTr (max (A.mul D).degTr (max (B.mul D).degTr
          (max A.degTr D.degTr))))) ∧
    (lemma18_step A B C D τ_prev τ_curr).CoeffsIn lo hi := by
  unfold lemma18_step
  dsimp only
  have hDA : ∀ q : ℚ, (D.mul A).coeff = (q : WithTop ℚ) → lo ≤ q ∧ q ≤ hi := by
    intro q hq; apply hAD q
    simpa [TropTerm.mul_def, add_comm] using hq
  have hDB : ∀ q : ℚ, (D.mul B).coeff = (q : WithTop ℚ) → lo ≤ q ∧ q ≤ hi := by
    intro q hq; apply hBD q
    simpa [TropTerm.mul_def, add_comm] using hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [TreeMPPC.numNodes_trans, TreeMPPC.numNodes_mulTerm, TreeMPPC.numNodes_cast]; omega
  · simp only [TreeMPPC.totalTerms_trans, TreeMPPC.totalTerms_mulTerm, TreeMPPC.totalTerms_cast]
    have hn : ∀ t : TropTerm V, numTerms t.toPoly ≤ 1 := fun t => by
      rw [numTerms_def, TropTerm.toPoly_def]; exact card_support_monomial_le_one _ _
    have hn1 := hn (A.mul C)
    have hn2 := hn (B.mul D)
    have hn3 : numTerms (A.toPoly * C.toPoly) ≤ 1 := by
      rw [← TropTerm.toPoly_mul]; exact hn (A.mul C)
    have hn4 : numTerms (A.toPoly * D.toPoly) ≤ 1 := by
      rw [← TropTerm.toPoly_mul]; exact hn (A.mul D)
    have hn5 : numTerms (D.toPoly * A.toPoly) ≤ 1 := by
      rw [← TropTerm.toPoly_mul]; exact hn (D.mul A)
    have hn6 : numTerms (D.toPoly * B.toPoly) ≤ 1 := by
      rw [← TropTerm.toPoly_mul]; exact hn (D.mul B)
    omega
  · simp only [TreeMPPC.maxDeg_trans, TreeMPPC.maxDeg_mulTerm, TreeMPPC.maxDeg_cast]
    have hd : ∀ t : TropTerm V, degTr t.toPoly ≤ t.degTr := fun t => by
      rw [degTr_def, TropTerm.toPoly_def]; exact MvPolynomial.totalDegree_monomial_le _ _
    have hd_comm : ∀ X Y : TropTerm V, (X.mul Y).degTr = (Y.mul X).degTr := fun X Y => by
      simp [TropTerm.degTr_def, TropTerm.mul_def, add_comm]
    have hdAC := hd (A.mul C)
    have hdAD := hd (A.mul D)
    have hdBD := hd (B.mul D)
    have hd_mAC : degTr (A.toPoly * C.toPoly) ≤ (A.mul C).degTr := by
      rw [← TropTerm.toPoly_mul]; exact hdAC
    have hd_mAD : degTr (A.toPoly * D.toPoly) ≤ (A.mul D).degTr := by
      rw [← TropTerm.toPoly_mul]; exact hdAD
    have hd_mDA : degTr (D.toPoly * A.toPoly) ≤ (A.mul D).degTr := by
      rw [← TropTerm.toPoly_mul]; exact (hd (D.mul A)).trans_eq (hd_comm D A)
    have hd_mDB : degTr (D.toPoly * B.toPoly) ≤ (B.mul D).degTr := by
      rw [← TropTerm.toPoly_mul]; exact (hd (D.mul B)).trans_eq (hd_comm D B)
    let M := max τ_prev.maxDeg (max τ_curr.maxDeg
      (max (A.mul C).degTr (max (A.mul D).degTr (max (B.mul D).degTr (max A.degTr D.degTr)))))
    have hprev : τ_prev.maxDeg ≤ M := le_max_left _ _
    have hcurr : τ_curr.maxDeg ≤ M :=
      le_max_of_le_right (le_max_left _ _)
    have hACle : (A.mul C).degTr ≤ M :=
      le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    have hADle : (A.mul D).degTr ≤ M :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    have hBDle : (B.mul D).degTr ≤ M :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_left _ _))))
    have hAle : A.degTr ≤ M :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
    have hDle : D.degTr ≤ M :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_refl _))))))
    change _ ≤ M
    repeat' apply max_le
    · exact hdAC.trans hACle
    · exact hdBD.trans hBDle
    · exact hAle
    · exact hd_mAC.trans hACle
    · exact hd_mAD.trans hADle
    · exact hprev
    · exact hDle
    · exact hd_mDA.trans hADle
    · exact hd_mDB.trans hBDle
    · exact hcurr
  · have hAC_poly : ∀ m ∈ (A.toPoly * C.toPoly).support,
        ∃ q : ℚ, (A.toPoly * C.toPoly).coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi := by
      rw [← TropTerm.toPoly_mul]; exact term_toPoly_coeffsIn _ hAC
    have hAD_poly : ∀ m ∈ (A.toPoly * D.toPoly).support,
        ∃ q : ℚ, (A.toPoly * D.toPoly).coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi := by
      rw [← TropTerm.toPoly_mul]; exact term_toPoly_coeffsIn _ hAD
    have hDA_poly : ∀ m ∈ (D.toPoly * A.toPoly).support,
        ∃ q : ℚ, (D.toPoly * A.toPoly).coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi := by
      rw [← TropTerm.toPoly_mul]; exact term_toPoly_coeffsIn _ hDA
    have hDB_poly : ∀ m ∈ (D.toPoly * B.toPoly).support,
        ∃ q : ℚ, (D.toPoly * B.toPoly).coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi := by
      rw [← TropTerm.toPoly_mul]; exact term_toPoly_coeffsIn _ hDB
    rw [TreeMPPC.coeffsIn_trans]
    refine ⟨term_toPoly_coeffsIn _ hAC, term_toPoly_coeffsIn _ hBD, ?_, ?_⟩
    · rw [TreeMPPC.coeffsIn_cast, TreeMPPC.coeffsIn_mulTerm]
      exact ⟨hA, hAC_poly, hAD_poly, hτ₁⟩
    · rw [TreeMPPC.coeffsIn_cast, TreeMPPC.coeffsIn_mulTerm]
      exact ⟨hD, hDA_poly, hDB_poly, hτ₂⟩

theorem lemma18_listProd_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (ps : List (TropTerm V × TropTerm V))
    (hs : ∀ ab ∈ ps, (ab.1.toPoly, ab.2.toPoly) ∈ S)
    {d : ℕ} {lo hi : ℚ} (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi)
    (hd : ∀ ab ∈ ps, ab.1.degTr ≤ d ∧ ab.2.degTr ≤ d)
    (hc : ∀ ab ∈ ps, (∃ q : ℚ, ab.1.coeff = (q : WithTop ℚ) ∧ lo ≤ q ∧ q ≤ hi) ∧
      (∃ q : ℚ, ab.2.coeff = (q : WithTop ℚ) ∧ lo ≤ q ∧ q ≤ hi)) :
    (lemma18_listProd (useRes := useRes) ps hs).numNodes ≤ 4 * ps.length + 1 ∧
    (lemma18_listProd (useRes := useRes) ps hs).totalTerms ≤ 8 * ps.length + 2 ∧
    (lemma18_listProd (useRes := useRes) ps hs).maxDeg ≤ ps.length * d ∧
    (lemma18_listProd (useRes := useRes) ps hs).CoeffsIn (ps.length * lo) (ps.length * hi) := by
  induction ps with
  | nil =>
    simp only [List.length_nil, mul_zero, Nat.cast_zero, zero_mul]
    change (TreeMPPC.cast zero_le_zero_const TreeMPPC.zero_le_zero).numNodes ≤ 1 ∧
      (TreeMPPC.cast zero_le_zero_const TreeMPPC.zero_le_zero).totalTerms ≤ 2 ∧
      (TreeMPPC.cast zero_le_zero_const TreeMPPC.zero_le_zero).maxDeg ≤ 0 ∧
      TreeMPPC.CoeffsIn 0 0 (TreeMPPC.cast zero_le_zero_const TreeMPPC.zero_le_zero)
    simp only [TreeMPPC.numNodes_cast, TreeMPPC.totalTerms_cast, TreeMPPC.maxDeg_cast,
      TreeMPPC.coeffsIn_cast]
    exact ⟨by simp, by simp,
      by simp, by simp⟩
  | cons ab rest ih =>
    have hd_rest : ∀ p ∈ rest, p.1.degTr ≤ d ∧ p.2.degTr ≤ d :=
      fun p hp => hd p (List.mem_cons_of_mem _ hp)
    have hc_rest : ∀ p ∈ rest,
        (∃ q : ℚ, p.1.coeff = (q : WithTop ℚ) ∧ lo ≤ q ∧ q ≤ hi) ∧
        (∃ q : ℚ, p.2.coeff = (q : WithTop ℚ) ∧ lo ≤ q ∧ q ≤ hi) :=
      fun p hp => hc p (List.mem_cons_of_mem _ hp)
    have ih' := ih (fun p hp => hs p (List.mem_cons_of_mem _ hp)) hd_rest hc_rest
    have hlo_mon : (rest.length + 1 : ℚ) * lo ≤ rest.length * lo := by nlinarith
    have hhi_mon : (rest.length : ℚ) * hi ≤ (rest.length + 1 : ℚ) * hi := by nlinarith
    have hlo_one : (rest.length + 1 : ℚ) * lo ≤ lo := by nlinarith
    have hhi_one : hi ≤ (rest.length + 1 : ℚ) * hi := by nlinarith
    have hτ₁ : (lemma18_listProd (useRes := useRes) (S := S) rest
        (fun p hp => hs p (List.mem_cons_of_mem _ hp))).CoeffsIn
        ((ab :: rest).length * lo) ((ab :: rest).length * hi) := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      exact TreeMPPC.coeffsIn_mono hlo_mon hhi_mon ih'.2.2.2
    have hc_ab := hc ab List.mem_cons_self
    have hτ₂ : (TreeMPPC.ax (useRes := useRes) (hs ab List.mem_cons_self)).CoeffsIn
        ((ab :: rest).length * lo) ((ab :: rest).length * hi) := by
      obtain ⟨⟨q₁, hq₁, h1a, h1b⟩, ⟨q₂, hq₂, h2a, h2b⟩⟩ := hc_ab
      simp only [TreeMPPC.coeffsIn_ax, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact ⟨term_toPoly_coeffsIn _ (fun q hq => by
          have : q = q₁ := WithTop.coe_inj.1 (by rw [← hq, hq₁])
          subst this; exact ⟨hlo_one.trans h1a, h1b.trans hhi_one⟩),
        term_toPoly_coeffsIn _ (fun q hq => by
          have : q = q₂ := WithTop.coe_inj.1 (by rw [← hq, hq₂])
          subst this; exact ⟨hlo_one.trans h2a, h2b.trans hhi_one⟩)⟩
    let acc₁ := prodTerm (rest.map Prod.fst)
    let acc₂ := prodTerm (rest.map Prod.snd)
    have hacc1_d : acc₁.degTr ≤ rest.length * d := by
      have h := prodTerm_degTr (rest.map Prod.fst) fun t ht => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht; exact (hd_rest p hp).1
      simpa using h
    have hacc2_d : acc₂.degTr ≤ rest.length * d := by
      have h := prodTerm_degTr (rest.map Prod.snd) fun t ht => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht; exact (hd_rest p hp).2
      simpa using h
    have hacc1_c : ∃ q : ℚ, acc₁.coeff = (q : WithTop ℚ) ∧
        (rest.length : ℚ) * lo ≤ q ∧ q ≤ (rest.length : ℚ) * hi := by
      have h := prodTerm_coeff (rest.map Prod.fst) fun t ht => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht; exact (hc_rest p hp).1
      simpa using h
    have hacc2_c : ∃ q : ℚ, acc₂.coeff = (q : WithTop ℚ) ∧
        (rest.length : ℚ) * lo ≤ q ∧ q ≤ (rest.length : ℚ) * hi := by
      have h := prodTerm_coeff (rest.map Prod.snd) fun t ht => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht; exact (hc_rest p hp).2
      simpa using h
    have hab_d := hd ab List.mem_cons_self
    have hdeg_mul := @tropTerm_mul_degTr V
    have hA : ∀ q : ℚ, ab.1.coeff = (q : WithTop ℚ) →
        ((ab :: rest).length : ℚ) * lo ≤ q ∧ q ≤ ((ab :: rest).length : ℚ) * hi := by
      intro q hq
      obtain ⟨q₁, hq₁, h1a, h1b⟩ := hc_ab.1
      have : q = q₁ := WithTop.coe_inj.1 (by rw [← hq, hq₁])
      subst this
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      exact ⟨hlo_one.trans h1a, h1b.trans hhi_one⟩
    have hD : ∀ q : ℚ, acc₂.coeff = (q : WithTop ℚ) →
        ((ab :: rest).length : ℚ) * lo ≤ q ∧ q ≤ ((ab :: rest).length : ℚ) * hi := by
      intro q hq
      obtain ⟨q₂, hq₂, h2a, h2b⟩ := hacc2_c
      have : q = q₂ := WithTop.coe_inj.1 (by rw [← hq, hq₂])
      subst this
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      exact ⟨hlo_mon.trans h2a, h2b.trans hhi_mon⟩
    have hAC : ∀ q : ℚ, (ab.1.mul acc₁).coeff = (q : WithTop ℚ) →
        ((ab :: rest).length : ℚ) * lo ≤ q ∧ q ≤ ((ab :: rest).length : ℚ) * hi := by
      intro q hq
      obtain ⟨qa, hqa, ha1, ha2⟩ := hacc1_c
      obtain ⟨q₁, hq₁, h1a, h1b⟩ := hc_ab.1
      have hmul : (ab.1.mul acc₁).coeff = ((q₁ + qa : ℚ) : WithTop ℚ) := by
        simp [TropTerm.mul_def, hqa, hq₁, WithTop.coe_add]
      have : q = q₁ + qa := WithTop.coe_inj.1 (by rw [← hq, hmul])
      subst this
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      exact ⟨by nlinarith, by nlinarith⟩
    have hAD : ∀ q : ℚ, (ab.1.mul acc₂).coeff = (q : WithTop ℚ) →
        ((ab :: rest).length : ℚ) * lo ≤ q ∧ q ≤ ((ab :: rest).length : ℚ) * hi := by
      intro q hq
      obtain ⟨qd, hqd, hd1, hd2⟩ := hacc2_c
      obtain ⟨q₁, hq₁, h1a, h1b⟩ := hc_ab.1
      have hmul : (ab.1.mul acc₂).coeff = ((q₁ + qd : ℚ) : WithTop ℚ) := by
        simp [TropTerm.mul_def, hqd, hq₁, WithTop.coe_add]
      have : q = q₁ + qd := WithTop.coe_inj.1 (by rw [← hq, hmul])
      subst this
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      exact ⟨by nlinarith, by nlinarith⟩
    have hBD : ∀ q : ℚ, (ab.2.mul acc₂).coeff = (q : WithTop ℚ) →
        ((ab :: rest).length : ℚ) * lo ≤ q ∧ q ≤ ((ab :: rest).length : ℚ) * hi := by
      intro q hq
      obtain ⟨qd, hqd, hd1, hd2⟩ := hacc2_c
      obtain ⟨q₂, hq₂, h2a, h2b⟩ := hc_ab.2
      have hmul : (ab.2.mul acc₂).coeff = ((q₂ + qd : ℚ) : WithTop ℚ) := by
        simp [TropTerm.mul_def, hqd, hq₂, WithTop.coe_add]
      have : q = q₂ + qd := WithTop.coe_inj.1 (by rw [← hq, hmul])
      subst this
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      exact ⟨by nlinarith, by nlinarith⟩
    let τ_step := lemma18_step (useRes := useRes) (S := S) ab.1 ab.2 acc₁ acc₂
      (lemma18_listProd (useRes := useRes) (S := S) rest
        (fun p hp => hs p (List.mem_cons_of_mem _ hp)))
      (TreeMPPC.ax (useRes := useRes) (S := S) (hs ab List.mem_cons_self))
    change τ_step.numNodes ≤ 4 * (ab :: rest).length + 1 ∧
      τ_step.totalTerms ≤ 8 * (ab :: rest).length + 2 ∧
      τ_step.maxDeg ≤ (ab :: rest).length * d ∧
      τ_step.CoeffsIn ((ab :: rest).length * lo) ((ab :: rest).length * hi)
    have hst := lemma18_step_bounds (useRes := useRes) ab.1 ab.2 acc₁ acc₂
      (lemma18_listProd rest (fun p hp => hs p (List.mem_cons_of_mem _ hp)))
      (TreeMPPC.ax (hs ab List.mem_cons_self))
      hτ₁ hτ₂ hA hD hAC hAD hBD
    have hn1 : numTerms ab.1.toPoly ≤ 1 := by
      rw [numTerms_def, TropTerm.toPoly_def]; exact card_support_monomial_le_one _ _
    have hn2 : numTerms ab.2.toPoly ≤ 1 := by
      rw [numTerms_def, TropTerm.toPoly_def]; exact card_support_monomial_le_one _ _
    have hd1 : degTr ab.1.toPoly ≤ d := by
      rw [degTr_def, TropTerm.toPoly_def]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans hab_d.1
    have hd2 : degTr ab.2.toPoly ≤ d := by
      rw [degTr_def, TropTerm.toPoly_def]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans hab_d.2
    refine ⟨?_, ?_, ?_, hst.2.2.2⟩
    · simp only [List.length_cons]
      have := hst.1; simp only [TreeMPPC.numNodes_ax] at this
      exact this.trans_le (by omega)
    · simp only [List.length_cons]
      have := hst.2.1; simp only [TreeMPPC.totalTerms_ax] at this
      exact this.trans (by omega)
    · simp only [List.length_cons, Nat.add_mul, one_mul]
      refine hst.2.2.1.trans (max_le (ih'.2.2.1.trans (Nat.le_add_right _ d)) (max_le ?_ ?_))
      · simp only [TreeMPPC.maxDeg_ax]; exact max_le (hd1.trans (by omega)) (hd2.trans (by omega))
      · repeat' apply max_le
        · rw [hdeg_mul]; omega
        · rw [hdeg_mul]; omega
        · rw [hdeg_mul]; omega
        · omega
        · omega

theorem lemma18_treeProd_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (ps : List (TropTerm V × TropTerm V))
    (hs : ∀ ab ∈ ps, (ab.1.toPoly, ab.2.toPoly) ∈ S)
    {d : ℕ} {lo hi : ℚ} (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi)
    (hd : ∀ ab ∈ ps, ab.1.degTr ≤ d ∧ ab.2.degTr ≤ d)
    (hc : ∀ ab ∈ ps, (∃ q : ℚ, ab.1.coeff = (q : WithTop ℚ) ∧ lo ≤ q ∧ q ≤ hi) ∧
      (∃ q : ℚ, ab.2.coeff = (q : WithTop ℚ) ∧ lo ≤ q ∧ q ≤ hi)) :
    (lemma18_treeProd (useRes := useRes) ps hs).numNodes ≤ 4 * ps.length + 1 ∧
    (lemma18_treeProd (useRes := useRes) ps hs).totalTerms ≤ 8 * ps.length + 2 ∧
    (lemma18_treeProd (useRes := useRes) ps hs).maxDeg ≤ ps.length * d ∧
    (lemma18_treeProd (useRes := useRes) ps hs).CoeffsIn (ps.length * lo) (ps.length * hi) := by
  unfold lemma18_treeProd
  simp only [TreeMPPC.numNodes_cast, TreeMPPC.totalTerms_cast, TreeMPPC.maxDeg_cast,
    TreeMPPC.coeffsIn_cast]
  exact lemma18_listProd_bounds ps hs hlo0 hhi0 hd hc

@[simp] theorem prodTerm_nil {V : Type*} :
    (prodTerm ([] : List (TropTerm V))) = TropTerm.const 0 := rfl

@[simp] theorem prodTerm_cons {V : Type*} (t : TropTerm V) (ts : List (TropTerm V)) :
    prodTerm (t :: ts) = t.mul (prodTerm ts) := rfl

theorem lemma18_step_def {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (A B C D : TropTerm V)
    (τ_prev : TreeMPPC useRes S (C.toPoly, D.toPoly))
    (τ_curr : TreeMPPC useRes S (A.toPoly, B.toPoly)) :
    lemma18_step A B C D τ_prev τ_curr =
      TreeMPPC.trans
        ((TreeMPPC.mulTerm A τ_prev).cast (toPoly_mul_pair A C D))
        ((TreeMPPC.mulTerm D τ_curr).cast (toPoly_mul_comm_pair A B D)) := rfl

end Lemma18

end Papers.lipics_stacs_2025_8
