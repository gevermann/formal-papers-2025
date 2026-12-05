module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.SubproductTree
public import Papers.arxiv_2511_10851.DivisorConjectures
public import Papers.arxiv_2511_10851.HighQPower
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Difference-Polynomial Intervals via GAP Preprocessing and Baby-Steps-Giant-Steps

This module formalizes Section 4 and Section 4.1 (`arXiv:2511.10851`,
`distinct_degree_factor.tex` lines 164–243) of Umans and Wang:

* Difference polynomial sequence `diffPolySeq` (`g_{j + ℓ|S|}(X) = X^(q^{s_j}) - X^(q^{t_ℓ})`),
  its 1-indexed wrapper `diffPolySeq1`, and Proposition 4.1
  (`dvd_prod_diffPolySeq_of_hasDivisorProperty`, `dvd_prod_diffPolySeq_of_isStrongDivisorPair`).
* Exact `toList` shift/append decomposition (`toList_append_singleton`) for
  `Nat.GeneralizedAP`, `gapPreprocessProg`,
  algebraic correctness (`gapPreprocessProg_eval`), and quasi-linear / Kedlaya–Umans bit-cost
  bounds (`gapPreprocessProg_bitCost_quasiLinear_le`, `gapPreprocessProg_bitCost_ku_le`)
  matching Lemma 4.2.
* Quotient-ring bridge `adjoinRoot_mk_polyQuotBivDiffProd_eq_fastBivariateDiffProd` connecting
  `Computability.polyQuotBivDiffProd` to `PaperLib.Polynomial.fastBivariateDiffProd` over
  `AdjoinRoot h` (used in `Papers.arxiv_2511_10851.IntervalPolyTheorem` for Lemma 4.3 and
  Theorem 4.4).
-/

public section

namespace Papers.arxiv_2511_10851

open PaperLib Polynomial
open scoped BigOperators

universe u

/-! ### Part 1: Difference Polynomial Sequence and Proposition 4.1 -/

section DifferencePolynomials

/-- Zero-indexed difference polynomial sequence `g_{j + ℓ * |S|}(X) = X^(q^{s_j}) - X^(q^{t_ℓ})`.
Returns `1` when `sList` is empty. -/
@[expose] noncomputable def diffPolySeq (F : Type*) [Field F] [Fintype F]
    (sList tList : List ℕ) (i : ℕ) : F[X] :=
  if sList.length = 0 then 1
  else
    X ^ (Fintype.card F ^ sList.getD (i % sList.length) 0) -
      X ^ (Fintype.card F ^ tList.getD (i / sList.length) 0)

theorem diffPolySeq_def (F : Type*) [Field F] [Fintype F]
    (sList tList : List ℕ) (i : ℕ) :
    diffPolySeq F sList tList i =
      if sList.length = 0 then 1
      else
        X ^ (Fintype.card F ^ sList.getD (i % sList.length) 0) -
          X ^ (Fintype.card F ^ tList.getD (i / sList.length) 0) := by rfl

/-- Equation `(1)` (`\ref{eq:gis}`): at `i = j + ℓ * sList.length` with `j < sList.length` and
`ℓ < tList.length`, `diffPolySeq F sList tList i = X^(|F|^{sList[j]}) - X^(|F|^{tList[ℓ]})`. -/
theorem diffPolySeq_add_mul (F : Type*) [Field F] [Fintype F]
    (sList tList : List ℕ) {j ℓ : ℕ} (hj : j < sList.length) (hℓ : ℓ < tList.length) :
    diffPolySeq F sList tList (j + ℓ * sList.length) =
      X ^ (Fintype.card F ^ sList[j]) - X ^ (Fintype.card F ^ tList[ℓ]) := by
  have hne : sList.length ≠ 0 := by omega
  have hmod : (j + ℓ * sList.length) % sList.length = j := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hdiv : (j + ℓ * sList.length) / sList.length = ℓ := by
    have hpos : 0 < sList.length := Nat.pos_of_ne_zero hne
    rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj, Nat.zero_add]
  rw [diffPolySeq_def, hmod, hdiv]
  simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hℓ, Option.getD_some]

/-- One-indexed wrapper `i ↦ diffPolySeq F sList tList (i - 1)`. -/
@[expose] noncomputable def diffPolySeq1 (F : Type*) [Field F] [Fintype F]
    (sList tList : List ℕ) (i : ℕ) : F[X] :=
  diffPolySeq F sList tList (i - 1)

@[simp]
theorem diffPolySeq1_def (F : Type*) [Field F] [Fintype F]
    (sList tList : List ℕ) (i : ℕ) :
    diffPolySeq1 F sList tList i = diffPolySeq F sList tList (i - 1) := by rfl

theorem diffPolySeq1_succ (F : Type*) [Field F] [Fintype F]
    (sList tList : List ℕ) (i : ℕ) :
    diffPolySeq1 F sList tList (i + 1) = diffPolySeq F sList tList i := by
  simp [diffPolySeq1_def]

theorem prod_Icc_diffPolySeq1_eq_prod_range (F : Type*) [Field F] [Fintype F]
    (sList tList : List ℕ) (N : ℕ) :
    ∏ i ∈ Finset.Icc 1 N, diffPolySeq1 F sList tList i =
      ∏ i ∈ Finset.range N, diffPolySeq F sList tList i := by
  refine Finset.prod_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i _
    rfl

private lemma isCoprime_of_monic_irreducible_ne {F : Type*} [Field F] {p q : F[X]}
    (hp_mon : p.Monic) (hq_mon : q.Monic) (hp_irr : Irreducible p) (hq_irr : Irreducible q)
    (hne : p ≠ q) : IsCoprime p q := by
  rw [hp_irr.coprime_iff_not_dvd]
  rintro ⟨c, rfl⟩
  rcases hq_irr.isUnit_or_isUnit rfl with hp_unit | hc_unit
  · exact hp_irr.not_isUnit hp_unit
  · exact hne (eq_of_monic_of_associated hp_mon hq_mon ⟨hc_unit.unit, rfl⟩)

/-- Proposition 4.1: if `S - T` satisfies the `n`-divisor property,
then every monic squarefree polynomial `f` of degree `≤ n` divides
`∏ i, diffPolySeq F sList tList i`. -/
theorem dvd_prod_diffPolySeq_of_hasDivisorProperty {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {sList tList : List ℕ}
    (hDiv : HasDivisorProperty n
      { a : ℤ | ∃ s ∈ sList, ∃ t ∈ tList, a = (s : ℤ) - (t : ℤ) })
    {f : F[X]} (hf_mon : f.Monic) (hf_sq : Squarefree f) (hf_deg : f.natDegree ≤ n) :
    f ∣ ∏ i ∈ Finset.range (sList.length * tList.length), diffPolySeq F sList tList i := by
  rw [← prod_monicIrreducibleDivisors hf_mon hf_sq]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro p hp q hq hpq
    rw [Finset.mem_coe, mem_monicIrreducibleDivisors_iff] at hp hq
    exact isCoprime_of_monic_irreducible_ne hp.2.2.1 hq.2.2.1 hp.2.1 hq.2.1 hpq
  · intro p hp
    rw [mem_monicIrreducibleDivisors_iff] at hp
    rcases hp with ⟨_, hp_irr, _, hp_dvd⟩
    have hp_deg_pos : 1 ≤ p.natDegree := hp_irr.natDegree_pos
    have hp_deg_le : p.natDegree ≤ n :=
      (Polynomial.natDegree_le_of_dvd hp_dvd hf_mon.ne_zero).trans hf_deg
    rcases hDiv.exists_dvd hp_deg_pos hp_deg_le with ⟨a, ha_mem, ha_dvd⟩
    rcases ha_mem with ⟨s, hs_mem, t, ht_mem, rfl⟩
    rw [List.mem_iff_getElem] at hs_mem ht_mem
    rcases hs_mem with ⟨j, hj, rfl⟩
    rcases ht_mem with ⟨ℓ, hℓ, rfl⟩
    have hi_lt : j + ℓ * sList.length < sList.length * tList.length := by
      have h1 : j + ℓ * sList.length < (ℓ + 1) * sList.length := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        exact Nat.add_lt_add_left hj (ℓ * sList.length)
      exact lt_of_lt_of_le h1 (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left sList.length hℓ)
    have hp_sub : p ∣ X ^ (Fintype.card F ^ sList[j]) - X ^ (Fintype.card F ^ tList[ℓ]) := by
      rw [irreducible_dvd_X_pow_card_pow_sub_iff hp_irr]
      exact Int.ofNat_dvd_left.mp ha_dvd
    rw [← diffPolySeq_add_mul F sList tList hj hℓ] at hp_sub
    exact hp_sub.trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi_lt))

/-- One-indexed version of Proposition 4.1. -/
theorem dvd_prod_Icc_diffPolySeq1_of_hasDivisorProperty {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {sList tList : List ℕ}
    (hDiv : HasDivisorProperty n
      { a : ℤ | ∃ s ∈ sList, ∃ t ∈ tList, a = (s : ℤ) - (t : ℤ) })
    {f : F[X]} (hf_mon : f.Monic) (hf_sq : Squarefree f) (hf_deg : f.natDegree ≤ n) :
    f ∣ ∏ i ∈ Finset.Icc 1 (sList.length * tList.length), diffPolySeq1 F sList tList i := by
  rw [prod_Icc_diffPolySeq1_eq_prod_range]
  exact dvd_prod_diffPolySeq_of_hasDivisorProperty hDiv hf_mon hf_sq hf_deg

private lemma hasDivisorProperty_toList_of_isStrongDivisorPair
    {n : ℕ} {α β δ : ℝ} {S T : Nat.GeneralizedAP}
    (hST : IsStrongDivisorPair n α β δ S T) :
    HasDivisorProperty n
      { a : ℤ | ∃ s ∈ S.toList, ∃ t ∈ T.toList, a = (s : ℤ) - (t : ℤ) } := by
  rw [isStrongDivisorPair_iff] at hST
  have hdiv := hST.2.2.2.2.2.2.2.2.2.2
  have heq : { a : ℤ | ∃ s ∈ S.toList, ∃ t ∈ T.toList, a = (s : ℤ) - (t : ℤ) } =
      { a : ℤ | ∃ s ∈ S.toFinset, ∃ t ∈ T.toFinset, a = (s : ℤ) - (t : ℤ) } := by
    ext a
    simp only [Set.mem_ofPred_eq, Nat.GeneralizedAP.toFinset_eq_toList_toFinset, List.mem_toFinset]
  rw [heq]
  exact hdiv

/-- Proposition 4.1 specialized to a strong divisor pair `(S, T)`. -/
theorem dvd_prod_diffPolySeq_of_isStrongDivisorPair {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {α β δ : ℝ} {S T : Nat.GeneralizedAP}
    (hST : IsStrongDivisorPair n α β δ S T)
    {f : F[X]} (hf_mon : f.Monic) (hf_sq : Squarefree f) (hf_deg : f.natDegree ≤ n) :
    f ∣ ∏ i ∈ Finset.range (S.prodSize * T.prodSize),
      diffPolySeq F S.toList T.toList i := by
  rw [← S.length_toList, ← T.length_toList]
  exact dvd_prod_diffPolySeq_of_hasDivisorProperty
    (hasDivisorProperty_toList_of_isStrongDivisorPair hST) hf_mon hf_sq hf_deg

/-- One-indexed Proposition 4.1 specialized to a strong divisor pair `(S, T)`. -/
theorem dvd_prod_Icc_diffPolySeq1_of_isStrongDivisorPair {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {α β δ : ℝ} {S T : Nat.GeneralizedAP}
    (hST : IsStrongDivisorPair n α β δ S T)
    {f : F[X]} (hf_mon : f.Monic) (hf_sq : Squarefree f) (hf_deg : f.natDegree ≤ n) :
    f ∣ ∏ i ∈ Finset.Icc 1 (S.prodSize * T.prodSize),
      diffPolySeq1 F S.toList T.toList i := by
  rw [prod_Icc_diffPolySeq1_eq_prod_range]
  exact dvd_prod_diffPolySeq_of_isStrongDivisorPair hST hf_mon hf_sq hf_deg

end DifferencePolynomials

/-! ### Part 2: GAP Shift/Append Decomposition and Preprocessing Program (Lemma 4.2) -/

section GAPPreprocessing

/-- Appending a single arithmetic progression to `listSum` expands via `flatMap` in list order. -/
theorem listSum_append_singleton (cs : List Nat.ArithProg) (p : Nat.ArithProg) :
    Nat.GeneralizedAP.listSum (cs ++ [p]) =
      (Nat.GeneralizedAP.listSum cs).flatMap fun u ↦ p.toList.map (u + ·) := by
  induction cs with
  | nil =>
    rw [List.nil_append, Nat.GeneralizedAP.listSum_cons, Nat.GeneralizedAP.listSum_nil]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    induction p.toList with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, Nat.add_zero, Nat.zero_add, List.flatMap_cons, List.map_nil,
        List.singleton_append]
      congr 1
      simp
  | cons q qs ih =>
    rw [List.cons_append, Nat.GeneralizedAP.listSum_cons, ih, Nat.GeneralizedAP.listSum_cons,
      List.flatMap_assoc]
    congr 1; funext x
    rw [List.map_flatMap, List.flatMap_map]
    congr 1; funext u
    rw [List.map_map]
    congr 1; funext y
    exact (Nat.add_assoc x u y).symm

/-- Exact list-order version of `toList` for appending a single component. -/
theorem toList_append_singleton (cs : List Nat.ArithProg) (p : Nat.ArithProg) :
    (Nat.GeneralizedAP.mk (cs ++ [p])).toList =
      (Nat.GeneralizedAP.mk cs).toList.flatMap fun u ↦ p.toList.map (u + ·) := by
  rw [Nat.GeneralizedAP.toList_eq_listSum, Nat.GeneralizedAP.toList_eq_listSum,
    listSum_append_singleton]

private lemma listSum_eq_map_singletonShift_add (cs : List Nat.ArithProg) :
    Nat.GeneralizedAP.listSum cs =
      (Nat.GeneralizedAP.listSum (Nat.GeneralizedAP.mk cs).nontrivialComponents).map
        ((Nat.GeneralizedAP.mk cs).singletonShift + ·) := by
  induction cs with
  | nil =>
    rw [Nat.GeneralizedAP.nontrivialComponents_eq_filter,
      Nat.GeneralizedAP.singletonShift_eq_sum_filter]
    simp [Nat.GeneralizedAP.listSum_nil]
  | cons p cs ih =>
    by_cases hp : p.bound = 0
    · have hp_list : p.toList = [p.start] := by
        rw [Nat.ArithProg.toList_eq_map_range, hp]
        simp
      have hnontriv : (Nat.GeneralizedAP.mk (p :: cs)).nontrivialComponents =
          (Nat.GeneralizedAP.mk cs).nontrivialComponents := by
        rw [Nat.GeneralizedAP.nontrivialComponents_eq_filter,
          Nat.GeneralizedAP.nontrivialComponents_eq_filter]
        simp [hp]
      have hshift : (Nat.GeneralizedAP.mk (p :: cs)).singletonShift =
          p.start + (Nat.GeneralizedAP.mk cs).singletonShift := by
        rw [Nat.GeneralizedAP.singletonShift_eq_sum_filter,
          Nat.GeneralizedAP.singletonShift_eq_sum_filter]
        simp [hp]
      rw [Nat.GeneralizedAP.listSum_cons, hp_list, List.flatMap_singleton, ih, hnontriv, hshift,
        List.map_map]
      congr 1; funext y
      exact (Nat.add_assoc _ _ _).symm
    · have hp_pos : 0 < p.bound := Nat.pos_of_ne_zero hp
      have hnontriv : (Nat.GeneralizedAP.mk (p :: cs)).nontrivialComponents =
          p :: (Nat.GeneralizedAP.mk cs).nontrivialComponents := by
        rw [Nat.GeneralizedAP.nontrivialComponents_eq_filter,
          Nat.GeneralizedAP.nontrivialComponents_eq_filter]
        simp [hp_pos]
      have hshift : (Nat.GeneralizedAP.mk (p :: cs)).singletonShift =
          (Nat.GeneralizedAP.mk cs).singletonShift := by
        rw [Nat.GeneralizedAP.singletonShift_eq_sum_filter,
          Nat.GeneralizedAP.singletonShift_eq_sum_filter]
        simp [hp]
      rw [hnontriv, hshift, Nat.GeneralizedAP.listSum_cons, Nat.GeneralizedAP.listSum_cons,
        List.map_flatMap]
      congr 1; funext x
      rw [ih, List.map_map, List.map_map]
      congr 1; funext y
      dsimp only [Function.comp_def]
      omega

/-- Exact list-order decomposition of `g.toList` into `g.singletonShift +` the nontrivial
components of `g`. -/
theorem toList_eq_map_singletonShift_add (g : Nat.GeneralizedAP) :
    g.toList = (Nat.GeneralizedAP.mk g.nontrivialComponents).toList.map (g.singletonShift + ·) := by
  cases g with
  | mk cs =>
    rw [Nat.GeneralizedAP.toList_eq_listSum, Nat.GeneralizedAP.toList_eq_listSum]
    exact listSum_eq_map_singletonShift_add cs

private def gapShiftStep {V : Computability.ValTy → Type u}
    (sh : V .nat) (p : V (.prod .nat (.prod .nat .nat))) : Computability.AlgExpr V .nat :=
  .letBind (.natLit 0) fun z ↦ .letBind (.snd p) fun bd ↦ .letBind (.snd bd) fun d ↦
    .letBind (.natEq d z) fun isZero ↦
      .ite isZero (.letBind (.fst p) fun a ↦ .natAdd sh a) (.var sh)

private def gapShiftExpr {V : Computability.ValTy → Type u}
    (comps : V (.list (.prod .nat (.prod .nat .nat)))) : Computability.AlgExpr V .nat :=
  .letBind (.natLit 0) fun z ↦ .listFoldl comps z gapShiftStep

private def gapNontrivStep {V : Computability.ValTy → Type u}
    (acc : V (.list (.prod .nat (.prod .nat .nat))))
    (p : V (.prod .nat (.prod .nat .nat))) :
    Computability.AlgExpr V (.list (.prod .nat (.prod .nat .nat))) :=
  .letBind (.natLit 0) fun z ↦ .letBind (.snd p) fun bd ↦ .letBind (.snd bd) fun d ↦
    .letBind (.natLt z d) fun isPos ↦ .ite isPos (.cons p acc) (.var acc)

private def gapNontrivExpr {V : Computability.ValTy → Type u}
    (comps : V (.list (.prod .nat (.prod .nat .nat)))) :
    Computability.AlgExpr V (.list (.prod .nat (.prod .nat .nat))) :=
  .letBind (.nil (a := .prod .nat (.prod .nat .nat))) fun emptyList ↦
    .letBind (.listFoldl comps emptyList gapNontrivStep) fun revList ↦ .listReverse revList

private def gapProgListStep {V : Computability.ValTy → Type u}
    (h xb : V .poly) (_i : V .nat) (st : V (.prod .poly (.list .poly))) :
    Computability.AlgExpr V (.prod .poly (.list .poly)) :=
  .letBind (.fst st) fun cur ↦ .letBind (.snd st) fun revList ↦
    .letBind (.polyModComp cur xb h) fun curNext ↦
      .letBind (.cons curNext revList) fun revNext ↦ .pair curNext revNext

private def gapProgListExpr {V : Computability.ValTy → Type u}
    (h : V .poly) (a b d : V .nat) : Computability.AlgExpr V (.list .poly) :=
  .letBind (.pair h a) fun ha ↦ .letBind (highQPowerProg.expr ha) fun xa ↦
    .letBind (.pair h b) fun hb ↦ .letBind (highQPowerProg.expr hb) fun xb ↦
      .letBind (.nil (a := .poly)) fun emptyPolys ↦
        .letBind (.cons xa emptyPolys) fun initList ↦
          .letBind (.pair xa initList) fun initState ↦
            .letBind (.natIter d initState (gapProgListStep h xb)) fun finalState ↦
              .letBind (.snd finalState) fun revList ↦ .listReverse revList

private def gapCombineInnerStep {V : Computability.ValTy → Type u}
    (h uPoly : V .poly) (innerRev : V (.list .poly)) (vPoly : V .poly) :
    Computability.AlgExpr V (.list .poly) :=
  .letBind (.polyModComp uPoly vPoly h) fun w ↦ .cons w innerRev

private def gapCombineOuterStep {V : Computability.ValTy → Type u}
    (h : V .poly) (pPolys outRev : V (.list .poly)) (uPoly : V .poly) :
    Computability.AlgExpr V (.list .poly) :=
  .listFoldl pPolys outRev (gapCombineInnerStep h uPoly)

private def gapCombineExpr {V : Computability.ValTy → Type u}
    (h : V .poly) (acc pPolys : V (.list .poly)) : Computability.AlgExpr V (.list .poly) :=
  .letBind (.nil (a := .poly)) fun emptyPolys ↦
    .letBind (.listFoldl acc emptyPolys (gapCombineOuterStep h pPolys)) fun revOut ↦
      .listReverse revOut

private def gapLoopStep {V : Computability.ValTy → Type u}
    (h : V .poly) (acc : V (.list .poly)) (comp : V (.prod .nat (.prod .nat .nat))) :
    Computability.AlgExpr V (.list .poly) :=
  .letBind (.fst comp) fun a ↦ .letBind (.snd comp) fun bd ↦
    .letBind (.fst bd) fun b ↦ .letBind (.snd bd) fun d ↦
      .letBind (gapProgListExpr h a b d) fun pPolys ↦ gapCombineExpr h acc pPolys

/-- Program computing `[X ^ (q ^ u) %ₘ h | u ∈ g.toList]` in exact `g.toList` order using
`2 * g.dim + 1` calls to `highQPowerProg` and `O(g.prodSize)` modular compositions modulo `h`
(Lemma 4.2). -/
def gapPreprocessProg :
    Computability.AlgProg.{u} (.prod .poly (.list (.prod .nat (.prod .nat .nat))))
      (.list .poly) where
  expr inp :=
    .letBind (.fst inp) fun h ↦ .letBind (.snd inp) fun comps ↦
      .letBind (gapShiftExpr comps) fun shift ↦
        .letBind (gapNontrivExpr comps) fun nontriv ↦
          .letBind (.pair h shift) fun hShift ↦
            .letBind (highQPowerProg.expr hShift) fun xShift ↦
              .letBind (.nil (a := .poly)) fun emptyPolys ↦
                .letBind (.cons xShift emptyPolys) fun initAcc ↦
                  .listFoldl nontriv initAcc (gapLoopStep h)

private lemma eval_gapShiftStep (R : Type u) [Field R] (s : ℕ)
    (p : ULift.{u} ℕ × (ULift.{u} ℕ × ULift.{u} ℕ)) :
    Computability.evalExpr R (gapShiftStep (ULift.up s) p) =
      ULift.up (if p.2.2.down = 0 then s + p.1.down else s) := by
  rw [gapShiftStep, evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_snd,
    evalExpr_letBind, evalExpr_snd, evalExpr_letBind, evalExpr_natEq, evalExpr_ite]
  by_cases hp : p.2.2.down = 0
  · simp only [hp, decide_true, ↓reduceIte]
    rw [evalExpr_letBind, evalExpr_fst, evalExpr_natAdd]
  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [evalExpr_var]

private lemma eval_gapShiftExpr (R : Type u) [Field R]
    (comps : List (ULift.{u} ℕ × (ULift.{u} ℕ × ULift.{u} ℕ))) :
    Computability.evalExpr R (gapShiftExpr comps) =
      ULift.up ((comps.filter fun p ↦ p.2.2.down = 0).map (fun p ↦ p.1.down)).sum := by
  rw [gapShiftExpr, evalExpr_letBind, evalExpr_natLit, evalExpr_listFoldl]
  have hfold : ∀ (xs : List (ULift.{u} ℕ × (ULift.{u} ℕ × ULift.{u} ℕ))) (s : ℕ),
      xs.foldl (fun acc p ↦ Computability.evalExpr R (gapShiftStep acc p)) (ULift.up s) =
        ULift.up (s + ((xs.filter fun p ↦ p.2.2.down = 0).map (fun p ↦ p.1.down)).sum) := by
    intro xs
    induction xs with
    | nil => intro s; simp
    | cons p xs ih =>
      intro s
      rw [List.foldl_cons, eval_gapShiftStep]
      by_cases hp : p.2.2.down = 0 <;> simp [hp, ih, Nat.add_assoc]
  have h0 := hfold comps 0
  rwa [Nat.zero_add] at h0

private lemma eval_gapNontrivStep (R : Type u) [Field R]
    (acc : List (ULift.{u} ℕ × (ULift.{u} ℕ × ULift.{u} ℕ)))
    (p : ULift.{u} ℕ × (ULift.{u} ℕ × ULift.{u} ℕ)) :
    Computability.evalExpr R (gapNontrivStep acc p) =
      if 0 < p.2.2.down then p :: acc else acc := by
  rw [gapNontrivStep, evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_snd,
    evalExpr_letBind, evalExpr_snd, evalExpr_letBind, evalExpr_natLt, evalExpr_ite]
  by_cases hp : 0 < p.2.2.down
  · simp only [hp, decide_true, ↓reduceIte]
    rw [evalExpr_cons]
  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [evalExpr_var]

private lemma eval_gapNontrivExpr (R : Type u) [Field R]
    (comps : List (ULift.{u} ℕ × (ULift.{u} ℕ × ULift.{u} ℕ))) :
    Computability.evalExpr R (gapNontrivExpr comps) =
      comps.filter fun p ↦ 0 < p.2.2.down := by
  rw [gapNontrivExpr, evalExpr_letBind, evalExpr_nil, evalExpr_letBind, evalExpr_listFoldl,
    evalExpr_listReverse]
  have hfold : ∀ (xs acc : List (ULift.{u} ℕ × (ULift.{u} ℕ × ULift.{u} ℕ))),
      xs.foldl (fun cur p ↦ Computability.evalExpr R (gapNontrivStep cur p)) acc =
        (xs.filter fun p ↦ 0 < p.2.2.down).reverse ++ acc := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons p xs ih =>
      intro acc
      rw [List.foldl_cons, eval_gapNontrivStep]
      by_cases hp : 0 < p.2.2.down <;> simp [hp, ih]
  rw [hfold comps [], List.append_nil, List.reverse_reverse]

private lemma evalExpr_highQPower {F : Type u} [Field F] [Fintype F]
    {h : F[X]} (hh : h.Monic) (a : ℕ) :
    Computability.evalExpr F (highQPowerProg.expr (h, ULift.up a)) =
      X ^ (Fintype.card F ^ a) %ₘ h := by
  have h1 := highQPowerProg_eval hh a
  rw [algProg_eval_eq] at h1
  simpa using h1

private lemma bitCostExpr_highQPower {F : Type u} [Field F]
    (mc : ℕ → ℕ → ℕ) (h : F[X]) (a : ℕ) :
    Computability.bitCostExpr F mc (highQPowerProg.expr (h, ULift.up a)) =
      highQPowerProg.bitCost F mc (h, a) := by
  rw [algProg_bitCost_eq]
  rfl

private lemma eval_gapProgListStep (R : Type u) [Field R]
    (h xb : R[X]) (i : ULift.{u} ℕ) (st : R[X] × List R[X]) :
    Computability.evalExpr R (gapProgListStep h xb i st) =
      ((st.1.comp xb) %ₘ h, ((st.1.comp xb) %ₘ h) :: st.2) := by
  rw [gapProgListStep, evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
    evalExpr_letBind, evalExpr_polyModComp, evalExpr_letBind, evalExpr_cons, evalExpr_pair]

private lemma eval_gapProgListExpr {F : Type u} [Field F] [Fintype F]
    {h : F[X]} (hh : h.Monic) (a b d : ℕ) :
    Computability.evalExpr F (gapProgListExpr h (ULift.up a) (ULift.up b) (ULift.up d)) =
      (List.range (d + 1)).map fun j ↦ X ^ (Fintype.card F ^ (a + j * b)) %ₘ h := by
  rw [gapProgListExpr, evalExpr_letBind, evalExpr_pair, evalExpr_letBind,
    evalExpr_highQPower hh a, evalExpr_letBind, evalExpr_pair, evalExpr_letBind,
    evalExpr_highQPower hh b, evalExpr_letBind, evalExpr_nil, evalExpr_letBind, evalExpr_cons,
    evalExpr_letBind, evalExpr_pair, evalExpr_letBind, evalExpr_natIter, evalExpr_letBind,
    evalExpr_snd, evalExpr_listReverse]
  set xa : F[X] := X ^ (Fintype.card F ^ a) %ₘ h
  set xb : F[X] := X ^ (Fintype.card F ^ b) %ₘ h
  have hinv : ∀ k : ℕ,
      Computability.natIterVal k (xa, [xa]) (fun i st ↦
        Computability.evalExpr F (gapProgListStep h xb (ULift.up i) st)) =
        (X ^ (Fintype.card F ^ (a + k * b)) %ₘ h,
          ((List.range (k + 1)).map fun j ↦ X ^ (Fintype.card F ^ (a + j * b)) %ₘ h).reverse) := by
    intro k
    induction k with
    | zero => rw [natIterVal_zero]; simp [xa]
    | succ k ih =>
      rw [natIterVal_succ, ih, eval_gapProgListStep]
      have hcomp : ((X ^ (Fintype.card F ^ (a + k * b)) %ₘ h).comp xb) %ₘ h =
          X ^ (Fintype.card F ^ (a + (k + 1) * b)) %ₘ h := by
        dsimp only [xb]
        rw [frobenius_modByMonic_comp hh, show a + k * b + b = a + (k + 1) * b by ring]
      have hrev : ((List.range (k + 1 + 1)).map
            fun j ↦ X ^ (Fintype.card F ^ (a + j * b)) %ₘ h).reverse =
          X ^ (Fintype.card F ^ (a + (k + 1) * b)) %ₘ h ::
            ((List.range (k + 1)).map
              fun j ↦ X ^ (Fintype.card F ^ (a + j * b)) %ₘ h).reverse := by
        rw [show k + 1 + 1 = (k + 1) + 1 from rfl, List.range_succ, List.map_append,
          List.map_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [hcomp, hrev]
  rw [hinv d, List.reverse_reverse]

private lemma eval_gapCombineExpr (R : Type u) [Field R] (h : R[X]) (acc pPolys : List R[X]) :
    Computability.evalExpr R (gapCombineExpr h acc pPolys) =
      acc.flatMap fun uPoly ↦ pPolys.map fun vPoly ↦ (uPoly.comp vPoly) %ₘ h := by
  rw [gapCombineExpr, evalExpr_letBind, evalExpr_nil, evalExpr_letBind, evalExpr_listFoldl,
    evalExpr_listReverse]
  have hinner : ∀ (vs r0 : List R[X]) (u : R[X]),
      vs.foldl (fun innerRev vPoly ↦
        Computability.evalExpr R (gapCombineInnerStep h u innerRev vPoly)) r0 =
        (vs.map fun v ↦ (u.comp v) %ₘ h).reverse ++ r0 := by
    intro vs; induction vs with
    | nil => intro r0 u; simp
    | cons v vs ih =>
      intro r0 u
      rw [List.foldl_cons, gapCombineInnerStep, evalExpr_letBind, evalExpr_polyModComp,
        evalExpr_cons, ih]
      simp
  have houter : ∀ (us r0 : List R[X]),
      us.foldl (fun outRev uPoly ↦
        Computability.evalExpr R (gapCombineOuterStep h pPolys outRev uPoly)) r0 =
        (us.flatMap fun u ↦ pPolys.map fun v ↦ (u.comp v) %ₘ h).reverse ++ r0 := by
    intro us; induction us with
    | nil => intro r0; simp
    | cons u us ih =>
      intro r0
      rw [List.foldl_cons, gapCombineOuterStep, evalExpr_listFoldl, hinner pPolys r0 u, ih]
      simp [List.flatMap_cons]
  rw [houter acc [], List.append_nil, List.reverse_reverse]

private lemma encodeGAP_shift_eq (g : Nat.GeneralizedAP) :
    (((((encodeGAP g).map fun p ↦
      (ULift.up p.1, (ULift.up p.2.1, ULift.up p.2.2))).filter fun p ↦ p.2.2.down = 0).map
      fun p ↦ p.1.down).sum) = g.singletonShift := by
  rw [encodeGAP_def, List.map_map, List.filter_map, List.map_map,
    Nat.GeneralizedAP.singletonShift_eq_sum_filter]
  rfl

private lemma encodeGAP_nontriv_eq (g : Nat.GeneralizedAP) :
    ((encodeGAP g).map fun p ↦
      (ULift.up p.1, (ULift.up p.2.1, ULift.up p.2.2))).filter (fun p ↦ 0 < p.2.2.down) =
      g.nontrivialComponents.map fun p ↦
        (ULift.up p.start, (ULift.up p.step, ULift.up p.bound)) := by
  rw [encodeGAP_def, Nat.GeneralizedAP.nontrivialComponents_eq_filter]
  induction g.components with
  | nil => simp
  | cons p cs ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases hp : 0 < p.bound <;> simpa [hp] using ih

private lemma eval_gapLoopStep {F : Type u} [Field F] [Fintype F]
    {h : F[X]} (hh : h.Monic) (acc : List F[X]) (p : Nat.ArithProg) :
    Computability.evalExpr F
        (gapLoopStep h acc (ULift.up p.start, (ULift.up p.step, ULift.up p.bound))) =
      acc.flatMap fun uPoly ↦
        ((List.range (p.bound + 1)).map fun j ↦
          X ^ (Fintype.card F ^ (p.start + j * p.step)) %ₘ h).map fun vPoly ↦
          (uPoly.comp vPoly) %ₘ h := by
  rw [gapLoopStep, evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
    evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd, evalExpr_letBind,
    eval_gapProgListExpr hh p.start p.step p.bound, eval_gapCombineExpr]

/-- Algebraic correctness of `gapPreprocessProg` (Lemma 4.2): evaluates to
`[X ^ (|F| ^ u) %ₘ h | u ∈ g.toList]` in exact `g.toList` order for every monic `h`. -/
theorem gapPreprocessProg_eval {F : Type u} [Field F] [Fintype F]
    {h : F[X]} (hh : h.Monic) (g : Nat.GeneralizedAP) :
    gapPreprocessProg.eval F (h, encodeGAP g) =
      g.toList.map fun u ↦ X ^ (Fintype.card F ^ u) %ₘ h := by
  rw [algProg_eval_eq]
  have hsem : (Computability.AlgType.toSem (R := F) (t := .prod .poly
      (.list (.prod .nat (.prod .nat .nat)))) (h, encodeGAP g)) =
      (h, (encodeGAP g).map fun p ↦ (ULift.up p.1, (ULift.up p.2.1, ULift.up p.2.2))) := by
    simp [Computability.AlgType.toSem_prod, Computability.AlgType.toSem_poly,
      Computability.AlgType.toSem_list, Computability.AlgType.toSem_nat]
  have hsymm : ∀ xs : List F[X], (Computability.AlgType.toSem (R := F) (t := .list .poly)
      (α := List F[X])).symm xs = xs := by
    intro xs; simp [Computability.AlgType.toSem_list, Computability.AlgType.toSem_poly]
  rw [hsymm, hsem]
  dsimp only [gapPreprocessProg]
  rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
    evalExpr_letBind, eval_gapShiftExpr, evalExpr_letBind, eval_gapNontrivExpr,
    encodeGAP_shift_eq, encodeGAP_nontriv_eq,
    evalExpr_letBind, evalExpr_pair, evalExpr_letBind, evalExpr_highQPower hh g.singletonShift,
    evalExpr_letBind, evalExpr_nil, evalExpr_letBind, evalExpr_cons, evalExpr_listFoldl]
  set shift := g.singletonShift
  have hfold : ∀ (cs prefixCs : List Nat.ArithProg),
      (cs.map fun p ↦ (ULift.up p.start, (ULift.up p.step, ULift.up p.bound))).foldl
        (fun acc comp ↦ Computability.evalExpr F (gapLoopStep h acc comp))
        ((Nat.GeneralizedAP.mk prefixCs).toList.map
          fun u ↦ X ^ (Fintype.card F ^ (shift + u)) %ₘ h) =
        (Nat.GeneralizedAP.mk (prefixCs ++ cs)).toList.map
          fun u ↦ X ^ (Fintype.card F ^ (shift + u)) %ₘ h := by
    intro cs; induction cs with
    | nil => intro prefixCs; simp
    | cons p cs ih =>
      intro prefixCs
      rw [List.map_cons, List.foldl_cons, eval_gapLoopStep hh]
      have hcomb :
          (((Nat.GeneralizedAP.mk prefixCs).toList.map fun u ↦
            X ^ (Fintype.card F ^ (shift + u)) %ₘ h).flatMap fun uPoly ↦
            ((List.range (p.bound + 1)).map fun j ↦
              X ^ (Fintype.card F ^ (p.start + j * p.step)) %ₘ h).map fun vPoly ↦
              (uPoly.comp vPoly) %ₘ h) =
            (Nat.GeneralizedAP.mk (prefixCs ++ [p])).toList.map
              fun u ↦ X ^ (Fintype.card F ^ (shift + u)) %ₘ h := by
        rw [toList_append_singleton, List.map_flatMap, List.flatMap_map]
        congr 1; funext u
        rw [List.map_map, Nat.ArithProg.toList_eq_map_range, List.map_map, List.map_map]
        congr 1; funext j
        dsimp only [Function.comp_def]
        rw [frobenius_modByMonic_comp hh, show shift + u + (p.start + j * p.step) =
          shift + (u + (p.start + j * p.step)) by ring]
      rw [hcomb]; simpa [List.append_assoc] using ih (prefixCs ++ [p])
  have hinit : [X ^ (Fintype.card F ^ shift) %ₘ h] =
      (Nat.GeneralizedAP.mk []).toList.map fun u ↦ X ^ (Fintype.card F ^ (shift + u)) %ₘ h := by
    rw [Nat.GeneralizedAP.toList_eq_listSum, Nat.GeneralizedAP.listSum_nil]; simp
  rw [hinit, hfold g.nontrivialComponents [], List.nil_append, toList_eq_map_singletonShift_add g,
    List.map_map]; rfl

private lemma bitLen_mul_le (a b : ℕ) :
    Computability.bitLen (a * b) ≤ Computability.bitLen a + Computability.bitLen b := by
  have hlt : a * b < 2 ^ (Computability.bitLen a + Computability.bitLen b) := by
    rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt (bitLen_lt_two_pow a) (bitLen_lt_two_pow b)
  exact bitLen_le_of_lt_two_pow (Nat.add_pos_left (Computability.bitLen_pos a) _) hlt

private lemma degSize_modByMonic_le {F : Type*} [Field F] (p : F[X]) {h : F[X]}
    (hh : h.Monic) : Computability.degSize (p %ₘ h) ≤ Computability.degSize h := by
  rw [Computability.degSize_def, Computability.degSize_def]
  by_cases hh0 : h.natDegree = 0
  · simp [Polynomial.eq_one_of_monic_natDegree_zero hh hh0, Polynomial.modByMonic_one]
  · by_cases hp0 : p %ₘ h = 0
    · simp [hp0]
    · have := Polynomial.natDegree_lt_natDegree hp0 (Polynomial.degree_modByMonic_lt p hh); omega

private lemma singletonShift_le_dim_mul (g : Nat.GeneralizedAP) {M : ℕ}
    (hM : ∀ p ∈ g.components, p.start ≤ M) : g.singletonShift ≤ g.dim * M := by
  rw [Nat.GeneralizedAP.singletonShift_eq_sum_filter, Nat.GeneralizedAP.dim_eq_length]
  have hmem : ∀ x ∈ (g.components.filter fun p ↦ p.bound = 0).map Nat.ArithProg.start,
      x ≤ M := fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hM p (List.mem_filter.mp hp).1
  have hsum : ((g.components.filter fun p ↦ p.bound = 0).map Nat.ArithProg.start).sum ≤
      (g.components.filter fun p ↦ p.bound = 0).length * M := by
    simpa [List.length_map] using List.sum_le_length_nsmul _ M hmem
  exact hsum.trans (Nat.mul_le_mul_right M (List.length_filter_le _ _))

private lemma bitCost_gapShiftStep_le (R : Type u) [Field R] (mc : ℕ → ℕ → ℕ)
    (s : ℕ) (p : ULift.{u} ℕ × (ULift.{u} ℕ × ULift.{u} ℕ))
    {W B : ℕ} (hp2 : p.2.2.down ≤ B)
    (hs : p.2.2.down = 0 → s ≤ W ∧ p.1.down ≤ W) :
    Computability.bitCostExpr R mc (gapShiftStep (ULift.up s) p) ≤
      6 + Computability.bitLen W + Computability.bitLen B := by
  rw [gapShiftStep, bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd, bitCostExpr_letBind, bitCostExpr_snd,
    evalExpr_snd, bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq, bitCostExpr_ite]
  have hm1 : max (Computability.bitLen p.2.2.down) (Computability.bitLen 0) ≤
      Computability.bitLen B :=
    max_le (Computability.bitLen_mono hp2) (Computability.bitLen_zero ▸ Computability.bitLen_pos B)
  have hW1 : 1 ≤ Computability.bitLen W := Computability.bitLen_pos _
  split_ifs with hcond
  · rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst, bitCostExpr_natAdd]
    have ⟨hs_le, hp1_le⟩ := hs (by simpa using hcond)
    have hm2 : max (Computability.bitLen s) (Computability.bitLen p.1.down) ≤
        Computability.bitLen W :=
      max_le (Computability.bitLen_mono hs_le) (Computability.bitLen_mono hp1_le)
    change 1 + (1 + (1 + (max (Computability.bitLen p.2.2.down) (Computability.bitLen 0) +
      (1 + (1 + max (Computability.bitLen s) (Computability.bitLen p.1.down)))))) ≤ _
    calc _ = 5 + max (Computability.bitLen p.2.2.down) (Computability.bitLen 0) +
            max (Computability.bitLen s) (Computability.bitLen p.1.down) := by ring
      _ ≤ 5 + Computability.bitLen B + Computability.bitLen W :=
          Nat.add_le_add (Nat.add_le_add_left hm1 5) hm2
      _ ≤ 6 + Computability.bitLen W + Computability.bitLen B := by omega
  · rw [bitCostExpr_var]
    change 1 + (1 + (1 + (max (Computability.bitLen p.2.2.down) (Computability.bitLen 0) +
      (1 + 0)))) ≤ _
    calc _ = 4 + max (Computability.bitLen p.2.2.down) (Computability.bitLen 0) := by ring
      _ ≤ 4 + Computability.bitLen B := Nat.add_le_add_left hm1 4
      _ ≤ 6 + Computability.bitLen W + Computability.bitLen B := by omega

private lemma bitCost_gapShiftExpr (R : Type u) [Field R] (mc : ℕ → ℕ → ℕ)
    (g : Nat.GeneralizedAP) {M B : ℕ}
    (hM : ∀ p ∈ g.components, p.start ≤ M) (hB : ∀ p ∈ g.components, p.bound ≤ B) :
    Computability.bitCostExpr R mc (gapShiftExpr ((encodeGAP g).map fun p ↦
        (ULift.up p.1, (ULift.up p.2.1, ULift.up p.2.2)))) ≤
      (g.dim + 1) * (7 + Computability.bitLen (g.dim * M) + Computability.bitLen B) := by
  rw [gapShiftExpr, bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit, bitCostExpr_listFoldl]
  set xs := (encodeGAP g).map fun p ↦ (ULift.up p.1, (ULift.up p.2.1, ULift.up p.2.2))
  set W := 7 + Computability.bitLen (g.dim * M) + Computability.bitLen B
  have hfold : ∀ (ys : List (ULift.{u} ℕ × (ULift.{u} ℕ × ULift.{u} ℕ))) (s : ℕ),
      (∀ y ∈ ys, y.1.down ≤ M ∧ y.2.2.down ≤ B) →
      s + ((ys.filter fun p ↦ p.2.2.down = 0).map (fun p ↦ p.1.down)).sum ≤ g.dim * M →
      Computability.listFoldlCost ys (ULift.up s)
        (fun acc p ↦ Computability.evalExpr R (gapShiftStep acc p))
        (fun acc p ↦ Computability.bitCostExpr R mc (gapShiftStep acc p)) ≤ ys.length * W + 1 := by
    intro ys; induction ys with
    | nil => intro s _ _; rw [listFoldlCost_nil]; simp
    | cons p ys ih =>
      intro s hmem htot; rw [listFoldlCost_cons, eval_gapShiftStep]
      have hp_mem := hmem p (by simp)
      have hc : Computability.bitCostExpr R mc (gapShiftStep (ULift.up s) p) ≤ W - 1 := by
        have hstep := bitCost_gapShiftStep_le (W := g.dim * M) R mc s p hp_mem.2 (fun hcond0 ↦ by
          have hfc : s + p.1.down ≤ s + (((p :: ys).filter fun q ↦
              q.2.2.down = 0).map (fun q ↦ q.1.down)).sum := by simp [hcond0]
          omega)
        omega
      have htot' : (if p.2.2.down = 0 then s + p.1.down else s) +
          ((ys.filter fun q ↦ q.2.2.down = 0).map (fun q ↦ q.1.down)).sum ≤ g.dim * M := by
        split_ifs with hp <;> simpa [hp, Nat.add_assoc] using htot
      have hih := ih _ (fun y hy ↦ hmem y (List.mem_cons_of_mem _ hy)) htot'
      rw [List.length_cons]
      calc 1 + Computability.bitCostExpr R mc (gapShiftStep (ULift.up s) p) +
            Computability.listFoldlCost ys _ _ _
          ≤ 1 + (W - 1) + (ys.length * W + 1) := Nat.add_le_add (Nat.add_le_add_left hc 1) hih
        _ = (ys.length + 1) * W + 1 := by rw [show 1 + (W - 1) = W by omega]; ring
  have hmem : ∀ y ∈ xs, y.1.down ≤ M ∧ y.2.2.down ≤ B := by
    intro y hy; simp only [xs, encodeGAP_def, List.mem_map] at hy
    rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨hM p hp, hB p hp⟩
  have htot : 0 + ((xs.filter fun p ↦ p.2.2.down = 0).map (fun p ↦ p.1.down)).sum ≤ g.dim * M := by
    rw [Nat.zero_add, show ((xs.filter fun p ↦ p.2.2.down = 0).map (fun p ↦ p.1.down)).sum =
      g.singletonShift from encodeGAP_shift_eq g]
    exact singletonShift_le_dim_mul g hM
  have h1 := hfold xs 0 hmem htot
  rw [show xs.length = g.dim by simp [xs, length_encodeGAP]] at h1
  have hbl0 : Computability.bitLen 0 = 1 := Computability.bitLen_zero
  have hW_pos : 2 ≤ W := by omega
  exact (Nat.add_le_add_left h1 _).trans (by nlinarith)

private lemma bitCost_gapNontrivStep_le (R : Type u) [Field R] (mc : ℕ → ℕ → ℕ)
    (acc : List (ULift.{u} ℕ × (ULift.{u} ℕ × ULift.{u} ℕ)))
    (p : ULift.{u} ℕ × (ULift.{u} ℕ × ULift.{u} ℕ))
    {B : ℕ} (hp2 : p.2.2.down ≤ B) :
    Computability.bitCostExpr R mc (gapNontrivStep acc p) ≤ 5 + Computability.bitLen B := by
  rw [gapNontrivStep, bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd, bitCostExpr_letBind, bitCostExpr_snd,
    evalExpr_snd, bitCostExpr_letBind, bitCostExpr_natLt, evalExpr_natLt, bitCostExpr_ite]
  have hm : max (Computability.bitLen 0) (Computability.bitLen p.2.2.down) ≤
      Computability.bitLen B :=
    max_le (Computability.bitLen_zero ▸ Computability.bitLen_pos B) (Computability.bitLen_mono hp2)
  rw [Computability.bitLen_zero] at hm ⊢
  split_ifs
  · rw [bitCostExpr_cons]; exact (le_of_eq (by ring)).trans (Nat.add_le_add_left hm 5)
  · rw [bitCostExpr_var]; omega

private lemma bitCost_gapNontrivExpr (R : Type u) [Field R] (mc : ℕ → ℕ → ℕ)
    (g : Nat.GeneralizedAP) {B : ℕ} (hB : ∀ p ∈ g.components, p.bound ≤ B) :
    Computability.bitCostExpr R mc (gapNontrivExpr ((encodeGAP g).map fun p ↦
        (ULift.up p.1, (ULift.up p.2.1, ULift.up p.2.2)))) ≤
      (g.dim + 1) * (8 + Computability.bitLen B) := by
  rw [gapNontrivExpr, bitCostExpr_letBind, bitCostExpr_nil, evalExpr_nil,
    bitCostExpr_letBind, evalExpr_listFoldl, bitCostExpr_listFoldl, bitCostExpr_listReverse]
  set xs : List (Computability.ValTy.Sem R (.prod .nat (.prod .nat .nat))) :=
    (encodeGAP g).map fun p ↦ (ULift.up p.1, (ULift.up p.2.1, ULift.up p.2.2))
  have hfold := Computability.listFoldl_invariant_and_bitCost_le R mc xs
    (5 + Computability.bitLen B) [] gapNontrivStep (fun _ ↦ True) trivial (fun acc _ p hp ↦
      ⟨trivial, bitCost_gapNontrivStep_le R mc acc p (by
        simp only [xs, encodeGAP_def, List.mem_map] at hp
        rcases hp with ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact hB q hq)⟩)
  have hlen : (xs.foldl (fun cur p ↦ Computability.evalExpr R (gapNontrivStep cur p)) []).length ≤
      g.dim := by
    have hev := eval_gapNontrivExpr R xs
    rw [gapNontrivExpr, evalExpr_letBind, evalExpr_nil, evalExpr_letBind, evalExpr_listFoldl,
      evalExpr_listReverse] at hev
    rw [← List.length_reverse, hev]
    exact (List.length_filter_le _ _).trans_eq (by simp [xs, length_encodeGAP])
  have hcost := hfold.2
  rw [bitCostExpr_listFoldl, show xs.length = g.dim by simp [xs, length_encodeGAP]] at hcost
  have hB1 : 1 ≤ Computability.bitLen B := Computability.bitLen_pos _; nlinarith

private lemma bitCost_gapProgListExpr {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {h : F[X]} (hh : h.Monic) (a b d : ℕ) :
    Computability.bitCostExpr F mc (gapProgListExpr h (ULift.up a) (ULift.up b) (ULift.up d)) ≤
      highQPowerProg.bitCost F mc (h, a) + highQPowerProg.bitCost F mc (h, b) +
        d * (mc (Computability.degSize h) (Computability.bitLen (Fintype.card F)) + 5) +
        (d + 9) := by
  rw [gapProgListExpr, bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind, bitCostExpr_highQPower mc h a, evalExpr_highQPower hh a,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind, bitCostExpr_highQPower mc h b, evalExpr_highQPower hh b,
    bitCostExpr_letBind, bitCostExpr_nil, evalExpr_nil, bitCostExpr_letBind, bitCostExpr_cons,
    evalExpr_cons, bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, bitCostExpr_letBind,
    bitCostExpr_natIter, evalExpr_natIter, bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_listReverse]
  set xa : F[X] := X ^ (Fintype.card F ^ a) %ₘ h
  set xb : F[X] := X ^ (Fintype.card F ^ b) %ₘ h
  have hxb : Computability.degSize xb ≤ Computability.degSize h := degSize_modByMonic_le _ hh
  have hiter := Computability.natIter_invariant_and_bitCost_le F mc d
    (mc (Computability.degSize h) (Computability.bitLen (Nat.card F)) + 4)
    (xa, [xa]) (gapProgListStep h xb)
    (fun k (st : Computability.ValTy.Sem F (.prod .poly (.list .poly))) ↦
      Computability.degSize st.1 ≤ Computability.degSize h ∧ st.2.length = k + 1)
    (And.intro (degSize_modByMonic_le _ hh) rfl)
    (fun i _ st hst ↦ by
      have hev := eval_gapProgListStep F h xb (ULift.up i) st
      have hbc : Computability.bitCostExpr F mc (gapProgListStep h xb (ULift.up i) st) ≤
          mc (Computability.degSize h) (Computability.bitLen (Nat.card F)) + 4 := by
        rw [gapProgListStep, bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
          bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd, bitCostExpr_letBind,
          bitCostExpr_polyModComp, evalExpr_polyModComp, bitCostExpr_letBind, bitCostExpr_cons,
          evalExpr_cons, bitCostExpr_pair, max_eq_right hxb, max_eq_right hst.1]
        omega
      exact ⟨by rw [hev]; exact ⟨degSize_modByMonic_le _ hh, by simp [hst.2]⟩, hbc⟩)
  have hlen := hiter.1.2
  have hcost := hiter.2
  rw [evalExpr_natIter] at hlen; rw [bitCostExpr_natIter, Nat.card_eq_fintype_card] at hcost
  rw [hlen]
  set M := mc (Computability.degSize h) (Computability.bitLen (Fintype.card F))
  set C := Computability.natIterCost d (xa, [xa])
    (fun i acc ↦ Computability.evalExpr F (gapProgListStep h xb (ULift.up i) acc))
    (fun i acc ↦ Computability.bitCostExpr F mc (gapProgListStep h xb (ULift.up i) acc))
  have hC : C ≤ 1 + d * (1 + (M + 4)) := hcost
  have h1 : 1 + (highQPowerProg.bitCost F mc (h, a) + (1 + (highQPowerProg.bitCost F mc (h, b) +
      (1 + (1 + (1 + (C + (1 + (d + 1 + 1))))))))) =
      highQPowerProg.bitCost F mc (h, a) + highQPowerProg.bitCost F mc (h, b) + C + d + 8 := by ring
  rw [h1, show d * (1 + (M + 4)) = d * (M + 5) from by ring] at *
  omega

private lemma bitCost_gapCombineExpr {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {h : F[X]} (_hh : h.Monic) (acc pPolys : List F[X])
    (hacc : ∀ p ∈ acc, Computability.degSize p ≤ Computability.degSize h)
    (hp : ∀ q ∈ pPolys, Computability.degSize q ≤ Computability.degSize h) :
    Computability.bitCostExpr F mc (gapCombineExpr h acc pPolys) ≤
      acc.length * pPolys.length *
        (mc (Computability.degSize h) (Computability.bitLen (Fintype.card F)) + 3) +
      2 * acc.length + 4 := by
  rw [gapCombineExpr, bitCostExpr_letBind, bitCostExpr_nil, evalExpr_nil,
    bitCostExpr_letBind, evalExpr_listFoldl, bitCostExpr_listFoldl, bitCostExpr_listReverse]
  set M := mc (Computability.degSize h) (Computability.bitLen (Nat.card F))
  have hinner : ∀ (u : F[X]) (r0 : List F[X]), Computability.degSize u ≤ Computability.degSize h →
      Computability.bitCostExpr F mc (gapCombineOuterStep h pPolys r0 u) ≤
        1 + pPolys.length * (M + 2) := fun u r0 hu ↦ by
    rw [gapCombineOuterStep]
    exact (Computability.listFoldl_invariant_and_bitCost_le F mc (a := .poly) (s := .list .poly)
      pPolys (M + 1) r0 (gapCombineInnerStep h u) (fun _ ↦ True) trivial (fun r _ v hv ↦
        ⟨trivial, by
          rw [gapCombineInnerStep, bitCostExpr_letBind, bitCostExpr_polyModComp,
            evalExpr_polyModComp, bitCostExpr_cons, max_eq_right (hp v hv), max_eq_right hu]⟩)
      ).2.trans (le_of_eq (by ring))
  have houter := Computability.listFoldl_invariant_and_bitCost_le F mc
    (a := .poly) (s := .list .poly) acc (1 + pPolys.length * (M + 2)) ([] : List F[X])
    (gapCombineOuterStep h pPolys) (fun _ ↦ True) trivial
    (fun r _ u hu ↦ ⟨trivial, hinner u r (hacc u hu)⟩)
  have hlen : (acc.foldl (fun outRev uPoly ↦
      Computability.evalExpr F (gapCombineOuterStep h pPolys outRev uPoly)) []).length =
      acc.length * pPolys.length := by
    have hev := eval_gapCombineExpr F h acc pPolys
    rw [gapCombineExpr, evalExpr_letBind, evalExpr_nil, evalExpr_letBind, evalExpr_listFoldl,
      evalExpr_listReverse] at hev
    rw [← List.length_reverse, hev, List.length_flatMap]; simp
  have hcost := houter.2; rw [bitCostExpr_listFoldl] at hcost
  change _ ≤ _
  rw [show (acc.foldl (fun acc x ↦
      Computability.evalExpr F (gapCombineOuterStep h pPolys acc x)) []).length =
      acc.length * pPolys.length from hlen]
  have hMeq : M = mc (Computability.degSize h) (Computability.bitLen (Fintype.card F)) := by
    simp [M, Nat.card_eq_fintype_card]
  rw [← hMeq]; nlinarith

private lemma foldl_gapLoop_bitCost_le {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {h : F[X]} (hh : h.Monic) (g : Nat.GeneralizedAP) {H_step M_mc : ℕ}
    (hH_step : ∀ p ∈ g.nontrivialComponents,
      highQPowerProg.bitCost F mc (h, p.start) + highQPowerProg.bitCost F mc (h, p.step) ≤ H_step)
    (hM_mc : mc (Computability.degSize h) (Computability.bitLen (Fintype.card F)) ≤ M_mc) :
    ∀ (cs prefixCs : List Nat.ArithProg) (acc : List F[X]),
      prefixCs ++ cs = g.nontrivialComponents →
      acc.length = (Nat.GeneralizedAP.mk prefixCs).prodSize →
      (∀ p ∈ acc, Computability.degSize p ≤ Computability.degSize h) →
      Computability.listFoldlCost
        (cs.map fun p ↦ (ULift.up p.start, (ULift.up p.step, ULift.up p.bound))) acc
        (fun acc comp ↦ Computability.evalExpr F (gapLoopStep h acc comp))
        (fun acc comp ↦ Computability.bitCostExpr F mc (gapLoopStep h acc comp)) ≤
        cs.length * (H_step + 19) +
          (∑ k ∈ Finset.range cs.length,
            (Nat.GeneralizedAP.mk (prefixCs ++ cs.take (k + 1))).prodSize) *
              (2 * M_mc + 12) + 1 := by
  intro cs; induction cs with
  | nil => intro prefixCs acc _ _ _; rw [List.map_nil, listFoldlCost_nil]; simp
  | cons p cs ih =>
    intro prefixCs acc hsplit hlen hdeg; rw [List.map_cons, listFoldlCost_cons]
    have hH_p := hH_step p (by rw [← hsplit]; simp)
    have hpPolys_ev := eval_gapProgListExpr hh p.start p.step p.bound
    set pPolys := Computability.evalExpr F
      (gapProgListExpr h (ULift.up p.start) (ULift.up p.step) (ULift.up p.bound))
    have hpPolys_len : pPolys.length = p.bound + 1 := by simp [pPolys, hpPolys_ev]
    have hpPolys_deg : ∀ q ∈ pPolys, Computability.degSize q ≤ Computability.degSize h := by
      intro q hq; rw [hpPolys_ev, List.mem_map] at hq
      rcases hq with ⟨j, _, rfl⟩; exact degSize_modByMonic_le _ hh
    set compSem : Computability.ValTy.Sem F (.prod .nat (.prod .nat .nat)) :=
      (ULift.up p.start, (ULift.up p.step, ULift.up p.bound))
    have hnext_eq := eval_gapLoopStep hh acc p
    set P := (Nat.GeneralizedAP.mk (prefixCs ++ [p])).prodSize
    have hP : P = (Nat.GeneralizedAP.mk prefixCs).prodSize * (p.bound + 1) := by
      rw [show P = (Nat.GeneralizedAP.mk (prefixCs ++ [p])).prodSize from rfl,
        Nat.GeneralizedAP.prodSize_append, Nat.GeneralizedAP.prodSize_cons,
        Nat.GeneralizedAP.prodSize_nil, Nat.mul_one]
    have hnext_len : (Computability.evalExpr F (gapLoopStep h acc compSem)).length = P := by
      rw [hnext_eq, List.length_flatMap]; simp [hlen, hP]
    have hnext_deg : ∀ q ∈ Computability.evalExpr F (gapLoopStep h acc compSem),
        Computability.degSize q ≤ Computability.degSize h := by
      intro q hq; rw [hnext_eq, List.mem_flatMap] at hq
      rcases hq with ⟨u, _, hq'⟩; rw [List.mem_map] at hq'; rcases hq' with ⟨v, _, rfl⟩
      exact degSize_modByMonic_le _ hh
    have hp1_le : p.bound + 1 ≤ P :=
      hP ▸ Nat.le_mul_of_pos_left _ (Nat.GeneralizedAP.prodSize_pos _)
    have hacc_le : acc.length ≤ P := by rw [hP, hlen]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hbody : Computability.bitCostExpr F mc (gapLoopStep h acc compSem) ≤
        H_step + 18 + P * (2 * M_mc + 12) := by
      rw [gapLoopStep, bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst, bitCostExpr_letBind,
        bitCostExpr_snd, evalExpr_snd, bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
        bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd, bitCostExpr_letBind]
      have hpl := bitCost_gapProgListExpr (F := F) mc hh p.start p.step p.bound
      have hcb := bitCost_gapCombineExpr (F := F) mc hh acc pPolys hdeg hpPolys_deg
      rw [hpPolys_len, hlen, ← hP] at hcb; nlinarith [hpl, hcb, hH_p, hM_mc, hp1_le, hacc_le]
    have hih := ih (prefixCs ++ [p]) (Computability.evalExpr F (gapLoopStep h acc compSem))
      (by simpa [List.append_assoc] using hsplit) hnext_len hnext_deg
    have hsum_split : ∑ k ∈ Finset.range (cs.length + 1),
        (Nat.GeneralizedAP.mk (prefixCs ++ (p :: cs).take (k + 1))).prodSize =
        P + ∑ k ∈ Finset.range cs.length,
          (Nat.GeneralizedAP.mk ((prefixCs ++ [p]) ++ cs.take (k + 1))).prodSize := by
      rw [Finset.sum_range_succ']; simp only [List.take_succ_cons, List.take_zero, P,
        Nat.GeneralizedAP.prodSize_append, Nat.GeneralizedAP.prodSize_cons,
        Nat.GeneralizedAP.prodSize_nil, Nat.mul_one, List.append_assoc, Nat.add_comm]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_comm 1 (k + 1), List.take_succ_cons, Nat.GeneralizedAP.prodSize_cons]
    rw [List.length_cons, hsum_split]
    have hbody_step : 1 + Computability.bitCostExpr F mc (gapLoopStep h acc compSem) ≤
        (H_step + 19) + P * (2 * M_mc + 12) := by omega
    exact (Nat.add_le_add hbody_step hih).trans (le_of_eq (by ring))

private lemma list_mem_le_prod {xs : List ℕ} (hx : ∀ y ∈ xs, 1 ≤ y) {a : ℕ} (ha : a ∈ xs) :
    a ≤ xs.prod := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    rw [List.prod_cons]
    have hb : 1 ≤ b := hx b (by simp)
    have hbs : 1 ≤ bs.prod := List.one_le_prod_of_one_le fun y hy ↦ hx y (by simp [hy])
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact Nat.le_mul_of_pos_right a hbs
    · exact (ih (fun y hy ↦ hx y (by simp [hy])) ha').trans (Nat.le_mul_of_pos_left _ hb)

private lemma gapPreprocessProg_bitCost_of_bounds {F : Type u} [Field F] [Fintype F]
    (mc : ℕ → ℕ → ℕ) {h : F[X]} (hh : h.Monic) (g : Nat.GeneralizedAP)
    {M H_val M_mc : ℕ} (hM : ∀ p ∈ g.components, p.start ≤ M ∧ p.step ≤ M)
    (hH : ∀ a : ℕ, Computability.bitLen a ≤ Computability.bitLen g.dim + Computability.bitLen M →
      highQPowerProg.bitCost F mc (h, a) ≤ H_val)
    (hM_mc : mc (Computability.degSize h) (Computability.bitLen (Fintype.card F)) ≤ M_mc) :
    gapPreprocessProg.bitCost F mc (h, encodeGAP g) ≤
      (2 * g.dim + 1) * H_val + 4 * g.prodSize * M_mc + 25 * g.prodSize +
      40 * (g.dim + 1) * (Computability.bitLen g.dim + Computability.bitLen M +
        Computability.bitLen g.prodSize + 1) := by
  set A := Computability.bitLen g.dim + Computability.bitLen M
  have hB : ∀ p ∈ g.components, p.bound ≤ g.prodSize := fun p hp ↦ by
    have h1 : p.bound + 1 ≤ g.prodSize := by
      rw [Nat.GeneralizedAP.prodSize_eq_prod]
      exact list_mem_le_prod (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; omega)
        (List.mem_map.mpr ⟨p, hp, rfl⟩)
    omega
  have hH_shift := hH g.singletonShift
    ((Computability.bitLen_mono (singletonShift_le_dim_mul g fun p hp ↦ (hM p hp).1)).trans
      (bitLen_mul_le g.dim M))
  have hH_step : ∀ p ∈ g.nontrivialComponents,
      highQPowerProg.bitCost F mc (h, p.start) + highQPowerProg.bitCost F mc (h, p.step) ≤
        2 * H_val := fun p hp ↦ by
    rw [Nat.GeneralizedAP.nontrivialComponents_eq_filter, List.mem_filter] at hp
    have ha := hH p.start ((Computability.bitLen_mono (hM p hp.1).1).trans (Nat.le_add_left _ _))
    have hb := hH p.step ((Computability.bitLen_mono (hM p hp.1).2).trans (Nat.le_add_left _ _))
    omega
  rw [algProg_bitCost_eq]
  have hsem : (Computability.AlgType.toSem (R := F) (t := .prod .poly
      (.list (.prod .nat (.prod .nat .nat)))) (h, encodeGAP g)) =
      (h, (encodeGAP g).map fun p ↦ (ULift.up p.1, (ULift.up p.2.1, ULift.up p.2.2))) := by
    simp [Computability.AlgType.toSem_prod, Computability.AlgType.toSem_poly,
      Computability.AlgType.toSem_list, Computability.AlgType.toSem_nat]
  rw [hsem]; dsimp only [gapPreprocessProg]
  rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst, bitCostExpr_letBind, bitCostExpr_snd,
    evalExpr_snd, bitCostExpr_letBind, eval_gapShiftExpr, bitCostExpr_letBind, eval_gapNontrivExpr,
    encodeGAP_shift_eq, encodeGAP_nontriv_eq, bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind, bitCostExpr_highQPower mc h g.singletonShift,
    evalExpr_highQPower hh g.singletonShift, bitCostExpr_letBind, bitCostExpr_nil, evalExpr_nil,
    bitCostExpr_letBind, bitCostExpr_cons, evalExpr_cons, bitCostExpr_listFoldl]
  have hc1 := bitCost_gapShiftExpr F mc g (fun p hp ↦ (hM p hp).1) hB
  have hc2 := bitCost_gapNontrivExpr F mc g hB
  have hc3 := foldl_gapLoop_bitCost_le mc hh g hH_step hM_mc g.nontrivialComponents []
    [X ^ (Fintype.card F ^ g.singletonShift) %ₘ h] rfl (by simp [Nat.GeneralizedAP.prodSize_nil])
    (fun p hp ↦ by simp only [List.mem_singleton] at hp; rw [hp]; exact degSize_modByMonic_le _ hh)
  have hsum_le := Nat.GeneralizedAP.sum_prefix_nontrivialComponents_prodSize_le_two_mul g
  have hlen_le : g.nontrivialComponents.length ≤ g.dim := by
    rw [Nat.GeneralizedAP.nontrivialComponents_eq_filter, Nat.GeneralizedAP.dim_eq_length]
    exact List.length_filter_le _ _
  have hbl_dm : Computability.bitLen (g.dim * M) ≤ A := bitLen_mul_le g.dim M
  have hsum_mul : (∑ k ∈ Finset.range g.nontrivialComponents.length,
      (Nat.GeneralizedAP.mk ([] ++ g.nontrivialComponents.take (k + 1))).prodSize) *
      (2 * M_mc + 12) ≤ 2 * g.prodSize * (2 * M_mc + 12) :=
    Nat.mul_le_mul_right _ (by simpa using hsum_le)
  have hlen_mul : g.nontrivialComponents.length * (2 * H_val + 19) ≤
      g.dim * (2 * H_val + 19) := Nat.mul_le_mul_right _ hlen_le
  have hprod_pos : 1 ≤ g.prodSize := Nat.GeneralizedAP.prodSize_pos g
  have hc_sum1 : (g.dim + 1) * (7 + Computability.bitLen (g.dim * M) +
      Computability.bitLen g.prodSize) + (g.dim + 1) * (8 + Computability.bitLen g.prodSize) ≤
      (g.dim + 1) * (15 + A + 2 * Computability.bitLen g.prodSize) :=
    (Nat.mul_le_mul_left (g.dim + 1) (by omega : 7 + Computability.bitLen (g.dim * M) +
      Computability.bitLen g.prodSize + (8 + Computability.bitLen g.prodSize) ≤
      15 + A + 2 * Computability.bitLen g.prodSize)).trans' (le_of_eq (by ring))
  have hrem_mul : (g.dim + 1) * (15 + A + 2 * Computability.bitLen g.prodSize) +
      g.dim * 19 + 5 ≤ 40 * (g.dim + 1) * (A + Computability.bitLen g.prodSize + 1) := by
    have h4 : 15 + A + 2 * Computability.bitLen g.prodSize ≤
        20 * (A + Computability.bitLen g.prodSize + 1) := by omega
    have h5 : g.dim * 19 + 5 ≤ 20 * (g.dim + 1) * (A + Computability.bitLen g.prodSize + 1) :=
      (by omega : g.dim * 19 + 5 ≤ 20 * (g.dim + 1) * 1).trans
        (Nat.mul_le_mul_left _ (by omega))
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ h4) h5).trans (le_of_eq (by ring))
  set C1 := Computability.bitCostExpr F mc (gapShiftExpr ((encodeGAP g).map fun p ↦
    (ULift.up p.1, (ULift.up p.2.1, ULift.up p.2.2))))
  set C2 := Computability.bitCostExpr F mc (gapNontrivExpr ((encodeGAP g).map fun p ↦
    (ULift.up p.1, (ULift.up p.2.1, ULift.up p.2.2))))
  set C3 := highQPowerProg.bitCost F mc (h, g.singletonShift)
  set C4 := Computability.listFoldlCost
    (g.nontrivialComponents.map fun p ↦ (ULift.up p.start, (ULift.up p.step, ULift.up p.bound)))
    [X ^ (Fintype.card F ^ g.singletonShift) %ₘ h]
    (fun acc comp ↦ Computability.evalExpr F (gapLoopStep h acc comp))
    (fun acc comp ↦ Computability.bitCostExpr F mc (gapLoopStep h acc comp))
  have h12 : C1 + C2 ≤ (g.dim + 1) * (15 + A + 2 * Computability.bitLen g.prodSize) :=
    (Nat.add_le_add hc1 hc2).trans hc_sum1
  have hloop : C4 ≤ g.dim * (2 * H_val) + g.dim * 19 +
      (4 * g.prodSize * M_mc + 25 * g.prodSize) := by
    have hsplit : g.dim * (2 * H_val + 19) = g.dim * (2 * H_val) + g.dim * 19 := by ring
    have hpm : 2 * g.prodSize * (2 * M_mc + 12) + 1 =
        4 * g.prodSize * M_mc + 24 * g.prodSize + 1 := by ring
    calc C4 ≤ g.nontrivialComponents.length * (2 * H_val + 19) +
          (∑ k ∈ Finset.range g.nontrivialComponents.length,
            (Nat.GeneralizedAP.mk ([] ++ g.nontrivialComponents.take (k + 1))).prodSize) *
              (2 * M_mc + 12) + 1 := hc3
      _ ≤ g.dim * (2 * H_val + 19) + 2 * g.prodSize * (2 * M_mc + 12) + 1 := by omega
      _ = g.dim * (2 * H_val) + g.dim * 19 + (2 * g.prodSize * (2 * M_mc + 12) + 1) := by
          rw [hsplit]; ring
      _ ≤ g.dim * (2 * H_val) + g.dim * 19 + (4 * g.prodSize * M_mc + 25 * g.prodSize) := by
          omega
  change 1 + (1 + (C1 + (C2 + (1 + (C3 + (1 + (1 + C4))))))) ≤ _
  calc 1 + (1 + (C1 + (C2 + (1 + (C3 + (1 + (1 + C4))))))) = (C1 + C2) + C3 + C4 + 5 := by ring
    _ ≤ (g.dim + 1) * (15 + A + 2 * Computability.bitLen g.prodSize) + H_val +
          (g.dim * (2 * H_val) + g.dim * 19 + (4 * g.prodSize * M_mc + 25 * g.prodSize)) + 5 := by
        omega
    _ = (H_val + g.dim * (2 * H_val)) + (4 * g.prodSize * M_mc + 25 * g.prodSize) +
          ((g.dim + 1) * (15 + A + 2 * Computability.bitLen g.prodSize) + g.dim * 19 + 5) := by
        ring
    _ ≤ (2 * g.dim + 1) * H_val + 4 * g.prodSize * M_mc + 25 * g.prodSize +
          40 * (g.dim + 1) * (A + Computability.bitLen g.prodSize + 1) := by
        rw [show H_val + g.dim * (2 * H_val) = (2 * g.dim + 1) * H_val by ring]
        exact (Nat.add_le_add_left hrem_mul _).trans (le_of_eq (by ring))

/-- Quasi-linear bit-cost bound for `gapPreprocessProg` on any generalized arithmetic
progression `g` with component starts and steps bounded by `M`. -/
theorem gapPreprocessProg_bitCost_quasiLinear_le {F : Type u} [Field F] [Fintype F]
    {h : F[X]} (hh : h.Monic) (hn : 1 ≤ h.natDegree) (g : Nat.GeneralizedAP) {M : ℕ}
    (hM : ∀ p ∈ g.components, p.start ≤ M ∧ p.step ≤ M) :
    gapPreprocessProg.bitCost F Computability.quasiLinearMcCost (h, encodeGAP g) ≤
      (2 * g.dim + 1) *
        (1400 * h.natDegree * (Computability.bitLen h.natDegree) ^ 2 *
            (Computability.bitLen (Fintype.card F)) ^ 2 *
            (Computability.bitLen (Fintype.card F) + Computability.bitLen g.dim +
              Computability.bitLen M) +
          320 * (Computability.bitLen g.dim + Computability.bitLen M) *
            (Computability.bitLen (Computability.bitLen g.dim + Computability.bitLen M)) ^ 3) +
      32 * g.prodSize * h.natDegree * (Computability.bitLen h.natDegree) ^ 2 *
        (Computability.bitLen (Fintype.card F)) ^ 2 +
      25 * g.prodSize + 40 * (g.dim + 1) * (Computability.bitLen g.dim + Computability.bitLen M +
        Computability.bitLen g.prodSize + 1) := by
  set d := h.natDegree; set qBits := Computability.bitLen (Fintype.card F)
  set A := Computability.bitLen g.dim + Computability.bitLen M
  have hres := gapPreprocessProg_bitCost_of_bounds Computability.quasiLinearMcCost hh g hM
    (H_val := 1400 * d * (Computability.bitLen d) ^ 2 * qBits ^ 2 * (qBits + A) +
      320 * A * (Computability.bitLen A) ^ 3)
    (M_mc := 8 * d * (Computability.bitLen d) ^ 2 * qBits ^ 2)
    (fun a ha ↦ (highQPowerProg_bitCost_quasiLinear_le hh hn a).trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left ha _))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 320 ha)
        (Nat.pow_le_pow_left (Computability.bitLen_mono ha) 3))))
    (by
      rw [Computability.quasiLinearMcCost_def, Computability.degSize_def]
      have hd1 : d + 1 ≤ 2 * d := by omega
      have hbl := (Computability.bitLen_mono hd1).trans (bitLen_two_mul_le d)
      have hsq : (Computability.bitLen (d + 1)) ^ 2 ≤ 4 * (Computability.bitLen d) ^ 2 := by
        nlinarith
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd1 hsq)).trans (le_of_eq (by ring)))
  exact hres.trans (le_of_eq (by dsimp [d, qBits, A]; ring))

/-- Kedlaya–Umans `kuMcCost ε` bit-cost bound for `gapPreprocessProg` on any
`g : Nat.GeneralizedAP`. -/
theorem gapPreprocessProg_bitCost_ku_le {F : Type u} [Field F] [Fintype F]
    {ε : ℝ} (hε : 0 ≤ ε) {h : F[X]} (hh : h.Monic) (hn : 1 ≤ h.natDegree)
    (g : Nat.GeneralizedAP) {M : ℕ} (hM : ∀ p ∈ g.components, p.start ≤ M ∧ p.step ≤ M) :
    gapPreprocessProg.bitCost F (Computability.kuMcCost ε) (h, encodeGAP g) ≤
      (2 * g.dim + 1) *
        (1400 * ⌈((h.natDegree + 1 : ℕ) : ℝ) ^ (1 + ε)⌉₊ *
            (Computability.bitLen h.natDegree) ^ 2 *
            (Computability.bitLen (Fintype.card F)) ^ 2 *
            (Computability.bitLen (Fintype.card F) + Computability.bitLen g.dim +
              Computability.bitLen M) +
          320 * (Computability.bitLen g.dim + Computability.bitLen M) *
            (Computability.bitLen (Computability.bitLen g.dim + Computability.bitLen M)) ^ 3) +
      4 * g.prodSize * ⌈((h.natDegree + 1 : ℕ) : ℝ) ^ (1 + ε)⌉₊ *
        (Computability.bitLen (Fintype.card F)) ^ 2 +
      25 * g.prodSize + 40 * (g.dim + 1) * (Computability.bitLen g.dim + Computability.bitLen M +
        Computability.bitLen g.prodSize + 1) := by
  set d := h.natDegree; set qBits := Computability.bitLen (Fintype.card F)
  set K := ⌈((d + 1 : ℕ) : ℝ) ^ (1 + ε)⌉₊
  set A := Computability.bitLen g.dim + Computability.bitLen M
  have hres := gapPreprocessProg_bitCost_of_bounds (Computability.kuMcCost ε) hh g hM
    (H_val := 1400 * K * (Computability.bitLen d) ^ 2 * qBits ^ 2 * (qBits + A) +
      320 * A * (Computability.bitLen A) ^ 3)
    (M_mc := K * qBits ^ 2)
    (fun a ha ↦ (highQPowerProg_bitCost_ku_le hε hh hn a).trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left ha _))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 320 ha)
        (Nat.pow_le_pow_left (Computability.bitLen_mono ha) 3))))
    (by
      rw [Computability.kuMcCost_def, Computability.degSize_def]
      have hbase1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
      have hge := Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith : (1 : ℝ) ≤ 1 + ε)
      rw [Real.rpow_one] at hge
      rw [max_eq_right (Nat.ceil_pos.mpr (by linarith))])
  exact hres.trans (le_of_eq (by dsimp [d, qBits, K, A]; ring))

end GAPPreprocessing

/-! ### Part 3: Baby-Steps–Giant-Steps Interval Polynomials (Lemma 4.3) -/

section BSGSInterval

private lemma adjoinRoot_mk_modByMonic {F : Type u} [Field F] (h p : F[X]) :
    AdjoinRoot.mk h (p %ₘ h) = AdjoinRoot.mk h p := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div p h]
  simp [map_add, map_mul, AdjoinRoot.mk_self]

private lemma mk_polyQuotBivDiffProd_eq {F : Type u} [Field F]
    (h : F[X]) (sPolys tPolys : List F[X]) :
    AdjoinRoot.mk h (Computability.polyQuotBivDiffProd h sPolys tPolys) =
      PaperLib.Polynomial.fastBivariateDiffProd (sPolys.map (AdjoinRoot.mk h))
        (tPolys.map (AdjoinRoot.mk h)) := by
  rw [Computability.polyQuotBivDiffProd_eq, PaperLib.Polynomial.fastBivariateDiffProd_eq_prod,
    adjoinRoot_mk_modByMonic, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun u _ ↦ ?_)
  rw [Function.comp_apply, Function.comp_apply, adjoinRoot_mk_modByMonic, map_list_prod,
    List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun v _ ↦ ?_)
  simp only [Function.comp_apply, adjoinRoot_mk_modByMonic, map_sub]

/-- Quotient-ring bridge connecting `Computability.polyQuotBivDiffProd` modulo `h` with
`PaperLib.Polynomial.fastBivariateDiffProd` over `AdjoinRoot h`, and establishing exact congruence
with the double difference product modulo `h`. -/
theorem adjoinRoot_mk_polyQuotBivDiffProd_eq_fastBivariateDiffProd {F : Type u} [Field F]
    {h : F[X]} (hh : h.Monic) (sPolys tPolys : List F[X]) :
    AdjoinRoot.mk h (Computability.polyQuotBivDiffProd h sPolys tPolys) =
        PaperLib.Polynomial.fastBivariateDiffProd (sPolys.map (AdjoinRoot.mk h))
          (tPolys.map (AdjoinRoot.mk h)) ∧
      Computability.polyQuotBivDiffProd h sPolys tPolys =
        (sPolys.map fun u ↦ (tPolys.map fun v ↦ u - v).prod).prod %ₘ h := by
  refine ⟨mk_polyQuotBivDiffProd_eq h sPolys tPolys, ?_⟩
  have hmk : AdjoinRoot.mk h (Computability.polyQuotBivDiffProd h sPolys tPolys) =
      AdjoinRoot.mk h ((sPolys.map fun u ↦ (tPolys.map fun v ↦ u - v).prod).prod %ₘ h) := by
    rw [mk_polyQuotBivDiffProd_eq, PaperLib.Polynomial.fastBivariateDiffProd_eq_prod,
      adjoinRoot_mk_modByMonic, map_list_prod, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun u _ ↦ ?_)
    rw [Function.comp_apply, Function.comp_apply, map_list_prod, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun v _ ↦ ?_)
    simp only [Function.comp_apply, map_sub]
  apply_fun AdjoinRoot.modByMonicHom hh at hmk
  simpa only [AdjoinRoot.modByMonicHom_mk, PaperLib.Polynomial.modByMonic_idem _ hh,
    Computability.polyQuotBivDiffProd_eq] using hmk

end BSGSInterval

end Papers.arxiv_2511_10851

