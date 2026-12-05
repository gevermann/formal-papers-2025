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

public import Papers.arxiv_2511_10851.IntervalPolynomials

/-!
# Baby-Steps–Giant-Steps Interval Polynomials (Lemma 4.3)

This module formalizes Lemma 4.3 (`\label{lem:baby-steps-giant-steps}`,
`distinct_degree_factor.tex` lines 202–232) of Chris Umans and Siki Wang, `arXiv:2511.10851`,
proved under standard Lean axioms:

* `Papers.arxiv_2511_10851.bsgsIntervalProg`,
  `Papers.arxiv_2511_10851.bsgsIntervalProg_eval`,
  `Papers.arxiv_2511_10851.bsgsIntervalProg_bitCost_le`: Kaltofen–Shoup baby-steps–giant-steps
  interval polynomial program over `F[X] / (h(X))`, exact modular evaluation, and
  `O((|S| + |T|) * (bitLen (|S| + |T|)) ^ 3 * fastPolyOpCost (degSize h) (bitLen |F|))` dynamic
  bit-operation bound.
-/

public section

namespace Papers.arxiv_2511_10851

open PaperLib Polynomial
open scoped BigOperators

universe u

section BSGSInterval

private lemma evalExpr_polyZero {R : Type u} [Field R] :
    Computability.evalExpr R .polyZero = (0 : R[X]) := by rfl

private lemma bitCostExpr_polyZero {R : Type u} [Field R] (mc : ℕ → ℕ → ℕ) :
    Computability.bitCostExpr R mc .polyZero = Computability.bitLen (Nat.card R) := by rfl

private lemma evalExpr_polyQuotBivariateDiffProd {R : Type u} [Field R]
    (h : R[X]) (sPolys tPolys : List R[X]) :
    Computability.evalExpr R (.polyQuotBivariateDiffProd h sPolys tPolys) =
      Computability.polyQuotBivDiffProd h sPolys tPolys := by rfl

private lemma bitCostExpr_polyQuotBivariateDiffProd {R : Type u} [Field R] (mc : ℕ → ℕ → ℕ)
    (h : R[X]) (sPolys tPolys : List R[X]) :
    Computability.bitCostExpr R mc (.polyQuotBivariateDiffProd h sPolys tPolys) =
      let m := sPolys.length + tPolys.length + 1
      let D := ((h :: (sPolys ++ tPolys)).map Computability.degSize).foldl max 1
      m * (Computability.bitLen m) ^ 3 *
        Computability.fastPolyOpCost D (Computability.bitLen (Nat.card R)) := by rfl

private lemma degSize_modByMonic_le {F : Type*} [Field F] (p : F[X]) {h : F[X]}
    (hh : h.Monic) : Computability.degSize (p %ₘ h) ≤ Computability.degSize h := by
  rw [Computability.degSize_def, Computability.degSize_def]
  by_cases hh0 : h.natDegree = 0
  · simp [_root_.Polynomial.eq_one_of_monic_natDegree_zero hh hh0,
      _root_.Polynomial.modByMonic_one]
  · by_cases hp0 : p %ₘ h = 0
    · simp [hp0]
    · have := _root_.Polynomial.natDegree_lt_natDegree hp0
        (_root_.Polynomial.degree_modByMonic_lt p hh)
      omega

private lemma list_prod_modByMonic {R : Type*} [CommRing R] (xs : List R[X]) {h : R[X]}
    (hh : h.Monic) : (xs.map (· %ₘ h)).prod %ₘ h = xs.prod %ₘ h := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, _root_.Polynomial.mul_modByMonic,
      PaperLib.Polynomial.modByMonic_idem _ hh, ih, ← _root_.Polynomial.mul_modByMonic]

private lemma list_prod_map_range {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Finset.prod_range_succ, ih]

private def bsgsRowStep {V : Computability.ValTy → Type u}
    (h tVal : V .poly) (acc u : V .poly) : Computability.AlgExpr V .poly :=
  .letBind (.polySub u tVal) fun diff ↦
    .letBind (.polyModByMonic diff h) fun diffMod ↦
      .letBind (.polyMul acc diffMod) fun prod ↦
        .polyModByMonic prod h

private def bsgsRowProdExpr {V : Computability.ValTy → Type u}
    (h : V .poly) (sSlice : V (.list .poly)) (tVal : V .poly) : Computability.AlgExpr V .poly :=
  .letBind .polyOne fun oneP ↦
    .letBind (.polyModByMonic oneP h) fun init1 ↦
      .listFoldl sSlice init1 (bsgsRowStep h tVal)

private def bsgsSameRowExpr {V : Computability.ValTy → Type u}
    (h : V .poly) (sPolys tPolys : V (.list .poly)) (a0 a1 b0 : V .nat) :
    Computability.AlgExpr V .poly :=
  .letBind (.natLit 1) fun oneN ↦
  .letBind (.natAdd b0 oneN) fun b0Succ ↦
  .letBind (.natSub b0Succ a0) fun len0 ↦
  .letBind (.listDrop a0 sPolys) fun sTail ↦
  .letBind (.listTake len0 sTail) fun sSlice ↦
  .letBind .polyZero fun zPoly ↦
  .letBind (.listGetD tPolys a1 zPoly) fun tVal ↦
  bsgsRowProdExpr h sSlice tVal

private def bsgsMultiRowExpr {V : Computability.ValTy → Type u}
    (h : V .poly) (sPolys tPolys : V (.list .poly)) (a0 a1 b0 b1 : V .nat) :
    Computability.AlgExpr V .poly :=
  .letBind (.natLit 1) fun oneN ↦
  .letBind .polyZero fun zPoly ↦
  .letBind (.listDrop a0 sPolys) fun sLeft ↦
  .letBind (.listGetD tPolys a1 zPoly) fun tLeft ↦
  .letBind (bsgsRowProdExpr h sLeft tLeft) fun pLeft ↦
  .letBind (.natAdd a1 oneN) fun a1Succ ↦
  .letBind (.natSub b1 a1Succ) fun midLen ↦
  .letBind (.listDrop a1Succ tPolys) fun tTail ↦
  .letBind (.listTake midLen tTail) fun tMid ↦
  .letBind (.polyQuotBivariateDiffProd h sPolys tMid) fun pMid ↦
  .letBind (.natAdd b0 oneN) fun rLen ↦
  .letBind (.listTake rLen sPolys) fun sRight ↦
  .letBind (.listGetD tPolys b1 zPoly) fun tRight ↦
  .letBind (bsgsRowProdExpr h sRight tRight) fun pRight ↦
  .letBind (.polyMul pLeft pMid) fun pLM ↦
  .letBind (.polyModByMonic pLM h) fun pLMMod ↦
  .letBind (.polyMul pLMMod pRight) fun pAll ↦
  .polyModByMonic pAll h

/-- Baby-steps–giant-steps interval polynomial program (Lemma 4.3): given
`(h, ((sPolys, tPolys), (a, b)))`, computes
`∏ i ∈ [a, b], (sPolys[i % |S|] - tPolys[i / |S|]) %ₘ h` using `O(|S| + |T|)` quotient-ring
operations via `polyQuotBivariateDiffProd`. -/
def bsgsIntervalProg :
    Computability.AlgProg.{u}
      (.prod .poly (.prod (.prod (.list .poly) (.list .poly)) (.prod .nat .nat))) .poly where
  expr inp :=
    .letBind (.fst inp) fun h ↦
    .letBind (.snd inp) fun rest ↦
    .letBind (.fst rest) fun st ↦
    .letBind (.snd rest) fun ab ↦
    .letBind (.fst st) fun sPolys ↦
    .letBind (.snd st) fun tPolys ↦
    .letBind (.fst ab) fun a ↦
    .letBind (.snd ab) fun b ↦
    .letBind (.listLength sPolys) fun sLen ↦
    .letBind (.natLit 0) fun z ↦
    .letBind (.natEq sLen z) fun sEmpty ↦
    .ite sEmpty (.letBind .polyOne fun oneP ↦ .polyModByMonic oneP h)
      (.letBind (.natMod a sLen) fun a0 ↦
       .letBind (.natDiv a sLen) fun a1 ↦
       .letBind (.natMod b sLen) fun b0 ↦
       .letBind (.natDiv b sLen) fun b1 ↦
       .letBind (.natEq a1 b1) fun sameRow ↦
       .ite sameRow
         (bsgsSameRowExpr h sPolys tPolys a0 a1 b0)
         (bsgsMultiRowExpr h sPolys tPolys a0 a1 b0 b1))

private lemma mul_modByMonic_left {R : Type*} [CommRing R] (a b : R[X]) {h : R[X]}
    (hh : h.Monic) : ((a %ₘ h) * b) %ₘ h = (a * b) %ₘ h := by
  apply _root_.Polynomial.modByMonic_eq_of_dvd_sub hh
  refine ⟨-(b * (a /ₘ h)), ?_⟩
  rw [_root_.Polynomial.modByMonic_eq_sub_mul_div]; ring

private lemma mul_modByMonic_right {R : Type*} [CommRing R] (a b : R[X]) {h : R[X]}
    (hh : h.Monic) : (a * (b %ₘ h)) %ₘ h = (a * b) %ₘ h := by
  rw [mul_comm, mul_modByMonic_left b a hh, mul_comm]

private lemma eval_bsgsRowProdExpr {F : Type u} [Field F] {h : F[X]} (hh : h.Monic)
    (sSlice : List F[X]) (tVal : F[X]) :
    Computability.evalExpr F (bsgsRowProdExpr h sSlice tVal) =
      (sSlice.map fun u ↦ u - tVal).prod %ₘ h := by
  rw [bsgsRowProdExpr, evalExpr_letBind, evalExpr_polyOne, evalExpr_letBind,
    evalExpr_polyModByMonic, evalExpr_listFoldl]
  have hfold : ∀ (xs : List F[X]) (acc : F[X]),
      xs.foldl (fun cur u ↦ Computability.evalExpr F (bsgsRowStep h tVal cur u)) (acc %ₘ h) =
        (acc * (xs.map fun u ↦ u - tVal).prod) %ₘ h := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons u xs ih =>
      intro acc
      rw [List.foldl_cons, bsgsRowStep, evalExpr_letBind, evalExpr_polySub, evalExpr_letBind,
        evalExpr_polyModByMonic, evalExpr_letBind, evalExpr_polyMul, evalExpr_polyModByMonic,
        mul_modByMonic_left acc ((u - tVal) %ₘ h) hh, mul_modByMonic_right acc (u - tVal) hh,
        ih (acc * (u - tVal)), List.map_cons, List.prod_cons, ← mul_assoc]
  simpa using hfold sSlice 1

private lemma bitCost_bsgsRowProdExpr {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {h : F[X]} (hh : h.Monic) (sSlice : List F[X]) (tVal : F[X])
    (hs : ∀ u ∈ sSlice, Computability.degSize u ≤ Computability.degSize h)
    (ht : Computability.degSize tVal ≤ Computability.degSize h) :
    Computability.bitCostExpr F mc (bsgsRowProdExpr h sSlice tVal) ≤
      16 * (sSlice.length + 1) *
        Computability.fastPolyOpCost (Computability.degSize h)
          (Computability.bitLen (Fintype.card F)) := by
  set D := Computability.degSize h
  set qB := Computability.bitLen (Fintype.card F)
  set FP := Computability.fastPolyOpCost D qB
  have hqcard : Computability.bitLen (Nat.card F) = qB := by
    simp [qB, Nat.card_eq_fintype_card]
  have hD_pos : 1 ≤ D := Computability.degSize_pos h
  have hq_pos : 1 ≤ qB := Computability.bitLen_pos _
  have hDq_le : D * qB ≤ FP := by
    dsimp only [FP]; rw [Computability.fastPolyOpCost_def]
    have hb2 : 1 ≤ (Computability.bitLen D) ^ 2 := pow_pos (Computability.bitLen_pos D) 2
    calc D * qB = D * 1 * (qB * 1) := by ring
      _ ≤ D * (Computability.bitLen D) ^ 2 * (qB * qB) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left D hb2) (Nat.mul_le_mul_left qB hq_pos)
      _ = D * (Computability.bitLen D) ^ 2 * qB ^ 2 := by ring
  have h2D_fp : Computability.fastPolyOpCost (2 * D) qB ≤ 8 * FP := by
    rw [Computability.fastPolyOpCost_def, show FP = D * (Computability.bitLen D) ^ 2 * qB ^ 2 from
      Computability.fastPolyOpCost_def D qB]
    have hbl := bitLen_two_mul_le D
    have hsq : (Computability.bitLen (2 * D)) ^ 2 ≤ 4 * (Computability.bitLen D) ^ 2 := by
      nlinarith
    calc 2 * D * (Computability.bitLen (2 * D)) ^ 2 * qB ^ 2
        ≤ 2 * D * (4 * (Computability.bitLen D) ^ 2) * qB ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq)
      _ = 8 * (D * (Computability.bitLen D) ^ 2 * qB ^ 2) := by ring
  have hstep : ∀ (acc : F[X]), Computability.degSize acc ≤ D → ∀ u ∈ sSlice,
      Computability.degSize (Computability.evalExpr F (bsgsRowStep h tVal acc u)) ≤ D ∧
      Computability.bitCostExpr F mc (bsgsRowStep h tVal acc u) ≤ 12 * FP := by
    intro acc hacc u hu
    have huD := hs u hu
    have hsubD : Computability.degSize (u - tVal) ≤ D := by
      have hd := _root_.Polynomial.natDegree_sub_le u tVal
      simp only [D, Computability.degSize_def] at huD ht ⊢; omega
    have hmodD : Computability.degSize ((u - tVal) %ₘ h) ≤ D := degSize_modByMonic_le _ hh
    have hmul2D : Computability.degSize (acc * ((u - tVal) %ₘ h)) ≤ 2 * D := by
      have hd := _root_.Polynomial.natDegree_mul_le (p := acc) (q := (u - tVal) %ₘ h)
      simp only [D, Computability.degSize_def] at hacc hmodD ⊢; omega
    refine ⟨by
      rw [bsgsRowStep, evalExpr_letBind, evalExpr_polySub, evalExpr_letBind,
        evalExpr_polyModByMonic, evalExpr_letBind, evalExpr_polyMul, evalExpr_polyModByMonic]
      exact degSize_modByMonic_le _ hh, ?_⟩
    rw [bsgsRowStep, bitCostExpr_letBind, bitCostExpr_polySub, evalExpr_polySub,
      bitCostExpr_letBind, bitCostExpr_polyModByMonic, evalExpr_polyModByMonic,
      bitCostExpr_letBind, bitCostExpr_polyMul, evalExpr_polyMul, bitCostExpr_polyModByMonic,
      hqcard]
    have hc1 : max (Computability.degSize u) (Computability.degSize tVal) * qB ≤ FP :=
      (Nat.mul_le_mul_right qB (max_le huD ht)).trans hDq_le
    have hc2 : Computability.fastPolyOpCost (max (Computability.degSize (u - tVal)) D) qB ≤ FP :=
      Computability.fastPolyOpCost_mono (max_le hsubD le_rfl) le_rfl
    have hc3 : Computability.fastPolyOpCost
        (max (Computability.degSize acc) (Computability.degSize ((u - tVal) %ₘ h))) qB ≤ FP :=
      Computability.fastPolyOpCost_mono (max_le hacc hmodD) le_rfl
    have hc4 : Computability.fastPolyOpCost
        (max (Computability.degSize (acc * ((u - tVal) %ₘ h))) D) qB ≤ 8 * FP :=
      (Computability.fastPolyOpCost_mono (max_le hmul2D (by omega)) le_rfl).trans h2D_fp
    linarith only [hc1, hc2, hc3, hc4]
  have hfold := Computability.listFoldl_invariant_and_bitCost_le F mc
    (a := .poly) (s := .poly) sSlice (12 * FP)
    ((1 : F[X]) %ₘ h) (bsgsRowStep h tVal) (fun acc ↦ Computability.degSize acc ≤ D)
    (degSize_modByMonic_le _ hh) hstep
  rw [bsgsRowProdExpr, bitCostExpr_letBind, bitCostExpr_polyOne, evalExpr_polyOne,
    bitCostExpr_letBind, bitCostExpr_polyModByMonic, evalExpr_polyModByMonic, hqcard]
  have h1D : Computability.degSize (1 : F[X]) ≤ D := by
    rw [Computability.degSize_def, _root_.Polynomial.natDegree_one]; exact hD_pos
  have hc0 : Computability.fastPolyOpCost (max (Computability.degSize (1 : F[X])) D) qB ≤ FP :=
    Computability.fastPolyOpCost_mono (max_le h1D le_rfl) le_rfl
  have hqFP : qB ≤ FP := (Nat.le_mul_of_pos_left qB hD_pos).trans hDq_le
  have hf2 := hfold.2
  have hFP1 : 1 ≤ FP := hq_pos.trans ((Nat.le_mul_of_pos_left qB hD_pos).trans hDq_le)
  have h16 : FP + (FP + (1 + sSlice.length * (1 + 12 * FP))) ≤ 16 * (sSlice.length + 1) * FP := by
    nlinarith
  linarith only [hqFP, hc0, hf2, h16]

private lemma prod_map_drop_take_modByMonic {F : Type u} [Field F] [Fintype F]
    {h : F[X]} (hh : h.Monic) (sList tList : List ℕ) (ℓ j₁ j₂ : ℕ)
    (hj : j₁ ≤ j₂) (hj₂ : j₂ ≤ sList.length) (hℓ : ℓ < tList.length) :
    let sPolys := sList.map fun u ↦ X ^ (Fintype.card F ^ u) %ₘ h
    let tPolys := tList.map fun v ↦ X ^ (Fintype.card F ^ v) %ₘ h
    (((sPolys.drop j₁).take (j₂ - j₁)).map fun u ↦ u - tPolys.getD ℓ 0).prod %ₘ h =
      (∏ j ∈ Finset.Ico j₁ j₂, diffPolySeq F sList tList (j + ℓ * sList.length)) %ₘ h := by
  intro sPolys tPolys
  have ht_get : tPolys.getD ℓ 0 = X ^ (Fintype.card F ^ tList[ℓ]) %ₘ h := by
    simp [tPolys, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hℓ)]
  have hmap' : (((sPolys.drop j₁).take (j₂ - j₁)).map fun u ↦ u - tPolys.getD ℓ 0) =
      (List.range (j₂ - j₁)).map fun k ↦
        diffPolySeq F sList tList ((j₁ + k) + ℓ * sList.length) %ₘ h := by
    refine List.ext_getElem (by simp [sPolys]; omega) fun k hk₁ hk₂ ↦ ?_
    simp only [sPolys, List.length_map, List.length_take, List.length_drop,
      List.length_range] at hk₁ hk₂
    have hjk : j₁ + k < sList.length := by omega
    simp only [sPolys, List.getElem_map, List.getElem_take, List.getElem_drop,
      List.getElem_range, ht_get]
    rw [diffPolySeq_add_mul F sList tList hjk hℓ, _root_.Polynomial.sub_modByMonic]
  have hcomp : ((List.range (j₂ - j₁)).map fun k ↦
      diffPolySeq F sList tList ((j₁ + k) + ℓ * sList.length) %ₘ h) =
    ((List.range (j₂ - j₁)).map fun k ↦
      diffPolySeq F sList tList ((j₁ + k) + ℓ * sList.length)).map (· %ₘ h) := by
    simp [List.map_map]
  rw [hmap', hcomp, list_prod_modByMonic _ hh, list_prod_map_range]
  have hIco : ∏ k ∈ Finset.range (j₂ - j₁),
        diffPolySeq F sList tList ((j₁ + k) + ℓ * sList.length) =
      ∏ j ∈ Finset.Ico j₁ j₂, diffPolySeq F sList tList (j + ℓ * sList.length) := by
    rw [← Nat.Ico_zero_eq_range]
    simpa [Nat.zero_add, Nat.sub_add_cancel hj] using
      (Finset.prod_Ico_add (fun j ↦ diffPolySeq F sList tList (j + ℓ * sList.length))
        0 (j₂ - j₁) j₁)
  rw [hIco]

private lemma prod_Ico_polyQuotBiv {F : Type u} [Field F] [Fintype F]
    {h : F[X]} (hh : h.Monic) (sList tList : List ℕ) (ℓ₁ ℓ₂ : ℕ)
    (hℓ : ℓ₁ ≤ ℓ₂) (hℓ₂ : ℓ₂ ≤ tList.length) :
    let sPolys := sList.map fun u ↦ X ^ (Fintype.card F ^ u) %ₘ h
    let tPolys := tList.map fun v ↦ X ^ (Fintype.card F ^ v) %ₘ h
    Computability.polyQuotBivDiffProd h sPolys ((tPolys.drop ℓ₁).take (ℓ₂ - ℓ₁)) =
      (∏ ℓ ∈ Finset.Ico ℓ₁ ℓ₂, ∏ j ∈ Finset.Ico 0 sList.length,
        diffPolySeq F sList tList (j + ℓ * sList.length)) %ₘ h := by
  intro sPolys tPolys
  rw [(adjoinRoot_mk_polyQuotBivDiffProd_eq_fastBivariateDiffProd hh sPolys _).2]
  set tMid := (tPolys.drop ℓ₁).take (ℓ₂ - ℓ₁)
  have hinner : ∀ (j : ℕ), j < sList.length →
      (tMid.map fun v ↦ sPolys.getD j 0 - v).prod %ₘ h =
        (∏ ℓ ∈ Finset.Ico ℓ₁ ℓ₂, diffPolySeq F sList tList (j + ℓ * sList.length)) %ₘ h := by
    intro j hj
    have hs_get : sPolys.getD j 0 = X ^ (Fintype.card F ^ sList[j]) %ₘ h := by
      simp [sPolys, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj)]
    have ht_map : (tMid.map fun v ↦ sPolys.getD j 0 - v) =
        (List.range (ℓ₂ - ℓ₁)).map fun k ↦
          diffPolySeq F sList tList (j + (ℓ₁ + k) * sList.length) %ₘ h := by
      refine List.ext_getElem (by simp [tMid, tPolys]; omega) fun k hk₁ hk₂ ↦ ?_
      simp only [tMid, tPolys, List.length_map, List.length_take, List.length_drop,
        List.length_range] at hk₁ hk₂
      have hℓk : ℓ₁ + k < tList.length := by omega
      simp only [tMid, tPolys, List.getElem_map, List.getElem_take, List.getElem_drop,
        List.getElem_range, hs_get]
      rw [diffPolySeq_add_mul F sList tList hj hℓk, _root_.Polynomial.sub_modByMonic]
    have hcomp1 : ((List.range (ℓ₂ - ℓ₁)).map fun k ↦
        diffPolySeq F sList tList (j + (ℓ₁ + k) * sList.length) %ₘ h) =
      ((List.range (ℓ₂ - ℓ₁)).map fun k ↦
        diffPolySeq F sList tList (j + (ℓ₁ + k) * sList.length)).map (· %ₘ h) := by
      simp [List.map_map]
    rw [ht_map, hcomp1,
      list_prod_modByMonic _ hh, list_prod_map_range, ← Nat.Ico_zero_eq_range]
    have hshift : ∏ k ∈ Finset.Ico 0 (ℓ₂ - ℓ₁),
          diffPolySeq F sList tList (j + (ℓ₁ + k) * sList.length) =
        ∏ ℓ ∈ Finset.Ico ℓ₁ ℓ₂, diffPolySeq F sList tList (j + ℓ * sList.length) := by
      simpa [Nat.zero_add, Nat.sub_add_cancel hℓ] using
        (Finset.prod_Ico_add (fun ℓ ↦ diffPolySeq F sList tList (j + ℓ * sList.length))
          0 (ℓ₂ - ℓ₁) ℓ₁)
    rw [hshift]
  have houter_map : (sPolys.map fun u ↦ (tMid.map fun v ↦ u - v).prod %ₘ h) =
      (List.range sList.length).map fun j ↦
        (∏ ℓ ∈ Finset.Ico ℓ₁ ℓ₂, diffPolySeq F sList tList (j + ℓ * sList.length)) %ₘ h := by
    refine List.ext_getElem (by simp [sPolys]) fun j hj₁ hj₂ ↦ ?_
    have hj_len : j < sList.length := by simpa using hj₂
    have hj_sp : j < sPolys.length := by simpa [sPolys] using hj_len
    simp only [List.getElem_map, List.getElem_range]
    have hsj : sPolys[j]'hj_sp = sPolys.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_sp]
    rw [hsj, hinner j hj_len]
  have hcomp2 : ((List.range sList.length).map fun j ↦
      (∏ ℓ ∈ Finset.Ico ℓ₁ ℓ₂, diffPolySeq F sList tList (j + ℓ * sList.length)) %ₘ h) =
    ((List.range sList.length).map fun j ↦
      ∏ ℓ ∈ Finset.Ico ℓ₁ ℓ₂, diffPolySeq F sList tList (j + ℓ * sList.length)).map (· %ₘ h) := by
    simp [List.map_map]
  rw [← list_prod_modByMonic _ hh, List.map_map, Function.comp_def, houter_map, hcomp2,
    list_prod_modByMonic _ hh, list_prod_map_range, ← Nat.Ico_zero_eq_range, Finset.prod_comm]

private lemma prod_Ico_grid_split {M : Type*} [CommMonoid M] (f : ℕ → M)
    {sLen a b a0 a1 b0 b1 : ℕ} (_hs : 0 < sLen) (hab : a ≤ b)
    (ha : a = a0 + a1 * sLen) (hb : b = b0 + b1 * sLen)
    (ha0 : a0 < sLen) (_hb0 : b0 < sLen) :
    (a1 = b1 →
      ∏ i ∈ Finset.Icc a b, f i =
        ∏ j ∈ Finset.Ico a0 (b0 + 1), f (j + a1 * sLen)) ∧
    (a1 < b1 →
      ∏ i ∈ Finset.Icc a b, f i =
        (∏ j ∈ Finset.Ico a0 sLen, f (j + a1 * sLen)) *
          (∏ ℓ ∈ Finset.Ico (a1 + 1) b1, ∏ j ∈ Finset.Ico 0 sLen, f (j + ℓ * sLen)) *
          (∏ j ∈ Finset.Ico 0 (b0 + 1), f (j + b1 * sLen))) := by
  have hrow : ∀ ℓ j₁ j₂, j₁ ≤ j₂ →
      ∏ i ∈ Finset.Ico (j₁ + ℓ * sLen) (j₂ + ℓ * sLen), f i =
        ∏ j ∈ Finset.Ico j₁ j₂, f (j + ℓ * sLen) := by
    intro ℓ j₁ j₂ _
    simpa [Nat.add_comm] using (Finset.prod_Ico_add' f j₁ j₂ (ℓ * sLen)).symm
  have hmid : ∀ m n, m ≤ n →
      ∏ i ∈ Finset.Ico (m * sLen) (n * sLen), f i =
        ∏ ℓ ∈ Finset.Ico m n, ∏ j ∈ Finset.Ico 0 sLen, f (j + ℓ * sLen) := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Nat.add_mul, Nat.one_mul, ← Finset.prod_Ico_consecutive f
        (Nat.mul_le_mul_right sLen (Nat.le_add_right m k))
        (by omega : (m + k) * sLen ≤ (m + k) * sLen + sLen), ih (Nat.le_add_right m k),
        Finset.prod_Ico_succ_top (Nat.le_add_right m k),
        show ∏ i ∈ Finset.Ico ((m + k) * sLen) ((m + k) * sLen + sLen), f i =
          ∏ j ∈ Finset.Ico 0 sLen, f (j + (m + k) * sLen) by
          have hr := hrow (m + k) 0 sLen (Nat.zero_le _)
          rw [Nat.zero_add, Nat.add_comm sLen] at hr; exact hr]
  have hIcc : Finset.Icc a b = Finset.Ico a (b + 1) := by ext z; simp
  rw [hIcc]
  constructor
  · intro heq; subst heq
    rw [ha, hb, show b0 + a1 * sLen + 1 = (b0 + 1) + a1 * sLen by ring]
    exact hrow a1 a0 (b0 + 1) (by omega)
  · intro hlt
    have h1 : a ≤ (a1 + 1) * sLen := by rw [ha, Nat.add_mul, Nat.one_mul]; omega
    have h2 : (a1 + 1) * sLen ≤ b1 * sLen := Nat.mul_le_mul_right sLen (by omega)
    have h3 : b1 * sLen ≤ b + 1 := by rw [hb]; omega
    rw [← Finset.prod_Ico_consecutive f h1 (h2.trans h3),
      ← Finset.prod_Ico_consecutive f h2 h3, ← mul_assoc]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
    · rw [ha, show (a1 + 1) * sLen = sLen + a1 * sLen by ring]
      exact hrow a1 a0 sLen (le_of_lt ha0)
    · exact hmid (a1 + 1) b1 (by omega)
    · rw [hb, show b0 + b1 * sLen + 1 = (b0 + 1) + b1 * sLen by ring]
      have hr := hrow b1 0 (b0 + 1) (Nat.zero_le _)
      rw [Nat.zero_add] at hr; exact hr

/-- Algebraic correctness of `bsgsIntervalProg`. -/
theorem bsgsIntervalProg_eval {F : Type u} [Field F] [Fintype F]
    {h : F[X]} (hh : h.Monic) (sList tList : List ℕ) {a b : ℕ}
    (hab : a ≤ b) (hb : b < sList.length * tList.length) :
    let sPolys := sList.map fun u ↦ X ^ (Fintype.card F ^ u) %ₘ h
    let tPolys := tList.map fun v ↦ X ^ (Fintype.card F ^ v) %ₘ h
    bsgsIntervalProg.eval F (h, ((sPolys, tPolys), (a, b))) =
      (∏ i ∈ Finset.Icc a b, diffPolySeq F sList tList i) %ₘ h := by
  intro sPolys tPolys
  have hs_len : sPolys.length = sList.length := List.length_map _
  have ht_len : tPolys.length = tList.length := List.length_map _
  have hs_pos : 0 < sList.length := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hb
  have hs_ne : sPolys.length ≠ 0 := by omega
  set a0 := a % sList.length; set a1 := a / sList.length
  set b0 := b % sList.length; set b1 := b / sList.length
  have ha0 : a0 < sList.length := Nat.mod_lt _ hs_pos
  have hb0 : b0 < sList.length := Nat.mod_lt _ hs_pos
  have ha_eq : a = a0 + a1 * sList.length := by
    have := Nat.div_add_mod a sList.length; dsimp only [a0, a1]; nlinarith
  have hb_eq : b = b0 + b1 * sList.length := by
    have := Nat.div_add_mod b sList.length; dsimp only [b0, b1]; nlinarith
  have hb1 : b1 < tList.length :=
    (Nat.div_lt_iff_lt_mul hs_pos).mpr (mul_comm sList.length tList.length ▸ hb)
  have ha1_le : a1 ≤ b1 := Nat.div_le_div_right hab
  have ha1 : a1 < tList.length := lt_of_le_of_lt ha1_le hb1
  have hgrid := prod_Ico_grid_split (diffPolySeq F sList tList) hs_pos hab ha_eq hb_eq ha0 hb0
  rw [algProg_eval_eq]
  have hto : Computability.AlgType.toSem (R := F)
      (t := .prod .poly (.prod (.prod (.list .poly) (.list .poly)) (.prod .nat .nat)))
      (h, ((sPolys, tPolys), (a, b))) =
      (h, ((sPolys, tPolys), (ULift.up a, ULift.up b))) := by
    simp [Computability.AlgType.toSem_prod, Computability.AlgType.toSem_poly,
      Computability.AlgType.toSem_list, Computability.AlgType.toSem_nat]
  rw [hto, Computability.AlgType.toSem_poly, Equiv.refl_symm, Equiv.refl_apply]
  dsimp only [bsgsIntervalProg]
  rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd, evalExpr_letBind,
    evalExpr_fst, evalExpr_letBind, evalExpr_snd, evalExpr_letBind, evalExpr_fst,
    evalExpr_letBind, evalExpr_snd, evalExpr_letBind, evalExpr_fst, evalExpr_letBind,
    evalExpr_snd, evalExpr_letBind, evalExpr_listLength, evalExpr_letBind, evalExpr_natLit,
    evalExpr_letBind, evalExpr_natEq, evalExpr_ite]
  have hs0 : decide (sPolys.length = 0) = false := decide_eq_false hs_ne
  simp only [hs0, Bool.false_eq_true, ↓reduceIte]
  rw [hs_len, evalExpr_letBind, evalExpr_natMod, evalExpr_letBind, evalExpr_natDiv,
    evalExpr_letBind, evalExpr_natMod, evalExpr_letBind, evalExpr_natDiv,
    evalExpr_letBind, evalExpr_natEq, evalExpr_ite]
  change (if decide (a1 = b1) = true then
      Computability.evalExpr F (bsgsSameRowExpr h sPolys tPolys
        (ULift.up a0) (ULift.up a1) (ULift.up b0))
    else
      Computability.evalExpr F (bsgsMultiRowExpr h sPolys tPolys
        (ULift.up a0) (ULift.up a1) (ULift.up b0) (ULift.up b1))) = _
  by_cases hsame : a1 = b1
  · simp only [hsame, decide_true, ↓reduceIte]
    have ha0_b0 : a0 ≤ b0 := by rw [hsame] at ha_eq; omega
    dsimp only [bsgsSameRowExpr]
    rw [evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_natAdd,
      evalExpr_letBind, evalExpr_natSub, evalExpr_letBind, evalExpr_listDrop,
      evalExpr_letBind, evalExpr_listTake, evalExpr_letBind, evalExpr_polyZero,
      evalExpr_letBind, evalExpr_listGetD, eval_bsgsRowProdExpr hh]
    rw [hgrid.1 hsame, ← hsame]
    exact prod_map_drop_take_modByMonic hh sList tList a1 a0 (b0 + 1) (by omega) (by omega) ha1
  · simp only [hsame, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt : a1 < b1 := lt_of_le_of_ne ha1_le hsame
    dsimp only [bsgsMultiRowExpr]
    rw [evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_polyZero,
      evalExpr_letBind, evalExpr_listDrop, evalExpr_letBind, evalExpr_listGetD,
      evalExpr_letBind, eval_bsgsRowProdExpr hh,
      evalExpr_letBind, evalExpr_natAdd, evalExpr_letBind, evalExpr_natSub,
      evalExpr_letBind, evalExpr_listDrop, evalExpr_letBind, evalExpr_listTake,
      evalExpr_letBind, evalExpr_polyQuotBivariateDiffProd,
      evalExpr_letBind, evalExpr_natAdd, evalExpr_letBind, evalExpr_listTake,
      evalExpr_letBind, evalExpr_listGetD, evalExpr_letBind, eval_bsgsRowProdExpr hh,
      evalExpr_letBind, evalExpr_polyMul, evalExpr_letBind, evalExpr_polyModByMonic,
      evalExpr_letBind, evalExpr_polyMul, evalExpr_polyModByMonic]
    have hL : ((sPolys.drop a0).map fun u ↦ u - tPolys.getD a1 0).prod %ₘ h =
        (∏ j ∈ Finset.Ico a0 sList.length,
          diffPolySeq F sList tList (j + a1 * sList.length)) %ₘ h := by
      have htake : (sPolys.drop a0).take (sList.length - a0) = sPolys.drop a0 :=
        List.take_of_length_le (by simp [hs_len])
      rw [← htake]
      exact prod_map_drop_take_modByMonic hh sList tList a1 a0 sList.length ha0.le le_rfl ha1
    have hM : Computability.polyQuotBivDiffProd h sPolys
          ((tPolys.drop (a1 + 1)).take (b1 - (a1 + 1))) =
        (∏ ℓ ∈ Finset.Ico (a1 + 1) b1, ∏ j ∈ Finset.Ico 0 sList.length,
          diffPolySeq F sList tList (j + ℓ * sList.length)) %ₘ h :=
      prod_Ico_polyQuotBiv hh sList tList (a1 + 1) b1 hlt hb1.le
    have hR : ((sPolys.take (b0 + 1)).map fun u ↦ u - tPolys.getD b1 0).prod %ₘ h =
        (∏ j ∈ Finset.Ico 0 (b0 + 1),
          diffPolySeq F sList tList (j + b1 * sList.length)) %ₘ h := by
      have h0 := prod_map_drop_take_modByMonic hh sList tList b1 0 (b0 + 1)
        (Nat.zero_le _) (by omega) hb1
      dsimp only at h0
      rwa [List.drop_zero, Nat.sub_zero] at h0
    rw [hL, hM, hR,
      ← _root_.Polynomial.mul_modByMonic
        (∏ j ∈ Finset.Ico a0 sList.length, diffPolySeq F sList tList (j + a1 * sList.length))
        (∏ ℓ ∈ Finset.Ico (a1 + 1) b1, ∏ j ∈ Finset.Ico 0 sList.length,
          diffPolySeq F sList tList (j + ℓ * sList.length)) h,
      ← _root_.Polynomial.mul_modByMonic _
        (∏ j ∈ Finset.Ico 0 (b0 + 1), diffPolySeq F sList tList (j + b1 * sList.length)) h,
      hgrid.2 hlt]

private lemma foldl_max_le_of_forall {xs : List ℕ} {init D : ℕ} (hi : init ≤ D)
    (hx : ∀ x ∈ xs, x ≤ D) : xs.foldl max init ≤ D := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    exact ih (max_le hi (hx x List.mem_cons_self)) fun y hy ↦ hx y (List.mem_cons_of_mem x hy)

private lemma fastIntOpCost_le_cube (a b : ℕ) :
    Computability.fastIntOpCost a b ≤ (Computability.bitLen (max a b)) ^ 3 := by
  rw [Computability.fastIntOpCost_def]
  have hm : max (Computability.bitLen a) (Computability.bitLen b) =
      Computability.bitLen (max a b) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (Computability.bitLen_mono h)]
    · rw [max_eq_left h, max_eq_left (Computability.bitLen_mono h)]
  rw [hm]
  have hbl : Computability.bitLen (Computability.bitLen (max a b)) ≤
      Computability.bitLen (max a b) := by
    have hp := Computability.bitLen_pos (max a b)
    rw [Computability.bitLen_def]
    exact Nat.add_le_of_le_sub hp (Nat.log_lt_self 2 (by omega) |> Nat.le_pred_of_lt)
  have hsq := Nat.pow_le_pow_left hbl 2
  calc Computability.bitLen (max a b) * (Computability.bitLen (Computability.bitLen (max a b))) ^ 2
      ≤ Computability.bitLen (max a b) * (Computability.bitLen (max a b)) ^ 2 :=
        Nat.mul_le_mul_left _ hsq
    _ = (Computability.bitLen (max a b)) ^ 3 := by ring

/-- Dynamic bit-cost bound for `bsgsIntervalProg`. -/
theorem bsgsIntervalProg_bitCost_le {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {h : F[X]} (hh : h.Monic) {sPolys tPolys : List F[X]} {a b : ℕ}
    (hab : a ≤ b) (hb : b < sPolys.length * tPolys.length)
    (hs : ∀ p ∈ sPolys, Computability.degSize p ≤ Computability.degSize h)
    (ht : ∀ q ∈ tPolys, Computability.degSize q ≤ Computability.degSize h) :
    bsgsIntervalProg.bitCost F mc (h, ((sPolys, tPolys), (a, b))) ≤
      160 * (sPolys.length + tPolys.length + 1) *
        (Computability.bitLen (sPolys.length + tPolys.length + 1)) ^ 3 *
        Computability.fastPolyOpCost (Computability.degSize h)
          (Computability.bitLen (Fintype.card F)) := by
  set m := sPolys.length; set nT := tPolys.length; set L := m + nT + 1
  set D := Computability.degSize h
  set qB := Computability.bitLen (Fintype.card F)
  set FP := Computability.fastPolyOpCost D qB
  set U := L * (Computability.bitLen L) ^ 3 * FP
  have hqcard : Computability.bitLen (Nat.card F) = qB := by
    simp [qB, Nat.card_eq_fintype_card]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [m, h0] at hb
  have hs_ne : sPolys.length ≠ 0 := by omega
  have hD_pos : 1 ≤ D := Computability.degSize_pos h
  have hq_pos : 1 ≤ qB := Computability.bitLen_pos _
  have hFP_pos : 1 ≤ FP := Computability.fastPolyOpCost_pos hD_pos hq_pos
  have hL3_pos : 1 ≤ (Computability.bitLen L) ^ 3 := pow_pos (Computability.bitLen_pos L) 3
  have hL_U : L ≤ U :=
    (Nat.le_mul_of_pos_right L hL3_pos).trans (Nat.le_mul_of_pos_right _ hFP_pos)
  have hFP_U : FP ≤ U := Nat.le_mul_of_pos_left FP (Nat.mul_pos (by omega : 0 < L) hL3_pos)
  have hq_FP : qB ≤ FP := by
    dsimp only [FP]; rw [Computability.fastPolyOpCost_def]
    calc qB ≤ qB ^ 2 := Nat.le_self_pow (by decide) qB
      _ ≤ D * (Computability.bitLen D) ^ 2 * qB ^ 2 :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos hD_pos (pow_pos (Computability.bitLen_pos D) 2))
  have hq_U : qB ≤ U := hq_FP.trans hFP_U
  have h2D_fp : Computability.fastPolyOpCost (2 * D) qB ≤ 8 * FP := by
    rw [Computability.fastPolyOpCost_def, show FP = D * (Computability.bitLen D) ^ 2 * qB ^ 2 from
      Computability.fastPolyOpCost_def D qB]
    have hbl := bitLen_two_mul_le D
    have hsq : (Computability.bitLen (2 * D)) ^ 2 ≤ 4 * (Computability.bitLen D) ^ 2 := by
      nlinarith
    calc 2 * D * (Computability.bitLen (2 * D)) ^ 2 * qB ^ 2
        ≤ 2 * D * (4 * (Computability.bitLen D) ^ 2) * qB ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq)
      _ = 8 * (D * (Computability.bitLen D) ^ 2 * qB ^ 2) := by ring
  set a0 := a % m; set a1 := a / m; set b0 := b % m; set b1 := b / m
  have ha0 : a0 < m := Nat.mod_lt _ hm_pos
  have hb0 : b0 < m := Nat.mod_lt _ hm_pos
  have hb1 : b1 < nT := (Nat.div_lt_iff_lt_mul hm_pos).mpr (mul_comm m nT ▸ hb)
  have ha1_le : a1 ≤ b1 := Nat.div_le_div_right hab
  have ha1 : a1 < nT := lt_of_le_of_lt ha1_le hb1
  have hm_eq : sPolys.length = m := rfl
  have hnT_eq : tPolys.length = nT := rfl
  have hL_eq : m + nT + 1 = L := rfl
  have ht_get : ∀ idx, Computability.degSize (tPolys.getD idx 0) ≤ D := fun idx ↦ by
    rw [List.getD_eq_getElem?_getD]
    rcases lt_or_ge idx tPolys.length with hlt | hge
    · rw [List.getElem?_eq_getElem hlt]; exact ht _ (List.getElem_mem hlt)
    · rw [List.getElem?_eq_none hge]; simp [hD_pos]
  have hbL_le : ∀ {x y : ℕ}, x ≤ L → y ≤ L →
      max (Computability.bitLen x) (Computability.bitLen y) ≤ U := fun {x y} hx hy ↦ by
    have hm1 : max (Computability.bitLen x) (Computability.bitLen y) ≤ Computability.bitLen L :=
      max_le (Computability.bitLen_mono hx) (Computability.bitLen_mono hy)
    have hm2 : Computability.bitLen L ≤ L * (Computability.bitLen L) ^ 3 := by
      calc Computability.bitLen L ≤ (Computability.bitLen L) ^ 3 :=
            Nat.le_self_pow (by decide) _
        _ ≤ L * (Computability.bitLen L) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
    exact (hm1.trans hm2).trans (Nat.le_mul_of_pos_right _ hFP_pos)
  have hfi_LL : Computability.fastIntOpCost (L * L) (L * L) ≤ 8 * U := by
    have hmul_bl : Computability.bitLen (L * L) ≤ 2 * Computability.bitLen L := by
      have hlt : L * L < 2 ^ (2 * Computability.bitLen L) := by
        rw [two_mul, pow_add]
        exact Nat.mul_lt_mul'' (bitLen_lt_two_pow L) (bitLen_lt_two_pow L)
      exact bitLen_le_of_lt_two_pow (by have := Computability.bitLen_pos L; omega) hlt
    calc Computability.fastIntOpCost (L * L) (L * L)
        ≤ (Computability.bitLen (L * L)) ^ 3 := by
          simpa using fastIntOpCost_le_cube (L * L) (L * L)
      _ ≤ (2 * Computability.bitLen L) ^ 3 := Nat.pow_le_pow_left hmul_bl 3
      _ = 8 * (Computability.bitLen L) ^ 3 := by ring
      _ ≤ 8 * (L * (Computability.bitLen L) ^ 3) :=
          Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left _ (by omega))
      _ ≤ 8 * U := Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_right _ hFP_pos)
  have hb_LL : b ≤ L * L := hb.le.trans (Nat.mul_le_mul (by omega) (by omega))
  have hm_LL : m ≤ L * L := (by omega : m ≤ L).trans (Nat.le_mul_of_pos_right L (by omega))
  have hfi_a : Computability.fastIntOpCost a m ≤ 8 * U := by
    rw [Computability.fastIntOpCost_def]
    have hm1 : max (Computability.bitLen a) (Computability.bitLen m) ≤
        max (Computability.bitLen (L * L)) (Computability.bitLen (L * L)) :=
      max_le_max (Computability.bitLen_mono (hab.trans hb_LL)) (Computability.bitLen_mono hm_LL)
    exact (Nat.mul_le_mul hm1 (Nat.pow_le_pow_left (Computability.bitLen_mono hm1) 2)).trans
      (by rwa [Computability.fastIntOpCost_def] at hfi_LL)
  have hfi_b : Computability.fastIntOpCost b m ≤ 8 * U := by
    rw [Computability.fastIntOpCost_def]
    have hm1 : max (Computability.bitLen b) (Computability.bitLen m) ≤
        max (Computability.bitLen (L * L)) (Computability.bitLen (L * L)) :=
      max_le_max (Computability.bitLen_mono hb_LL) (Computability.bitLen_mono hm_LL)
    exact (Nat.mul_le_mul hm1 (Nat.pow_le_pow_left (Computability.bitLen_mono hm1) 2)).trans
      (by rwa [Computability.fastIntOpCost_def] at hfi_LL)
  rw [algProg_bitCost_eq]
  have hto : Computability.AlgType.toSem (R := F)
      (t := .prod .poly (.prod (.prod (.list .poly) (.list .poly)) (.prod .nat .nat)))
      (h, ((sPolys, tPolys), (a, b))) =
      (h, ((sPolys, tPolys), (ULift.up a, ULift.up b))) := by
    simp [Computability.AlgType.toSem_prod, Computability.AlgType.toSem_poly,
      Computability.AlgType.toSem_list, Computability.AlgType.toSem_nat]
  rw [hto]; dsimp only [bsgsIntervalProg]
  rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_listLength, evalExpr_listLength,
    bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
    bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq, bitCostExpr_ite]
  have hm0 : decide (m = 0) = false := decide_eq_false (by omega)
  simp only [hm_eq, hm0, Bool.false_eq_true, ↓reduceIte, Computability.bitLen_zero]
  rw [bitCostExpr_letBind, bitCostExpr_natMod, evalExpr_natMod,
    bitCostExpr_letBind, bitCostExpr_natDiv, evalExpr_natDiv,
    bitCostExpr_letBind, bitCostExpr_natMod, evalExpr_natMod,
    bitCostExpr_letBind, bitCostExpr_natDiv, evalExpr_natDiv,
    bitCostExpr_letBind, bitCostExpr_natEq, evalExpr_natEq, bitCostExpr_ite]
  dsimp only [ULift.down]
  have hm0_U := hbL_le (by omega : m ≤ L) (by omega : 0 ≤ L)
  rw [Computability.bitLen_zero] at hm0_U
  have ha1b1_U := hbL_le (by omega : a1 ≤ L) (by omega : b1 ≤ L)
  have h1_U : 1 ≤ U := (by omega : 1 ≤ L).trans hL_U
  have h16U : 16 * L * FP ≤ 16 * U := by
    dsimp only [U]
    calc 16 * L * FP = 16 * (L * 1 * FP) := by ring
      _ ≤ 16 * (L * (Computability.bitLen L) ^ 3 * FP) :=
        Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right FP (Nat.mul_le_mul_left L hL3_pos))
  have hb01 := hbL_le (by omega : b0 ≤ L) (by omega : 1 ≤ L)
  have hb0a0 := hbL_le (by omega : b0 + 1 ≤ L) (by omega : a0 ≤ L)
  have h1a1 := hbL_le (by omega : a1 ≤ L) (by omega : 1 ≤ L)
  have hb1a1 := hbL_le (by omega : b1 ≤ L) (by omega : a1 + 1 ≤ L)
  rw [Computability.bitLen_one] at hb01 h1a1
  have hm1_L : m + 1 ≤ L := by dsimp only [L]; omega
  have hdL : min a0 sPolys.length + 1 ≤ U :=
    ((Nat.add_le_add_right (min_le_right a0 sPolys.length) 1).trans
      (hm_eq ▸ hm1_L)).trans hL_U
  have hd2_same : min (b0 + 1 - a0) (sPolys.drop a0).length + 1 ≤ U := by
    have hle : min (b0 + 1 - a0) (sPolys.drop a0).length + 1 ≤ m + 1 :=
      Nat.add_le_add_right ((min_le_right _ _).trans
        (by rw [List.length_drop, hm_eq]; exact Nat.sub_le m a0)) 1
    exact (hle.trans hm1_L).trans hL_U
  have hnT1_L : nT + 1 ≤ L := by dsimp only [L]; omega
  have hdT : min (a1 + 1) tPolys.length + 1 ≤ U :=
    ((Nat.add_le_add_right (min_le_right _ _) 1).trans (hnT_eq ▸ hnT1_L)).trans hL_U
  have htM : min (b1 - (a1 + 1)) (tPolys.drop (a1 + 1)).length + 1 ≤ U := by
    have hle : min (b1 - (a1 + 1)) (tPolys.drop (a1 + 1)).length + 1 ≤ nT + 1 :=
      Nat.add_le_add_right ((min_le_right _ _).trans
        (by rw [List.length_drop, hnT_eq]; exact Nat.sub_le nT _)) 1
    exact (hle.trans hnT1_L).trans hL_U
  have htR : min (b0 + 1) sPolys.length + 1 ≤ U :=
    ((Nat.add_le_add_right (min_le_right _ _) 1).trans (hm_eq ▸ hm1_L)).trans hL_U
  have hD_2D : D ≤ 2 * D := Nat.le_mul_of_pos_left D (by decide)
  have hbr_cost : (if decide (a1 = b1) = true then
        Computability.bitCostExpr F mc (bsgsSameRowExpr h sPolys tPolys
          (ULift.up a0) (ULift.up a1) (ULift.up b0))
      else
        Computability.bitCostExpr F mc (bsgsMultiRowExpr h sPolys tPolys
          (ULift.up a0) (ULift.up a1) (ULift.up b0) (ULift.up b1))) ≤ 90 * U := by
    by_cases hsame : a1 = b1
    · simp only [hsame, decide_true, ↓reduceIte]; dsimp only [bsgsSameRowExpr]
      rw [bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
        bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd,
        bitCostExpr_letBind, bitCostExpr_natSub, evalExpr_natSub,
        bitCostExpr_letBind, bitCostExpr_listDrop, evalExpr_listDrop,
        bitCostExpr_letBind, bitCostExpr_listTake, evalExpr_listTake,
        bitCostExpr_letBind, bitCostExpr_polyZero, evalExpr_polyZero,
        bitCostExpr_letBind, bitCostExpr_listGetD, evalExpr_listGetD,
        hqcard, Computability.bitLen_one]
      dsimp only [ULift.down]
      set sSlice := (sPolys.drop a0).take (b0 + 1 - a0)
      have hs_sl : ∀ u ∈ sSlice, Computability.degSize u ≤ D := fun u hu ↦
        hs u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
      have hlen_sl : sSlice.length + 1 ≤ L := by
        dsimp only [sSlice]
        have htk : ((sPolys.drop a0).take (b0 + 1 - a0)).length ≤ m :=
          (List.length_take_le' (b0 + 1 - a0) (sPolys.drop a0)).trans
            (by rw [List.length_drop, hm_eq]; exact Nat.sub_le m a0)
        exact (Nat.add_le_add_right htk 1).trans hm1_L
      have hrow_c : Computability.bitCostExpr F mc
          (bsgsRowProdExpr h sSlice (tPolys.getD b1 0)) ≤ 16 * U :=
        (bitCost_bsgsRowProdExpr mc hh sSlice (tPolys.getD b1 0) hs_sl (ht_get b1)).trans
          ((Nat.mul_le_mul_right FP (Nat.mul_le_mul_left 16 hlen_sl)).trans h16U)
      linarith only [h1_U, hb01, hb0a0, hdL, hd2_same, hq_U, hrow_c]
    · simp only [hsame, decide_false, Bool.false_eq_true, ↓reduceIte]
      dsimp only [bsgsMultiRowExpr]
      rw [bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
        bitCostExpr_letBind, bitCostExpr_polyZero, evalExpr_polyZero,
        bitCostExpr_letBind, bitCostExpr_listDrop, evalExpr_listDrop,
        bitCostExpr_letBind, bitCostExpr_listGetD, evalExpr_listGetD,
        bitCostExpr_letBind, eval_bsgsRowProdExpr hh,
        bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd,
        bitCostExpr_letBind, bitCostExpr_natSub, evalExpr_natSub,
        bitCostExpr_letBind, bitCostExpr_listDrop, evalExpr_listDrop,
        bitCostExpr_letBind, bitCostExpr_listTake, evalExpr_listTake,
        bitCostExpr_letBind, bitCostExpr_polyQuotBivariateDiffProd,
        evalExpr_polyQuotBivariateDiffProd,
        bitCostExpr_letBind, bitCostExpr_natAdd, evalExpr_natAdd,
        bitCostExpr_letBind, bitCostExpr_listTake, evalExpr_listTake,
        bitCostExpr_letBind, bitCostExpr_listGetD, evalExpr_listGetD,
        bitCostExpr_letBind, eval_bsgsRowProdExpr hh,
        bitCostExpr_letBind, bitCostExpr_polyMul, evalExpr_polyMul,
        bitCostExpr_letBind, bitCostExpr_polyModByMonic, evalExpr_polyModByMonic,
        bitCostExpr_letBind, bitCostExpr_polyMul, evalExpr_polyMul,
        bitCostExpr_polyModByMonic, hqcard, Computability.bitLen_one]
      dsimp only [ULift.down]
      set sLeft := sPolys.drop a0
      set tMid := (tPolys.drop (a1 + 1)).take (b1 - (a1 + 1))
      set sRight := sPolys.take (b0 + 1)
      have hrcL : Computability.bitCostExpr F mc
          (bsgsRowProdExpr h sLeft (tPolys.getD a1 0)) ≤ 16 * U := by
        have hlen : sLeft.length + 1 ≤ L := by
          dsimp only [sLeft]; rw [List.length_drop, hm_eq]
          exact (Nat.add_le_add_right (Nat.sub_le m a0) 1).trans hm1_L
        exact (bitCost_bsgsRowProdExpr mc hh sLeft _
          (fun u hu ↦ hs u (List.mem_of_mem_drop hu)) (ht_get a1)).trans
          ((Nat.mul_le_mul_right FP (Nat.mul_le_mul_left 16 hlen)).trans h16U)
      have hrcR : Computability.bitCostExpr F mc
          (bsgsRowProdExpr h sRight (tPolys.getD b1 0)) ≤ 16 * U := by
        have hlen : sRight.length + 1 ≤ L := by
          dsimp only [sRight]
          exact (Nat.add_le_add_right ((List.length_take_le' (b0 + 1) sPolys).trans
            (le_of_eq hm_eq)) 1).trans hm1_L
        exact (bitCost_bsgsRowProdExpr mc hh sRight _
          (fun u hu ↦ hs u (List.mem_of_mem_take hu)) (ht_get b1)).trans
          ((Nat.mul_le_mul_right FP (Nat.mul_le_mul_left 16 hlen)).trans h16U)
      have hm_mid : sPolys.length + tMid.length + 1 ≤ L := by
        have htm : tMid.length ≤ nT := by
          dsimp only [tMid]
          exact (List.length_take_le' (b1 - (a1 + 1)) (tPolys.drop (a1 + 1))).trans
            (by rw [List.length_drop, hnT_eq]; exact Nat.sub_le nT _)
        rw [hm_eq, ← hL_eq]; exact Nat.add_le_add_right (Nat.add_le_add_left htm m) 1
      have hD_mid : (((h :: (sPolys ++ tMid)).map Computability.degSize).foldl max 1) ≤ D := by
        refine foldl_max_le_of_forall hD_pos fun x hx ↦ ?_
        rw [List.mem_map] at hx; rcases hx with ⟨p, hp, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact le_rfl
        · rcases List.mem_append.mp hp' with hps | hpt
          · exact hs p hps
          · exact ht p (List.mem_of_mem_drop (List.mem_of_mem_take hpt))
      have hbiv_c : (sPolys.length + tMid.length + 1) *
          (Computability.bitLen (sPolys.length + tMid.length + 1)) ^ 3 *
          Computability.fastPolyOpCost
            (((h :: (sPolys ++ tMid)).map Computability.degSize).foldl max 1) qB ≤ U :=
        Nat.mul_le_mul
          (Nat.mul_le_mul hm_mid (Nat.pow_le_pow_left (Computability.bitLen_mono hm_mid) 3))
          (Computability.fastPolyOpCost_mono hD_mid le_rfl)
      set pLeft := (sLeft.map fun u ↦ u - tPolys.getD a1 0).prod %ₘ h
      set pMid := Computability.polyQuotBivDiffProd h sPolys tMid
      set pRight := (sRight.map fun u ↦ u - tPolys.getD b1 0).prod %ₘ h
      have hpL_D : Computability.degSize pLeft ≤ D := degSize_modByMonic_le _ hh
      have hpM_D : Computability.degSize pMid ≤ D := by
        rw [show pMid = _ from
          (adjoinRoot_mk_polyQuotBivDiffProd_eq_fastBivariateDiffProd hh sPolys tMid).2]
        exact degSize_modByMonic_le _ hh
      have hpR_D : Computability.degSize pRight ≤ D := degSize_modByMonic_le _ hh
      have hpLM_2D : Computability.degSize (pLeft * pMid) ≤ 2 * D := by
        have hd := _root_.Polynomial.natDegree_mul_le (p := pLeft) (q := pMid)
        rw [Computability.degSize_def] at hpL_D hpM_D ⊢
        linarith only [hd, hpL_D, hpM_D]
      have hpLMM_D : Computability.degSize ((pLeft * pMid) %ₘ h) ≤ D :=
        degSize_modByMonic_le _ hh
      have hpAll_2D : Computability.degSize (((pLeft * pMid) %ₘ h) * pRight) ≤ 2 * D := by
        have hd := _root_.Polynomial.natDegree_mul_le (p := (pLeft * pMid) %ₘ h) (q := pRight)
        rw [Computability.degSize_def] at hpLMM_D hpR_D ⊢
        linarith only [hd, hpLMM_D, hpR_D]
      have hmul1 : Computability.fastPolyOpCost
          (max (Computability.degSize pLeft) (Computability.degSize pMid)) qB ≤ U :=
        (Computability.fastPolyOpCost_mono (max_le hpL_D hpM_D) le_rfl).trans hFP_U
      have hmod1 : Computability.fastPolyOpCost
          (max (Computability.degSize (pLeft * pMid)) D) qB ≤ 8 * U :=
        ((Computability.fastPolyOpCost_mono (max_le hpLM_2D hD_2D) le_rfl).trans h2D_fp).trans
          (Nat.mul_le_mul_left 8 hFP_U)
      have hmul2 : Computability.fastPolyOpCost
          (max (Computability.degSize ((pLeft * pMid) %ₘ h))
            (Computability.degSize pRight)) qB ≤ U :=
        (Computability.fastPolyOpCost_mono (max_le hpLMM_D hpR_D) le_rfl).trans hFP_U
      have hmod2 : Computability.fastPolyOpCost
          (max (Computability.degSize (((pLeft * pMid) %ₘ h) * pRight)) D) qB ≤ 8 * U :=
        ((Computability.fastPolyOpCost_mono (max_le hpAll_2D hD_2D) le_rfl).trans h2D_fp).trans
          (Nat.mul_le_mul_left 8 hFP_U)
      linarith only [h1_U, hq_U, hdL, hrcL, h1a1, hb1a1, hdT, htM, hbiv_c, hb01, htR, hrcR,
        hmul1, hmod1, hmul2, hmod2]
  have h160_eq : 160 * (sPolys.length + tPolys.length + 1) *
      (Computability.bitLen (sPolys.length + tPolys.length + 1)) ^ 3 *
      Computability.fastPolyOpCost (Computability.degSize h)
        (Computability.bitLen (Fintype.card F)) = 160 * U := by
    dsimp only [U, L, m, nT, FP, D, qB]; ring
  rw [h160_eq]
  dsimp only [a0, a1, b0, b1, ULift.up] at ha1b1_U hbr_cost ⊢
  linarith only [h1_U, hm0_U, hfi_a, hfi_b, ha1b1_U, hbr_cost]

end BSGSInterval

end Papers.arxiv_2511_10851
