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

public import Papers.arxiv_2511_10851.HighQPower

/-!
# Balanced Polynomial Product Merging and Distinct-Degree Bucket Grouping

This module formalizes the quasi-linear balanced pairwise polynomial multiplication tree and
degree-bucket grouping subroutines used in the recursive splitting distinct-degree factorization
framework of Chris Umans and Siki Wang, `arXiv:2511.10851` (Section 2), proved under standard
Lean axioms.

## Main declarations

* `toSem_list_poly`, `toSem_list_list_poly`: semantic equivalence helpers.
* `Papers.arxiv_2511_10851.balancedProdProg`,
  `Papers.arxiv_2511_10851.balancedProdProg_eval`,
  `Papers.arxiv_2511_10851.balancedProdProg_bitCost_le`: balanced pairwise polynomial product
  program evaluating `xs.prod` in `Õ(xs.length + ∑_{p ∈ xs} p.natDegree) * (log |F|) ^ 2` bit
  operations.
* `Papers.arxiv_2511_10851.scatterAll`,
  `Papers.arxiv_2511_10851.bucketGroupProg`,
  `Papers.arxiv_2511_10851.bucketGroupProg_spec`,
  `Papers.arxiv_2511_10851.bucketGroup_scatter_ddf`: degree-bucket scattering and balanced merging
  of leaf distinct-degree factorizations into `distinctDegreeFactors f` in
  `Õ(n) * (log |F|) ^ 2` bit operations.

## Source correspondence

* `distinct_degree_factor.tex` (`arXiv:2511.10851`):
  * Theorem 2.1 grouping step (`\label{recur-split}`, lines 113–114):
    `balancedProdProg`, `balancedProdProg_eval`, `balancedProdProg_bitCost_le`,
    `bucketGroupProg`, `bucketGroupProg_spec`, `bucketGroup_scatter_ddf`.

-/

public section

namespace Papers.arxiv_2511_10851

open Polynomial
open scoped BigOperators

universe u

/-! ### Semantic Equiv Helpers and Monic List-Product Facts -/

/-- Semantic equivalence simplification for `List R[X]` under `Computability.AlgType`. -/
theorem toSem_list_poly {R : Type u} [Field R] (xs : List R[X]) :
    Computability.AlgType.toSem (R := R) (t := .list .poly) xs = xs ∧
      (Computability.AlgType.toSem (R := R) (t := .list .poly)).symm xs = xs := by
  simp

/-- Semantic equivalence simplification for `List (List R[X])` under `Computability.AlgType`. -/
theorem toSem_list_list_poly {R : Type u} [Field R] (xss : List (List R[X])) :
    Computability.AlgType.toSem (R := R) (t := .list (.list .poly)) xss = xss ∧
      (Computability.AlgType.toSem (R := R) (t := .list (.list .poly))).symm xss = xss := by
  have h : (Computability.listMapEquiv (Equiv.refl R[X]) : List R[X] → List R[X]) = id :=
    funext fun xs ↦ by simp
  have hs : ((Computability.listMapEquiv (Equiv.refl R[X])).symm : List R[X] → List R[X]) = id :=
    funext fun xs ↦ by simp
  simp [h, hs]

/-- A list product of monic polynomials over a field is monic with degree equal to the sum of
the factor degrees. -/
theorem natDegree_list_prod_of_monic {F : Type u} [Field F] :
    ∀ {L : List F[X]}, (∀ p ∈ L, p.Monic) →
      L.prod.Monic ∧ L.prod.natDegree = (L.map Polynomial.natDegree).sum
  | [], _ => ⟨monic_one, by simp⟩
  | p :: tl, hmon => by
    have hp := hmon p List.mem_cons_self
    obtain ⟨htl_mon, htl_deg⟩ := natDegree_list_prod_of_monic
      (fun q hq ↦ hmon q (List.mem_cons_of_mem p hq))
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    exact ⟨hp.mul htl_mon, by rw [natDegree_mul hp.ne_zero htl_mon.ne_zero, htl_deg]⟩

/-- Distinct-degree factors distribute multiplicatively over any list of monic polynomials whose
product is squarefree. -/
theorem distinctDegreeFactor_list_prod {F : Type u} [Field F] :
    ∀ {leaves : List F[X]}, (∀ h ∈ leaves, h.Monic) → Squarefree leaves.prod → ∀ i : ℕ,
      distinctDegreeFactor leaves.prod i = (leaves.map (fun h ↦ distinctDegreeFactor h i)).prod
  | [], _, _, _ => by simp
  | h :: tl, hmon, hsq, i => by
    have hh := hmon h List.mem_cons_self
    have htl_mon := (natDegree_list_prod_of_monic (fun g hg ↦ hmon g (List.mem_cons_of_mem h hg))).1
    have hsq_tl := hsq.squarefree_of_dvd (dvd_mul_left tl.prod h)
    simp only [List.prod_cons, List.map_cons]
    rw [distinctDegreeFactor_mul hh htl_mon hsq i,
      distinctDegreeFactor_list_prod (fun g hg ↦ hmon g (List.mem_cons_of_mem h hg)) hsq_tl i]

/-! ### Balanced Pairwise Polynomial Multiplication (`balancedProdProg`) -/

private noncomputable def pairMulStep {F : Type u} [Field F] : List F[X] → List F[X]
  | [] => []
  | [a] => [a]
  | a :: b :: tl => (a * b) :: pairMulStep tl

private lemma pairMulStep_props {F : Type u} [Field F] (xs : List F[X]) :
    (pairMulStep xs).prod = xs.prod ∧
      (pairMulStep xs).length = (xs.length + 1) / 2 ∧
      ((pairMulStep xs).map Polynomial.natDegree).sum ≤ (xs.map Polynomial.natDegree).sum := by
  match xs with
  | [] => simp [pairMulStep]
  | [a] => simp [pairMulStep]
  | a :: b :: tl =>
    obtain ⟨hp, hl, hd⟩ := pairMulStep_props tl
    simp only [pairMulStep, List.prod_cons, List.length_cons, List.map_cons, List.sum_cons]
    refine ⟨by rw [hp, mul_assoc], by omega, ?_⟩
    have := natDegree_mul_le (p := a) (q := b); omega

private noncomputable def pmFold {F : Type u} [Field F]
    (st : List F[X] × Bool × F[X]) (p : F[X]) : List F[X] × Bool × F[X] :=
  if st.2.1 then ((st.2.2 * p) :: st.1, false, 1) else (st.1, true, p)

private lemma foldl_pmFold_finish {F : Type u} [Field F] :
    ∀ (ys acc : List F[X]),
      let r := ys.foldl pmFold (acc, false, 1)
      (if r.2.1 then r.2.2 :: r.1 else r.1) = (pairMulStep ys).reverse ++ acc
  | [], acc => by simp [pairMulStep]
  | [a], acc => by simp [pmFold, pairMulStep]
  | a :: b :: tl, acc => by
    simp only [List.foldl_cons, pmFold, Bool.false_eq_true, ↓reduceIte, pairMulStep,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    exact foldl_pmFold_finish tl ((a * b) :: acc)

private def pmStepExpr {V : Computability.ValTy → Type u}
    (f0 : V (.prod .bool .poly)) (st : V (.prod (.list .poly) (.prod .bool .poly)))
    (p : V .poly) : Computability.AlgExpr V (.prod (.list .poly) (.prod .bool .poly)) :=
  .letBind (.fst st) fun acc ↦ .letBind (.snd st) fun hp ↦
  .letBind (.fst hp) fun hasPend ↦ .letBind (.snd hp) fun pend ↦
  .ite hasPend
    (.letBind (.polyMul pend p) fun prod ↦ .letBind (.cons prod acc) fun acc1 ↦ .pair acc1 f0)
    (.letBind (.boolLit true) fun tt ↦ .letBind (.pair tt p) fun tp ↦ .pair acc tp)

private def pairMulStepProg : Computability.AlgProg.{u} (.list .poly) (.list .poly) where
  expr xs :=
    .letBind .nil fun emp ↦ .letBind (.boolLit false) fun ff ↦ .letBind .polyOne fun oneP ↦
    .letBind (.pair ff oneP) fun f0 ↦ .letBind (.pair emp f0) fun init ↦
    .letBind (.listFoldl xs init (pmStepExpr f0)) fun fin ↦
    .letBind (.fst fin) fun acc ↦ .letBind (.snd fin) fun hp ↦
    .letBind (.fst hp) fun hasPend ↦ .letBind (.snd hp) fun pend ↦
    .letBind (.ite hasPend (.cons pend acc) (.var acc)) fun rev ↦ .listReverse rev

private lemma pmStepExpr_eval {F : Type u} [Field F] (acc : List F[X]) (b : Bool) (pend p : F[X]) :
    Computability.evalExpr F (pmStepExpr (ULift.up false, 1) (acc, (ULift.up b, pend)) p) =
      let r := pmFold (acc, b, pend) p
      (r.1, (ULift.up r.2.1, r.2.2)) := by
  dsimp only [pmStepExpr, pmFold]
  cases b <;> simp

private lemma pairMulStepProg_eval {F : Type u} [Field F] (xs : List F[X]) :
    pairMulStepProg.eval F xs = pairMulStep xs := by
  have hfold : ∀ (ys acc : List F[X]) (b : Bool) (pend : F[X]),
      Computability.evalExpr F (.listFoldl (a := .poly) ys (acc, (ULift.up b, pend))
        (pmStepExpr (ULift.up false, 1))) =
        let r := ys.foldl pmFold (acc, b, pend)
        (r.1, (ULift.up r.2.1, r.2.2)) := by
    intro ys; induction ys with
    | nil => intro acc b pend; rfl
    | cons y tl ih =>
      intro acc b pend
      rw [evalExpr_listFoldl, List.foldl_cons, pmStepExpr_eval, ← evalExpr_listFoldl]
      exact ih _ _ _
  have hf := hfold xs [] false 1
  have hfin := foldl_pmFold_finish xs []
  simp only [List.append_nil] at hfin
  rw [algProg_eval_eq, (toSem_list_poly xs).1, (toSem_list_poly _).2]
  dsimp only [pairMulStepProg]
  rw [evalExpr_letBind, evalExpr_nil, evalExpr_letBind, evalExpr_boolLit,
    evalExpr_letBind, evalExpr_polyOne, evalExpr_letBind, evalExpr_pair,
    evalExpr_letBind, evalExpr_pair, evalExpr_letBind, hf]
  dsimp only
  simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_ite, evalExpr_cons,
    evalExpr_var, evalExpr_listReverse]
  rw [hfin, List.reverse_reverse]

private lemma pmStepExpr_bitCost {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {D : ℕ} (acc : List F[X]) (b : Bool) (pend p : F[X])
    (hdeg : (if b then pend.natDegree else 0) + p.natDegree + 1 ≤ D) :
    Computability.bitCostExpr F mc
        (pmStepExpr (V := Computability.ValTy.Sem F) (ULift.up false, 1)
          (acc, (ULift.up b, pend)) p) +
      (if (pmFold (acc, b, pend) p).2.1 then (pmFold (acc, b, pend) p).2.2.natDegree else 0) *
        (8 * ((Computability.bitLen D) ^ 2 * (Computability.bitLen (Fintype.card F)) ^ 2)) ≤
      12 * ((Computability.bitLen D) ^ 2 * (Computability.bitLen (Fintype.card F)) ^ 2) +
        ((if b then pend.natDegree else 0) + p.natDegree) *
          (8 * ((Computability.bitLen D) ^ 2 * (Computability.bitLen (Fintype.card F)) ^ 2)) ∧
      (pmFold (acc, b, pend) p).1.length ≤ acc.length + 1 ∧
      (if (pmFold (acc, b, pend) p).2.1 then (pmFold (acc, b, pend) p).2.2.natDegree else 0) ≤
        (if b then pend.natDegree else 0) + p.natDegree := by
  set qBits := Computability.bitLen (Fintype.card F)
  set U := (Computability.bitLen D) ^ 2 * qBits ^ 2
  have hcard_q : Computability.bitLen (Nat.card F) = qBits := by
    simp [qBits, Nat.card_eq_fintype_card]
  have hq_pos : 1 ≤ qBits := Computability.bitLen_pos _
  have hU_pos : 1 ≤ U := Nat.mul_pos (pow_pos (Computability.bitLen_pos D) 2) (pow_pos hq_pos 2)
  dsimp only [pmStepExpr, pmFold]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, bitCostExpr_letBind, bitCostExpr_fst,
      bitCostExpr_snd, bitCostExpr_ite, bitCostExpr_boolLit, bitCostExpr_pair,
      evalExpr_fst, evalExpr_snd, evalExpr_boolLit, evalExpr_pair, zero_add]
    exact ⟨by omega, Nat.le_succ _, by simp⟩
  · simp only [↓reduceIte, bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_ite,
      bitCostExpr_polyMul, bitCostExpr_cons, bitCostExpr_pair, evalExpr_fst, evalExpr_snd,
      evalExpr_polyMul, evalExpr_cons, hcard_q, List.length_cons, Bool.false_eq_true,
      zero_mul, add_zero]
    have hM : max (Computability.degSize pend) (Computability.degSize p) ≤
        pend.natDegree + p.natDegree + 1 := by
      simp [Computability.degSize_def]
    have hmul_c : Computability.fastPolyOpCost
        (max (Computability.degSize pend) (Computability.degSize p)) qBits ≤
        (pend.natDegree + p.natDegree + 1) * U := by
      rw [Computability.fastPolyOpCost_def]
      exact (Nat.mul_le_mul_right (qBits ^ 2) (Nat.mul_le_mul hM
        (Nat.pow_le_pow_left (Computability.bitLen_mono (hM.trans hdeg)) 2))).trans_eq
        (by dsimp [U]; ring)
    have hm8 : (pend.natDegree + p.natDegree + 1) * U ≤
        U + (pend.natDegree + p.natDegree) * (8 * U) := by
      rw [Nat.add_mul, one_mul, Nat.add_comm]; exact Nat.add_le_add_left (by nlinarith) U
    exact ⟨by omega, le_rfl, by simp⟩

private lemma pairMulStepProg_bitCost_le {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (xs : List F[X]) :
    pairMulStepProg.bitCost F mc xs ≤
      36 * (xs.length + (xs.map Polynomial.natDegree).sum + 1) *
        (Computability.bitLen (xs.length + (xs.map Polynomial.natDegree).sum + 1)) ^ 2 *
        (Computability.bitLen (Fintype.card F)) ^ 2 := by
  set qBits := Computability.bitLen (Fintype.card F)
  have hcard_q : Computability.bitLen (Nat.card F) = qBits := by
    simp [qBits, Nat.card_eq_fintype_card]
  have hq_pos : 1 ≤ qBits := Computability.bitLen_pos _
  set D := xs.length + (xs.map Polynomial.natDegree).sum + 1
  have hD_pos : 1 ≤ D := by dsimp [D]; omega
  set U := (Computability.bitLen D) ^ 2 * qBits ^ 2
  have hU_pos : 1 ≤ U := Nat.mul_pos (pow_pos (Computability.bitLen_pos D) 2) (pow_pos hq_pos 2)
  have hfold : ∀ (ys acc : List F[X]) (b : Bool) (pend : F[X]),
      (if b then pend.natDegree else 0) + (ys.map Polynomial.natDegree).sum + 1 ≤ D →
      (ys.foldl pmFold (acc, b, pend)).1.length ≤ acc.length + ys.length ∧
      Computability.bitCostExpr F mc (.listFoldl (a := .poly) ys (acc, (ULift.up b, pend))
        (pmStepExpr (ULift.up false, 1))) ≤
        1 + ys.length * (13 * U) +
          ((if b then pend.natDegree else 0) + (ys.map Polynomial.natDegree).sum) * (8 * U) := by
    intro ys; induction ys with
    | nil =>
      intro acc b pend _
      rw [bitCostExpr_listFoldl, listFoldlCost_nil]
      simp only [List.foldl_nil, List.length_nil, add_zero, zero_mul, List.map_nil, List.sum_nil]
      exact ⟨le_rfl, Nat.le_add_right _ _⟩
    | cons p tl ih =>
      intro acc b pend hsum
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum ⊢
      have hsum' : (if b then pend.natDegree else 0) + p.natDegree +
          (tl.map Polynomial.natDegree).sum + 1 ≤ D := by
        dsimp [D] at hsum ⊢; omega
      have hstep := pmStepExpr_bitCost (F := F) mc acc b pend p
        (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right _ _)) hsum')
      rcases hstep with ⟨hsc, hlen1, hdeg1⟩
      set st1 := pmFold (acc, b, pend) p
      have hev1 : Computability.evalExpr F
          (pmStepExpr (ULift.up false, 1) (acc, (ULift.up b, pend)) p) =
          (st1.1, (ULift.up st1.2.1, st1.2.2)) := pmStepExpr_eval acc b pend p
      have hsum1 : (if st1.2.1 then st1.2.2.natDegree else 0) +
          (tl.map Polynomial.natDegree).sum + 1 ≤ D := by
        have h1 : (if st1.2.1 then st1.2.2.natDegree else 0) +
            (tl.map Polynomial.natDegree).sum + 1 ≤
            (if b then pend.natDegree else 0) + p.natDegree +
              (tl.map Polynomial.natDegree).sum + 1 :=
          Nat.succ_le_succ (Nat.add_le_add_right hdeg1 _)
        exact h1.trans hsum'
      obtain ⟨ih_l, ih_c⟩ := ih st1.1 st1.2.1 st1.2.2 hsum1
      refine ⟨by simpa [List.foldl_cons, st1] using ih_l.trans (by omega), ?_⟩
      rw [bitCostExpr_listFoldl, listFoldlCost_cons, hev1]
      rw [bitCostExpr_listFoldl] at ih_c
      have hsc' : Computability.bitCostExpr F mc
          (pmStepExpr (ULift.up false, 1) (acc, (ULift.up b, pend)) p) +
          (if st1.2.1 then st1.2.2.natDegree else 0) * (8 * U) ≤
          12 * U + ((if b then pend.natDegree else 0) + p.natDegree) * (8 * U) := hsc
      have hih_split : ((if st1.2.1 then st1.2.2.natDegree else 0) +
          (tl.map Polynomial.natDegree).sum) * (8 * U) =
          (if st1.2.1 then st1.2.2.natDegree else 0) * (8 * U) +
            (tl.map Polynomial.natDegree).sum * (8 * U) := by ring
      have hm1 : (tl.length + 1) * (13 * U) = tl.length * (13 * U) + 13 * U := by ring
      have hm2 : ((if b then pend.natDegree else 0) +
          (p.natDegree + (tl.map Polynomial.natDegree).sum)) * (8 * U) =
          ((if b then pend.natDegree else 0) + p.natDegree) * (8 * U) +
            (tl.map Polynomial.natDegree).sum * (8 * U) := by ring
      rw [hih_split] at ih_c
      rw [hm1, hm2]
      calc (1 + Computability.bitCostExpr F mc
            (pmStepExpr (ULift.up false, 1) (acc, (ULift.up b, pend)) p)) +
            Computability.listFoldlCost tl (st1.1, (ULift.up st1.2.1, st1.2.2))
              (fun acc x ↦ Computability.evalExpr F (pmStepExpr (ULift.up false, 1) acc x))
              (fun acc x ↦ Computability.bitCostExpr F mc (pmStepExpr (ULift.up false, 1) acc x))
          ≤ (1 + Computability.bitCostExpr F mc
              (pmStepExpr (ULift.up false, 1) (acc, (ULift.up b, pend)) p)) +
              (1 + tl.length * (13 * U) +
                ((if st1.2.1 then st1.2.2.natDegree else 0) * (8 * U) +
                  (tl.map Polynomial.natDegree).sum * (8 * U))) :=
            Nat.add_le_add_left ih_c _
        _ = 1 + (1 + tl.length * (13 * U)) +
              (Computability.bitCostExpr F mc
                (pmStepExpr (ULift.up false, 1) (acc, (ULift.up b, pend)) p) +
                (if st1.2.1 then st1.2.2.natDegree else 0) * (8 * U)) +
              (tl.map Polynomial.natDegree).sum * (8 * U) := by ring
        _ ≤ 1 + (1 + tl.length * (13 * U)) +
              (12 * U + ((if b then pend.natDegree else 0) + p.natDegree) * (8 * U)) +
              (tl.map Polynomial.natDegree).sum * (8 * U) :=
            Nat.add_le_add_right (Nat.add_le_add_left hsc' _) _
        _ ≤ 1 + (tl.length * (13 * U) + 13 * U) +
              (((if b then pend.natDegree else 0) + p.natDegree) * (8 * U) +
                (tl.map Polynomial.natDegree).sum * (8 * U)) := by omega
  obtain ⟨hlen_ev, hfc⟩ := hfold xs [] false 1 (by simp [D])
  simp only [List.length_nil, zero_add, Bool.false_eq_true, ↓reduceIte] at hlen_ev hfc
  set finExpr : Computability.AlgExpr (Computability.ValTy.Sem F)
      (.prod (.list .poly) (.prod .bool .poly)) :=
    Computability.AlgExpr.listFoldl (a := .poly) xs
      (([] : List F[X]), (ULift.up false, (1 : F[X])))
      (pmStepExpr (V := Computability.ValTy.Sem F) (ULift.up false, (1 : F[X])))
  have hfin_ev : Computability.evalExpr F finExpr =
      ((xs.foldl pmFold ([], false, 1)).1,
        (ULift.up (xs.foldl pmFold ([], false, 1)).2.1,
          (xs.foldl pmFold ([], false, 1)).2.2)) := by
    dsimp only [finExpr]
    clear hfc hlen_ev
    suffices ∀ (ys acc : List F[X]) (b : Bool) (pend : F[X]),
        Computability.evalExpr F (.listFoldl (a := .poly) ys (acc, (ULift.up b, pend))
          (pmStepExpr (ULift.up false, 1))) =
          ((ys.foldl pmFold (acc, b, pend)).1,
            (ULift.up (ys.foldl pmFold (acc, b, pend)).2.1,
              (ys.foldl pmFold (acc, b, pend)).2.2)) from this xs [] false 1
    intro ys; induction ys with
    | nil => intro _ _ _; rfl
    | cons y tl ih =>
      intro _ _ _
      rw [evalExpr_listFoldl, List.foldl_cons, pmStepExpr_eval, ← evalExpr_listFoldl]
      exact ih _ _ _
  rw [algProg_bitCost_eq, (toSem_list_poly xs).1]
  dsimp only [pairMulStepProg]
  rw [bitCostExpr_letBind, bitCostExpr_nil, evalExpr_nil,
    bitCostExpr_letBind, bitCostExpr_boolLit, evalExpr_boolLit,
    bitCostExpr_letBind, bitCostExpr_polyOne, evalExpr_polyOne,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind, show (Computability.AlgExpr.listFoldl xs ([], (ULift.up false, (1 : F[X])))
      (pmStepExpr (ULift.up false, 1))) = finExpr from rfl, hfin_ev]
  set r := xs.foldl pmFold ([], false, 1)
  rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_ite, evalExpr_ite, bitCostExpr_listReverse]
  simp only [hcard_q]
  have hfin_ite_cost : (if r.2.1 = true then
      Computability.bitCostExpr F mc (Computability.AlgExpr.cons (a := .poly) r.2.2 r.1)
      else Computability.bitCostExpr F mc (Computability.AlgExpr.var (t := .list .poly) r.1)) ≤
      1 := by
    cases r.2.1 <;> simp
  have hqU : qBits ≤ U :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) qBits).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (Computability.bitLen_pos D) 2))
  have hxs_DU : xs.length ≤ D * U :=
    (by omega : xs.length ≤ D).trans (Nat.le_mul_of_pos_right D hU_pos)
  have hq_DU : qBits ≤ D * U := hqU.trans (Nat.le_mul_of_pos_left U hD_pos)
  have hDU_pos : 1 ≤ D * U := Nat.mul_pos hD_pos hU_pos
  have h36 : 36 * D * (Computability.bitLen D) ^ 2 * qBits ^ 2 = 36 * (D * U) := by dsimp [U]; ring
  rw [h36]
  have hfc' : Computability.bitCostExpr F mc finExpr ≤
      1 + xs.length * (13 * U) + (xs.map Polynomial.natDegree).sum * (8 * U) := hfc
  have hfold_D : xs.length * (13 * U) + (xs.map Polynomial.natDegree).sum * (8 * U) ≤
      13 * (D * U) := by
    have h8_13 : (xs.map Polynomial.natDegree).sum * (8 * U) ≤
        (xs.map Polynomial.natDegree).sum * (13 * U) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right U (by omega))
    calc xs.length * (13 * U) + (xs.map Polynomial.natDegree).sum * (8 * U)
        ≤ xs.length * (13 * U) + (xs.map Polynomial.natDegree).sum * (13 * U) :=
          Nat.add_le_add_left h8_13 _
      _ = (xs.length + (xs.map Polynomial.natDegree).sum) * (13 * U) := by ring
      _ ≤ D * (13 * U) := Nat.mul_le_mul_right _ (by omega)
      _ = 13 * (D * U) := by ring
  have hlen_ev' : r.1.length ≤ xs.length := hlen_ev
  have hfin_len' : (if r.2.1 = true then
      Computability.evalExpr F (Computability.AlgExpr.cons (a := .poly) r.2.2 r.1)
      else Computability.evalExpr F (Computability.AlgExpr.var (t := .list .poly) r.1)).length ≤
      xs.length + 1 := by
    cases r.2.1 <;> simp [List.length_cons, hlen_ev', Nat.le_succ_of_le]
  have hfc_DU : Computability.bitCostExpr F mc finExpr ≤ 14 * (D * U) := by omega
  omega

/-- Balanced pairwise polynomial product program computing `xs.prod` in `O(log xs.length)` parallel
rounds. -/
def balancedProdProg : Computability.AlgProg.{u} (.list .poly) .poly where
  expr xs :=
    .letBind (.listLength xs) fun m ↦ .letBind (.natClog2 m) fun r ↦
    .letBind (.natIter r xs fun _ ys ↦ pairMulStepProg.expr ys) fun fin ↦
    .letBind .polyOne fun oneP ↦ .letBind (.natLit 0) fun z ↦ .listGetD fin z oneP

/-- Exact evaluation of `balancedProdProg`: `balancedProdProg.eval F xs = xs.prod`. -/
theorem balancedProdProg_eval {F : Type u} [Field F] (xs : List F[X]) :
    balancedProdProg.eval F xs = xs.prod := by
  have hprops : ∀ (k : ℕ) (ys : List F[X]),
      (Computability.natIterVal k ys (fun _ ↦ pairMulStep)).prod = ys.prod ∧
      (ys.length ≤ 2 ^ k → (Computability.natIterVal k ys (fun _ ↦ pairMulStep)).length ≤ 1) := by
    intro k; induction k with
    | zero => intro ys; exact ⟨rfl, fun h ↦ by simpa using h⟩
    | succ k ih =>
      intro ys
      obtain ⟨ihp, ihl⟩ := ih ys
      obtain ⟨sp, sl, _⟩ := pairMulStep_props (Computability.natIterVal k ys (fun _ ↦ pairMulStep))
      refine ⟨sp.trans ihp, fun hy ↦ ?_⟩
      by_cases hle1 : ys.length ≤ 1
      · have := ihl (hle1.trans Nat.one_le_two_pow); rw [natIterVal_succ, sl]; omega
      · have hcomm : ∀ (m : ℕ) (zs : List F[X]),
            Computability.natIterVal (m + 1) zs (fun _ ↦ pairMulStep) =
              Computability.natIterVal m (pairMulStep zs) (fun _ ↦ pairMulStep) := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m im => intro zs; rw [natIterVal_succ, im zs]; rfl
        have hlen1 : (pairMulStep ys).length ≤ 2 ^ k := by
          rw [(pairMulStep_props ys).2.1]
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
          omega
        rw [hcomm k ys]; exact (ih (pairMulStep ys)).2 hlen1
  have hlen_le : xs.length ≤ 2 ^ Nat.clog 2 xs.length :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  obtain ⟨hprod, hlen⟩ := hprops (Nat.clog 2 xs.length) xs
  have hfin_len := hlen hlen_le
  set fin := Computability.natIterVal (Nat.clog 2 xs.length) xs (fun _ ↦ pairMulStep)
  have hget : fin.getD 0 1 = fin.prod := by
    cases hfin : fin with
    | nil => simp
    | cons a tl =>
      rw [hfin] at hfin_len
      have : tl = [] := by
        refine List.eq_nil_of_length_eq_zero ?_
        simp only [List.length_cons] at hfin_len; omega
      subst this; simp
  have hev_step : ∀ ys : List F[X],
      Computability.evalExpr F (pairMulStepProg.expr ys) = pairMulStep ys := fun ys ↦ by
    have := evalExpr_prog pairMulStepProg (R := F) (β := List F[X]) ys
    rw [(toSem_list_poly ys).1, (toSem_list_poly _).1, pairMulStepProg_eval] at this; exact this
  rw [algProg_eval_eq, (toSem_list_poly xs).1, Computability.AlgType.toSem_poly, Equiv.refl_symm,
    Equiv.refl_apply]
  dsimp only [balancedProdProg]
  simp only [evalExpr_letBind, evalExpr_listLength, evalExpr_natClog2, evalExpr_natIter,
    evalExpr_polyOne, evalExpr_natLit, evalExpr_listGetD, hev_step]
  exact hget.trans hprod

/-- Quasi-linear bit-cost bound for `balancedProdProg`: `Õ(xs.length + ∑ p ∈ xs, p.natDegree)`
times `(bitLen |F|) ^ 2`. -/
theorem balancedProdProg_bitCost_le {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (xs : List F[X]) :
    balancedProdProg.bitCost F mc xs ≤
      75 * (xs.length + (xs.map Polynomial.natDegree).sum + 1) *
        (Computability.bitLen (xs.length + (xs.map Polynomial.natDegree).sum + 1)) ^ 3 *
        (Computability.bitLen (Fintype.card F)) ^ 2 := by
  set qBits := Computability.bitLen (Fintype.card F)
  have hcard_q : Computability.bitLen (Nat.card F) = qBits := by
    simp [qBits, Nat.card_eq_fintype_card]
  have hq_pos : 1 ≤ qBits := Computability.bitLen_pos _
  set D := xs.length + (xs.map Polynomial.natDegree).sum + 1
  set r := Nat.clog 2 xs.length
  have hr_le : r ≤ Computability.bitLen D :=
    (clog_two_le_bitLen xs.length).trans (Computability.bitLen_mono (by omega))
  set U := (Computability.bitLen D) ^ 2 * qBits ^ 2
  have hU_pos : 1 ≤ U := Nat.mul_pos (pow_pos (Computability.bitLen_pos D) 2) (pow_pos hq_pos 2)
  have hev_step : ∀ ys : List F[X],
      Computability.evalExpr F (pairMulStepProg.expr ys) = pairMulStep ys := fun ys ↦ by
    have := evalExpr_prog pairMulStepProg (R := F) (β := List F[X]) ys
    rw [(toSem_list_poly ys).1, (toSem_list_poly _).1, pairMulStepProg_eval] at this; exact this
  have hiter := Computability.natIter_invariant_and_bitCost_le F mc r (36 * D * U) xs
    (fun _ ys ↦ pairMulStepProg.expr ys)
    (fun _ ys ↦ ys.length ≤ xs.length ∧
      (ys.map Polynomial.natDegree).sum ≤ (xs.map Polynomial.natDegree).sum)
    ⟨le_rfl, le_rfl⟩
    (fun _ _ ys ⟨hyl, hyd⟩ ↦ by
      rw [hev_step ys]
      obtain ⟨_, hsl, hsd⟩ := pairMulStep_props ys
      refine ⟨⟨by omega, hsd.trans hyd⟩, ?_⟩
      have hbc := bitCostExpr_prog mc pairMulStepProg (R := F) ys
      rw [(toSem_list_poly ys).1] at hbc; rw [hbc]
      have hDy : ys.length + (ys.map Polynomial.natDegree).sum + 1 ≤ D := by omega
      have hle := (pairMulStepProg_bitCost_le mc ys).trans <|
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 36 hDy)
          (Nat.pow_le_pow_left (Computability.bitLen_mono hDy) 2))
      simpa [U, qBits, mul_assoc] using hle)
  rw [algProg_bitCost_eq, (toSem_list_poly xs).1]
  dsimp only [balancedProdProg]
  simp only [bitCostExpr_letBind, bitCostExpr_listLength, bitCostExpr_natClog2, bitCostExpr_natIter,
    bitCostExpr_polyOne, bitCostExpr_natLit, bitCostExpr_listGetD, evalExpr_listLength,
    evalExpr_natClog2, hcard_q, Computability.bitLen_zero]
  have hfio : Computability.fastIntOpCost xs.length xs.length ≤ 32 * D := by
    have := fastIntOpCost_le_linear xs.length xs.length; omega
  have hr_mul : r * (1 + 36 * D * U) ≤ 37 * D * Computability.bitLen D * U := by
    have hstep : 1 + 36 * D * U ≤ 37 * (D * U) := by
      have : 1 ≤ D * U := Nat.mul_pos (by omega) hU_pos
      rw [mul_assoc]; omega
    calc r * (1 + 36 * D * U) ≤ Computability.bitLen D * (37 * (D * U)) :=
          Nat.mul_le_mul hr_le hstep
      _ = 37 * D * Computability.bitLen D * U := by ring
  have hDU_pos : 1 ≤ D * Computability.bitLen D * U :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Computability.bitLen_pos D)) hU_pos
  have h75 : 75 * D * (Computability.bitLen D) ^ 3 * qBits ^ 2 =
      75 * (D * Computability.bitLen D * U) := by dsimp [U]; ring
  have h37 : 37 * D * Computability.bitLen D * U =
      37 * (D * Computability.bitLen D * U) := by ring
  have hD_le : D ≤ D * Computability.bitLen D * U := by
    calc D = D * 1 := by ring
      _ ≤ D * (Computability.bitLen D * U) :=
        Nat.mul_le_mul_left D (Nat.mul_pos (Computability.bitLen_pos D) hU_pos)
      _ = D * Computability.bitLen D * U := by ring
  have hq_le : qBits ≤ D * Computability.bitLen D * U :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) qBits).trans <|
      (Nat.le_mul_of_pos_left _ (pow_pos (Computability.bitLen_pos D) 2)).trans
        (Nat.le_mul_of_pos_left U (Nat.mul_pos (by omega) (Computability.bitLen_pos D)))
  rw [h75]; rw [h37] at hr_mul
  have hit_c := hiter.2
  have hD_U_le : 32 * D ≤ 32 * (D * Computability.bitLen D * U) := Nat.mul_le_mul_left 32 hD_le
  change 1 + (Computability.fastIntOpCost xs.length xs.length + (Computability.bitCostExpr F mc
    (.natIter (ULift.up r) xs fun _ ys ↦ pairMulStepProg.expr ys) + (qBits + (1 + 1)))) ≤ _
  omega

/-! ### Degree-Bucket Scattering and Leaf Grouping (`bucketGroupProg`) -/

private lemma list_getD_eq_getElem {α : Type*} (xs : List α) (d : α) {i : ℕ} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma list_getD_eq_default {α : Type*} (xs : List α) (d : α) {i : ℕ}
    (hi : xs.length ≤ i) : xs.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private lemma list_set_map_sum_add {α : Type*} (w : α → ℕ) (xs : List α) {j : ℕ}
    (hj : j < xs.length) (v : α) (δ : ℕ) (hδ : w v = w xs[j] + δ) :
    ((xs.set j v).map w).sum = (xs.map w).sum + δ := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a tl ih =>
    cases j with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons, List.getElem_cons_zero] at hδ ⊢
      omega
    | succ j =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ] at hδ ⊢
      rw [ih (by simp at hj; omega) hδ]; ring

private noncomputable def scatterStep {F : Type u} [Field F] (st : List (List F[X]) × ℕ)
    (p : F[X]) : List (List F[X]) × ℕ :=
  if Computability.propBool (p = 1) then (st.1, st.2 + 1)
  else (st.1.set st.2 (p :: st.1.getD st.2 []), st.2 + 1)

private noncomputable def scatterCand {F : Type u} [Field F] (buckets : List (List F[X]))
    (fs : List F[X]) : List (List F[X]) := (fs.foldl scatterStep (buckets, 0)).1

/-- Scatters each non-unit entry of each leaf factorization list in `leafDdfs` into its
degree-indexed bucket among `n` buckets. -/
noncomputable def scatterAll {F : Type u} [Field F] (n : ℕ)
    (leafDdfs : List (List F[X])) : List (List F[X]) :=
  leafDdfs.foldl scatterCand (List.replicate n [])

private lemma scatterStep_props {F : Type u} [Field F] (bks : List (List F[X])) (j : ℕ)
    (p : F[X]) (hj : j < bks.length) :
    let st' := scatterStep (bks, j) p
    st'.2 = j + 1 ∧ st'.1.length = bks.length ∧
      (∀ i < bks.length, (st'.1.getD i []).prod =
        (if i = j then p else 1) * (bks.getD i []).prod) ∧
      (st'.1.map List.length).sum =
        (bks.map List.length).sum + (if Computability.propBool (p = 1) then 0 else 1) ∧
      (st'.1.map (fun bk ↦ (bk.map Polynomial.natDegree).sum)).sum =
        (bks.map (fun bk ↦ (bk.map Polynomial.natDegree).sum)).sum + p.natDegree := by
  dsimp only [scatterStep]; cases hp : Computability.propBool (p = 1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hget : bks.getD j [] = bks[j] := list_getD_eq_getElem bks [] hj
    refine ⟨trivial, List.length_set, fun i hi ↦ ?_,
      list_set_map_sum_add List.length bks hj (p :: bks.getD j []) 1 (by rw [hget]; simp),
      list_set_map_sum_add (fun bk ↦ (bk.map Polynomial.natDegree).sum) bks hj
        (p :: bks.getD j []) p.natDegree (by rw [hget]; simp [Nat.add_comm])⟩
    by_cases hij : i = j
    · subst hij; rw [list_getD_eq_getElem _ [] (by simp [hi]), List.getElem_set_self, hget]; simp
    · rw [list_getD_eq_getElem _ [] (by simp [hi]), list_getD_eq_getElem _ [] hi,
        List.getElem_set_ne (Ne.symm hij)]; simp [hij]
  · obtain rfl : p = 1 := (Computability.propBool_eq_true_iff _).mp hp
    simp only [↓reduceIte]
    exact ⟨trivial, trivial, fun i _ ↦ by split_ifs <;> simp, by simp, by simp⟩

private lemma scatterCand_props {F : Type u} [Field F] {bks : List (List F[X])}
    {fs : List F[X]} (hlen : fs.length ≤ bks.length) :
    (scatterCand bks fs).length = bks.length ∧
      (∀ i < bks.length, ((scatterCand bks fs).getD i []).prod =
        fs.getD i 1 * (bks.getD i []).prod) ∧
      ((scatterCand bks fs).map List.length).sum ≤ (bks.map List.length).sum + fs.length ∧
      ((scatterCand bks fs).map (fun bk ↦ (bk.map Polynomial.natDegree).sum)).sum =
        (bks.map (fun bk ↦ (bk.map Polynomial.natDegree).sum)).sum +
          (fs.map Polynomial.natDegree).sum := by
  have hgen : ∀ (ys : List F[X]) (cur : List (List F[X])) (j : ℕ), j + ys.length ≤ cur.length →
      let r := ys.foldl scatterStep (cur, j)
      r.1.length = cur.length ∧
        (∀ i < cur.length, (r.1.getD i []).prod =
          (if j ≤ i then ys.getD (i - j) 1 else 1) * (cur.getD i []).prod) ∧
        (r.1.map List.length).sum ≤ (cur.map List.length).sum + ys.length ∧
        (r.1.map (fun bk ↦ (bk.map Polynomial.natDegree).sum)).sum =
          (cur.map (fun bk ↦ (bk.map Polynomial.natDegree).sum)).sum +
            (ys.map Polynomial.natDegree).sum := by
    intro ys; induction ys with
    | nil => intro cur j _; exact ⟨rfl, fun i _ ↦ by split_ifs <;> simp, by simp, by simp⟩
    | cons p tl ih =>
      intro cur j hj; simp only [List.length_cons] at hj
      obtain ⟨hs_idx, hs_len, hs_prod, hs_cnt, hs_deg⟩ := scatterStep_props cur j p (by omega)
      set st1 := scatterStep (cur, j) p
      obtain ⟨ih_len, ih_prod, ih_cnt, ih_deg⟩ := ih st1.1 (j + 1) (by rw [hs_len]; omega)
      rw [List.foldl_cons, show scatterStep (cur, j) p = st1 from rfl,
        show st1 = (st1.1, j + 1) from Prod.ext rfl hs_idx]
      refine ⟨ih_len.trans hs_len, fun i hi ↦ ?_, ?_, ?_⟩
      · rw [ih_prod i (hs_len ▸ hi), hs_prod i hi]
        by_cases hij : i < j
        · simp [show ¬ j + 1 ≤ i by omega, show i ≠ j by omega, show ¬ j ≤ i by omega]
        · by_cases heq : i = j
          · subst heq; simp
          · simp [show j + 1 ≤ i by omega, heq, show j ≤ i by omega,
              show i - j = (i - (j + 1)) + 1 by omega]
      · simp only [List.length_cons]
        have : (if Computability.propBool (p = 1) then 0 else 1) ≤ 1 := by split_ifs <;> decide
        omega
      · simp only [List.map_cons, List.sum_cons]; omega
  simpa [scatterCand] using hgen fs bks 0 (by simpa using hlen)

lemma scatterAll_props {F : Type u} [Field F] (n : ℕ) :
    ∀ leafDdfs : List (List F[X]), (∀ fs ∈ leafDdfs, fs.length ≤ n) →
      (scatterAll n leafDdfs).length = n ∧
      (∀ i < n, ((scatterAll n leafDdfs).getD i []).prod =
        (leafDdfs.map (fun fs ↦ fs.getD i 1)).prod) ∧
      ((scatterAll n leafDdfs).map List.length).sum ≤ (leafDdfs.map List.length).sum ∧
      ((scatterAll n leafDdfs).map (fun bk ↦ (bk.map Polynomial.natDegree).sum)).sum =
        (leafDdfs.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum := by
  have hgen : ∀ (xss : List (List F[X])) (bks : List (List F[X])),
      bks.length = n → (∀ fs ∈ xss, fs.length ≤ n) →
      (xss.foldl scatterCand bks).length = n ∧
      (∀ i < n, ((xss.foldl scatterCand bks).getD i []).prod =
        (bks.getD i []).prod * (xss.map (fun fs ↦ fs.getD i 1)).prod) ∧
      ((xss.foldl scatterCand bks).map List.length).sum ≤
        (bks.map List.length).sum + (xss.map List.length).sum ∧
      ((xss.foldl scatterCand bks).map (fun bk ↦ (bk.map Polynomial.natDegree).sum)).sum =
        (bks.map (fun bk ↦ (bk.map Polynomial.natDegree).sum)).sum +
          (xss.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum := by
    intro xss; induction xss with
    | nil => intro bks hbl _; exact ⟨hbl, fun i _ ↦ by simp, by simp, by simp⟩
    | cons fs tl ih =>
      intro bks hbl hfs
      obtain ⟨sc_l, sc_p, sc_c, sc_d⟩ := scatterCand_props (hbl ▸ hfs fs List.mem_cons_self)
      obtain ⟨ih_l, ih_p, ih_c, ih_d⟩ := ih (scatterCand bks fs) (sc_l.trans hbl)
        (fun gs hgs ↦ hfs gs (List.mem_cons_of_mem _ hgs))
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, List.sum_cons]
      refine ⟨ih_l, fun i hi ↦ ?_, by omega, by omega⟩
      rw [ih_p i hi, sc_p i (hbl ▸ hi)]; ring
  intro leafDdfs hfs
  obtain ⟨hl, hp, hc, hd⟩ := hgen leafDdfs (List.replicate n []) (by simp) hfs
  refine ⟨hl, fun i hi ↦ ?_, by simpa [scatterAll] using hc, by simpa [scatterAll] using hd⟩
  have hrep : ((List.replicate n ([] : List F[X])).getD i []).prod = 1 := by
    rw [list_getD_eq_getElem _ [] (by simp [hi])]; simp
  have hp' := hp i hi
  rw [hrep, one_mul] at hp'
  exact hp'

private def scatterInStepExpr {V : Computability.ValTy → Type u}
    (oneP : V .poly) (empP : V (.list .poly)) (oneN : V .nat)
    (st : V (.prod (.list (.list .poly)) .nat)) (p : V .poly) :
    Computability.AlgExpr V (.prod (.list (.list .poly)) .nat) :=
  .letBind (.fst st) fun curBks ↦ .letBind (.snd st) fun j ↦
  .letBind (.polyEq p oneP) fun isOne ↦ .letBind (.natAdd j oneN) fun j1 ↦
  .ite isOne (.pair curBks j1)
    (.letBind (.listGetD curBks j empP) fun bk ↦ .letBind (.cons p bk) fun bk' ↦
     .letBind (.listSet curBks j bk') fun nextBks ↦ .pair nextBks j1)

/-- Structured program scattering non-unit leaf DDF entries into degree buckets and merging each
bucket via `balancedProdProg`. -/
def bucketGroupProg :
    Computability.AlgProg.{u} (.prod (.list (.list .poly)) .nat) (.list .poly) where
  expr inp :=
    .letBind (.fst inp) fun leafDdfs ↦ .letBind (.snd inp) fun n ↦
    .letBind .nil fun empP ↦ .letBind (.listReplicate n empP) fun initBks ↦
    .letBind .polyOne fun oneP ↦ .letBind (.natLit 0) fun zN ↦ .letBind (.natLit 1) fun oneN ↦
    .letBind (.listFoldl leafDdfs initBks fun bks fs ↦
      .letBind (.pair bks zN) fun initSt ↦
      .letBind (.listFoldl fs initSt (scatterInStepExpr oneP empP oneN)) fun finSt ↦
      .fst finSt) fun allBks ↦
    .letBind (.listFoldl allBks empP fun acc bk ↦
      .letBind (balancedProdProg.expr bk) fun pr ↦ .cons pr acc) fun revOut ↦
    .listReverse revOut

/-- Evaluation and `Õ(n) * (bitLen |F|) ^ 2` dynamic bit-cost bound for `bucketGroupProg` whenever
total leaf-list entries and degrees are bounded by `n`. -/
theorem bucketGroupProg_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (leafDdfs : List (List F[X])) {n : ℕ} (hn : 1 ≤ n)
    (hCount : leafDdfs.length ≤ n) (hLen : (leafDdfs.map List.length).sum ≤ n)
    (hDeg : (leafDdfs.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum ≤ n) :
    bucketGroupProg.eval F (leafDdfs, n) = (scatterAll n leafDdfs).map List.prod ∧
      bucketGroupProg.bitCost F mc (leafDdfs, n) ≤
        2050 * n * (Computability.bitLen (2 * n + 1)) ^ 3 *
          (Computability.bitLen (Fintype.card F)) ^ 2 := by
  set qBits := Computability.bitLen (Fintype.card F)
  have hcard_q : Computability.bitLen (Nat.card F) = qBits := by
    simp [qBits, Nat.card_eq_fintype_card]
  have hq_pos : 1 ≤ qBits := Computability.bitLen_pos _
  have hfs_le_n : ∀ fs ∈ leafDdfs, fs.length ≤ n := fun fs hfs ↦
    (List.le_sum_of_mem (List.mem_map_of_mem hfs)).trans hLen
  let inStep : Computability.ValTy.Sem F (.prod (.list (.list .poly)) .nat) → F[X] →
      Computability.AlgExpr (Computability.ValTy.Sem F)
        (.prod (.list (.list .poly)) .nat) :=
    scatterInStepExpr (1 : F[X]) ([] : List F[X]) (ULift.up 1)
  let outStep : Computability.ValTy.Sem F (.list (.list .poly)) → List F[X] →
      Computability.AlgExpr (Computability.ValTy.Sem F) (.list (.list .poly)) := fun bks fs ↦
    .letBind (.pair bks (ULift.up 0)) fun initSt ↦
    .letBind (.listFoldl (a := .poly) fs initSt inStep) fun finSt ↦ .fst finSt
  set bN := Computability.bitLen (2 * n + 1)
  have hbN_pos : 1 ≤ bN := Computability.bitLen_pos _
  set Z := bN ^ 3 * qBits ^ 2
  have hZ_pos : 1 ≤ Z := Nat.mul_pos (pow_pos hbN_pos 3) (pow_pos hq_pos 2)
  have hin_fold : ∀ (ys : List F[X]) (bks : List (List F[X])) (j : ℕ), j + ys.length ≤ n →
      Computability.evalExpr F (.listFoldl (a := .poly) ys (bks, ULift.up j) inStep) =
        ((ys.foldl scatterStep (bks, j)).1, ULift.up (ys.foldl scatterStep (bks, j)).2) ∧
      Computability.bitCostExpr F mc (.listFoldl (a := .poly) ys (bks, ULift.up j) inStep) ≤
        1 + (ys.length + (ys.map Polynomial.natDegree).sum) * (12 * Z) := by
    intro ys; induction ys with
    | nil => intro bks j _; exact ⟨rfl, by rw [bitCostExpr_listFoldl, listFoldlCost_nil]; simp⟩
    | cons p tl ih =>
      intro bks j hj; simp only [List.length_cons, List.map_cons, List.sum_cons] at hj ⊢
      have hst_ev : Computability.evalExpr F (inStep (bks, ULift.up j) p) =
          ((scatterStep (bks, j) p).1, ULift.up (scatterStep (bks, j) p).2) := by
        dsimp only [inStep, scatterInStepExpr, scatterStep]
        simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_polyEq, evalExpr_natAdd,
          evalExpr_ite]
        cases Computability.propBool (p = 1) <;> rfl
      have hj_idx : (scatterStep (bks, j) p).2 = j + 1 := by
        dsimp [scatterStep]; split_ifs <;> rfl
      obtain ⟨ih_ev, ih_c⟩ := ih (scatterStep (bks, j) p).1 (j + 1) (by omega)
      rw [← hj_idx] at ih_ev ih_c
      rw [evalExpr_listFoldl, List.foldl_cons, hst_ev, ← evalExpr_listFoldl]
      refine ⟨ih_ev, ?_⟩
      rw [bitCostExpr_listFoldl, listFoldlCost_cons, hst_ev]
      rw [bitCostExpr_listFoldl] at ih_c
      have hbj : Computability.bitLen j ≤ bN := Computability.bitLen_mono (by omega)
      have hbZ : bN ≤ Z := (Nat.le_self_pow (by decide : 3 ≠ 0) bN).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hq_pos 2))
      have hqZ : qBits ≤ Z := (Nat.le_self_pow (by decide : 2 ≠ 0) qBits).trans
        (Nat.le_mul_of_pos_left _ (pow_pos hbN_pos 3))
      have hpq : (p.natDegree + 1) * qBits ≤ (p.natDegree + 1) * Z := Nat.mul_le_mul_left _ hqZ
      have hsc : Computability.bitCostExpr F mc (inStep (bks, ULift.up j) p) ≤
          10 * Z + p.natDegree * Z := by
        dsimp only [inStep, scatterInStepExpr]
        simp only [evalExpr_fst, evalExpr_snd, evalExpr_polyEq, evalExpr_natAdd,
          bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_polyEq,
          bitCostExpr_natAdd, bitCostExpr_ite, hcard_q, Computability.bitLen_one,
          show Computability.degSize (1 : F[X]) = 1 by simp [Computability.degSize_def],
          show max (Computability.degSize p) 1 = p.natDegree + 1 by
            rw [max_eq_left (Computability.degSize_pos p), Computability.degSize_def]]
        have : (p.natDegree + 1) * Z = p.natDegree * Z + Z := by ring
        cases Computability.propBool (p = 1) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, bitCostExpr_listGetD, bitCostExpr_cons,
            bitCostExpr_listSet, bitCostExpr_pair, evalExpr_listGetD, evalExpr_cons,
            evalExpr_listSet] <;> omega
      rw [show (tl.length + 1 + (p.natDegree + (tl.map Polynomial.natDegree).sum)) * (12 * Z) =
          (tl.length + (tl.map Polynomial.natDegree).sum) * (12 * Z) + 12 * Z +
            12 * (p.natDegree * Z) by ring]; omega
  have hout_fold : ∀ (xss bks : List (List F[X])), (∀ fs ∈ xss, fs.length ≤ n) →
      Computability.evalExpr F (.listFoldl (a := .list .poly) xss bks outStep) =
        xss.foldl scatterCand bks ∧
      Computability.bitCostExpr F mc (.listFoldl (a := .list .poly) xss bks outStep) ≤
        1 + xss.length * 4 + ((xss.map List.length).sum +
          (xss.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum) * (12 * Z) := by
    intro xss; induction xss with
    | nil => intro bks _; exact ⟨rfl, by rw [bitCostExpr_listFoldl, listFoldlCost_nil]; simp⟩
    | cons fs tl ih =>
      intro bks hfs
      obtain ⟨in_ev, in_c⟩ := hin_fold fs bks 0 (by simpa using hfs fs List.mem_cons_self)
      have hos_ev : Computability.evalExpr F (outStep bks fs) = scatterCand bks fs := by
        dsimp only [outStep]; rw [evalExpr_letBind, evalExpr_pair, evalExpr_letBind, in_ev]; rfl
      have hos_c : Computability.bitCostExpr F mc (outStep bks fs) =
          2 + Computability.bitCostExpr F mc
            (.listFoldl (a := .poly) fs (bks, ULift.up 0) inStep) := by
        dsimp only [outStep]
        rw [bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair, bitCostExpr_letBind, in_ev,
          bitCostExpr_fst]; omega
      obtain ⟨ih_ev, ih_c⟩ := ih (scatterCand bks fs)
        (fun gs hgs ↦ hfs gs (List.mem_cons_of_mem _ hgs))
      rw [evalExpr_listFoldl, List.foldl_cons, hos_ev, ← evalExpr_listFoldl]
      refine ⟨ih_ev, ?_⟩
      rw [bitCostExpr_listFoldl, listFoldlCost_cons, hos_ev, hos_c]
      rw [bitCostExpr_listFoldl] at ih_c
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      rw [show (fs.length + (tl.map List.length).sum + ((fs.map Polynomial.natDegree).sum +
          (tl.map (fun gs ↦ (gs.map Polynomial.natDegree).sum)).sum)) * (12 * Z) =
          (fs.length + (fs.map Polynomial.natDegree).sum) * (12 * Z) + ((tl.map List.length).sum +
          (tl.map (fun gs ↦ (gs.map Polynomial.natDegree).sum)).sum) * (12 * Z) by ring]; omega
  obtain ⟨hscat_ev, hscat_c⟩ := hout_fold leafDdfs (List.replicate n []) hfs_le_n
  rw [show leafDdfs.foldl scatterCand (List.replicate n []) = scatterAll n leafDdfs from rfl]
    at hscat_ev
  obtain ⟨hall_len, _, hall_cnt, hall_deg⟩ := scatterAll_props n leafDdfs hfs_le_n
  let prodStep : Computability.ValTy.Sem F (.list .poly) →
      Computability.ValTy.Sem F (.list .poly) →
      Computability.AlgExpr (Computability.ValTy.Sem F) (.list .poly) := fun acc bk ↦
    .letBind (balancedProdProg.expr bk) fun pr ↦ .cons pr acc
  have hprod_fold : ∀ (bks : List (List F[X])) (Top : ℕ) (acc : List F[X]),
      bks.length + (bks.map List.length).sum +
        (bks.map (fun bk ↦ (bk.map Polynomial.natDegree).sum)).sum + 1 ≤ Top →
      Computability.evalExpr F (.listFoldl (a := .list .poly) (s := .list .poly) bks acc prodStep) =
        (bks.map List.prod).reverse ++ acc ∧
      Computability.bitCostExpr F mc
        (.listFoldl (a := .list .poly) (s := .list .poly) bks acc prodStep) ≤
        1 + (bks.length + (bks.map List.length).sum +
          (bks.map (fun bk ↦ (bk.map Polynomial.natDegree).sum)).sum) *
          (77 * (Computability.bitLen Top) ^ 3 * qBits ^ 2) := by
    intro ys Top
    set U := (Computability.bitLen Top) ^ 3 * qBits ^ 2
    have hU_pos : 1 ≤ U := Nat.mul_pos (pow_pos (Computability.bitLen_pos Top) 3) (pow_pos hq_pos 2)
    induction ys with
    | nil => intro acc _; exact ⟨by simp, by rw [bitCostExpr_listFoldl, listFoldlCost_nil]; simp⟩
    | cons bk tl ih =>
      intro acc htop; simp only [List.length_cons, List.map_cons, List.sum_cons] at htop ⊢
      have hbp_ev := evalExpr_prog balancedProdProg (R := F) (β := F[X]) bk
      have hbp_c := bitCostExpr_prog mc balancedProdProg (R := F) bk
      rw [(toSem_list_poly bk).1, Computability.AlgType.toSem_poly, Equiv.refl_apply,
        balancedProdProg_eval] at hbp_ev
      rw [(toSem_list_poly bk).1] at hbp_c
      have hps_ev : Computability.evalExpr F (prodStep acc bk) = bk.prod :: acc := by
        dsimp only [prodStep]; rw [evalExpr_letBind, hbp_ev, evalExpr_cons]
      have hps_c : Computability.bitCostExpr F mc (prodStep acc bk) ≤
          1 + 75 * (1 + bk.length + (bk.map Polynomial.natDegree).sum) * U := by
        dsimp only [prodStep]; rw [bitCostExpr_letBind, hbp_c, bitCostExpr_cons]
        have hb3 : (Computability.bitLen (bk.length + (bk.map Polynomial.natDegree).sum + 1)) ^ 3 ≤
            (Computability.bitLen Top) ^ 3 :=
          Nat.pow_le_pow_left (Computability.bitLen_mono (by omega)) 3
        have hbc' : Computability.AlgProg.bitCost F mc balancedProdProg bk ≤
            75 * (1 + bk.length + (bk.map Polynomial.natDegree).sum) * U := by
          refine (balancedProdProg_bitCost_le mc bk).trans ?_
          rw [show 75 * (bk.length + (bk.map Polynomial.natDegree).sum + 1) *
              (Computability.bitLen (bk.length + (bk.map Polynomial.natDegree).sum + 1)) ^ 3 *
              (Computability.bitLen (Fintype.card F)) ^ 2 =
              75 * (1 + bk.length + (bk.map Polynomial.natDegree).sum) *
              ((Computability.bitLen (bk.length + (bk.map Polynomial.natDegree).sum + 1)) ^ 3 *
                qBits ^ 2) by dsimp [qBits]; ring]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb3)
        omega
      obtain ⟨ih_ev, ih_c⟩ := ih (bk.prod :: acc) (by omega)
      rw [evalExpr_listFoldl, List.foldl_cons, hps_ev, ← evalExpr_listFoldl]
      refine ⟨by rw [ih_ev]; simp [List.append_assoc], ?_⟩
      rw [bitCostExpr_listFoldl, listFoldlCost_cons, hps_ev]; rw [bitCostExpr_listFoldl] at ih_c
      set Kb := 1 + bk.length + (bk.map Polynomial.natDegree).sum
      have hKb_pos : 1 ≤ Kb := by dsimp [Kb]; omega
      have hstep_ub : 1 + Computability.bitCostExpr F mc (prodStep acc bk) ≤ Kb * (77 * U) := by
        have h2 : 2 ≤ Kb * (2 * U) := by nlinarith
        rw [show 75 * Kb * U = Kb * (75 * U) by ring] at hps_c; nlinarith
      rw [show 77 * (Computability.bitLen Top) ^ 3 * qBits ^ 2 = 77 * U by dsimp [U]; ring]
        at ih_c ⊢
      rw [show (tl.length + 1 + (bk.length + (tl.map List.length).sum) +
          ((bk.map Polynomial.natDegree).sum +
            (tl.map (fun b ↦ (b.map Polynomial.natDegree).sum)).sum)) * (77 * U) =
          Kb * (77 * U) + (tl.length + (tl.map List.length).sum +
            (tl.map (fun b ↦ (b.map Polynomial.natDegree).sum)).sum) * (77 * U) by
          dsimp [Kb]; ring]; omega
  set S_tot := (scatterAll n leafDdfs).length + ((scatterAll n leafDdfs).map List.length).sum +
    ((scatterAll n leafDdfs).map (fun bk ↦ (bk.map Polynomial.natDegree).sum)).sum
  obtain ⟨hp_ev, hp_c⟩ := hprod_fold (scatterAll n leafDdfs) (S_tot + 1) [] le_rfl
  simp only [List.append_nil] at hp_ev
  refine ⟨?_, ?_⟩
  · rw [algProg_eval_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
      (toSem_list_list_poly leafDdfs).1, Computability.AlgType.toSem_nat, (toSem_list_poly _).2]
    dsimp only [bucketGroupProg]
    rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
      evalExpr_letBind, evalExpr_nil, evalExpr_letBind, evalExpr_listReplicate,
      evalExpr_letBind, evalExpr_polyOne, evalExpr_letBind, evalExpr_natLit,
      evalExpr_letBind, evalExpr_natLit]
    simp only [show (Equiv.ulift.symm n : ULift.{u} ℕ).down = n from rfl]
    rw [evalExpr_letBind, show Computability.AlgExpr.listFoldl leafDdfs (List.replicate n [])
        (fun bks fs ↦ .letBind (.pair bks (ULift.up 0)) fun initSt ↦
          .letBind (.listFoldl fs initSt (scatterInStepExpr 1 [] (ULift.up 1))) fun finSt ↦
          .fst finSt) = .listFoldl (a := .list .poly) leafDdfs (List.replicate n []) outStep
      from rfl, hscat_ev, evalExpr_letBind,
      show Computability.AlgExpr.listFoldl (scatterAll n leafDdfs) []
        (fun acc bk ↦ .letBind (balancedProdProg.expr bk) fun pr ↦ .cons pr acc) =
        .listFoldl (a := .list .poly) (s := .list .poly) (scatterAll n leafDdfs) [] prodStep
      from rfl, hp_ev, evalExpr_listReverse, List.reverse_reverse]
  · rw [algProg_bitCost_eq, Computability.AlgType.toSem_prod, Equiv.prodCongr_apply, Prod.map_apply,
      (toSem_list_list_poly leafDdfs).1, Computability.AlgType.toSem_nat]
    dsimp only [bucketGroupProg]
    rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
      bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
      bitCostExpr_letBind, bitCostExpr_nil, evalExpr_nil,
      bitCostExpr_letBind, bitCostExpr_listReplicate, evalExpr_listReplicate,
      bitCostExpr_letBind, bitCostExpr_polyOne, evalExpr_polyOne,
      bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
      bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit]
    simp only [hcard_q, Computability.bitLen_zero, Computability.bitLen_one,
      show (Equiv.ulift.symm n : ULift.{u} ℕ).down = n from rfl]
    rw [bitCostExpr_letBind,
      show Computability.AlgExpr.listFoldl leafDdfs (List.replicate n [])
        (fun bks fs ↦ .letBind (.pair bks (ULift.up 0)) fun initSt ↦
          .letBind (.listFoldl fs initSt (scatterInStepExpr 1 [] (ULift.up 1))) fun finSt ↦
          .fst finSt) = .listFoldl (a := .list .poly) leafDdfs (List.replicate n []) outStep
      from rfl, hscat_ev, bitCostExpr_letBind,
      show Computability.AlgExpr.listFoldl (scatterAll n leafDdfs) []
        (fun acc bk ↦ .letBind (balancedProdProg.expr bk) fun pr ↦ .cons pr acc) =
        .listFoldl (a := .list .poly) (s := .list .poly) (scatterAll n leafDdfs) [] prodStep
      from rfl, hp_ev, bitCostExpr_listReverse, List.length_reverse, List.length_map, hall_len]
    have hS_le : S_tot ≤ 3 * n := by dsimp [S_tot]; omega
    have hb_top : Computability.bitLen (S_tot + 1) ≤ 2 * bN :=
      (Computability.bitLen_mono (by omega : S_tot + 1 ≤ 2 * (2 * n + 1))).trans
        (bitLen_two_mul_le (2 * n + 1))
    have h77_ub : S_tot * (77 * (Computability.bitLen (S_tot + 1)) ^ 3 * qBits ^ 2) ≤
        1848 * (n * Z) := by
      have hb3 : (Computability.bitLen (S_tot + 1)) ^ 3 ≤ 8 * bN ^ 3 :=
        (Nat.pow_le_pow_left hb_top 3).trans (by ring_nf; exact le_rfl)
      exact (Nat.mul_le_mul hS_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 77 hb3))).trans
        (by dsimp [Z]; ring_nf; exact le_rfl)
    have hscat_ub : ((leafDdfs.map List.length).sum +
        (leafDdfs.map (fun fs ↦ (fs.map Polynomial.natDegree).sum)).sum) * (12 * Z) ≤
        24 * (n * Z) :=
      (Nat.mul_le_mul_right _ (by omega : _ ≤ 2 * n)).trans (by ring_nf; exact le_rfl)
    have hS_eq : (scatterAll n leafDdfs).length + ((scatterAll n leafDdfs).map List.length).sum +
        ((scatterAll n leafDdfs).map (fun bk ↦ (bk.map Polynomial.natDegree).sum)).sum = S_tot := by
      rfl
    rw [hS_eq] at hp_c
    have hnZ : n ≤ n * Z := Nat.le_mul_of_pos_right n hZ_pos
    have hq_nZ : qBits ≤ n * Z :=
      (Nat.le_self_pow (by decide) _).trans <|
        (Nat.le_mul_of_pos_left _ (pow_pos hbN_pos 3)).trans (Nat.le_mul_of_pos_left Z hn)
    have hnZ_pos : 1 ≤ n * Z := Nat.mul_pos hn hZ_pos
    rw [show 2050 * n * bN ^ 3 * qBits ^ 2 = 2050 * (n * Z) by dsimp [Z]; ring]; omega

/-- Correctness of bucket-scattering DDF assembly: scattering and multiplying the individual
distinct-degree factorizations of monic leaves whose product is squarefree `f` yields
`distinctDegreeFactors f`. -/
theorem bucketGroup_scatter_ddf {F : Type u} [Field F] {f : F[X]}
    (hf_sq : Squarefree f) {leaves : List F[X]} (hmon : ∀ h ∈ leaves, h.Monic)
    (hprod : leaves.prod = f) :
    (scatterAll f.natDegree (leaves.map distinctDegreeFactors)).map List.prod =
      distinctDegreeFactors f := by
  have hfs_le : ∀ fs ∈ leaves.map distinctDegreeFactors, fs.length ≤ f.natDegree := by
    intro fs hfs; obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hfs
    rw [length_distinctDegreeFactors]
    have hd := (natDegree_list_prod_of_monic hmon).2
    rw [hprod] at hd; exact (List.le_sum_of_mem (List.mem_map_of_mem hh)).trans hd.symm.le
  obtain ⟨hall_len, hall_prod, _, _⟩ := scatterAll_props f.natDegree
    (leaves.map distinctDegreeFactors) hfs_le
  refine List.ext_getElem (by rw [List.length_map, hall_len, length_distinctDegreeFactors])
    fun i hi1 hi2 ↦ ?_
  have hi_deg : i < f.natDegree := by rwa [List.length_map, hall_len] at hi1
  have hget_sc : (scatterAll f.natDegree (leaves.map distinctDegreeFactors))[i]'
      (by rwa [hall_len]) =
      (scatterAll f.natDegree (leaves.map distinctDegreeFactors)).getD i [] :=
    (list_getD_eq_getElem _ [] (by rwa [hall_len])).symm
  rw [List.getElem_map, hget_sc, hall_prod i hi_deg, getElem_distinctDegreeFactors f i hi2,
    ← hprod, distinctDegreeFactor_list_prod hmon (hprod ▸ hf_sq) (i + 1)]
  congr 1; rw [List.map_map]
  refine List.map_congr_left fun h hh ↦ ?_
  by_cases hlt : i < h.natDegree
  · have hlt_len : i < (distinctDegreeFactors h).length := by rwa [length_distinctDegreeFactors]
    rw [Function.comp_apply, list_getD_eq_getElem _ 1 hlt_len,
      getElem_distinctDegreeFactors h i hlt_len]
  · rw [Function.comp_apply, list_getD_eq_default _ 1 (by simp; omega),
      distinctDegreeFactor_eq_one_of_natDegree_lt (hmon h hh).ne_zero (by omega)]

end Papers.arxiv_2511_10851
