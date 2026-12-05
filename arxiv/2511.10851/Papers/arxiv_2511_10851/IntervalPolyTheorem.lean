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

public import Papers.arxiv_2511_10851.BSGSInterval

/-!
# Combined Interval Polynomial Program and Theorem 4.4

This module completes Section 4.1 (`distinct_degree_factor.tex` lines 234–243, Theorem 4.4) of
Chris Umans and Siki Wang, `arXiv:2511.10851`, proved under standard Lean axioms:

* `Papers.arxiv_2511_10851.intervalPolyProg`,
  `Papers.arxiv_2511_10851.intervalPolyProg_eval`,
  `Papers.arxiv_2511_10851.intervalPolyProg_bitCost_quasiLinear_strongDivisorPair`,
  `Papers.arxiv_2511_10851.intervalPolyProg_bitCost_ku_strongDivisorPair`,
  `Papers.arxiv_2511_10851.interval_polynomials_of_strongDivisorConjecture`: combined GAP
  preprocessing and baby-steps–giant-steps interval polynomial program realizing Property 2 of
  Theorem 2.1 under both `Computability.quasiLinearMcCost` and
  `Computability.kuMcCost`.
-/

public section

namespace Papers.arxiv_2511_10851

open PaperLib Polynomial
open scoped BigOperators

universe u

section IntervalPolyTheorem

private lemma toSem_list_poly {F : Type u} [Semiring F] (xs : List F[X]) :
    Computability.AlgType.toSem (R := F) (t := .list .poly) xs = xs ∧
    (Computability.AlgType.toSem (R := F) (t := .list .poly)).symm xs = xs := by
  simp [Computability.AlgType.toSem_list]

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

private lemma bitLen_le_self_add_one (n : ℕ) : Computability.bitLen n ≤ n + 1 := by
  rw [Computability.bitLen_def]
  exact Nat.add_le_add_right (Nat.log_le_self 2 n) 1


private def polyGapCodeExpr {V : Computability.ValTy → Type u} :
    List (ℕ × (ℕ × ℕ)) → Computability.AlgExpr V (.list (.prod .nat (.prod .nat .nat)))
  | [] => .nil
  | (a, (b, d)) :: tl =>
    .letBind (.natLit a) fun aV ↦
    .letBind (.natLit b) fun bV ↦
    .letBind (.natLit d) fun dV ↦
    .letBind (.pair bV dV) fun bdV ↦
    .letBind (.pair aV bdV) fun itemV ↦
    .letBind (polyGapCodeExpr tl) fun tlV ↦
    .cons itemV tlV

private lemma polyGapCodeExpr_spec {R : Type u} [Field R] (mc : ℕ → ℕ → ℕ)
    (xs : List (ℕ × (ℕ × ℕ))) {K : ℕ}
    (hK : ∀ x ∈ xs, x.1 ≤ K ∧ x.2.1 ≤ K ∧ x.2.2 ≤ K) :
    Computability.evalExpr R (polyGapCodeExpr xs) =
        (xs.map fun x ↦ (ULift.up x.1, (ULift.up x.2.1, ULift.up x.2.2))) ∧
      Computability.bitCostExpr R mc (polyGapCodeExpr xs) ≤
        1 + 6 * xs.length * Computability.bitLen K := by
  induction xs with
  | nil =>
    exact ⟨rfl, by simp [polyGapCodeExpr]⟩
  | cons x tl ih =>
    rcases x with ⟨a, b, d⟩
    obtain ⟨ha, hb, hd⟩ := hK (a, (b, d)) List.mem_cons_self
    obtain ⟨ihev, ihc⟩ := ih fun y hy ↦ hK y (List.mem_cons_of_mem _ hy)
    refine ⟨?_, ?_⟩
    · dsimp only [polyGapCodeExpr]
      rw [evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_natLit,
        evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_pair,
        evalExpr_letBind, evalExpr_pair, evalExpr_letBind, ihev, evalExpr_cons]
      rfl
    · dsimp only [polyGapCodeExpr]
      rw [bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
        bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
        bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
        bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
        bitCostExpr_letBind, ihev, bitCostExpr_cons]
      have hba := Computability.bitLen_mono ha
      have hbb := Computability.bitLen_mono hb
      have hbd := Computability.bitLen_mono hd
      have hpos := Computability.bitLen_pos K
      rw [List.length_cons]
      nlinarith

/-- One-indexed combined interval polynomial program: given
`(h, (a, b))` with `1 ≤ a ≤ b ≤ S.prodSize * T.prodSize`, runs `gapPreprocessProg` on `S` and `T`
and then invokes `bsgsIntervalProg` on `(a - 1, b - 1)`. -/
def intervalPolyProg (S T : Nat.GeneralizedAP) :
    Computability.AlgProg.{u} (.prod .poly (.prod .nat .nat)) .poly where
  expr inp :=
    .letBind (.fst inp) fun h ↦
    .letBind (.snd inp) fun ab ↦
    .letBind (.fst ab) fun a ↦
    .letBind (.snd ab) fun b ↦
    .letBind (polyGapCodeExpr (encodeGAP S)) fun codeS ↦
    .letBind (polyGapCodeExpr (encodeGAP T)) fun codeT ↦
    .letBind (.pair h codeS) fun hs ↦
    .letBind (gapPreprocessProg.expr hs) fun sPolys ↦
    .letBind (.pair h codeT) fun ht ↦
    .letBind (gapPreprocessProg.expr ht) fun tPolys ↦
    .letBind (.natLit 1) fun oneN ↦
    .letBind (.natSub a oneN) fun a' ↦
    .letBind (.natSub b oneN) fun b' ↦
    .letBind (.pair sPolys tPolys) fun stPolys ↦
    .letBind (.pair a' b') fun ab' ↦
    .letBind (.pair stPolys ab') fun bsgsRest ↦
    .letBind (.pair h bsgsRest) fun bsgsInp ↦
    bsgsIntervalProg.expr bsgsInp

private lemma prod_Icc_diffPolySeq1_shift {F : Type*} [Field F] [Fintype F]
    (sList tList : List ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∏ i ∈ Finset.Icc a b, diffPolySeq1 F sList tList i =
      ∏ j ∈ Finset.Icc (a - 1) (b - 1), diffPolySeq F sList tList j := by
  refine Finset.prod_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i _; rfl

/-- Algebraic correctness of `intervalPolyProg`: for every monic
`h : F[X]` and `1 ≤ a ≤ b ≤ S.prodSize * T.prodSize`, `(intervalPolyProg S T).eval F (h, (a, b))`
equals `(∏ i ∈ Finset.Icc a b, diffPolySeq1 F S.toList T.toList i) %ₘ h`. -/
theorem intervalPolyProg_eval {F : Type u} [Field F] [Fintype F]
    (S T : Nat.GeneralizedAP) {h : F[X]} (hh : h.Monic)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ S.prodSize * T.prodSize) :
    (intervalPolyProg S T).eval F (h, (a, b)) =
      (∏ i ∈ Finset.Icc a b, diffPolySeq1 F S.toList T.toList i) %ₘ h := by
  have hcT_eval : ∀ (xs : List (ℕ × (ℕ × ℕ))),
      Computability.evalExpr F (polyGapCodeExpr xs) =
        (xs.map fun x ↦ (ULift.up x.1, (ULift.up x.2.1, ULift.up x.2.2))) := by
    intro xs; induction xs with
    | nil => rfl
    | cons x tl ih =>
      rcases x with ⟨x1, x2, x3⟩; dsimp only [polyGapCodeExpr]
      rw [evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_natLit,
        evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_pair,
        evalExpr_letBind, evalExpr_pair, evalExpr_letBind, ih, evalExpr_cons]; rfl
  have hto_gap : ∀ xs : List (ℕ × (ℕ × ℕ)),
      Computability.AlgType.toSem (R := F)
        (t := .prod .poly (.list (.prod .nat (.prod .nat .nat)))) (h, xs) =
      (h, xs.map fun x ↦ (ULift.up x.1, (ULift.up x.2.1, ULift.up x.2.2))) := by
    intro xs
    simp only [Computability.AlgType.toSem_prod, Computability.AlgType.toSem_poly,
      Computability.AlgType.toSem_list, Computability.AlgType.toSem_nat,
      Equiv.prodCongr_apply, Equiv.refl_apply, Computability.listMapEquiv_apply, Prod.map_apply]
    exact congrArg (Prod.mk h) (List.map_congr_left fun ⟨_, _, _⟩ _ ↦ rfl)
  have hprepS : Computability.evalExpr F (gapPreprocessProg.expr
      (h, (encodeGAP S).map fun x ↦ (ULift.up x.1, (ULift.up x.2.1, ULift.up x.2.2)))) =
      (S.toList.map fun u ↦ X ^ (Fintype.card F ^ u) %ₘ h) := by
    have hev := evalExpr_prog gapPreprocessProg (R := F) (β := List F[X]) (h, encodeGAP S)
    rwa [hto_gap (encodeGAP S), gapPreprocessProg_eval hh S, (toSem_list_poly _).1] at hev
  have hprepT : Computability.evalExpr F (gapPreprocessProg.expr
      (h, (encodeGAP T).map fun x ↦ (ULift.up x.1, (ULift.up x.2.1, ULift.up x.2.2)))) =
      (T.toList.map fun v ↦ X ^ (Fintype.card F ^ v) %ₘ h) := by
    have hev := evalExpr_prog gapPreprocessProg (R := F) (β := List F[X]) (h, encodeGAP T)
    rwa [hto_gap (encodeGAP T), gapPreprocessProg_eval hh T, (toSem_list_poly _).1] at hev
  set sPolys := S.toList.map fun u ↦ X ^ (Fintype.card F ^ u) %ₘ h
  set tPolys := T.toList.map fun v ↦ X ^ (Fintype.card F ^ v) %ₘ h
  have hto_bsgs : Computability.AlgType.toSem (R := F)
      (t := .prod .poly (.prod (.prod (.list .poly) (.list .poly)) (.prod .nat .nat)))
      (h, ((sPolys, tPolys), (a - 1, b - 1))) =
      (h, ((sPolys, tPolys), (ULift.up (a - 1), ULift.up (b - 1)))) := by
    simp only [Computability.AlgType.toSem_prod, Computability.AlgType.toSem_poly,
      (toSem_list_poly sPolys).1, (toSem_list_poly tPolys).1, Computability.AlgType.toSem_nat,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]; rfl
  have hbsgs : Computability.evalExpr F (bsgsIntervalProg.expr
      (h, ((sPolys, tPolys), (ULift.up (a - 1), ULift.up (b - 1))))) =
      (∏ j ∈ Finset.Icc (a - 1) (b - 1), diffPolySeq F S.toList T.toList j) %ₘ h := by
    have hev := evalExpr_prog bsgsIntervalProg (R := F) (β := F[X])
      (h, ((sPolys, tPolys), (a - 1, b - 1)))
    have hb_lt : b - 1 < S.toList.length * T.toList.length := by
      rw [S.length_toList, T.length_toList]; omega
    rwa [hto_bsgs, bsgsIntervalProg_eval hh S.toList T.toList (by omega : a - 1 ≤ b - 1) hb_lt,
      Computability.AlgType.toSem_poly, Equiv.refl_apply] at hev
  have hto_in : Computability.AlgType.toSem (R := F) (t := .prod .poly (.prod .nat .nat))
      (h, (a, b)) = (h, (ULift.up a, ULift.up b)) := rfl
  have hto_out : (Computability.AlgType.toSem (R := F) (t := .poly)).symm = Equiv.refl F[X] := rfl
  rw [algProg_eval_eq, hto_in, hto_out, Equiv.refl_apply]
  dsimp only [intervalPolyProg]
  rw [evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
    evalExpr_letBind, evalExpr_fst, evalExpr_letBind, evalExpr_snd,
    evalExpr_letBind, hcT_eval (encodeGAP S), evalExpr_letBind, hcT_eval (encodeGAP T),
    evalExpr_letBind, evalExpr_pair, evalExpr_letBind, hprepS,
    evalExpr_letBind, evalExpr_pair, evalExpr_letBind, hprepT,
    evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_natSub,
    evalExpr_letBind, evalExpr_natSub, evalExpr_letBind, evalExpr_pair,
    evalExpr_letBind, evalExpr_pair, evalExpr_letBind, evalExpr_pair,
    evalExpr_letBind, evalExpr_pair, hbsgs, prod_Icc_diffPolySeq1_shift _ _ ha hab]

private lemma bitCost_intervalPolyProg_le {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    (S T : Nat.GeneralizedAP) {h : F[X]} (hh : h.Monic) {K a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ S.prodSize * T.prodSize)
    (hKS : ∀ x ∈ encodeGAP S, x.1 ≤ K ∧ x.2.1 ≤ K ∧ x.2.2 ≤ K)
    (hKT : ∀ x ∈ encodeGAP T, x.1 ≤ K ∧ x.2.1 ≤ K ∧ x.2.2 ≤ K) :
    (intervalPolyProg S T).bitCost F mc (h, (a, b)) ≤
      gapPreprocessProg.bitCost F mc (h, encodeGAP S) +
      gapPreprocessProg.bitCost F mc (h, encodeGAP T) +
      160 * (S.prodSize + T.prodSize + 1) *
        (Computability.bitLen (S.prodSize + T.prodSize + 1)) ^ 3 *
        Computability.fastPolyOpCost (Computability.degSize h)
          (Computability.bitLen (Fintype.card F)) +
      6 * (S.dim + T.dim) * Computability.bitLen K +
      2 * Computability.bitLen (S.prodSize * T.prodSize) + 25 := by
  have hcS := polyGapCodeExpr_spec (R := F) mc (encodeGAP S) hKS
  have hcT := polyGapCodeExpr_spec (R := F) mc (encodeGAP T) hKT
  set sPolys := S.toList.map fun u ↦ X ^ (Fintype.card F ^ u) %ₘ h
  set tPolys := T.toList.map fun v ↦ X ^ (Fintype.card F ^ v) %ₘ h
  have hto_gap : ∀ xs : List (ℕ × (ℕ × ℕ)),
      Computability.AlgType.toSem (R := F)
        (t := .prod .poly (.list (.prod .nat (.prod .nat .nat)))) (h, xs) =
      (h, xs.map fun x ↦ (ULift.up x.1, (ULift.up x.2.1, ULift.up x.2.2))) := by
    intro xs
    simp only [Computability.AlgType.toSem_prod, Computability.AlgType.toSem_poly,
      Computability.AlgType.toSem_list, Computability.AlgType.toSem_nat,
      Equiv.prodCongr_apply, Equiv.refl_apply, Computability.listMapEquiv_apply, Prod.map_apply]
    exact congrArg (Prod.mk h) (List.map_congr_left fun ⟨_, _, _⟩ _ ↦ rfl)
  have hprepS_ev : Computability.evalExpr F (gapPreprocessProg.expr
      (h, (encodeGAP S).map fun x ↦ (ULift.up x.1, (ULift.up x.2.1, ULift.up x.2.2)))) =
        sPolys := by
    have hev := evalExpr_prog gapPreprocessProg (R := F) (β := List F[X]) (h, encodeGAP S)
    rwa [hto_gap (encodeGAP S), gapPreprocessProg_eval hh S, (toSem_list_poly _).1] at hev
  have hprepS_c : Computability.bitCostExpr F mc (gapPreprocessProg.expr
      (h, (encodeGAP S).map fun x ↦ (ULift.up x.1, (ULift.up x.2.1, ULift.up x.2.2)))) =
      gapPreprocessProg.bitCost F mc (h, encodeGAP S) := by
    have hc := bitCostExpr_prog mc gapPreprocessProg (R := F) (h, encodeGAP S)
    rwa [hto_gap (encodeGAP S)] at hc
  have hprepT_ev : Computability.evalExpr F (gapPreprocessProg.expr
      (h, (encodeGAP T).map fun x ↦ (ULift.up x.1, (ULift.up x.2.1, ULift.up x.2.2)))) =
        tPolys := by
    have hev := evalExpr_prog gapPreprocessProg (R := F) (β := List F[X]) (h, encodeGAP T)
    rwa [hto_gap (encodeGAP T), gapPreprocessProg_eval hh T, (toSem_list_poly _).1] at hev
  have hprepT_c : Computability.bitCostExpr F mc (gapPreprocessProg.expr
      (h, (encodeGAP T).map fun x ↦ (ULift.up x.1, (ULift.up x.2.1, ULift.up x.2.2)))) =
      gapPreprocessProg.bitCost F mc (h, encodeGAP T) := by
    have hc := bitCostExpr_prog mc gapPreprocessProg (R := F) (h, encodeGAP T)
    rwa [hto_gap (encodeGAP T)] at hc
  have hto_bsgs : Computability.AlgType.toSem (R := F)
      (t := .prod .poly (.prod (.prod (.list .poly) (.list .poly)) (.prod .nat .nat)))
      (h, ((sPolys, tPolys), (a - 1, b - 1))) =
      (h, ((sPolys, tPolys), (ULift.up (a - 1), ULift.up (b - 1)))) := by
    simp only [Computability.AlgType.toSem_prod, Computability.AlgType.toSem_poly,
      (toSem_list_poly sPolys).1, (toSem_list_poly tPolys).1, Computability.AlgType.toSem_nat,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]; rfl
  have hbsgs_c : Computability.bitCostExpr F mc (bsgsIntervalProg.expr
      (h, ((sPolys, tPolys), (ULift.up (a - 1), ULift.up (b - 1))))) =
      bsgsIntervalProg.bitCost F mc (h, ((sPolys, tPolys), (a - 1, b - 1))) := by
    have hc := bitCostExpr_prog mc bsgsIntervalProg (R := F)
      (h, ((sPolys, tPolys), (a - 1, b - 1)))
    rwa [hto_bsgs] at hc
  have hposST : 1 ≤ S.prodSize * T.prodSize :=
    Nat.mul_pos (Nat.GeneralizedAP.prodSize_pos S) (Nat.GeneralizedAP.prodSize_pos T)
  have hbsgs_ub : bsgsIntervalProg.bitCost F mc (h, ((sPolys, tPolys), (a - 1, b - 1))) ≤
      160 * (S.prodSize + T.prodSize + 1) *
        (Computability.bitLen (S.prodSize + T.prodSize + 1)) ^ 3 *
        Computability.fastPolyOpCost (Computability.degSize h)
          (Computability.bitLen (Fintype.card F)) := by
    have hs_len : sPolys.length = S.prodSize := by simp [sPolys, S.length_toList]
    have ht_len : tPolys.length = T.prodSize := by simp [tPolys, T.length_toList]
    have hb_lt : b - 1 < sPolys.length * tPolys.length := by rw [hs_len, ht_len]; omega
    have hs_deg : ∀ p ∈ sPolys, Computability.degSize p ≤ Computability.degSize h := by
      intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨_, _, rfl⟩
      exact degSize_modByMonic_le _ hh
    have ht_deg : ∀ q ∈ tPolys, Computability.degSize q ≤ Computability.degSize h := by
      intro q hq; rw [List.mem_map] at hq; rcases hq with ⟨_, _, rfl⟩
      exact degSize_modByMonic_le _ hh
    simpa [hs_len, ht_len] using
      bsgsIntervalProg_bitCost_le mc hh (by omega : a - 1 ≤ b - 1) hb_lt hs_deg ht_deg
  have hto_in : Computability.AlgType.toSem (R := F) (t := .prod .poly (.prod .nat .nat))
      (h, (a, b)) = (h, (ULift.up a, ULift.up b)) := rfl
  rw [algProg_bitCost_eq, hto_in]
  dsimp only [intervalPolyProg]
  rw [bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, bitCostExpr_fst, evalExpr_fst,
    bitCostExpr_letBind, bitCostExpr_snd, evalExpr_snd,
    bitCostExpr_letBind, hcS.1, bitCostExpr_letBind, hcT.1,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind, hprepS_c, hprepS_ev,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind, hprepT_c, hprepT_ev,
    bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit,
    bitCostExpr_letBind, bitCostExpr_natSub, evalExpr_natSub,
    bitCostExpr_letBind, bitCostExpr_natSub, evalExpr_natSub,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    bitCostExpr_letBind, bitCostExpr_pair, evalExpr_pair,
    hbsgs_c, Computability.bitLen_one]
  dsimp only
  have h1 := hcS.2; rw [length_encodeGAP] at h1
  have h2 := hcT.2; rw [length_encodeGAP] at h2
  have hba : max (Computability.bitLen a) 1 ≤ Computability.bitLen (S.prodSize * T.prodSize) :=
    max_le (Computability.bitLen_mono (hab.trans hb)) (Computability.bitLen_pos _)
  have hbb : max (Computability.bitLen b) 1 ≤ Computability.bitLen (S.prodSize * T.prodSize) :=
    max_le (Computability.bitLen_mono hb) (Computability.bitLen_pos _)
  generalize Computability.bitCostExpr F mc (polyGapCodeExpr (encodeGAP S)) = c_codeS at h1 ⊢
  generalize Computability.bitCostExpr F mc (polyGapCodeExpr (encodeGAP T)) = c_codeT at h2 ⊢
  generalize gapPreprocessProg.bitCost F mc (h, encodeGAP S) = c_prepS
  generalize gapPreprocessProg.bitCost F mc (h, encodeGAP T) = c_prepT
  generalize bsgsIntervalProg.bitCost F mc (h, ((sPolys, tPolys), (a - 1, b - 1))) = c_bsgs
    at hbsgs_ub ⊢
  linarith only [h1, h2, hba, hbb, hbsgs_ub]

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

lemma bitLen_le_four_mul_log_add_two (m : ℕ) :
    (Computability.bitLen m : ℝ) ≤ 4 * Real.log ((m : ℝ) + 2) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Computability.bitLen_zero, Nat.cast_one, Nat.cast_zero, zero_add]
    have hlog2 := half_le_log_two
    linarith
  · have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hm0
    have hlog_le : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log ((m : ℝ) + 2) := by
      calc (Nat.log 2 m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 m) :=
            (Real.log_pow 2 (Nat.log 2 m)).symm
        _ ≤ Real.log ((m : ℝ) + 2) :=
            Real.log_le_log (by positivity) (by linarith)
    have hlog2 := half_le_log_two
    have h1 : (Nat.log 2 m : ℝ) ≤ 2 * Real.log ((m : ℝ) + 2) := by nlinarith
    have h2 : (1 : ℝ) ≤ 2 * Real.log ((m : ℝ) + 2) := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := le_add_of_nonneg_left (Nat.cast_nonneg m)
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hm2
      linarith
    rw [Computability.bitLen_def, Nat.cast_add, Nat.cast_one]
    linarith

lemma bitLen_le_of_le_exp {m : ℕ} {B : ℝ} (hB : 0 ≤ B) (hm : (m : ℝ) ≤ Real.exp B) :
    (Computability.bitLen m : ℝ) ≤ 2 * B + 1 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Computability.bitLen_zero, Nat.cast_one]; linarith
  · have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ Real.exp B :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hm0 : (2 : ℝ) ^ Nat.log 2 m ≤ m).trans hm
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_exp] at hlog
    have hlog2 := half_le_log_two
    rw [Computability.bitLen_def, Nat.cast_add, Nat.cast_one]
    nlinarith

lemma one_le_log_add_two {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Real.log ((n : ℝ) + 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp1 : Real.exp 1 < 3 := by
    have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
    have h2 : Real.exp (1 / 6) * Real.exp (-1 / 6) = 1 := by rw [← Real.exp_add]; norm_num
    have h3 : Real.exp (1 / 6) ≤ 6 / 5 := by nlinarith [Real.exp_pos (1 / 6)]
    have h4 : Real.exp 1 = (Real.exp (1 / 6)) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    have h5 : (Real.exp (1 / 6)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) h3 6
    linarith [show (6 / 5 : ℝ) ^ 6 < 3 by norm_num]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) (by linarith)

lemma log_add_two_le_mul_log {n : ℕ} (hn : 1 ≤ n) {X : ℝ} {k : ℕ}
    (hX : 0 ≤ X) (hle : X ≤ 8 * (n : ℝ) ^ k) :
    Real.log (X + 2) ≤ (k + 4 : ℝ) * Real.log ((n : ℝ) + 2) := by
  have h10 : X + 2 ≤ ((n : ℝ) + 2) ^ (k + 4) := by
    have hn_le : (n : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have hpow_k : (n : ℝ) ^ k ≤ ((n : ℝ) + 2) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le k
    have h3_4 : (10 : ℝ) ≤ ((n : ℝ) + 2) ^ 4 := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ n + 2)
      calc (10 : ℝ) ≤ 3 ^ 4 := by norm_num
        _ ≤ ((n : ℝ) + 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h3 4
    have h1_k : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ k :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n + 2))
    rw [pow_add]
    nlinarith
  calc Real.log (X + 2) ≤ Real.log (((n : ℝ) + 2) ^ (k + 4)) :=
        Real.log_le_log (by linarith) h10
    _ = (k + 4 : ℝ) * Real.log ((n : ℝ) + 2) := by rw [Real.log_pow]; push_cast; ring

private lemma list_mem_le_prod_nat {xs : List ℕ} (hx : ∀ y ∈ xs, 1 ≤ y) {a : ℕ} (ha : a ∈ xs) :
    a ≤ xs.prod := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    rw [List.prod_cons]
    have hb : 1 ≤ b := hx b List.mem_cons_self
    have hbs : 1 ≤ bs.prod := List.one_le_prod_of_one_le fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact Nat.le_mul_of_pos_right a hbs
    · exact (ih (fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)) ha').trans
        (Nat.le_mul_of_pos_left _ hb)

lemma log_add_two_pow_le_rpow (q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (Real.log ((n : ℝ) + 2)) ^ q ≤ C * (n : ℝ) ^ δ := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨1, le_rfl, fun n hn ↦ by
      simp [Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) hδ.le]⟩
  · have hq_pos : (0 : ℝ) < q := by positivity
    set η : ℝ := δ / q
    have hη : 0 < η := div_pos hδ hq_pos
    set C₀ : ℝ := (3 : ℝ) ^ η / η
    refine ⟨max 1 (C₀ ^ q), le_max_left _ _, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsingle : Real.log ((n : ℝ) + 2) ≤ C₀ * (n : ℝ) ^ η := by
      have hx_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : η * Real.log ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ η := by
        rw [← Real.log_rpow hx_pos η]
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos η)]
      have h2 : ((n : ℝ) + 2) ^ η ≤ (3 : ℝ) ^ η * (n : ℝ) ^ η := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow hx_pos.le (by linarith) hη.le
      simpa [C₀, div_mul_eq_mul_div] using (le_div_iff₀' hη).mpr (h1.trans h2)
    calc (Real.log ((n : ℝ) + 2)) ^ q ≤ (C₀ * (n : ℝ) ^ η) ^ q :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hsingle q
      _ = C₀ ^ q * (n : ℝ) ^ δ := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ η) q, ← Real.rpow_mul (by positivity),
            div_mul_cancel₀ δ hq_pos.ne']
      _ ≤ max 1 (C₀ ^ q) * (n : ℝ) ^ δ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma ceil_add_one_rpow_le {d n : ℕ} {ε : ℝ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (⌈((d + 1 : ℕ) : ℝ) ^ (1 + ε)⌉₊ : ℝ) ≤ 5 * (d : ℝ) * (n : ℝ) ^ ε := by
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
  have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by push_cast; linarith
  have hpow : ((d + 1 : ℕ) : ℝ) ^ (1 + ε) ≤ 4 * (d : ℝ) * (n : ℝ) ^ ε := by
    calc ((d + 1 : ℕ) : ℝ) ^ (1 + ε) ≤ (2 * (d : ℝ)) ^ (1 + ε) :=
          Real.rpow_le_rpow (by positivity) hd1_le (by linarith)
      _ = (2 : ℝ) ^ (1 + ε) * ((d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ ε) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            Real.rpow_add (by positivity : (0 : ℝ) < d)]
      _ ≤ (2 : ℝ) ^ (2 : ℝ) * ((d : ℝ) * (n : ℝ) ^ ε) := by
          rw [Real.rpow_one]
          exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdn_r hε0)
              (by positivity)) (by positivity) (by positivity)
      _ = 4 * (d : ℝ) * (n : ℝ) ^ ε := by rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; ring
  have h1 : (1 : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ ε :=
    one_le_mul_of_one_le_of_one_le hd_r (Real.one_le_rpow (hd_r.trans hdn_r) hε0)
  linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg (d + 1)) (1 + ε))]

private lemma gapPreprocess_ub_of_mc {n d qB M : ℕ} {α β δ μ c_g : ℝ}
    (hn : 1 ≤ n) (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hd1 : 1 ≤ d)
    (hq_ge1 : (1 : ℝ) ≤ (qB : ℝ))
    (hbld : (Computability.bitLen d : ℝ) ≤ 4 * Real.log ((n : ℝ) + 2))
    (hblM : (Computability.bitLen M : ℝ) ≤ 3 * (n : ℝ) ^ α)
    {g : Nat.GeneralizedAP} (hgd : (g.dim : ℝ) ≤ (n : ℝ) ^ δ)
    (hgp : (g.prodSize : ℝ) ≤ (n : ℝ) ^ β)
    (hbgd : (Computability.bitLen g.dim : ℝ) ≤
      4 * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2))
    (hbgp : (Computability.bitLen g.prodSize : ℝ) ≤
      4 * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2))
    (hp : c_g ≤
      (2 * g.dim + 1 : ℝ) *
        (7000 * (d : ℝ) * (n : ℝ) ^ μ * (Computability.bitLen d : ℝ) ^ 2 *
            (qB : ℝ) ^ 2 *
            ((qB : ℝ) + ((Computability.bitLen g.dim + Computability.bitLen M : ℕ) : ℝ)) +
          320 * ((Computability.bitLen g.dim + Computability.bitLen M : ℕ) : ℝ) *
            (Computability.bitLen (Computability.bitLen g.dim + Computability.bitLen M) : ℝ) ^ 3) +
      (32 * (g.prodSize : ℝ) * (d : ℝ) * (n : ℝ) ^ μ *
          (Computability.bitLen d : ℝ) ^ 2 * (qB : ℝ) ^ 2 +
        25 * (g.prodSize : ℝ)) +
      40 * ((g.dim : ℝ) + 1) *
        (((Computability.bitLen g.dim + Computability.bitLen M : ℕ) : ℝ) +
          (Computability.bitLen g.prodSize : ℝ) + 1)) :
    c_g ≤ 3200000 * ((d : ℝ) * (n : ℝ) ^ μ *
      (((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ) ^ 4 *
        ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
        (Real.log ((n : ℝ) + 2)) ^ 5 * (qB : ℝ) ^ 3)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 := one_le_log_add_two hn
  set Ck : ℝ := ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ)
  set Lr := Real.log ((n : ℝ) + 2)
  set nμ := (n : ℝ) ^ μ
  set U := Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3
  have hCk6 : 6 ≤ Ck := by dsimp [Ck]; exact_mod_cast Nat.le_add_left 6 _
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hnμ_ge1 : (1 : ℝ) ≤ nμ := Real.one_le_rpow hn1 hμ
  have hna_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα
  have hnd_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ
  have hCkLr_le : Ck * Lr ≤ Ck * (n : ℝ) ^ α * Lr := by
    calc Ck * Lr = Ck * 1 * Lr := by ring
      _ ≤ Ck * (n : ℝ) ^ α * Lr := by gcongr
  have hna_le : (n : ℝ) ^ α ≤ Ck * (n : ℝ) ^ α * Lr := by
    calc (n : ℝ) ^ α = 1 * (n : ℝ) ^ α * 1 := by ring
      _ ≤ Ck * (n : ℝ) ^ α * Lr :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            hlog1 zero_le_one (by positivity)
  have hnad : (n : ℝ) ^ α * (n : ℝ) ^ δ = (n : ℝ) ^ (α + δ) :=
    (Real.rpow_add (by positivity) α δ).symm
  set A : ℕ := Computability.bitLen g.dim + Computability.bitLen M
  have hblA : (Computability.bitLen A : ℝ) ≤ 4 * Ck * Lr := by
    have hg_le : (Computability.bitLen g.dim : ℝ) ≤ 2 * (n : ℝ) ^ ⌈δ⌉₊ := by
      have h1 : (Computability.bitLen g.dim : ℝ) ≤ (g.dim : ℝ) + 1 := by
        exact_mod_cast bitLen_le_self_add_one g.dim
      have h2 : (n : ℝ) ^ δ ≤ (n : ℝ) ^ ⌈δ⌉₊ := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil δ)
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ ⌈δ⌉₊ := one_le_pow₀ hn1
      linarith
    have hm_le : (Computability.bitLen M : ℝ) ≤ 3 * (n : ℝ) ^ ⌈α⌉₊ := by
      have h2 : (n : ℝ) ^ α ≤ (n : ℝ) ^ ⌈α⌉₊ := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil α)
      linarith
    have hA_pow : (A : ℝ) ≤ 8 * (n : ℝ) ^ (⌈α⌉₊ + ⌈δ⌉₊) := by
      have hp1 : (n : ℝ) ^ ⌈α⌉₊ ≤ (n : ℝ) ^ (⌈α⌉₊ + ⌈δ⌉₊) :=
        pow_le_pow_right₀ hn1 (Nat.le_add_right _ _)
      have hp2 : (n : ℝ) ^ ⌈δ⌉₊ ≤ (n : ℝ) ^ (⌈α⌉₊ + ⌈δ⌉₊) :=
        pow_le_pow_right₀ hn1 (Nat.le_add_left _ _)
      push_cast [A]; linarith
    have hl := log_add_two_le_mul_log hn (Nat.cast_nonneg A) hA_pow
    have hck : ((⌈α⌉₊ + ⌈δ⌉₊ : ℕ) + 4 : ℝ) ≤ Ck := by dsimp [Ck]; push_cast; linarith
    calc (Computability.bitLen A : ℝ) ≤ 4 * Real.log ((A : ℝ) + 2) :=
          bitLen_le_four_mul_log_add_two A
      _ ≤ 4 * (((⌈α⌉₊ + ⌈δ⌉₊ : ℕ) + 4 : ℝ) * Lr) :=
          mul_le_mul_of_nonneg_left hl (by norm_num)
      _ ≤ 4 * (Ck * Lr) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hck (by linarith only [hlog1])) (by norm_num)
      _ = 4 * Ck * Lr := by ring
  have hA_ub : (A : ℝ) ≤ 7 * Ck * (n : ℝ) ^ α * Lr := by
    have : (A : ℝ) = (Computability.bitLen g.dim : ℝ) + (Computability.bitLen M : ℝ) := by
      push_cast [A]; rfl
    linarith
  have h1_cna : (1 : ℝ) ≤ Ck * (n : ℝ) ^ α * Lr :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) hna_ge1) hlog1
  have hqA_ub : (qB : ℝ) + (A : ℝ) ≤ 8 * Ck * (n : ℝ) ^ α * Lr * (qB : ℝ) := by
    have h1 : (qB : ℝ) ≤ Ck * (n : ℝ) ^ α * Lr * (qB : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_cna (Nat.cast_nonneg qB)
    have h2 : (A : ℝ) ≤ 7 * Ck * (n : ℝ) ^ α * Lr * (qB : ℝ) := by
      calc (A : ℝ) ≤ (7 * Ck * (n : ℝ) ^ α * Lr) * 1 := by linarith
        _ ≤ (7 * Ck * (n : ℝ) ^ α * Lr) * (qB : ℝ) :=
            mul_le_mul_of_nonneg_left hq_ge1 (by positivity)
        _ = 7 * Ck * (n : ℝ) ^ α * Lr * (qB : ℝ) := by ring
    linarith
  have hmain1 : (2 * g.dim + 1 : ℝ) *
      (7000 * (d : ℝ) * nμ * (Computability.bitLen d : ℝ) ^ 2 * (qB : ℝ) ^ 2 *
        ((qB : ℝ) + (A : ℝ)) + 320 * (A : ℝ) * (Computability.bitLen A : ℝ) ^ 3) ≤
      3120000 * ((d : ℝ) * nμ * U) := by
    have ht1 : 7000 * (d : ℝ) * nμ * (Computability.bitLen d : ℝ) ^ 2 * (qB : ℝ) ^ 2 *
        ((qB : ℝ) + (A : ℝ)) ≤
        896000 * Ck ^ 4 * (d : ℝ) * nμ * (n : ℝ) ^ α * Lr ^ 5 * (qB : ℝ) ^ 3 := by
      have hck : Ck ≤ Ck ^ 4 := le_self_pow₀ (by linarith) (by decide)
      have hlr : Lr ^ 3 ≤ Lr ^ 5 := pow_le_pow_right₀ hlog1 (by decide)
      calc 7000 * (d : ℝ) * nμ * (Computability.bitLen d : ℝ) ^ 2 * (qB : ℝ) ^ 2 *
            ((qB : ℝ) + (A : ℝ))
          ≤ 7000 * (d : ℝ) * nμ * (4 * Lr) ^ 2 * (qB : ℝ) ^ 2 *
            (8 * Ck * (n : ℝ) ^ α * Lr * (qB : ℝ)) := by gcongr
        _ = 896000 * (Ck * Lr ^ 3) * ((d : ℝ) * nμ * (n : ℝ) ^ α * (qB : ℝ) ^ 3) := by ring
        _ ≤ 896000 * (Ck ^ 4 * Lr ^ 5) * ((d : ℝ) * nμ * (n : ℝ) ^ α * (qB : ℝ) ^ 3) := by
            gcongr
        _ = 896000 * Ck ^ 4 * (d : ℝ) * nμ * (n : ℝ) ^ α * Lr ^ 5 * (qB : ℝ) ^ 3 := by ring
    have ht2 : 320 * (A : ℝ) * (Computability.bitLen A : ℝ) ^ 3 ≤
        143360 * Ck ^ 4 * (d : ℝ) * nμ * (n : ℝ) ^ α * Lr ^ 5 * (qB : ℝ) ^ 3 := by
      have hdnq : (1 : ℝ) ≤ (d : ℝ) * nμ * Lr * (qB : ℝ) ^ 3 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd_ge1 hnμ_ge1) hlog1)
          (one_le_pow₀ hq_ge1)
      calc 320 * (A : ℝ) * (Computability.bitLen A : ℝ) ^ 3
          ≤ 320 * (7 * Ck * (n : ℝ) ^ α * Lr) * (4 * Ck * Lr) ^ 3 := by gcongr
        _ = (143360 * Ck ^ 4 * (n : ℝ) ^ α * Lr ^ 4) * 1 := by ring
        _ ≤ (143360 * Ck ^ 4 * (n : ℝ) ^ α * Lr ^ 4) * ((d : ℝ) * nμ * Lr * (qB : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hdnq (by positivity)
        _ = 143360 * Ck ^ 4 * (d : ℝ) * nμ * (n : ℝ) ^ α * Lr ^ 5 * (qB : ℝ) ^ 3 := by ring
    calc (2 * g.dim + 1 : ℝ) * _
        ≤ (3 * (n : ℝ) ^ δ) *
          (1039360 * Ck ^ 4 * (d : ℝ) * nμ * (n : ℝ) ^ α * Lr ^ 5 * (qB : ℝ) ^ 3) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 3118080 * ((d : ℝ) * nμ * (Ck ^ 4 * ((n : ℝ) ^ α * (n : ℝ) ^ δ) *
            Lr ^ 5 * (qB : ℝ) ^ 3)) := by ring
      _ ≤ 3120000 * ((d : ℝ) * nμ * U) := by
          rw [hnad]; dsimp only [U]
          have : 0 ≤ (d : ℝ) * nμ * (Ck ^ 4 * (n : ℝ) ^ β * Lr ^ 5 * (qB : ℝ) ^ 3) := by
            positivity
          have : 0 ≤ (d : ℝ) * nμ * (Ck ^ 4 * (n : ℝ) ^ (α + δ) * Lr ^ 5 * (qB : ℝ) ^ 3) := by
            positivity
          linarith
  have hmain2 : 32 * (g.prodSize : ℝ) * (d : ℝ) * nμ * (Computability.bitLen d : ℝ) ^ 2 *
      (qB : ℝ) ^ 2 + 25 * (g.prodSize : ℝ) ≤ 600 * ((d : ℝ) * nμ * U) := by
    have hck4 : (1 : ℝ) ≤ Ck ^ 4 := one_le_pow₀ (by linarith)
    have hlr2 : Lr ^ 2 ≤ Lr ^ 5 := pow_le_pow_right₀ hlog1 (by decide)
    have hq2 : (qB : ℝ) ^ 2 ≤ (qB : ℝ) ^ 3 := pow_le_pow_right₀ hq_ge1 (by decide)
    have hnb_le : (n : ℝ) ^ β ≤ (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β :=
      le_add_of_nonneg_left (by positivity)
    have hp1 : 32 * (g.prodSize : ℝ) * (d : ℝ) * nμ * (Computability.bitLen d : ℝ) ^ 2 *
        (qB : ℝ) ^ 2 ≤ 512 * ((d : ℝ) * nμ * U) := by
      dsimp only [U]
      calc 32 * (g.prodSize : ℝ) * (d : ℝ) * nμ * (Computability.bitLen d : ℝ) ^ 2 * (qB : ℝ) ^ 2
          ≤ 32 * (n : ℝ) ^ β * (d : ℝ) * nμ * (4 * Lr) ^ 2 * (qB : ℝ) ^ 2 := by gcongr
        _ = 512 * ((d : ℝ) * nμ * (1 * (n : ℝ) ^ β * Lr ^ 2 * (qB : ℝ) ^ 2)) := by ring
        _ ≤ 512 * ((d : ℝ) * nμ *
            (Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3)) := by gcongr
    have hp2 : 25 * (g.prodSize : ℝ) ≤ 25 * ((d : ℝ) * nμ * U) := by
      dsimp only [U]
      have h1 : (1 : ℝ) ≤ (d : ℝ) * nμ * Ck ^ 4 * Lr ^ 5 * (qB : ℝ) ^ 3 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le hd_ge1 hnμ_ge1) hck4)
            (one_le_pow₀ hlog1)) (one_le_pow₀ hq_ge1)
      calc 25 * (g.prodSize : ℝ) ≤ 25 * (((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * 1) := by linarith
        _ ≤ 25 * (((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
            ((d : ℝ) * nμ * Ck ^ 4 * Lr ^ 5 * (qB : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)
        _ = 25 * ((d : ℝ) * nμ *
            (Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3)) := by ring
    linarith
  have hmain3 : 40 * ((g.dim : ℝ) + 1) *
      ((A : ℝ) + (Computability.bitLen g.prodSize : ℝ) + 1) ≤ 1000 * ((d : ℝ) * nμ * U) := by
    have ha_all : (A : ℝ) + (Computability.bitLen g.prodSize : ℝ) + 1 ≤
        12 * Ck * (n : ℝ) ^ α * Lr := by linarith
    have hmul : 40 * ((g.dim : ℝ) + 1) *
        ((A : ℝ) + (Computability.bitLen g.prodSize : ℝ) + 1) ≤
        960 * (Ck * (n : ℝ) ^ (α + δ) * Lr) := by
      calc 40 * ((g.dim : ℝ) + 1) * ((A : ℝ) + (Computability.bitLen g.prodSize : ℝ) + 1)
          ≤ 40 * (2 * (n : ℝ) ^ δ) * (12 * Ck * (n : ℝ) ^ α * Lr) :=
            mul_le_mul (by linarith) ha_all (by positivity) (by positivity)
        _ = 960 * (Ck * ((n : ℝ) ^ α * (n : ℝ) ^ δ) * Lr) := by ring
        _ = 960 * (Ck * (n : ℝ) ^ (α + δ) * Lr) := by rw [hnad]
    have hub : Ck * (n : ℝ) ^ (α + δ) * Lr ≤ (d : ℝ) * nμ * U := by
      dsimp only [U]
      have hck : Ck ≤ Ck ^ 4 := le_self_pow₀ (by linarith) (by decide)
      have hlr : Lr ≤ Lr ^ 5 := le_self_pow₀ hlog1 (by decide)
      have hq3 : (1 : ℝ) ≤ (qB : ℝ) ^ 3 := one_le_pow₀ hq_ge1
      have hnad_le : (n : ℝ) ^ (α + δ) ≤ (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β :=
        le_add_of_nonneg_right (by positivity)
      calc Ck * (n : ℝ) ^ (α + δ) * Lr
          = 1 * 1 * (Ck * (n : ℝ) ^ (α + δ) * Lr * 1) := by ring
        _ ≤ (d : ℝ) * nμ *
            (Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3) := by gcongr
    exact hmul.trans ((mul_le_mul_of_nonneg_left hub (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by dsimp only [U]; positivity)))
  exact (hp.trans (add_le_add (add_le_add hmain1 hmain2) hmain3)).trans
    ((by ring : 3120000 * ((d : ℝ) * nμ * U) + 600 * ((d : ℝ) * nμ * U) +
        1000 * ((d : ℝ) * nμ * U) = 3121600 * ((d : ℝ) * nμ * U)).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) (by dsimp only [U]; positivity)))

private lemma intervalPolyProg_bitCost_of_mc_le {F : Type u} [Field F] [Fintype F]
    (mc : ℕ → ℕ → ℕ) {n : ℕ} {α β δ μ : ℝ} {S T : Nat.GeneralizedAP} (hn : 1 ≤ n)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    (hST : IsStrongDivisorPair n α β δ S T)
    {h : F[X]} (hh : h.Monic) (hd1 : 1 ≤ h.natDegree) (hdn : h.natDegree ≤ n)
    (hmc : ∀ g : Nat.GeneralizedAP,
      (∀ p ∈ g.components,
        p.start ≤ ⌊Real.exp ((n : ℝ) ^ α)⌋₊ ∧ p.step ≤ ⌊Real.exp ((n : ℝ) ^ α)⌋₊) →
      (gapPreprocessProg.bitCost F mc (h, encodeGAP g) : ℝ) ≤
        (2 * g.dim + 1 : ℝ) *
          (7000 * (h.natDegree : ℝ) * (n : ℝ) ^ μ *
              (Computability.bitLen h.natDegree : ℝ) ^ 2 *
              (Computability.bitLen (Fintype.card F) : ℝ) ^ 2 *
              ((Computability.bitLen (Fintype.card F) : ℝ) +
                ((Computability.bitLen g.dim +
                  Computability.bitLen ⌊Real.exp ((n : ℝ) ^ α)⌋₊ : ℕ) : ℝ)) +
            320 * ((Computability.bitLen g.dim +
                Computability.bitLen ⌊Real.exp ((n : ℝ) ^ α)⌋₊ : ℕ) : ℝ) *
              (Computability.bitLen (Computability.bitLen g.dim +
                Computability.bitLen ⌊Real.exp ((n : ℝ) ^ α)⌋₊) : ℝ) ^ 3) +
        (32 * (g.prodSize : ℝ) * (h.natDegree : ℝ) * (n : ℝ) ^ μ *
            (Computability.bitLen h.natDegree : ℝ) ^ 2 *
            (Computability.bitLen (Fintype.card F) : ℝ) ^ 2 +
          25 * (g.prodSize : ℝ)) +
        40 * ((g.dim : ℝ) + 1) *
          (((Computability.bitLen g.dim +
              Computability.bitLen ⌊Real.exp ((n : ℝ) ^ α)⌋₊ : ℕ) : ℝ) +
            (Computability.bitLen g.prodSize : ℝ) + 1))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ S.prodSize * T.prodSize) :
    ((intervalPolyProg S T).bitCost F mc (h, (a, b)) : ℝ) ≤
      (h.natDegree : ℝ) * (n : ℝ) ^ μ *
        (11000000 * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ) ^ 4 *
          ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
          (Real.log ((n : ℝ) + 2)) ^ 5 *
          (Computability.bitLen (Fintype.card F) : ℝ) ^ 3) := by
  rcases isStrongDivisorPair_iff.mp hST with
    ⟨_, _, hDimS, hDimT, hCS, hCT, _, _, hProdS, hProdT, _⟩
  set M := ⌊Real.exp ((n : ℝ) ^ α)⌋₊
  set K := M + S.prodSize + T.prodSize
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 := one_le_log_add_two hn
  have hMS : ∀ p ∈ S.components, p.start ≤ M ∧ p.step ≤ M := fun p hp ↦
    ⟨Nat.le_floor (hCS p hp).2.1, Nat.le_floor (hCS p hp).2.2⟩
  have hMT : ∀ p ∈ T.components, p.start ≤ M ∧ p.step ≤ M := fun p hp ↦
    ⟨Nat.le_floor (hCT p hp).2.1, Nat.le_floor (hCT p hp).2.2⟩
  have hBound : ∀ g : Nat.GeneralizedAP, ∀ p ∈ g.components, p.bound ≤ g.prodSize := fun g p hp ↦ by
    have h1 : p.bound + 1 ≤ g.prodSize := by
      rw [Nat.GeneralizedAP.prodSize_eq_prod]
      exact list_mem_le_prod_nat
        (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; omega)
        (List.mem_map.mpr ⟨p, hp, rfl⟩)
    omega
  have hKS : ∀ x ∈ encodeGAP S, x.1 ≤ K ∧ x.2.1 ≤ K ∧ x.2.2 ≤ K := by
    intro x hx; rw [encodeGAP_def, List.mem_map] at hx; rcases hx with ⟨p, hp, rfl⟩
    have hm := hMS p hp; have hbd := hBound S p hp; dsimp only; exact ⟨by omega, by omega, by omega⟩
  have hKT : ∀ x ∈ encodeGAP T, x.1 ≤ K ∧ x.2.1 ≤ K ∧ x.2.2 ≤ K := by
    intro x hx; rw [encodeGAP_def, List.mem_map] at hx; rcases hx with ⟨p, hp, rfl⟩
    have hm := hMT p hp; have hbd := hBound T p hp; dsimp only; exact ⟨by omega, by omega, by omega⟩
  have hcomb := bitCost_intervalPolyProg_le mc S T hh hab hb hKS hKT
  set d := h.natDegree
  set qB := Computability.bitLen (Fintype.card F)
  set Ck : ℝ := ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ)
  set Lr := Real.log ((n : ℝ) + 2)
  set nμ := (n : ℝ) ^ μ
  set U := Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3
  have hCk6 : 6 ≤ Ck := by dsimp [Ck]; exact_mod_cast Nat.le_add_left 6 _
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hnμ_ge1 : (1 : ℝ) ≤ nμ := Real.one_le_rpow hn1 hμ
  have hq_ge1 : (1 : ℝ) ≤ (qB : ℝ) := by exact_mod_cast Computability.bitLen_pos _
  have hna_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα
  have hnb_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1 hβ
  have hnd_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ
  have hnad : (n : ℝ) ^ α * (n : ℝ) ^ δ = (n : ℝ) ^ (α + δ) :=
    (Real.rpow_add (by positivity) α δ).symm
  have hblM : (Computability.bitLen M : ℝ) ≤ 3 * (n : ℝ) ^ α :=
    by linarith [bitLen_le_of_le_exp (by positivity) (Nat.floor_le (Real.exp_nonneg ((n : ℝ) ^ α)))]
  have hblDim : ∀ {D_val : ℕ}, (D_val : ℝ) ≤ (n : ℝ) ^ δ →
      (Computability.bitLen D_val : ℝ) ≤ 4 * Ck * Lr := fun {D_val} hD ↦ by
    have hle : (D_val : ℝ) ≤ 8 * (n : ℝ) ^ ⌈δ⌉₊ := by
      have h1 : (n : ℝ) ^ δ ≤ (n : ℝ) ^ ⌈δ⌉₊ := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil δ)
      linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) ⌈δ⌉₊]
    have hl := log_add_two_le_mul_log hn (Nat.cast_nonneg _) hle
    have hck : (⌈δ⌉₊ + 4 : ℝ) ≤ Ck := by dsimp [Ck]; push_cast; linarith
    calc (Computability.bitLen D_val : ℝ) ≤ 4 * Real.log ((D_val : ℝ) + 2) :=
          bitLen_le_four_mul_log_add_two D_val
      _ ≤ 4 * ((⌈δ⌉₊ + 4 : ℝ) * Lr) := mul_le_mul_of_nonneg_left hl (by norm_num)
      _ ≤ 4 * (Ck * Lr) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hck (by linarith only [hlog1])) (by norm_num)
      _ = 4 * Ck * Lr := by ring
  have hblProd : ∀ {P : ℕ}, (P : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β) →
      (Computability.bitLen P : ℝ) ≤ 4 * Ck * Lr := fun {P} hP ↦ by
    have hle : (P : ℝ) ≤ 8 * (n : ℝ) ^ ⌈2 * β⌉₊ := by
      have h1 : (n : ℝ) ^ (2 * β) ≤ (n : ℝ) ^ ⌈2 * β⌉₊ := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil _)
      linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) ⌈2 * β⌉₊]
    have hl := log_add_two_le_mul_log hn (Nat.cast_nonneg _) hle
    have hck : (⌈2 * β⌉₊ + 4 : ℝ) ≤ Ck := by dsimp [Ck]; push_cast; linarith
    calc (Computability.bitLen P : ℝ) ≤ 4 * Real.log ((P : ℝ) + 2) :=
          bitLen_le_four_mul_log_add_two P
      _ ≤ 4 * ((⌈2 * β⌉₊ + 4 : ℝ) * Lr) := mul_le_mul_of_nonneg_left hl (by norm_num)
      _ ≤ 4 * (Ck * Lr) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hck (by linarith only [hlog1])) (by norm_num)
      _ = 4 * Ck * Lr := by ring
  have hn2b : (n : ℝ) ^ β ≤ (n : ℝ) ^ (2 * β) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hblDimS := hblDim hDimS
  have hblDimT := hblDim hDimT
  have hblPS := hblProd (hProdS.trans (by linarith))
  have hblPT := hblProd (hProdT.trans (by linarith))
  have hblPST := hblProd (P := S.prodSize * T.prodSize) (by
    push_cast
    calc (S.prodSize : ℝ) * T.prodSize ≤ (n : ℝ) ^ β * (n : ℝ) ^ β :=
          mul_le_mul hProdS hProdT (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (2 * β) := by rw [← Real.rpow_add (by positivity)]; ring_nf
      _ ≤ 3 * (n : ℝ) ^ (2 * β) :=
          by linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (2 * β)])
  have hblL := hblProd (P := S.prodSize + T.prodSize + 1) (by push_cast; linarith)
  have hCkLr_le : Ck * Lr ≤ Ck * (n : ℝ) ^ α * Lr := by
    calc Ck * Lr = Ck * 1 * Lr := by ring
      _ ≤ Ck * (n : ℝ) ^ α * Lr := by gcongr
  have hna_le : (n : ℝ) ^ α ≤ Ck * (n : ℝ) ^ α * Lr := by
    calc (n : ℝ) ^ α = 1 * (n : ℝ) ^ α * 1 := by ring
      _ ≤ Ck * (n : ℝ) ^ α * Lr :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            hlog1 zero_le_one (by positivity)
  have hblK : (Computability.bitLen K : ℝ) ≤ 12 * Ck * (n : ℝ) ^ α * Lr := by
    have hadd : ∀ x y : ℕ, Computability.bitLen (x + y) ≤
        Computability.bitLen x + Computability.bitLen y := fun x y ↦ by
      refine bitLen_le_of_lt_two_pow (Nat.add_pos_left (Computability.bitLen_pos x) _) ?_
      have hx := bitLen_lt_two_pow x; have hy := bitLen_lt_two_pow y
      have hx1 : 1 ≤ 2 ^ Computability.bitLen x := Nat.one_le_two_pow
      have hy1 : 1 ≤ 2 ^ Computability.bitLen y := Nat.one_le_two_pow
      rw [pow_add]; nlinarith only [hx, hy, hx1, hy1]
    have h1 : Computability.bitLen K ≤ Computability.bitLen M +
        Computability.bitLen S.prodSize + Computability.bitLen T.prodSize :=
      (hadd (M + S.prodSize) T.prodSize).trans (Nat.add_le_add_right (hadd M S.prodSize) _)
    have h1r : (Computability.bitLen K : ℝ) ≤
        (Computability.bitLen M : ℝ) + (Computability.bitLen S.prodSize : ℝ) +
          (Computability.bitLen T.prodSize : ℝ) := by exact_mod_cast h1
    linarith
  have hbld : (Computability.bitLen d : ℝ) ≤ 4 * Lr :=
    (Nat.cast_le.mpr (Computability.bitLen_mono hdn)).trans (bitLen_le_four_mul_log_add_two n)
  have hFP_ub : (Computability.fastPolyOpCost (Computability.degSize h) qB : ℝ) ≤
      128 * (d : ℝ) * Lr ^ 2 * (qB : ℝ) ^ 2 := by
    have hd2 : Computability.degSize h ≤ 2 * d := by rw [Computability.degSize_def]; omega
    have hbl2d : (Computability.bitLen (2 * d) : ℝ) ≤ 8 * Lr := by
      have : (Computability.bitLen (2 * d) : ℝ) ≤ 2 * (Computability.bitLen d : ℝ) := by
        exact_mod_cast bitLen_two_mul_le d
      linarith
    have hfp_r : (Computability.fastPolyOpCost (Computability.degSize h) qB : ℝ) ≤
        2 * (d : ℝ) * (Computability.bitLen (2 * d) : ℝ) ^ 2 * (qB : ℝ) ^ 2 :=
      (Nat.cast_le.mpr (Computability.fastPolyOpCost_mono hd2 le_rfl)).trans_eq (by
        rw [Computability.fastPolyOpCost_def]; push_cast; ring)
    calc (Computability.fastPolyOpCost (Computability.degSize h) qB : ℝ)
        ≤ 2 * (d : ℝ) * (Computability.bitLen (2 * d) : ℝ) ^ 2 * (qB : ℝ) ^ 2 := hfp_r
      _ ≤ 2 * (d : ℝ) * (8 * Lr) ^ 2 * (qB : ℝ) ^ 2 := by gcongr
      _ = 128 * (d : ℝ) * Lr ^ 2 * (qB : ℝ) ^ 2 := by ring
  have hpS : (gapPreprocessProg.bitCost F mc (h, encodeGAP S) : ℝ) ≤
      3200000 * ((d : ℝ) * nμ * U) :=
    gapPreprocess_ub_of_mc hn hα hδ hμ hd1 hq_ge1 hbld hblM hDimS hProdS hblDimS hblPS (hmc S hMS)
  have hpT : (gapPreprocessProg.bitCost F mc (h, encodeGAP T) : ℝ) ≤
      3200000 * ((d : ℝ) * nμ * U) :=
    gapPreprocess_ub_of_mc hn hα hδ hμ hd1 hq_ge1 hbld hblM hDimT hProdT hblDimT hblPT (hmc T hMT)
  have hbsgs_term : 160 * ((S.prodSize : ℝ) + (T.prodSize : ℝ) + 1) *
      (Computability.bitLen (S.prodSize + T.prodSize + 1) : ℝ) ^ 3 *
      (Computability.fastPolyOpCost (Computability.degSize h) qB : ℝ) ≤
      4000000 * ((d : ℝ) * nμ * U) := by
    have hL3 : (S.prodSize : ℝ) + (T.prodSize : ℝ) + 1 ≤ 3 * (n : ℝ) ^ β := by linarith
    have hck : Ck ^ 3 ≤ Ck ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
    have hq2 : (qB : ℝ) ^ 2 ≤ (qB : ℝ) ^ 3 := pow_le_pow_right₀ hq_ge1 (by decide)
    have hnb_le : (n : ℝ) ^ β ≤ (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β :=
      le_add_of_nonneg_left (by positivity)
    dsimp only [U]
    calc 160 * ((S.prodSize : ℝ) + (T.prodSize : ℝ) + 1) *
          (Computability.bitLen (S.prodSize + T.prodSize + 1) : ℝ) ^ 3 *
          (Computability.fastPolyOpCost (Computability.degSize h) qB : ℝ)
        ≤ 160 * (3 * (n : ℝ) ^ β) * (4 * Ck * Lr) ^ 3 *
          (128 * (d : ℝ) * Lr ^ 2 * (qB : ℝ) ^ 2) := by gcongr
      _ = 3932160 * ((d : ℝ) * 1 * (Ck ^ 3 * (n : ℝ) ^ β * Lr ^ 5 * (qB : ℝ) ^ 2)) := by ring
      _ ≤ 3932160 * ((d : ℝ) * nμ *
          (Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3)) := by gcongr
      _ ≤ 4000000 * ((d : ℝ) * nμ *
          (Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hrem_term : 6 * ((S.dim : ℝ) + (T.dim : ℝ)) * (Computability.bitLen K : ℝ) +
      2 * (Computability.bitLen (S.prodSize * T.prodSize) : ℝ) + 25 ≤
      200 * ((d : ℝ) * nμ * U) := by
    have h1 : 6 * ((S.dim : ℝ) + (T.dim : ℝ)) * (Computability.bitLen K : ℝ) ≤
        144 * (Ck * (n : ℝ) ^ (α + δ) * Lr) := by
      calc 6 * ((S.dim : ℝ) + (T.dim : ℝ)) * (Computability.bitLen K : ℝ)
          ≤ 6 * (2 * (n : ℝ) ^ δ) * (12 * Ck * (n : ℝ) ^ α * Lr) :=
            mul_le_mul (by linarith) hblK (by positivity) (by positivity)
        _ = 144 * (Ck * ((n : ℝ) ^ α * (n : ℝ) ^ δ) * Lr) := by ring
        _ = 144 * (Ck * (n : ℝ) ^ (α + δ) * Lr) := by rw [hnad]
    have h2 : 2 * (Computability.bitLen (S.prodSize * T.prodSize) : ℝ) + 25 ≤
        33 * (Ck * (n : ℝ) ^ (α + δ) * Lr) := by
      have hn_ad1 : (1 : ℝ) ≤ (n : ℝ) ^ (α + δ) := Real.one_le_rpow hn1 (by linarith)
      have hck_lr : (1 : ℝ) ≤ Ck * Lr :=
        one_le_mul_of_one_le_of_one_le (by linarith) hlog1
      have : Ck * Lr ≤ Ck * (n : ℝ) ^ (α + δ) * Lr := by
        calc Ck * Lr = Ck * 1 * Lr := by ring
          _ ≤ Ck * (n : ℝ) ^ (α + δ) * Lr := by gcongr
      linarith
    have hub : Ck * (n : ℝ) ^ (α + δ) * Lr ≤ (d : ℝ) * nμ * U := by
      dsimp only [U]
      have hck : Ck ≤ Ck ^ 4 := le_self_pow₀ (by linarith) (by decide)
      have hlr : Lr ≤ Lr ^ 5 := le_self_pow₀ hlog1 (by decide)
      have hq3 : (1 : ℝ) ≤ (qB : ℝ) ^ 3 := one_le_pow₀ hq_ge1
      have hnad_le : (n : ℝ) ^ (α + δ) ≤ (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β :=
        le_add_of_nonneg_right (by positivity)
      calc Ck * (n : ℝ) ^ (α + δ) * Lr
          = 1 * 1 * (Ck * (n : ℝ) ^ (α + δ) * Lr * 1) := by ring
        _ ≤ (d : ℝ) * nμ *
            (Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Lr ^ 5 * (qB : ℝ) ^ 3) := by gcongr
    have hdnu0 : 0 ≤ (d : ℝ) * nμ * U := by dsimp only [U]; positivity
    linarith
  generalize (intervalPolyProg S T).bitCost F mc (h, (a, b)) = c_int at hcomb ⊢
  generalize gapPreprocessProg.bitCost F mc (h, encodeGAP S) = c_gS at hcomb hpS
  generalize gapPreprocessProg.bitCost F mc (h, encodeGAP T) = c_gT at hcomb hpT
  generalize Computability.fastPolyOpCost (Computability.degSize h) qB = c_fp at hcomb hbsgs_term
  generalize Computability.bitLen (S.prodSize + T.prodSize + 1) = bl_ST at hcomb hbsgs_term
  generalize Computability.bitLen K = bl_K at hcomb hrem_term
  generalize Computability.bitLen (S.prodSize * T.prodSize) = bl_pST at hcomb hrem_term
  have hcomb_r : (c_int : ℝ) ≤
      ((c_gS : ℝ) + (c_gT : ℝ)) +
      160 * ((S.prodSize : ℝ) + (T.prodSize : ℝ) + 1) * (bl_ST : ℝ) ^ 3 * (c_fp : ℝ) +
      (6 * ((S.dim : ℝ) + (T.dim : ℝ)) * (bl_K : ℝ) + 2 * (bl_pST : ℝ) + 25) :=
    (Nat.cast_le.mpr hcomb).trans_eq
      (by simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring)
  calc (c_int : ℝ)
      ≤ (3200000 * ((d : ℝ) * nμ * U) + 3200000 * ((d : ℝ) * nμ * U)) +
          4000000 * ((d : ℝ) * nμ * U) + 200 * ((d : ℝ) * nμ * U) :=
        hcomb_r.trans (add_le_add (add_le_add (add_le_add hpS hpT) hbsgs_term) hrem_term)
    _ ≤ 11000000 * ((d : ℝ) * nμ * U) := by
        rw [show (3200000 * ((d : ℝ) * nμ * U) + 3200000 * ((d : ℝ) * nμ * U)) +
          4000000 * ((d : ℝ) * nμ * U) + 200 * ((d : ℝ) * nμ * U) =
          10400200 * ((d : ℝ) * nμ * U) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by dsimp only [U]; positivity)
    _ = (d : ℝ) * nμ * (11000000 * Ck ^ 4 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
          Lr ^ 5 * (qB : ℝ) ^ 3) := by dsimp only [U]; ring

/-- Theorem 4.4 (`\label{thm:interval-polys}`, quasi-linear modular composition): under
`IsStrongDivisorPair n α β δ S T`, `intervalPolyProg S T` computes
`(∏ i ∈ Finset.Icc a b, diffPolySeq1 F S.toList T.toList i) %ₘ h` in at most
`h.natDegree * O((n ^ (α + δ) + n ^ β) * (log (n + 2)) ^ 5 * (bitLen |F|) ^ 3)` bit operations. -/
theorem intervalPolyProg_bitCost_quasiLinear_strongDivisorPair {F : Type u} [Field F] [Fintype F]
    {n : ℕ} {α β δ : ℝ} {S T : Nat.GeneralizedAP} (hn : 1 ≤ n)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hST : IsStrongDivisorPair n α β δ S T)
    {h : F[X]} (hh : h.Monic) (hd1 : 1 ≤ h.natDegree) (hdn : h.natDegree ≤ n)
    {a b : ℕ} (_ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ S.prodSize * T.prodSize) :
    ((intervalPolyProg S T).bitCost F Computability.quasiLinearMcCost (h, (a, b)) : ℝ) ≤
      (h.natDegree : ℝ) *
        (11000000 * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ) ^ 4 *
          ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
          (Real.log ((n : ℝ) + 2)) ^ 5 *
          (Computability.bitLen (Fintype.card F) : ℝ) ^ 3) := by
  have h0 := intervalPolyProg_bitCost_of_mc_le (F := F) Computability.quasiLinearMcCost
    (μ := 0) hn hα hβ hδ le_rfl hST hh hd1 hdn ?_ hab hb
  · rw [Real.rpow_zero, mul_one] at h0; exact h0
  · intro g hgm
    have hp := gapPreprocessProg_bitCost_quasiLinear_le (F := F) hh hd1 g hgm
    generalize gapPreprocessProg.bitCost F Computability.quasiLinearMcCost (h, encodeGAP g) = c_g
      at hp ⊢
    refine (Nat.cast_le.mpr hp).trans ?_
    rw [Real.rpow_zero]
    push_cast
    nlinarith [show 0 ≤ (2 * (g.dim : ℝ) + 1) *
      ((h.natDegree : ℝ) * (Computability.bitLen h.natDegree : ℝ) ^ 2 *
        (Computability.bitLen (Fintype.card F) : ℝ) ^ 2 *
        ((Computability.bitLen (Fintype.card F) : ℝ) +
          ((Computability.bitLen g.dim : ℝ) +
            (Computability.bitLen ⌊Real.exp ((n : ℝ) ^ α)⌋₊ : ℝ)))) by positivity]

/-- Theorem 4.4 (`\label{thm:interval-polys}`, Kedlaya–Umans `kuMcCost ε`): under
`IsStrongDivisorPair n α β δ S T` and `0 ≤ ε ≤ 1`, `intervalPolyProg S T` runs in at most
`h.natDegree * n ^ ε * O((n ^ (α + δ) + n ^ β) * (log (n + 2)) ^ 5 * (bitLen |F|) ^ 3)` bit
operations. -/
theorem intervalPolyProg_bitCost_ku_strongDivisorPair {F : Type u} [Field F] [Fintype F]
    {n : ℕ} {α β δ ε : ℝ} {S T : Nat.GeneralizedAP} (hn : 1 ≤ n)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hST : IsStrongDivisorPair n α β δ S T)
    {h : F[X]} (hh : h.Monic) (hd1 : 1 ≤ h.natDegree) (hdn : h.natDegree ≤ n)
    {a b : ℕ} (_ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ S.prodSize * T.prodSize) :
    ((intervalPolyProg S T).bitCost F (Computability.kuMcCost ε) (h, (a, b)) : ℝ) ≤
      (h.natDegree : ℝ) * (n : ℝ) ^ ε *
        (11000000 * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈δ⌉₊ + 6 : ℕ) : ℝ) ^ 4 *
          ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
          (Real.log ((n : ℝ) + 2)) ^ 5 *
          (Computability.bitLen (Fintype.card F) : ℝ) ^ 3) := by
  refine intervalPolyProg_bitCost_of_mc_le (F := F) (Computability.kuMcCost ε)
    (μ := ε) hn hα hβ hδ hε0 hST hh hd1 hdn ?_ hab hb
  intro g hgm
  have hp := gapPreprocessProg_bitCost_ku_le (F := F) hε0 hh hd1 g hgm
  generalize gapPreprocessProg.bitCost F (Computability.kuMcCost ε) (h, encodeGAP g) = c_g at hp ⊢
  have hceil := ceil_add_one_rpow_le hd1 hdn hε0 hε1
  push_cast at hceil
  have hbld_sq : (1 : ℝ) ≤ (Computability.bitLen h.natDegree : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Computability.bitLen_pos h.natDegree)
  refine (Nat.cast_le.mpr hp).trans ?_
  set M := ⌊Real.exp ((n : ℝ) ^ α)⌋₊
  set qB : ℝ := (Computability.bitLen (Fintype.card F) : ℝ)
  set A : ℝ := (Computability.bitLen g.dim : ℝ) + (Computability.bitLen M : ℝ)
  have ht1 : 1400 * (⌈((h.natDegree : ℝ) + 1) ^ (1 + ε)⌉₊ : ℝ) *
      (Computability.bitLen h.natDegree : ℝ) ^ 2 * qB ^ 2 *
        (qB + (Computability.bitLen g.dim : ℝ) + (Computability.bitLen M : ℝ)) ≤
      7000 * (h.natDegree : ℝ) * (n : ℝ) ^ ε *
        (Computability.bitLen h.natDegree : ℝ) ^ 2 * qB ^ 2 * (qB + A) := by
    have hqA : qB + (Computability.bitLen g.dim : ℝ) + (Computability.bitLen M : ℝ) = qB + A := by
      dsimp only [A]; ring
    rw [hqA]
    have := mul_le_mul_of_nonneg_right hceil
      (by positivity : 0 ≤ 1400 * (Computability.bitLen h.natDegree : ℝ) ^ 2 * qB ^ 2 * (qB + A))
    linarith
  have ht2 : 4 * (g.prodSize : ℝ) * (⌈((h.natDegree : ℝ) + 1) ^ (1 + ε)⌉₊ : ℝ) * qB ^ 2 ≤
      32 * (g.prodSize : ℝ) * (h.natDegree : ℝ) * (n : ℝ) ^ ε *
        (Computability.bitLen h.natDegree : ℝ) ^ 2 * qB ^ 2 := by
    calc 4 * (g.prodSize : ℝ) * (⌈((h.natDegree : ℝ) + 1) ^ (1 + ε)⌉₊ : ℝ) * qB ^ 2
        ≤ 4 * (g.prodSize : ℝ) * (5 * (h.natDegree : ℝ) * (n : ℝ) ^ ε) * 1 * qB ^ 2 := by
          have := mul_le_mul_of_nonneg_right hceil (by positivity : 0 ≤
            4 * (g.prodSize : ℝ) * qB ^ 2)
          linarith
      _ ≤ 4 * (g.prodSize : ℝ) * (5 * (h.natDegree : ℝ) * (n : ℝ) ^ ε) *
          (Computability.bitLen h.natDegree : ℝ) ^ 2 * qB ^ 2 := by gcongr
      _ ≤ 32 * (g.prodSize : ℝ) * (h.natDegree : ℝ) * (n : ℝ) ^ ε *
          (Computability.bitLen h.natDegree : ℝ) ^ 2 * qB ^ 2 := by
          nlinarith [show 0 ≤ (g.prodSize : ℝ) * (h.natDegree : ℝ) * (n : ℝ) ^ ε *
            (Computability.bitLen h.natDegree : ℝ) ^ 2 * qB ^ 2 by positivity]
  push_cast [M, qB, A] at ht1 ht2 ⊢
  have hmul1 := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 2 * (g.dim : ℝ) + 1)
  linarith only [hmul1, ht2]

/-- Theorem 4.4 (`\label{thm:interval-polys}`, `distinct_degree_factor.tex` lines 236–242):
assuming `StrongDivisorConjecture α β` (`0 ≤ α`, `0 ≤ β`), for every `η > 0` and every threshold
`N`, there exist `n ≥ N` and generalized arithmetic progressions `S, T` satisfying
`IsStrongDivisorPair n α β (o n) S T` such that for every finite field `F`, every monic polynomial
`h : F[X]` of degree `1 ≤ deg(h) ≤ n`, and every interval `1 ≤ a ≤ b ≤ |S| * |T|`,
`intervalPolyProg S T` computes `(∏ i ∈ [a, b], g_i(X)) %ₘ h` in at most
`deg(h) * n ^ (max α β + η) * (bitLen |F|) ^ 3` bit operations under quasi-linear modular
composition (and `deg(h) * n ^ (max α β + ε + η) * (bitLen |F|) ^ 3` under `kuMcCost ε`). -/
theorem interval_polynomials_of_strongDivisorConjecture {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hSDC : StrongDivisorConjecture α β) {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∃ n ≥ N, ∃ (δ : ℝ) (S T : Nat.GeneralizedAP), 0 ≤ δ ∧ IsStrongDivisorPair n α β δ S T ∧
      (∀ (F : Type u) [Field F] [Fintype F] (h : F[X]),
        h.Monic → 1 ≤ h.natDegree → h.natDegree ≤ n →
        ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ S.prodSize * T.prodSize →
          (intervalPolyProg S T).eval F (h, (a, b)) =
            (∏ i ∈ Finset.Icc a b, diffPolySeq1 F S.toList T.toList i) %ₘ h ∧
          ((intervalPolyProg S T).bitCost F Computability.quasiLinearMcCost (h, (a, b)) : ℝ) ≤
            (h.natDegree : ℝ) * (n : ℝ) ^ (max α β + η) *
              (Computability.bitLen (Fintype.card F) : ℝ) ^ 3 ∧
          ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
            ((intervalPolyProg S T).bitCost F (Computability.kuMcCost ε) (h, (a, b)) : ℝ) ≤
              (h.natDegree : ℝ) * (n : ℝ) ^ (max α β + ε + η) *
                (Computability.bitLen (Fintype.card F) : ℝ) ^ 3) := by
  obtain ⟨o, ho0, hot, hInf⟩ := strongDivisorConjecture_iff.mp hSDC
  have hη2 : 0 < η / 2 := by positivity
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hot (η / 2) hη2
  obtain ⟨C_log, hC_log1, hC_log⟩ := log_add_two_pow_le_rpow 5 hη4
  set C₀ : ℝ := ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈η / 2⌉₊ + 6 : ℕ) : ℝ)
  set K_const : ℝ := 22000000 * C₀ ^ 4 * C_log
  set N₂ : ℕ := ⌈K_const ^ (4 / η)⌉₊ + 2
  obtain ⟨n, hn_max, S, T, hST⟩ := hInf (max N (max N₁ N₂))
  have hnN : N ≤ n := (le_max_left _ _).trans hn_max
  have hn1_nat : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_max
  have hn2_nat : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_max
  have hn_pos : 1 ≤ n := by omega
  have hn_r1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have ho_lt : o n ≤ η / 2 := by
    have hd := hN₁ n hn1_nat
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ho0 n)] at hd; exact hd.le
  have hCk_le : ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈o n⌉₊ + 6 : ℕ) : ℝ) ≤ C₀ := by
    dsimp only [C₀]
    exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left (Nat.ceil_mono ho_lt) _) 6
  have hsum_rpow : (n : ℝ) ^ (α + o n) + (n : ℝ) ^ β ≤ 2 * (n : ℝ) ^ (max α β + η / 2) := by
    have h1 : (n : ℝ) ^ (α + o n) ≤ (n : ℝ) ^ (max α β + η / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn_r1 (by linarith [le_max_left α β])
    have h2 : (n : ℝ) ^ β ≤ (n : ℝ) ^ (max α β + η / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn_r1 (by linarith [le_max_right α β])
    linarith
  have hK_le_n : K_const ≤ (n : ℝ) ^ (η / 4) := by
    have hK1 : 1 ≤ K_const := by
      dsimp only [K_const]
      have h1C0 : (1 : ℝ) ≤ C₀ := by
        dsimp [C₀]; exact_mod_cast (by omega : 1 ≤ ⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈η / 2⌉₊ + 6)
      have h1C0_4 : (1 : ℝ) ≤ C₀ ^ 4 := one_le_pow₀ h1C0
      nlinarith only [h1C0_4, hC_log1]
    have hbase : K_const ^ (4 / η) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈K_const ^ (4 / η)⌉₊ ≤ n))
    calc K_const = (K_const ^ (4 / η)) ^ (η / 4) := by
          rw [← Real.rpow_mul (by positivity), show (4 / η) * (η / 4) = 1 by field_simp,
            Real.rpow_one]
      _ ≤ (n : ℝ) ^ (η / 4) := Real.rpow_le_rpow (by positivity) hbase hη4.le
  have hfactor : 11000000 * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈o n⌉₊ + 6 : ℕ) : ℝ) ^ 4 *
      ((n : ℝ) ^ (α + o n) + (n : ℝ) ^ β) * (Real.log ((n : ℝ) + 2)) ^ 5 ≤
      (n : ℝ) ^ (max α β + η) := by
    have hlog5 := hC_log n hn_pos
    have hlog_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ 5 :=
      pow_nonneg (le_trans zero_le_one (one_le_log_add_two hn_pos)) 5
    calc 11000000 * ((⌈α⌉₊ + ⌈2 * β⌉₊ + ⌈o n⌉₊ + 6 : ℕ) : ℝ) ^ 4 *
          ((n : ℝ) ^ (α + o n) + (n : ℝ) ^ β) * (Real.log ((n : ℝ) + 2)) ^ 5
        ≤ 11000000 * C₀ ^ 4 * (2 * (n : ℝ) ^ (max α β + η / 2)) *
          (C_log * (n : ℝ) ^ (η / 4)) :=
          mul_le_mul
            (mul_le_mul
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hCk_le 4) (by norm_num))
              hsum_rpow (by positivity) (by positivity))
            hlog5 hlog_nn (by positivity)
      _ = K_const * (n : ℝ) ^ (max α β + η / 2) * (n : ℝ) ^ (η / 4) := by
          dsimp only [K_const]; ring
      _ ≤ (n : ℝ) ^ (η / 4) * (n : ℝ) ^ (max α β + η / 2) * (n : ℝ) ^ (η / 4) := by gcongr
      _ = (n : ℝ) ^ (max α β + η) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
          congr 1; ring
  refine ⟨n, hnN, o n, S, T, ho0 n, hST, ?_⟩
  intro F _ _ h hh hd1 hdn a b ha hab hb
  refine ⟨intervalPolyProg_eval S T hh ha hab hb, ?_, fun ε hε0 hε1 ↦ ?_⟩
  · refine (intervalPolyProg_bitCost_quasiLinear_strongDivisorPair hn_pos hα hβ (ho0 n) hST
      hh hd1 hdn ha hab hb).trans ?_
    calc (h.natDegree : ℝ) * (_ * (Computability.bitLen (Fintype.card F) : ℝ) ^ 3)
        ≤ (h.natDegree : ℝ) * ((n : ℝ) ^ (max α β + η) *
            (Computability.bitLen (Fintype.card F) : ℝ) ^ 3) := by gcongr
      _ = (h.natDegree : ℝ) * (n : ℝ) ^ (max α β + η) *
            (Computability.bitLen (Fintype.card F) : ℝ) ^ 3 := by ring
  · refine (intervalPolyProg_bitCost_ku_strongDivisorPair hn_pos hα hβ (ho0 n) hε0 hε1 hST
      hh hd1 hdn ha hab hb).trans ?_
    calc (h.natDegree : ℝ) * (n : ℝ) ^ ε * (_ * (Computability.bitLen (Fintype.card F) : ℝ) ^ 3)
        ≤ (h.natDegree : ℝ) * (n : ℝ) ^ ε * ((n : ℝ) ^ (max α β + η) *
            (Computability.bitLen (Fintype.card F) : ℝ) ^ 3) := by gcongr
      _ = (h.natDegree : ℝ) * ((n : ℝ) ^ ε * (n : ℝ) ^ (max α β + η)) *
            (Computability.bitLen (Fintype.card F) : ℝ) ^ 3 := by ring
      _ = (h.natDegree : ℝ) * (n : ℝ) ^ (max α β + ε + η) *
            (Computability.bitLen (Fintype.card F) : ℝ) ^ 3 := by
          rw [← Real.rpow_add (by positivity), show ε + (max α β + η) = max α β + ε + η by ring]

end IntervalPolyTheorem

end Papers.arxiv_2511_10851
