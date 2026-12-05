module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Keppeler, Malin Sjodahl, Bernanda
   Telalovic, "An $N$-independent tensor decomposition for SU($N$)", arXiv:2507.22981 (v1),
   https://arxiv.org/abs/2507.22981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22981.BarredMultiplication
public import Papers.arxiv_2507_22981.PairDimension
public import Papers.arxiv_2507_22981.PairOrdExamples
public import Papers.arxiv_2507_22981.AppendixC

/-!
# Conjugation Symmetry and Worked Examples for Pair-by-Barred Multiplication

This module proves injectivity of `YoungDiagramPair.toDominantWeight`, rank-threshold vanishing
of `pairBarMultiplicity`, and the conjugation symmetry $P \otimes \overline{\mu} \cong
\overline{\overline{P} \otimes \mu}$, implements verified executable walk enumerators
(`pairBarTableauxFin`, `pairBarRanksFin`), and verifies the worked examples from Section 5.2
and Appendix C of *An $N$-independent tensor decomposition for $\mathrm{SU}(N)$*
(`arXiv:2507.22981v1`) by Stefan Keppeler, Malin Sjodahl, and Bernanda Telalovic under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_22981.YoungDiagramPair.toDominantWeight_injective`,
  `pairBarMultiplicity_eq_zero_of_minRank_lt`, `pairBarMultiplicity_eq_pairOrdMultiplicity_conj`:
  injectivity on composite dominant weights and exact conjugation symmetry between
  $P \otimes \overline{\mu}$ and $\overline{P} \otimes \mu$.
* `Papers.arxiv_2507_22981.pairBarColWordFin`, `pairBarMinRankFin`, `pairBarTableauxFin`,
  `pairBarRanksFin`, `pairBarMultiplicity_ofPartList`: verified executable enumerator for
  pair-by-barred semitableau chains.
* `Papers.arxiv_2507_22981.pairBar_example_box`, `pairBar_example_two_one`,
  `pairBar_example_two_one_appendixC`: worked examples from Section 5.2 (eqs. 5.8–5.14) and
  Appendix C (eqs. C.1–C.4).

## Source correspondence

* `main.tex` (`arXiv:2507.22981v1`):
  - Section 5.2, eqs. `\label{eq:Nc_general_adding_box}`
    and `\label{eq:pair x 21bar N-dep}`–`\label{eq:eq:pair x 21bar final}`:
    `pairBar_example_box`, `pairBar_example_two_one`.
  - Appendix C, eqs.
    `\label{eq:pair x 21bar N-dep copy}`–`\label{eq:pair x 21bar barred labels}`:
    Appendix C $N = 4$ checks in `pairBar_example_two_one_appendixC`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22981

open Finset TauCeti

/-! ### Injectivity and conjugation symmetry -/

/-- For every rank $N \ge \max(N_{\min}(P), N_{\min}(Q))$, the composite dominant weight map
`P ↦ P.toDominantWeight N hP` is injective. -/
theorem YoungDiagramPair.toDominantWeight_injective {N : ℕ} {P Q : YoungDiagramPair}
    (hP : P.minRank ≤ N) (hQ : Q.minRank ≤ N) :
    P.toDominantWeight N hP = Q.toDominantWeight N hQ → P = Q := by
  intro heq
  have hdisj : ∀ (R : YoungDiagramPair), R.minRank ≤ N → ∀ i < N,
      R.ordinary.rowLen i = 0 ∨ R.barred.rowLen (N - 1 - i) = 0 := fun R hR i hi ↦ by
    by_contra h; push Not at h
    have ho := YoungDiagram.lt_colLen_zero_of_mem
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h.1))
    have hb := YoungDiagram.lt_colLen_zero_of_mem
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h.2))
    rw [YoungDiagramPair.minRank_def] at hR; omega
  have hrow_lt : ∀ i < N, P.ordinary.rowLen i = Q.ordinary.rowLen i ∧
      P.barred.rowLen (N - 1 - i) = Q.barred.rowLen (N - 1 - i) := fun i hi ↦ by
    have hcoord := congrFun (congrArg Subtype.val heq) ⟨i, hi⟩
    rw [YoungDiagramPair.toDominantWeight_apply, YoungDiagramPair.toDominantWeight_apply] at hcoord
    dsimp only at hcoord
    rcases hdisj P hP i hi with hPo | hPb <;> rcases hdisj Q hQ i hi with hQo | hQb <;> omega
  ext1 <;> apply YoungDiagram.rowLen_injective <;> ext i
  · by_cases hi : i < N
    · have h := (hrow_lt (N - 1 - i) (by omega)).2
      rwa [show N - 1 - (N - 1 - i) = i by omega] at h
    · have hPb : P.barred.colLen 0 ≤ i := by rw [YoungDiagramPair.minRank_def] at hP; omega
      have hQb : Q.barred.colLen 0 ≤ i := by rw [YoungDiagramPair.minRank_def] at hQ; omega
      rw [P.barred.rowLen_eq_zero_of_colLen_le hPb, Q.barred.rowLen_eq_zero_of_colLen_le hQb]
  · by_cases hi : i < N
    · exact (hrow_lt i hi).1
    · have hPo : P.ordinary.colLen 0 ≤ i := by rw [YoungDiagramPair.minRank_def] at hP; omega
      have hQo : Q.ordinary.colLen 0 ≤ i := by rw [YoungDiagramPair.minRank_def] at hQ; omega
      rw [P.ordinary.rowLen_eq_zero_of_colLen_le hPo, Q.ordinary.rowLen_eq_zero_of_colLen_le hQo]

/-- Whenever $N < N_{\min}(P)$, $N < \ell(\mu)$, or $N < N_{\min}(Q)$, the pair-by-barred
multiplicity `pairBarMultiplicity P μ Q N` is zero. -/
theorem pairBarMultiplicity_eq_zero_of_minRank_lt {P Q : YoungDiagramPair} {μ : YoungDiagram}
    {N : ℕ} (h : N < P.minRank ∨ N < μ.colLen 0 ∨ N < Q.minRank) :
    pairBarMultiplicity P μ Q N = 0 := by
  rw [pairBarMultiplicity_def]
  have : IsEmpty {T : PairBarTableau P μ // T.minRank ≤ N ∧ T.finalPair = Q} :=
    ⟨fun ⟨T, hTN, hfin⟩ ↦ by
      rcases h with h1 | h2 | h3
      · exact absurd (T.init_minRank_le.trans hTN) (not_le_of_gt h1)
      · exact absurd (T.colLen_zero_le_minRank.trans hTN) (not_le_of_gt h2)
      · exact absurd (hfin ▸ T.finalPair_minRank_le.trans hTN) (not_le_of_gt h3)⟩
  simp

private theorem pairOrdMultiplicity_eq_zero_of_minRank_lt {P Q : YoungDiagramPair}
    {μ : YoungDiagram} {N : ℕ} (h : N < P.minRank ∨ N < Q.minRank) :
    pairOrdMultiplicity P μ Q N = 0 := by
  rw [pairOrdMultiplicity_def]
  have : IsEmpty {T : PairOrdTableau P μ // T.minRank ≤ N ∧ T.finalPair = Q} :=
    ⟨fun ⟨T, hTN, hfin⟩ ↦ by
      rcases h with h1 | h2
      · exact absurd (T.init_minRank_le.trans hTN) (not_le_of_gt h1)
      · exact absurd (hfin ▸ T.finalPair_minRank_le.trans hTN) (not_le_of_gt h2)⟩
  simp

private theorem integral_finset_sum_c {α ι E : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsum_int : ∀ t : Finset ι, (∀ j ∈ t, MeasureTheory.Integrable (f j) μ) →
        MeasureTheory.Integrable (fun a ↦ ∑ j ∈ t, f j a) μ := fun t ht ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert k u hku ihu =>
        simp only [Finset.sum_insert hku]
        exact (ht k (Finset.mem_insert_self k u)).add
          (ihu fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact (MeasureTheory.integral_add (hf i (Finset.mem_insert_self i s))
      (hsum_int s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).trans
      (by rw [ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)])

/-- **Conjugation symmetry** $P \otimes \overline{\mu} \cong \overline{\overline{P} \otimes \mu}$:
for all ranks $N \ge \max(N_{\min}(P), \ell(\mu))$ and every pair $Q$, the multiplicity of $Q$ in
$P \otimes \overline{\mu}$ equals the multiplicity of $\overline{Q}$ in
$\overline{P} \otimes \mu$. -/
theorem pairBarMultiplicity_eq_pairOrdMultiplicity_conj {P Q : YoungDiagramPair}
    {μ : YoungDiagram} {N : ℕ} (hP : P.minRank ≤ N) (hμ : μ.colLen 0 ≤ N) :
    pairBarMultiplicity P μ Q N = pairOrdMultiplicity P.conj μ Q.conj N := by
  by_cases hQ_lt : N < Q.minRank
  · rw [pairBarMultiplicity_eq_zero_of_minRank_lt (Or.inr (Or.inr hQ_lt)),
      pairOrdMultiplicity_eq_zero_of_minRank_lt (Or.inr (by simpa using hQ_lt))]
  have hQ : Q.minRank ≤ N := not_lt.mp hQ_lt
  have hPc : P.conj.minRank ≤ N := by simpa using hP
  have hQc : Q.conj.minRank ≤ N := by simpa using hQ
  have hint_prod : ∀ l m : DominantWeight N,
      MeasureTheory.Integrable (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        unitaryWeylChar N l U⁻¹ * unitaryWeylChar N m U)
        (haarProb (Matrix.unitaryGroup (Fin N) ℂ)) := fun l m ↦
    integrable_continuousMap (Matrix.unitaryGroup (Fin N) ℂ)
      ⟨fun U ↦ unitaryWeylChar N l U⁻¹ * unitaryWeylChar N m U,
        ((unitaryWeylChar N l).continuous.comp continuous_inv).mul
          (unitaryWeylChar N m).continuous⟩
  have hlhs : ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      unitaryWeylChar N (Q.toDominantWeight N hQ) U⁻¹ *
        (unitaryWeylChar N (P.toDominantWeight N hP) U *
          unitaryWeylChar N (weightOfShape N μ).dual U)
      ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      (pairBarMultiplicity P μ Q N : ℂ) := by
    have hfun : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        unitaryWeylChar N (Q.toDominantWeight N hQ) U⁻¹ *
          (unitaryWeylChar N (P.toDominantWeight N hP) U *
            unitaryWeylChar N (weightOfShape N μ).dual U)) =
        fun U ↦ ∑ R ∈ (pairBarActiveSupport P μ N).attach,
          (pairBarMultiplicity P μ R.1 N : ℂ) *
            (unitaryWeylChar N (Q.toDominantWeight N hQ) U⁻¹ *
              unitaryWeylChar N
                (R.1.toDominantWeight N (minRank_le_of_mem_pairBarActiveSupport R.2)) U) := by
      ext U
      rw [unitaryWeylChar_mul_dual_eq_sum_pairBarMultiplicity hP hμ U, Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      ring
    rw [hfun, integral_finset_sum_c fun R _ ↦ (hint_prod _ _).const_mul _]
    have hterm : ∀ R : {R // R ∈ pairBarActiveSupport P μ N},
        (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          (pairBarMultiplicity P μ R.1 N : ℂ) *
            (unitaryWeylChar N (Q.toDominantWeight N hQ) U⁻¹ *
              unitaryWeylChar N
                (R.1.toDominantWeight N (minRank_le_of_mem_pairBarActiveSupport R.2)) U)
          ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ)) =
        if Q = R.1 then (pairBarMultiplicity P μ R.1 N : ℂ) else 0 := fun R ↦ by
      rw [MeasureTheory.integral_const_mul, integral_haarProb_unitaryWeylChar_mul_inv]
      by_cases hQR : Q = R.1
      · simp [hQR]
      · have hne : Q.toDominantWeight N hQ ≠
            R.1.toDominantWeight N (minRank_le_of_mem_pairBarActiveSupport R.2) :=
          fun heq ↦ hQR (YoungDiagramPair.toDominantWeight_injective hQ _ heq)
        simp [hQR, hne]
    simp_rw [hterm]
    by_cases hmem : Q ∈ pairBarActiveSupport P μ N
    · rw [Finset.sum_eq_single ⟨Q, hmem⟩]
      · simp
      · intro R _ hne
        have hQR : Q ≠ R.1 := fun h ↦ hne (Subtype.ext h.symm)
        simp [hQR]
      · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
    · rw [Finset.sum_eq_zero]
      · have hzero : pairBarMultiplicity P μ Q N = 0 := by
          by_contra hpos
          exact hmem (mem_pairBarActiveSupport.mpr (Nat.pos_of_ne_zero hpos))
        simp [hzero]
      · intro R _
        have hQR : Q ≠ R.1 := fun h ↦ hmem (h ▸ R.2)
        simp [hQR]
  have hrhs : ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      unitaryWeylChar N (Q.toDominantWeight N hQ) U⁻¹ *
        (unitaryWeylChar N (P.toDominantWeight N hP) U *
          unitaryWeylChar N (weightOfShape N μ).dual U)
      ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      (pairOrdMultiplicity P.conj μ Q.conj N : ℂ) := by
    have hfun : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        unitaryWeylChar N (Q.toDominantWeight N hQ) U⁻¹ *
          (unitaryWeylChar N (P.toDominantWeight N hP) U *
            unitaryWeylChar N (weightOfShape N μ).dual U)) =
        fun U ↦ ∑ R ∈ (pairOrdActiveSupport P.conj μ N).attach,
          (pairOrdMultiplicity P.conj μ R.1 N : ℂ) *
            (unitaryWeylChar N
                (R.1.toDominantWeight N (minRank_le_of_mem_pairOrdActiveSupport R.2)) U⁻¹ *
              unitaryWeylChar N (Q.conj.toDominantWeight N hQc) U) := by
      ext U
      have hQ_eq : unitaryWeylChar N (Q.toDominantWeight N hQ) U⁻¹ =
          unitaryWeylChar N (Q.conj.toDominantWeight N hQc) U := by
        rw [← YoungDiagramPair.dual_toDominantWeight N Q hQ, unitaryWeylChar_dual]
      have hP_eq : unitaryWeylChar N (P.toDominantWeight N hP) U =
          unitaryWeylChar N (P.conj.toDominantWeight N hPc) U⁻¹ := by
        rw [← YoungDiagramPair.dual_toDominantWeight N P hP, unitaryWeylChar_dual, inv_inv]
      have hμ_eq : unitaryWeylChar N (weightOfShape N μ).dual U =
          unitaryWeylChar N (weightOfShape N μ) U⁻¹ :=
        unitaryWeylChar_dual N (weightOfShape N μ) U
      rw [hQ_eq, hP_eq, hμ_eq, unitaryWeylChar_mul_ordinary_eq_sum_pairOrdMultiplicity hPc hμ U⁻¹,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      ring
    rw [hfun, integral_finset_sum_c fun R _ ↦ (hint_prod _ _).const_mul _]
    have hterm : ∀ R : {R // R ∈ pairOrdActiveSupport P.conj μ N},
        (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          (pairOrdMultiplicity P.conj μ R.1 N : ℂ) *
            (unitaryWeylChar N
                (R.1.toDominantWeight N (minRank_le_of_mem_pairOrdActiveSupport R.2)) U⁻¹ *
              unitaryWeylChar N (Q.conj.toDominantWeight N hQc) U)
          ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ)) =
        if Q.conj = R.1 then (pairOrdMultiplicity P.conj μ R.1 N : ℂ) else 0 := fun R ↦ by
      rw [MeasureTheory.integral_const_mul, integral_haarProb_unitaryWeylChar_mul_inv]
      by_cases hQR : Q.conj = R.1
      · simp [hQR]
      · have hne : R.1.toDominantWeight N (minRank_le_of_mem_pairOrdActiveSupport R.2) ≠
            Q.conj.toDominantWeight N hQc :=
          fun heq ↦ hQR (YoungDiagramPair.toDominantWeight_injective _ hQc heq).symm
        simp [hQR, hne]
    simp_rw [hterm]
    by_cases hmem : Q.conj ∈ pairOrdActiveSupport P.conj μ N
    · rw [Finset.sum_eq_single ⟨Q.conj, hmem⟩]
      · simp
      · intro R _ hne
        have hQR : Q.conj ≠ R.1 := fun h ↦ hne (Subtype.ext h.symm)
        simp [hQR]
      · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
    · rw [Finset.sum_eq_zero]
      · have hzero : pairOrdMultiplicity P.conj μ Q.conj N = 0 := by
          by_contra hpos
          exact hmem (mem_pairOrdActiveSupport.mpr (Nat.pos_of_ne_zero hpos))
        simp [hzero]
      · intro R _
        have hQR : Q.conj ≠ R.1 := fun h ↦ hmem (h ▸ R.2)
        simp [hQR]
  exact Nat.cast_injective (hlhs.symm.trans hrhs)

/-! ### Executable walk enumerator for pair-by-barred multiplication -/

/-- Executable barred column reading word of a partition-list step chain. -/
def pairBarColWordFin {K : ℕ} (st : Fin (K + 1) → List ℕ × List ℕ) : List ℕ :=
  ((List.range ((st (Fin.last K)).1.getD 0 0)).reverse.flatMap fun c ↦
    (List.range (st (Fin.last K)).1.length).flatMap fun r ↦
      (List.finRange K).flatMap fun m : Fin K ↦
        if (st m.castSucc).1.getD r 0 ≤ c ∧ c < (st m.succ).1.getD r 0
        then [K - m.1] else []) ++
  ((List.range ((st 0).2.getD 0 0)).flatMap fun c' ↦
    (List.range (st 0).2.length).reverse.flatMap fun i ↦
      (List.finRange K).flatMap fun m : Fin K ↦
        if (st m.succ).2.getD i 0 ≤ c' ∧ c' < (st m.castSucc).2.getD i 0
        then [K - m.1] else [])

/-- Executable minimum rank $N_{\min}$ of a pair-by-barred partition-list step chain. -/
def pairBarMinRankFin {K : ℕ} (st : Fin (K + 1) → List ℕ × List ℕ) : ℕ :=
  ((List.finRange K).map fun m ↦ (st m.succ).1.length + (st m.castSucc).2.length).foldr max
    ((st 0).1.length + (st 0).2.length)

private theorem foldr_max_map_eq_sup {α : Type*} [DecidableEq α] (f : α → ℕ) (b : ℕ)
    (l : List α) : (l.map f).foldr max b = l.toFinset.sup f ⊔ b := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons, List.toFinset_cons, Finset.sup_insert, ih,
      sup_assoc]

private theorem getElem?_getD_rowLens (μ : YoungDiagram) (i : ℕ) :
    μ.rowLens[i]?.getD 0 = μ.rowLen i := by
  rw [← List.getD_eq_getElem?_getD, μ.getD_rowLens]

private def stepPairBarList (ck : ℕ) (p : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  (partLists (p.1.sum + ck) (p.1.headD 0 + 1)).flatMap fun b' ↦
    ((partLists p.2.length (p.2.headD 0)).filter fun o' ↦
      b'.sum + p.2.sum == p.1.sum + o'.sum + ck &&
        isVertStripBool b' p.1 (b'.sum - p.1.sum) &&
        isVertStripBool p.2 o' (p.2.sum - o'.sum)).map (b', ·)

private theorem nodup_stepPairBarList (ck : ℕ) (p : List ℕ × List ℕ) :
    (stepPairBarList ck p).Nodup :=
  List.nodup_flatMap.mpr
    ⟨fun _ _ ↦ ((nodup_partLists _ _).filter _).map fun _ _ h ↦ (Prod.mk.inj h).2,
     (nodup_partLists _ _).imp fun hne _ h1 h2 ↦ by
       obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
       exact hne (Prod.mk.inj heq).1.symm⟩

private def rawPairBarFin (b0 o0 m0 : List ℕ) : ∀ k : ℕ, List (Fin (k + 1) → List ℕ × List ℕ)
  | 0 => [fun _ ↦ (b0, o0)]
  | k + 1 =>
    let ck := (m0.filter fun x ↦ decide (m0.headD 0 - 1 - k < x)).length
    (rawPairBarFin b0 o0 m0 k).flatMap fun st ↦
      (stepPairBarList ck (st (Fin.last k))).map (Fin.snoc st)

private theorem nodup_rawPairBarFin (b0 o0 m0 : List ℕ) :
    ∀ k : ℕ, (rawPairBarFin b0 o0 m0 k).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => List.nodup_flatMap.mpr
      ⟨fun _ _ ↦ (nodup_stepPairBarList _ _).map fun _ _ h ↦ by
         simpa using congrFun h (Fin.last (k + 1)),
       (nodup_rawPairBarFin b0 o0 m0 k).imp fun hne _ h1 h2 ↦ by
         obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
         exact hne (funext fun s ↦ by simpa using (congrFun heq s.castSucc).symm)⟩

/-- Executable enumerator of all valid `PairBarTableau` partition-list chains. -/
def pairBarTableauxFin (b0 o0 m0 : List ℕ) : List (Fin (m0.headD 0 + 1) → List ℕ × List ℕ) :=
  (rawPairBarFin b0 o0 m0 (m0.headD 0)).filter fun st ↦
    decide (IsAdmissibleSeq (pairBarColWordFin st))

/-- Minimum ranks $N_{\min}$ of valid `PairBarTableau` chains ending at `(bQ, oQ)`. -/
def pairBarRanksFin (b0 o0 m0 bQ oQ : List ℕ) : List ℕ :=
  (pairBarTableauxFin b0 o0 m0).filterMap fun st ↦
    if st (Fin.last (m0.headD 0)) = (bQ, oQ) then some (pairBarMinRankFin st) else none

private theorem mem_rawPairBarFin_iff {b0 o0 m0 : List ℕ} (hb0 : IsPartList b0)
    (ho0 : IsPartList o0) :
    ∀ {k : ℕ} {st : Fin (k + 1) → List ℕ × List ℕ},
      st ∈ rawPairBarFin b0 o0 m0 k ↔
        st 0 = (b0, o0) ∧ (∀ s, IsPartList (st s).1 ∧ IsPartList (st s).2) ∧
        ∀ m : Fin k, let p := st m.castSucc; let q := st m.succ
          q.1.sum + p.2.sum = p.1.sum + q.2.sum +
            (m0.filter fun x ↦ decide (m0.headD 0 - 1 - m.1 < x)).length ∧
          isVertStripBool q.1 p.1 (q.1.sum - p.1.sum) = true ∧
          isVertStripBool p.2 q.2 (p.2.sum - q.2.sum) = true
  | 0, st => by
    simp only [rawPairBarFin, List.mem_singleton, IsEmpty.forall_iff, and_true]
    refine ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ ↦ ⟨hb0, ho0⟩⟩, fun ⟨h0, _⟩ ↦ funext fun s ↦ ?_⟩
    rw [show s = 0 by ext; omega, h0]
  | k + 1, st => by
    simp only [rawPairBarFin, List.mem_flatMap, List.mem_map]
    refine ⟨?_, fun ⟨h0, hpart, hstep⟩ ↦ ?_⟩
    · rintro ⟨st₀, hst₀, nxt, hnxt, rfl⟩
      obtain ⟨h0, hpart, hstep⟩ := (mem_rawPairBarFin_iff hb0 ho0).mp hst₀
      simp only [stepPairBarList, List.mem_flatMap, List.mem_map, List.mem_filter,
        Bool.and_eq_true, beq_iff_eq] at hnxt
      rcases hnxt with ⟨b', hb', o', ⟨ho', ⟨hsum, hvb⟩, hvo⟩, rfl⟩
      refine ⟨by simpa using h0, Fin.lastCases ?_ (fun s ↦ by simpa using hpart s),
        Fin.lastCases ?_ fun m ↦ ?_⟩
      · simp only [Fin.snoc_last]
        exact ⟨(mem_partLists_iff.mp hb').1, (mem_partLists_iff.mp ho').1⟩
      · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last]
        exact ⟨hsum, hvb, hvo⟩
      · simp only [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.val_castSucc]; exact hstep m
    · refine ⟨Fin.init st, (mem_rawPairBarFin_iff hb0 ho0).mpr
        ⟨by simpa [Fin.init] using h0, fun s ↦ hpart s.castSucc, fun m ↦ ?_⟩,
        st (Fin.last (k + 1)), ?_, Fin.snoc_init_self st⟩
      · simpa [Fin.init, Fin.castSucc_succ] using hstep m.castSucc
      have hs := hstep (Fin.last k)
      have hsl : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext (by simp)
      rw [hsl, Fin.val_last] at hs
      simp only [Fin.init]
      obtain ⟨hb_p, ho_p⟩ := hpart (Fin.last k).castSucc
      obtain ⟨hb_q, ho_q⟩ := hpart (Fin.last (k + 1))
      obtain ⟨hsum, hvb, hvo⟩ := hs
      have hvb' := hvb; have hvo' := hvo
      rw [← rowLens_ofPartList hb_q, ← rowLens_ofPartList hb_p] at hvb'
      rw [← rowLens_ofPartList ho_p, ← rowLens_ofPartList ho_q] at hvo'
      have hs_b := (isVertStripBool_eq_true_iff.mp hvb').1
      have hs_o := (isVertStripBool_eq_true_iff.mp hvo').1
      simp only [stepPairBarList, List.mem_flatMap, List.mem_map, List.mem_filter,
        Bool.and_eq_true, beq_iff_eq]
      refine ⟨(st (Fin.last (k + 1))).1, mem_partLists_iff.mpr ⟨hb_q, ?_, ?_⟩,
        (st (Fin.last (k + 1))).2, ⟨mem_partLists_iff.mpr ⟨ho_q, ?_, ?_⟩,
          ⟨hsum, hvb⟩, hvo⟩, rfl⟩
      · have hl := (length_and_headD_le_sum hb_q.2).1
        have ho_le : (st (Fin.last (k + 1))).2.sum ≤ (st (Fin.last k).castSucc).2.sum := by
          rw [← rowLens_ofPartList ho_q, ← rowLens_ofPartList ho_p, sum_rowLens, sum_rowLens]
          exact Finset.card_le_card hs_o.le
        omega
      · rw [← rowLens_ofPartList hb_q, ← rowLens_ofPartList hb_p, headD_rowLens, headD_rowLens]
        exact hs_b.rowLen_le_succ 0
      · rw [← rowLens_ofPartList ho_q, ← rowLens_ofPartList ho_p, YoungDiagram.length_rowLens,
          YoungDiagram.length_rowLens]; exact YoungDiagram.colLen_le_of_le hs_o.le 0
      · rw [← rowLens_ofPartList ho_q, ← rowLens_ofPartList ho_p, headD_rowLens, headD_rowLens]
        exact YoungDiagram.rowLen_le_of_le hs_o.le 0

private theorem cast_pairBarFin {K₁ K₂ : ℕ} (h : K₁ = K₂) (st : Fin (K₁ + 1) → List ℕ × List ℕ)
    (b0 o0 m0 : List ℕ) :
    let st' := st ∘ Fin.cast (congrArg (· + 1) h.symm)
    (st' ∈ rawPairBarFin b0 o0 m0 K₂ ↔ st ∈ rawPairBarFin b0 o0 m0 K₁) ∧
      pairBarColWordFin st' = pairBarColWordFin st ∧
      pairBarMinRankFin st' = pairBarMinRankFin st ∧
      st' (Fin.last K₂) = st (Fin.last K₁) := by
  subst h; exact ⟨Iff.rfl, rfl, rfl, rfl⟩

private theorem length_filter_pairBarRanksFin (b0 o0 m0 bQ oQ : List ℕ) (N : ℕ) :
    ((pairBarTableauxFin b0 o0 m0).filter fun st ↦
      decide (pairBarMinRankFin st ≤ N ∧ st (Fin.last (m0.headD 0)) = (bQ, oQ))).length =
    ((pairBarRanksFin b0 o0 m0 bQ oQ).filter fun r ↦ decide (r ≤ N)).length := by
  rw [pairBarRanksFin]
  simp_rw [Bool.decide_and]
  induction pairBarTableauxFin b0 o0 m0 with
  | nil => rfl
  | cons st rest ih =>
    by_cases h1 : st (Fin.last (m0.headD 0)) = (bQ, oQ) <;>
      by_cases h2 : pairBarMinRankFin st ≤ N <;>
      simp [h1, h2, ih]

/-- Computable evaluation of `pairBarMultiplicity` on concrete partition lists for all `N : ℕ`. -/
theorem pairBarMultiplicity_ofPartList {b0 o0 m0 bQ oQ : List ℕ}
    (hb0 : IsPartList b0) (ho0 : IsPartList o0) (hm0 : IsPartList m0)
    (hbQ : IsPartList bQ) (hoQ : IsPartList oQ) (N : ℕ) :
    pairBarMultiplicity ⟨ofPartList b0, ofPartList o0⟩ (ofPartList m0)
      ⟨ofPartList bQ, ofPartList oQ⟩ N =
      ((pairBarRanksFin b0 o0 m0 bQ oQ).filter fun r ↦ decide (r ≤ N)).length := by
  set P : YoungDiagramPair := ⟨ofPartList b0, ofPartList o0⟩
  set μ : YoungDiagram := ofPartList m0; set Q : YoungDiagramPair := ⟨ofPartList bQ, ofPartList oQ⟩
  set K := m0.headD 0
  have hK : μ.rowLen 0 = K := by rw [← headD_rowLens, rowLens_ofPartList hm0]
  have hμ_col : ∀ m : Fin (μ.rowLen 0),
      μ.colLen (μ.rowLen 0 - 1 - (m : ℕ)) =
        (m0.filter fun x ↦ decide (m0.headD 0 - 1 - m.1 < x)).length := fun m ↦ by
    have hsub : μ.rowLen 0 - 1 - (m : ℕ) = m0.headD 0 - 1 - (m : ℕ) :=
      congrArg (· - 1 - (m : ℕ)) hK
    rw [colLen_eq_length_filter_rowLens, rowLens_ofPartList hm0, hsub]
  let L := (pairBarTableauxFin b0 o0 m0).filter fun st ↦
    decide (pairBarMinRankFin st ≤ N ∧ st (Fin.last K) = (bQ, oQ))
  rw [← length_filter_pairBarRanksFin]
  have hnodup : L.Nodup :=
    List.Nodup.filter _ (List.Nodup.filter _ (nodup_rawPairBarFin b0 o0 m0 K))
  have hcard_L : Nat.card {st // st ∈ L} = L.length := by
    have hbij : Function.Bijective
        (fun i : Fin L.length ↦ (⟨L[i.1], List.getElem_mem i.2⟩ : {st // st ∈ L})) :=
      ⟨fun _ _ hij ↦ Fin.ext (hnodup.getElem_inj_iff.mp (congrArg Subtype.val hij)),
       fun ⟨_, hst⟩ ↦ let ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hst; ⟨⟨i, hi⟩, Subtype.ext heq⟩⟩
    exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm.trans (Nat.card_fin L.length)
  rw [pairBarMultiplicity_def, ← hcard_L]
  let stOf : (Fin (μ.rowLen 0 + 1) → YoungDiagramPair) → Fin (K + 1) → List ℕ × List ℕ :=
    fun steps ↦ (fun s ↦ ((steps s).barred.rowLens, (steps s).ordinary.rowLens)) ∘
      Fin.cast (congrArg (· + 1) hK.symm)
  let fwd : {T : PairBarTableau P μ // T.minRank ≤ N ∧ T.finalPair = Q} → {st // st ∈ L} :=
    fun ⟨T, hTN, hfin⟩ ↦ ⟨stOf T.steps, by
      let st₀ : Fin (μ.rowLen 0 + 1) → List ℕ × List ℕ :=
        fun s ↦ ((T.steps s).barred.rowLens, (T.steps s).ordinary.rowLens)
      obtain ⟨hraw, hword, hmin, hlast⟩ := cast_pairBarFin hK st₀ b0 o0 m0
      simp only [L, List.mem_filter, pairBarTableauxFin, decide_eq_true_eq]
      dsimp only [stOf]; rw [hraw, hword, hmin, hlast]
      have hw0 : pairBarColWordFin st₀ =
          pairBarColWord (fun m : Fin (μ.rowLen 0) ↦ μ.rowLen 0 - (m : ℕ)) T.steps := by
        simp [pairBarColWordFin, pairBarColWord_def, st₀, getElem?_getD_rowLens]
      have hm0_eq : pairBarMinRankFin st₀ = T.minRank := by
        rw [pairBarMinRankFin, foldr_max_map_eq_sup, List.toFinset_finRange]
        simp [PairBarTableau.minRank_def, st₀, T.steps_zero, YoungDiagramPair.minRank_def]
      have hl0 : st₀ (Fin.last (μ.rowLen 0)) = (bQ, oQ) := by
        rw [PairBarTableau.finalPair_def] at hfin
        change ((T.steps (Fin.last (μ.rowLen 0))).barred.rowLens,
          (T.steps (Fin.last (μ.rowLen 0))).ordinary.rowLens) = (bQ, oQ)
        rw [hfin]; exact Prod.ext (rowLens_ofPartList hbQ) (rowLens_ofPartList hoQ)
      refine ⟨⟨(mem_rawPairBarFin_iff hb0 ho0).mpr ⟨?_, fun s ↦ ⟨isPartList_rowLens _,
        isPartList_rowLens _⟩, fun m ↦ ?_⟩, hw0 ▸ T.admissible⟩, hm0_eq ▸ hTN, hl0⟩
      · simp [st₀, T.steps_zero, P, rowLens_ofPartList hb0, rowLens_ofPartList ho0]
      · simp only [st₀, sum_rowLens]
        have hcs := T.card_step m; rw [hμ_col m] at hcs
        have hb_le : (T.steps m.castSucc).barred.card ≤ (T.steps m.succ).barred.card :=
          Finset.card_le_card (T.barred_strip m).le
        have ho_le : (T.steps m.succ).ordinary.card ≤ (T.steps m.castSucc).ordinary.card :=
          Finset.card_le_card (T.ordinary_strip m).le
        exact ⟨hcs, isVertStripBool_eq_true_iff.mpr ⟨T.barred_strip m, by omega⟩,
          isVertStripBool_eq_true_iff.mpr ⟨T.ordinary_strip m, by omega⟩⟩⟩
  refine Nat.card_congr (Equiv.ofBijective fwd ⟨fun ⟨T₁, _, _⟩ ⟨T₂, _, _⟩ heq ↦ ?_, ?_⟩)
  · refine Subtype.ext (PairBarTableau.ext (funext fun s ↦ ?_))
    have hs := congrFun (congrArg Subtype.val heq) (Fin.cast (congrArg (· + 1) hK) s)
    simp only [fwd, stOf, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] at hs
    ext1
    · rw [← ofPartList_rowLens (T₁.steps s).barred, (Prod.mk.inj hs).1, ofPartList_rowLens]
    · rw [← ofPartList_rowLens (T₁.steps s).ordinary, (Prod.mk.inj hs).2, ofPartList_rowLens]
  · rintro ⟨st, hst⟩
    let st₀ : Fin (μ.rowLen 0 + 1) → List ℕ × List ℕ := st ∘ Fin.cast (congrArg (· + 1) hK)
    have hst_eq : st = st₀ ∘ Fin.cast (congrArg (· + 1) hK.symm) := funext fun s ↦ by simp [st₀]
    obtain ⟨hraw, hword, hmin, hlast⟩ := cast_pairBarFin hK st₀ b0 o0 m0
    simp only [L, List.mem_filter, pairBarTableauxFin, decide_eq_true_eq] at hst
    rw [hst_eq, hraw, hword, hmin, hlast] at hst
    obtain ⟨⟨hmem, hadm⟩, hminN, hlastQ⟩ := hst
    obtain ⟨h0, hpart, hstep⟩ := (mem_rawPairBarFin_iff hb0 ho0).mp hmem
    let steps : Fin (μ.rowLen 0 + 1) → YoungDiagramPair := fun s ↦
      ⟨ofPartList (st₀ s).1, ofPartList (st₀ s).2⟩
    have hst₀_eq : (fun s ↦ ((steps s).barred.rowLens, (steps s).ordinary.rowLens)) = st₀ :=
      funext fun s ↦ Prod.ext (rowLens_ofPartList (hpart s).1) (rowLens_ofPartList (hpart s).2)
    have h0P : steps 0 = P := by simp [steps, h0, P]
    let T : PairBarTableau P μ :=
      { steps := steps
        steps_zero := h0P
        barred_strip := fun m ↦ by
          have hvb := (hstep m).2.1
          rw [← rowLens_ofPartList (hpart m.succ).1, ← rowLens_ofPartList (hpart m.castSucc).1]
            at hvb
          exact (isVertStripBool_eq_true_iff.mp hvb).1
        ordinary_strip := fun m ↦ by
          have hvo := (hstep m).2.2
          rw [← rowLens_ofPartList (hpart m.castSucc).2, ← rowLens_ofPartList (hpart m.succ).2]
            at hvo
          exact (isVertStripBool_eq_true_iff.mp hvo).1
        card_step := fun m ↦ by
          have hsum := (hstep m).1
          dsimp only [steps]; rw [hμ_col m, ← sum_rowLens, ← sum_rowLens, ← sum_rowLens,
            ← sum_rowLens, rowLens_ofPartList (hpart m.succ).1,
            rowLens_ofPartList (hpart m.castSucc).2, rowLens_ofPartList (hpart m.castSucc).1,
            rowLens_ofPartList (hpart m.succ).2]; exact hsum
        admissible := by
          have hw0 : pairBarColWord (fun m : Fin (μ.rowLen 0) ↦ μ.rowLen 0 - (m : ℕ)) steps =
              pairBarColWordFin st₀ := by
            rw [← hst₀_eq]; simp [pairBarColWordFin, pairBarColWord_def, getElem?_getD_rowLens]
          rwa [hw0] }
    have hm0_eq : T.minRank = pairBarMinRankFin st₀ := by
      rw [← hst₀_eq, pairBarMinRankFin, foldr_max_map_eq_sup, List.toFinset_finRange]
      dsimp only [T]
      simp [PairBarTableau.minRank_def, h0P, YoungDiagramPair.minRank_def]
    have hfin : T.finalPair = Q := by
      rw [PairBarTableau.finalPair_def]; change steps (Fin.last (μ.rowLen 0)) = Q
      dsimp only [steps]; rw [hlastQ]
    refine ⟨⟨T, hm0_eq ▸ hminN, hfin⟩, Subtype.ext ?_⟩
    dsimp only [fwd, stOf]; rw [hst₀_eq, ← hst_eq]

/-! ### Worked examples (Section 5.2 and Appendix C) -/

/-- Worked example $(\overline{(1, 1)}, (2, 1)) \otimes \overline{(1)}$ (eqs. 5.8–5.9): four
resulting pairs with exact general-$N$ multiplicities (`1_4, 1_5, 1_4, 1_4`), intrinsic vs.
within-product $N_{\min}$ gap (`3 < 4`) on $(\overline{(1, 1)}, (2))$, and fixed-$N = 5$
`fixedPairDiagram 5 2` and `toYoungDiagram 5` shapes. -/
theorem pairBar_example_box :
    let P : YoungDiagramPair := ⟨ofPartList [1, 1], ofPartList [2, 1]⟩
    let μ := ofPartList [1]
    P.minRank = 4 ∧ (pairBarTableauxFin [1, 1] [2, 1] [1]).length = 4 ∧
      (⟨ofPartList [1, 1], ofPartList [2]⟩ : YoungDiagramPair).minRank = 3 ∧
      (∀ N, pairBarMultiplicity P μ ⟨ofPartList [2, 1], ofPartList [2, 1]⟩ N =
        if 4 ≤ N then 1 else 0) ∧
      (∀ N, pairBarMultiplicity P μ ⟨ofPartList [1, 1, 1], ofPartList [2, 1]⟩ N =
        if 5 ≤ N then 1 else 0) ∧
      (∀ N, pairBarMultiplicity P μ ⟨ofPartList [1, 1], ofPartList [2]⟩ N =
        if 4 ≤ N then 1 else 0) ∧
      (∀ N, pairBarMultiplicity P μ ⟨ofPartList [1, 1], ofPartList [1, 1]⟩ N =
        if 4 ≤ N then 1 else 0) ∧
      fixedPairDiagram 5 2 ⟨ofPartList [2, 1], ofPartList [2, 1]⟩ = ofPartList [4, 3, 2, 1] ∧
      (⟨ofPartList [2, 1], ofPartList [2, 1]⟩ : YoungDiagramPair).toYoungDiagram 5 =
        ofPartList [4, 3, 2, 1] ∧
      fixedPairDiagram 5 2 ⟨ofPartList [1, 1, 1], ofPartList [2, 1]⟩ =
        ofPartList [4, 3, 1, 1, 1] ∧
      (⟨ofPartList [1, 1, 1], ofPartList [2, 1]⟩ : YoungDiagramPair).toYoungDiagram 5 =
        ofPartList [3, 2] ∧
      fixedPairDiagram 5 2 ⟨ofPartList [1, 1], ofPartList [2]⟩ = ofPartList [4, 2, 2, 1, 1] ∧
      (⟨ofPartList [1, 1], ofPartList [2]⟩ : YoungDiagramPair).toYoungDiagram 5 =
        ofPartList [3, 1, 1] ∧
      fixedPairDiagram 5 2 ⟨ofPartList [1, 1], ofPartList [1, 1]⟩ = ofPartList [3, 3, 2, 1, 1] ∧
      (⟨ofPartList [1, 1], ofPartList [1, 1]⟩ : YoungDiagramPair).toYoungDiagram 5 =
        ofPartList [2, 2, 1] := by
  dsimp only
  refine ⟨by rw [minRank_ofPartList (by decide) (by decide)]; decide, by decide,
    by rw [minRank_ofPartList (by decide) (by decide)]; decide, ?_, ?_, ?_, ?_,
    fixedPairDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide),
    toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide),
    fixedPairDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide),
    toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide),
    fixedPairDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide),
    toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide),
    fixedPairDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide),
    toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)⟩
  · intro N; rw [pairBarMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairBarRanksFin _ _ _ _ _ = [4])]
    by_cases h : 4 ≤ N <;> simp [h]
  · intro N; rw [pairBarMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairBarRanksFin _ _ _ _ _ = [5])]
    by_cases h : 5 ≤ N <;> simp [h]
  · intro N; rw [pairBarMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairBarRanksFin _ _ _ _ _ = [4])]
    by_cases h : 4 ≤ N <;> simp [h]
  · intro N; rw [pairBarMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairBarRanksFin _ _ _ _ _ = [4])]
    by_cases h : 4 ≤ N <;> simp [h]

private theorem twoStepColWord_ofPartList {L : Type*} (x y : L) {a b g : List ℕ}
    (ha : IsPartList a) (hb : IsPartList b) (hg : IsPartList g)
    (hab : ofPartList a ≤ ofPartList b) (hbg : ofPartList b ≤ ofPartList g) :
    twoStepColWord x y (ofPartList a) (ofPartList b) (ofPartList g) =
      (List.range (g.getD 0 0)).flatMap fun c ↦
        (List.range g.length).reverse.flatMap fun i ↦
          if a.getD i 0 ≤ c ∧ c < b.getD i 0 then [x]
          else if b.getD i 0 ≤ c ∧ c < g.getD i 0 then [y] else [] := by
  rw [twoStepColWord_eq_pad x y (ofPartList a) (ofPartList b) (ofPartList g)
    (by rw [rowLen_ofPartList hg 0])
    (by rw [← YoungDiagram.length_rowLens, rowLens_ofPartList hg]) hab hbg]
  simp only [rowLen_ofPartList ha, rowLen_ofPartList hb, rowLen_ofPartList hg]

private theorem twoStepReducedColWord_ofPartList {L : Type*} (x y : L) {a b g : List ℕ}
    (ha : IsPartList a) (hb : IsPartList b) (hg : IsPartList g)
    (hab : ofPartList a ≤ ofPartList b) (hbg : ofPartList b ≤ ofPartList g) :
    twoStepReducedColWord x y (ofPartList a) (ofPartList b) (ofPartList g) =
      (List.range (g.getD 0 0)).flatMap fun c ↦
        (List.range g.length).reverse.flatMap fun i ↦
          if a.getD i 0 < b.getD i 0 ∧ b.getD i 0 < g.getD i 0 then []
          else if a.getD i 0 ≤ c ∧ c < b.getD i 0 then [x]
          else if b.getD i 0 ≤ c ∧ c < g.getD i 0 then [y] else [] := by
  rw [twoStepReducedColWord_eq_pad x y (ofPartList a) (ofPartList b) (ofPartList g)
    (by rw [rowLen_ofPartList hg 0])
    (by rw [← YoungDiagram.length_rowLens, rowLens_ofPartList hg]) hab hbg]
  simp only [rowLen_ofPartList ha, rowLen_ofPartList hb, rowLen_ofPartList hg]

private theorem le_ofPartList_iff {a b : List ℕ} (ha : IsPartList a) (hb : IsPartList b)
    (h : ((List.range a.length).all fun i ↦ decide (a.getD i 0 ≤ b.getD i 0)) = true) :
    ofPartList a ≤ ofPartList b := by
  rw [List.all_eq_true] at h
  refine YoungDiagram.le_of_forall_rowLen_le fun i ↦ ?_
  rw [rowLen_ofPartList ha, rowLen_ofPartList hb]
  by_cases hi : i < a.length
  · simpa using h i (List.mem_range.mpr hi)
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; exact Nat.zero_le _

/-- Worked example $(\overline{(1)}, (1)) \otimes \overline{(2, 1)}$ (Section 5.2, eqs. 5.10–5.14):
7 valid semitableau pairs, exact general-$N$ multiplicities (`1_3`, `1_2 + 1_3`, `1_4`,
`1_3`, `1_2`, `1_3`), inadmissibility of crossed-out `[2, 1, 1]` chains, and $N = 3$
specialization matching `8 ⊗ 8`. -/
theorem pairBar_example_two_one :
    let P : YoungDiagramPair := ⟨ofPartList [1], ofPartList [1]⟩
    let μ := ofPartList [2, 1]
    (pairBarTableauxFin [1] [1] [2, 1]).length = 7 ∧
      pairBarColWordFin ![([1], [1]), ([2], [1]), ([2, 1], [])] = [2, 1, 1] ∧
      pairBarColWordFin ![([1], [1]), ([2], [1]), ([2, 1, 1], [1])] = [2, 1, 1] ∧
      pairBarColWordFin ![([1], [1]), ([1, 1], [1]), ([1, 1, 1], [])] = [2, 1, 1] ∧
      pairBarColWordFin ![([1], [1]), ([1, 1], [1]), ([1, 1, 1, 1], [1])] = [2, 1, 1] ∧
      ¬ IsAdmissibleSeq ([2, 1, 1] : List ℕ) ∧
      (∀ N, pairBarMultiplicity P μ ⟨ofPartList [1, 1, 1], ⊥⟩ N =
        if 3 ≤ N then 1 else 0) ∧
      (∀ N, pairBarMultiplicity P μ ⟨ofPartList [2, 1], ⊥⟩ N =
        (if 2 ≤ N then 1 else 0) + (if 3 ≤ N then 1 else 0)) ∧
      (∀ N, pairBarMultiplicity P μ ⟨ofPartList [2, 1, 1], ofPartList [1]⟩ N =
        if 4 ≤ N then 1 else 0) ∧
      (∀ N, pairBarMultiplicity P μ ⟨ofPartList [2, 2], ofPartList [1]⟩ N =
        if 3 ≤ N then 1 else 0) ∧
      (∀ N, pairBarMultiplicity P μ ⟨ofPartList [3], ⊥⟩ N = if 2 ≤ N then 1 else 0) ∧
      (∀ N, pairBarMultiplicity P μ ⟨ofPartList [3, 1], ofPartList [1]⟩ N =
        if 3 ≤ N then 1 else 0) ∧
      (⟨ofPartList [1, 1, 1], ⊥⟩ : YoungDiagramPair).toYoungDiagram 3 = ⊥ ∧
      (⟨ofPartList [2, 1], ⊥⟩ : YoungDiagramPair).toYoungDiagram 3 = ofPartList [2, 1] ∧
      pairBarMultiplicity P μ ⟨ofPartList [2, 1], ⊥⟩ 3 = 2 ∧
      pairBarMultiplicity P μ ⟨ofPartList [2, 1, 1], ofPartList [1]⟩ 3 = 0 ∧
      (⟨ofPartList [2, 2], ofPartList [1]⟩ : YoungDiagramPair).toYoungDiagram 3 =
        ofPartList [3] ∧
      (⟨ofPartList [3], ⊥⟩ : YoungDiagramPair).toYoungDiagram 3 = ofPartList [3, 3] ∧
      (⟨ofPartList [3, 1], ofPartList [1]⟩ : YoungDiagramPair).toYoungDiagram 3 =
        ofPartList [4, 2] := by
  dsimp only; have hbot : (⊥ : YoungDiagram) = ofPartList [] := ofPartList_nil.symm
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N; rw [hbot, pairBarMultiplicity_ofPartList (by decide) (by decide) (by decide)
      (by decide) (by decide), (by decide : pairBarRanksFin _ _ _ _ _ = [3])]
    by_cases h : 3 ≤ N <;> simp [h]
  · intro N; rw [hbot, pairBarMultiplicity_ofPartList (by decide) (by decide) (by decide)
      (by decide) (by decide), (by decide : pairBarRanksFin _ _ _ _ _ = [2, 3])]
    by_cases h2 : 2 ≤ N <;> by_cases h3 : 3 ≤ N <;> simp [h2, h3]
  · intro N; rw [pairBarMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairBarRanksFin _ _ _ _ _ = [4])]
    by_cases h : 4 ≤ N <;> simp [h]
  · intro N; rw [pairBarMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairBarRanksFin _ _ _ _ _ = [3])]
    by_cases h : 3 ≤ N <;> simp [h]
  · intro N; rw [hbot, pairBarMultiplicity_ofPartList (by decide) (by decide) (by decide)
      (by decide) (by decide), (by decide : pairBarRanksFin _ _ _ _ _ = [2])]
    by_cases h : 2 ≤ N <;> simp [h]
  · intro N; rw [pairBarMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide), (by decide : pairBarRanksFin _ _ _ _ _ = [3])]
    by_cases h : 3 ≤ N <;> simp [h]
  · rw [hbot]; exact toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
  · rw [hbot]; exact toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
  · rw [hbot, pairBarMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide)
      (by decide)]; decide
  · rw [pairBarMultiplicity_ofPartList (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide
  · exact toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
  · rw [hbot]; exact toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
  · exact toYoungDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)

/-- Appendix C (eqs. C.1–C.4) verification for $(\overline{(1)}, (1)) \otimes \overline{(2, 1)}$
at $N = 4$: all 7 fixed-$N = 4$ final shapes under `fixedPairDiagram 4 3`, barred reading sequences,
negative-label column reading words `twoStepColWord (-2) (-1)`, and reduced column words
`twoStepReducedColWord (-2) (-1)`. -/
theorem pairBar_example_two_one_appendixC :
    let d0 := ofPartList [2, 1, 1]
    let d1A := ofPartList [3, 2, 2]
    let d1B := ofPartList [3, 2, 1, 1]
    let d1C := ofPartList [2, 2, 2, 1]
    let d2_1 := ofPartList [4, 3, 2]
    let d2_2 := ofPartList [3, 3, 3]
    let d2_3 := ofPartList [4, 3, 1, 1]
    let d2_4 := ofPartList [4, 2, 2, 1]
    let d2_5 := ofPartList [3, 3, 2, 1]
    let d2_7 := ofPartList [3, 2, 2, 2]
    fixedPairDiagram 4 3 ⟨ofPartList [3, 1], ofPartList [1]⟩ = d2_1 ∧
      fixedPairDiagram 4 3 ⟨ofPartList [3], ⊥⟩ = d2_2 ∧
      fixedPairDiagram 4 3 ⟨ofPartList [2, 2], ofPartList [1]⟩ = d2_3 ∧
      fixedPairDiagram 4 3 ⟨ofPartList [2, 1, 1], ofPartList [1]⟩ = d2_4 ∧
      fixedPairDiagram 4 3 ⟨ofPartList [2, 1], ⊥⟩ = d2_5 ∧
      fixedPairDiagram 4 3 ⟨ofPartList [1, 1, 1], ⊥⟩ = d2_7 ∧
      (pairBarTableauxFin [1] [1] [2, 1]).map pairBarColWordFin =
        [[1, 1, 2], [1, 1, 2], [1, 2, 1], [1, 2, 1], [1, 1, 2], [1, 2, 1], [1, 2, 1]] ∧
      twoStepColWord (-2 : ℤ) (-1) d0 d1A d2_1 = [-2, -2, -1, -2, -1] ∧
      twoStepColWord (-2 : ℤ) (-1) d0 d1A d2_2 = [-2, -2, -1, -1, -2] ∧
      twoStepColWord (-2 : ℤ) (-1) d0 d1B d2_3 = [-2, -2, -1, -2, -1] ∧
      twoStepColWord (-2 : ℤ) (-1) d0 d1B d2_4 = [-2, -1, -2, -2, -1] ∧
      twoStepColWord (-2 : ℤ) (-1) d0 d1B d2_5 = [-2, -1, -2, -1, -2] ∧
      twoStepColWord (-2 : ℤ) (-1) d0 d1C d2_5 = [-2, -2, -2, -1, -1] ∧
      twoStepColWord (-2 : ℤ) (-1) d0 d1C d2_7 = [-2, -1, -2, -2, -1] ∧
      twoStepReducedColWord (-2 : ℤ) (-1) d0 d1A d2_1 = [-2] ∧
      twoStepReducedColWord (-2 : ℤ) (-1) d0 d1A d2_2 = [-2] ∧
      twoStepReducedColWord (-2 : ℤ) (-1) d0 d1B d2_3 = [-2] ∧
      twoStepReducedColWord (-2 : ℤ) (-1) d0 d1B d2_4 = [-2, -1, -2] ∧
      twoStepReducedColWord (-2 : ℤ) (-1) d0 d1B d2_5 = [-2, -1, -2] ∧
      twoStepReducedColWord (-2 : ℤ) (-1) d0 d1C d2_5 = [-2, -2, -1] ∧
      twoStepReducedColWord (-2 : ℤ) (-1) d0 d1C d2_7 = [-2, -2, -1] := by
  dsimp only; have hbot : (⊥ : YoungDiagram) = ofPartList [] := ofPartList_nil.symm
  refine ⟨fixedPairDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide),
    ?_,
    fixedPairDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide),
    fixedPairDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide),
    ?_, ?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbot]; exact fixedPairDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
  · rw [hbot]; exact fixedPairDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
  · rw [hbot]; exact fixedPairDiagram_ofPartList_eq (by decide) (by decide) (by decide) (by decide)
  all_goals
    first
    | rw [twoStepColWord_ofPartList _ _ (by decide) (by decide) (by decide)
        (le_ofPartList_iff (by decide) (by decide) (by decide))
        (le_ofPartList_iff (by decide) (by decide) (by decide))]
    | rw [twoStepReducedColWord_ofPartList _ _ (by decide) (by decide) (by decide)
        (le_ofPartList_iff (by decide) (by decide) (by decide))
        (le_ofPartList_iff (by decide) (by decide) (by decide))]
    decide

end Papers.arxiv_2507_22981
