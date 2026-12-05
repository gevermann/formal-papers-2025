module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Nils van de Berg, Robin
   Simoens, "Counting cospectral graphs obtained via switching", arXiv:2503.08627,
   https://arxiv.org/abs/2503.08627, DOI: https://doi.org/10.1016/j.disc.2025.114775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08627.RegularGraph3Counts

/-!
# Theorem 1 and Small-Order Applications (`GM_4`, `WQH_4`, `GM_6`, `WQH_6`, `GM_8`, `WQH_8`)

This module derives Theorem 1 (`thm:gmcount`) and the small-order asymptotic corollaries
(Corollaries 20 (`GM_4`), 21 (`WQH_6`, `GM_6`), and 22 (`WQH_8`, `GM_8`), together with Table 1)
of Abiad, van de Berg, and Simoens, *Counting cospectral graphs obtained via switching*
(`arXiv:2503.08627`), under standard Lean axioms:

1. **Permutation-equivalence invariance of `qMateCount`**: left row-permutation transport
   combined with `qMateCount_mul_permMatrix_eq` yields `qMateCount_eq_of_areMatrixEquivalent`,
   establishing `qMateCount (qWQH 2) n = qMateCount (qGM 2) n = qMateCount Matrix.qGM4 n`.
2. **Corollary 20 and Theorem 1 (`GM_4`-switching, `thm:gmcount`)**:
   - `gm4_asymptotic`: `qMateCount (qGM 2) n ~ (1 / 3) * 8^(n - 4) * g_{n - 4}`.
   - `gm4_asymptotic_n3`: `qMateCount (qGM 2) n ~ (1 / 24) * n^3 * g_{n - 1}` (plus `wqh4` /
     `qGM4` forms).
   - `gm4_lowerBound_n3` and `cospectralMateCount_lowerBound_n3` (`thm:gmcount`).
3. **Corollary 21 (Six-vertex switching, `WQH_6` and `GM_6`)**:
   - `wqh6_asymptotic`: `qMateCount (qWQH 3) n ~ (43 / 18) * 22^(n - 6) * g_{n - 6}`.
   - `gm6_asymptotic`: `qMateCount (qGM 3) n ~ (43 / 180) * 22^(n - 6) * g_{n - 6}`.
   (`AH_6` is formalized in `Papers.«arxiv-2503.08627».FanoAndAH6`.)
4. **Corollary 22 (Eight-vertex switching, `WQH_8` and `GM_8`) and Erratum 3a**:
   - `gm8_asymptotic`: `qMateCount (qGM 4) n ~ (319 / 280) * 72^(n - 8) * g_{n - 8}`.
   - `wqh8_asymptotic_sharp`: `qMateCount (qWQH 4) n ~ (319 / 8) * 72^(n - 8) * g_{n - 8}`.
   - `not_wqh8_asymptotic_20213_576`: refutes the claimed `20213 / 576` coefficient for `WQH_8`.

## Main declarations

- `Papers.«arxiv-2503.08627».qMateCount_eq_of_areMatrixEquivalent`,
  `Papers.«arxiv-2503.08627».qMateCount_qGM_two_eq_qGM4`,
  `Papers.«arxiv-2503.08627».qMateCount_qWQH_two_eq_qGM_two`
- `Papers.«arxiv-2503.08627».gm4_asymptotic`, `Papers.«arxiv-2503.08627».gm4_base_asymptotic_n3`,
  `Papers.«arxiv-2503.08627».gm4_asymptotic_n3`, `Papers.«arxiv-2503.08627».wqh4_asymptotic_n3`,
  `Papers.«arxiv-2503.08627».qGM4_asymptotic_n3`, `Papers.«arxiv-2503.08627».gm4_lowerBound_n3`,
  `Papers.«arxiv-2503.08627».cospectralMateCount_lowerBound_n3`
- `Papers.«arxiv-2503.08627».wqh6_asymptotic`, `Papers.«arxiv-2503.08627».gm6_asymptotic`
- `Papers.«arxiv-2503.08627».gm8_asymptotic`, `Papers.«arxiv-2503.08627».wqh8_asymptotic_sharp`,
  `Papers.«arxiv-2503.08627».not_wqh8_asymptotic_20213_576`

## Source correspondence

Corresponds to `paper_enumeration.tex` (`arXiv:2503.08627`):
- Section 1 (`\label{thm:gmcount}`, lines 111–115).
- Section 4 (`tab:appliedformula`, lines 602–609), Section 4.2.1 (lines 730–814), Section 4.2.2
  (`WQH_6` and `GM_6`, lines 829–836), and Section 4.2.3 (`WQH_8` and `GM_8`, lines 934–943).

## Formalization notes

Refutes and repairs the `WQH_8` coefficient in Table 1 (line 607) and Corollary 22 (line 940):
the true asymptotic coefficient is `45936 / 1152 = 319 / 8` (`wqh8_asymptotic_sharp`), rather than
`20213 / 576` (`not_wqh8_asymptotic_20213_576`).
-/

public section

namespace Papers.arxiv_2503_08627

open Filter Asymptotics
open scoped Topology Matrix

/-! ### 1. Left Row-Permutation and `AreMatrixEquivalent` Invariance of `qMateCount` -/

private lemma permMatrix_mul_apply_left {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (σ : Equiv.Perm n) (A : Matrix n n R) (i j : n) :
    (σ.permMatrix R * A) i j = A (σ i) j :=
  congrFun (Matrix.permMatrix_mulVec σ (v := fun x ↦ A x j)) i

private lemma mul_transpose_permMatrix_apply {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (σ : Equiv.Perm n) (i j : n) :
    (A * (σ.permMatrix R)ᵀ) i j = A i (σ j) := by
  have h : (A * (σ.permMatrix R)ᵀ)ᵀ j i = (σ.permMatrix R * Aᵀ) j i := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.transpose_apply (A * (σ.permMatrix R)ᵀ) j i, h, permMatrix_mul_apply_left,
    Matrix.transpose_apply]

private lemma switchedAdjMatrix_transpose_permMatrix_mul {m : ℕ}
    (p : Equiv.Perm (Fin m)) (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ : SimpleGraph (Fin m)) [DecidableRel Γ.Adj] :
    Matrix.switchedAdjMatrix ((p.permMatrix ℝ)ᵀ * Q) Γ =
      Matrix.switchedAdjMatrix Q (Γ.comap p.toEmbedding) := by
  have hmid : p.permMatrix ℝ * Γ.adjMatrix ℝ * (p.permMatrix ℝ)ᵀ =
      (Γ.comap p.toEmbedding).adjMatrix ℝ := by
    ext i j
    rw [mul_transpose_permMatrix_apply, permMatrix_mul_apply_left]
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.comap_adj]
  rw [Matrix.switchedAdjMatrix_def, Matrix.switchedAdjMatrix_def, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← hmid]
  simp only [Matrix.mul_assoc]

private lemma switchedAdjMatrix_congr {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    {Γ₁ Γ₂ : SimpleGraph (Fin m)} [inst₁ : DecidableRel Γ₁.Adj]
    [inst₂ : DecidableRel Γ₂.Adj] (h : Γ₁ = Γ₂) :
    Q.switchedAdjMatrix Γ₁ = Q.switchedAdjMatrix Γ₂ := by
  subst h
  cases Subsingleton.elim inst₁ inst₂
  rfl

private lemma transpose_permMatrix_mul_hasQSwitchingTuple_iff {m : ℕ} {W : Type*}
    (G : SimpleGraph W) [DecidableRel G.Adj] (p : Equiv.Perm (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) (X : Fin m ↪ W) :
    G.HasQSwitchingTuple ((p.permMatrix ℝ)ᵀ * Q) X ↔
      G.HasQSwitchingTuple Q (p.toEmbedding.trans X) := by
  rw [SimpleGraph.hasQSwitchingTuple_iff, SimpleGraph.hasQSwitchingTuple_iff]
  have hcom : (G.comap X).comap p.toEmbedding = G.comap (p.toEmbedding.trans X) := by
    ext i j; simp
  have hsw : Matrix.IsSwitchingGraph ((p.permMatrix ℝ)ᵀ * Q) (G.comap X) ↔
      Matrix.IsSwitchingGraph Q (G.comap (p.toEmbedding.trans X)) := by
    rw [Matrix.isSwitchingGraph_iff, Matrix.isSwitchingGraph_iff,
      switchedAdjMatrix_transpose_permMatrix_mul, switchedAdjMatrix_congr Q hcom]
  have hrange : Set.range (p.toEmbedding.trans X) = Set.range X := by
    ext w; simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨p i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨p.symm i, by simpa using hi⟩⟩
  refine and_congr hsw ?_
  rw [hrange]
  refine forall₂_congr fun w _ ↦ ?_
  rw [Matrix.isRespectingVec_iff, Matrix.isRespectingVec_iff]
  have hbin : Matrix.IsBinaryVec (fun i ↦ if G.Adj (X i) w then (1 : ℝ) else 0) ∧
      Matrix.IsBinaryVec (fun i ↦
        if G.Adj ((p.toEmbedding.trans X) i) w then (1 : ℝ) else 0) :=
    ⟨fun i ↦ by dsimp only; split_ifs <;> simp, fun i ↦ by dsimp only; split_ifs <;> simp⟩
  rw [and_iff_right hbin.1, and_iff_right hbin.2]
  have hmv : ((p.permMatrix ℝ)ᵀ * Q)ᵀ *ᵥ (fun i ↦ if G.Adj (X i) w then (1 : ℝ) else 0) =
      Qᵀ *ᵥ (fun i ↦ if G.Adj ((p.toEmbedding.trans X) i) w then (1 : ℝ) else 0) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
    congr 1; ext i; rw [Matrix.permMatrix_mulVec]; rfl
  rw [hmv]

private noncomputable def qSwitch_transpose_permMatrix_mul_iso {m : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (p : Equiv.Perm (Fin m)) (Q : Matrix (Fin m) (Fin m) ℝ) (X : Fin m ↪ W) :
    G.qSwitch ((p.permMatrix ℝ)ᵀ * Q) X ≃g G.qSwitch Q (p.toEmbedding.trans X) where
  toEquiv :=
    (SimpleGraph.splitEquiv X).symm.trans
      ((Equiv.sumCongr (Equiv.refl (Fin m))
        (Equiv.subtypeEquivRight fun w ↦ by
          have hrange : Set.range (p.toEmbedding.trans X) = Set.range X := by
            ext u; simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
            exact ⟨fun ⟨i, hi⟩ ↦ ⟨p i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨p.symm i, by simpa using hi⟩⟩
          rw [hrange])).trans
      (SimpleGraph.splitEquiv (p.toEmbedding.trans X)))
  map_rel_iff' := by
    classical
    intro u v
    let X' : Fin m ↪ W := p.toEmbedding.trans X
    have hrange : Set.range X' = Set.range X := by
      ext w; simp only [X', Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨p i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨p.symm i, by simpa using hi⟩⟩
    let π : W ≃ W :=
      (SimpleGraph.splitEquiv X).symm.trans
        ((Equiv.sumCongr (Equiv.refl (Fin m))
          (Equiv.subtypeEquivRight fun w ↦ by rw [hrange])).trans
        (SimpleGraph.splitEquiv X'))
    have hπ_in : ∀ i : Fin m, π (X i) = X' i := fun i ↦ by
      dsimp [π]; rw [← SimpleGraph.splitEquiv_inl X i, Equiv.symm_apply_apply]; rfl
    have hπ_out : ∀ y : {w : W // w ∉ Set.range X}, π y.1 = y.1 := fun y ↦ by
      dsimp [π]; rw [← SimpleGraph.splitEquiv_inr X y, Equiv.symm_apply_apply]; rfl
    have hcom : (G.comap X).comap p.toEmbedding = G.comap X' := by ext i j; simp [X']
    have hmv : ∀ w : W,
        ((p.permMatrix ℝ)ᵀ * Q)ᵀ *ᵥ (fun k ↦ if G.Adj (X k) w then (1 : ℝ) else 0) =
          Qᵀ *ᵥ (fun k ↦ if G.Adj (X' k) w then (1 : ℝ) else 0) := fun w ↦ by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
      congr 1; ext i; rw [Matrix.permMatrix_mulVec]; rfl
    obtain ⟨a, rfl⟩ := (SimpleGraph.splitEquiv X).surjective u
    obtain ⟨b, rfl⟩ := (SimpleGraph.splitEquiv X).surjective v
    rcases a with i | y <;> rcases b with j | z
    · simp only [SimpleGraph.splitEquiv_inl]
      change (G.qSwitch Q X').Adj (π (X i)) (π (X j)) ↔
        (G.qSwitch ((p.permMatrix ℝ)ᵀ * Q) X).Adj (X i) (X j)
      rw [hπ_in i, hπ_in j]
      have h1 : (G.qSwitch Q X').Adj (X' i) (X' j) ↔ ((G.qSwitch Q X').comap X').Adj i j := Iff.rfl
      have h2 : (G.qSwitch ((p.permMatrix ℝ)ᵀ * Q) X).Adj (X i) (X j) ↔
          ((G.qSwitch ((p.permMatrix ℝ)ᵀ * Q) X).comap X).Adj i j := Iff.rfl
      rw [h1, h2, SimpleGraph.comap_qSwitch_adj_iff, SimpleGraph.comap_qSwitch_adj_iff,
        switchedAdjMatrix_transpose_permMatrix_mul, switchedAdjMatrix_congr Q hcom]
    · simp only [SimpleGraph.splitEquiv_inl, SimpleGraph.splitEquiv_inr]
      change (G.qSwitch Q X').Adj (π (X i)) (π z.1) ↔
        (G.qSwitch ((p.permMatrix ℝ)ᵀ * Q) X).Adj (X i) z.1
      have hz' : z.1 ∉ Set.range X' := by rw [hrange]; exact z.2
      rw [hπ_in i, hπ_out z, SimpleGraph.qSwitch_adj_tuple_outside G Q X' i hz',
        SimpleGraph.qSwitch_adj_tuple_outside G ((p.permMatrix ℝ)ᵀ * Q) X i z.2, hmv z.1]
    · simp only [SimpleGraph.splitEquiv_inr, SimpleGraph.splitEquiv_inl]
      change (G.qSwitch Q X').Adj (π y.1) (π (X j)) ↔
        (G.qSwitch ((p.permMatrix ℝ)ᵀ * Q) X).Adj y.1 (X j)
      have hy' : y.1 ∉ Set.range X' := by rw [hrange]; exact y.2
      rw [hπ_out y, hπ_in j, SimpleGraph.adj_comm (G := G.qSwitch Q X'),
        SimpleGraph.adj_comm (G := G.qSwitch ((p.permMatrix ℝ)ᵀ * Q) X),
        SimpleGraph.qSwitch_adj_tuple_outside G Q X' j hy',
        SimpleGraph.qSwitch_adj_tuple_outside G ((p.permMatrix ℝ)ᵀ * Q) X j y.2, hmv y.1]
    · simp only [SimpleGraph.splitEquiv_inr]
      change (G.qSwitch Q X').Adj (π y.1) (π z.1) ↔
        (G.qSwitch ((p.permMatrix ℝ)ᵀ * Q) X).Adj y.1 z.1
      have hy' : y.1 ∉ Set.range X' := by rw [hrange]; exact y.2
      have hz' : z.1 ∉ Set.range X' := by rw [hrange]; exact z.2
      rw [hπ_out y, hπ_out z, SimpleGraph.qSwitch_adj_outside G Q X' hy' hz',
        SimpleGraph.qSwitch_adj_outside G ((p.permMatrix ℝ)ᵀ * Q) X y.2 z.2]

private lemma hasCospectralMateViaQ_transpose_permMatrix_mul_iff {m : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] (G : SimpleGraph W) (p : Equiv.Perm (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    HasCospectralMateViaQ G ((p.permMatrix ℝ)ᵀ * Q) ↔ HasCospectralMateViaQ G Q := by
  classical
  rw [hasCospectralMateViaQ_iff, hasCospectralMateViaQ_iff]
  let act : (Fin m ↪ W) ≃ (Fin m ↪ W) :=
    { toFun := fun X ↦ p.toEmbedding.trans X
      invFun := fun X ↦ p.symm.toEmbedding.trans X
      left_inv := fun X ↦ by ext i; simp
      right_inv := fun X ↦ by ext i; simp }
  refine act.exists_congr fun X ↦ ?_
  dsimp only [act]
  refine and_congr (transpose_permMatrix_mul_hasQSwitchingTuple_iff G p Q X) ?_
  let e := qSwitch_transpose_permMatrix_mul_iso G p Q X
  rw [isCospectralMate_iff, isCospectralMate_iff]
  exact and_congr ⟨fun h ↦ h.trans e.areCospectral, fun h ↦ h.trans e.symm.areCospectral⟩
    ⟨fun h ↦ ⟨fun φ ↦ h.false (φ.trans e.symm)⟩, fun h ↦ ⟨fun φ ↦ h.false (φ.trans e)⟩⟩

/-- Left row-permutation preserves `qMateCount`. -/
theorem qMateCount_transpose_permMatrix_mul_eq {m : ℕ} (p : Equiv.Perm (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) :
    qMateCount ((p.permMatrix ℝ)ᵀ * Q) n = qMateCount Q n := by
  rw [qMateCount_def, qMateCount_def]
  exact SimpleGraph.unlabeledCount_congr fun C ↦
    SimpleGraph.liftUnlabeled_congr
      (fun G ↦ hasCospectralMateViaQ_transpose_permMatrix_mul_iff G p Q) C

/-- Permutation-equivalent matrices produce the same `qMateCount`. -/
theorem qMateCount_eq_of_areMatrixEquivalent {m : ℕ} {Q₁ Q₂ : Matrix (Fin m) (Fin m) ℝ}
    (h : Matrix.AreMatrixEquivalent Q₁ Q₂) (n : ℕ) : qMateCount Q₁ n = qMateCount Q₂ n := by
  obtain ⟨p, r, rfl⟩ := h
  rw [qMateCount_mul_permMatrix_eq, qMateCount_transpose_permMatrix_mul_eq]

/-- `qMateCount (qGM 2) n = qMateCount Matrix.qGM4 n`. -/
theorem qMateCount_qGM_two_eq_qGM4 (n : ℕ) : qMateCount (qGM 2) n = qMateCount Matrix.qGM4 n := by
  rw [qGM_two_eq_qGM4]

/-- `qMateCount (qWQH 2) n = qMateCount (qGM 2) n` (`WQH_4` coincides with `GM_4`). -/
theorem qMateCount_qWQH_two_eq_qGM_two (n : ℕ) : qMateCount (qWQH 2) n = qMateCount (qGM 2) n :=
  qMateCount_eq_of_areMatrixEquivalent (areMatrixEquivalent_qWQH_qGM (k := 2) (le_refl 2)) n

/-! ### 2. Respecting-Vector Cardinalities for `k = 2, 3, 4` -/

/-- `|𝒱_{GM_4}| = 8`. -/
theorem card_respectingVecs_qGM_two : Nat.card (qGM 2).respectingVecs = 8 := by
  rw [card_respectingVecs_qGM (by decide)]; decide

/-- `|𝒱_{GM_6}| = 22`. -/
theorem card_respectingVecs_qGM_three : Nat.card (qGM 3).respectingVecs = 22 := by
  rw [card_respectingVecs_qGM (by decide)]; decide

/-- `|𝒱_{WQH_6}| = 22`. -/
theorem card_respectingVecs_qWQH_three : Nat.card (qWQH 3).respectingVecs = 22 := by
  rw [card_respectingVecs_qWQH (by decide)]; decide

/-- `|𝒱_{GM_8}| = 72`. -/
theorem card_respectingVecs_qGM_four : Nat.card (qGM 4).respectingVecs = 72 := by
  rw [card_respectingVecs_qGM (by decide)]; decide

/-- `|𝒱_{WQH_8}| = 72`. -/
theorem card_respectingVecs_qWQH_four : Nat.card (qWQH 4).respectingVecs = 72 := by
  rw [card_respectingVecs_qWQH (by decide)]; decide

/-! ### 3. Corollary 20 and Theorem 1 (`GM_4`-Switching, `thm:gmcount`) -/

private lemma choose_two_add_three (k : ℕ) : (k + 3).choose 2 = k.choose 2 + 3 * k + 3 := by
  have hstep : ∀ m : ℕ, (m + 1).choose 2 = m.choose 2 + m := fun m ↦ by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl, add_comm]
  linarith [hstep k, hstep (k + 1), hstep (k + 2)]

/-- Table 1 (`GM_4` row): `qMateCount (qGM 2) n ~ (1 / 3) * 8^(n - 4) * g_{n - 4}` as `n → ∞`. -/
theorem gm4_asymptotic :
    (fun n ↦ (qMateCount (qGM 2) n : ℝ)) ~[atTop]
      fun n ↦ (1 / 3 : ℝ) * (8 : ℝ) ^ (n - 4) *
        (SimpleGraph.unlabeledGraphCount (n - 4) : ℝ) := by
  have h := qMateCount_qGM_eq_card_div (k := 2) (le_refl 2)
  rw [card_switchingGraphs_qGM_two] at h
  have hsum : (4 : ℝ) + ∑ i ∈ Finset.Ico 1 2, ((2 : ℕ).choose i : ℝ) ^ 2 = 8 := by norm_num
  have hdiv : (8 : ℝ) / (Nat.factorial 4 : ℝ) = 1 / 3 := by
    rw [show Nat.factorial 4 = 24 from rfl]; norm_num
  simpa only [show 2 * 2 = 4 from rfl, hsum, Nat.cast_ofNat, hdiv] using h

/-- Base asymptotic identity for `GM_4` (`paper_enumeration.tex`, lines 811–812):
`8^(n - 4) * g_{n - 4} ~ (1 / 8) * n^3 * g_{n - 1}` as `n → ∞`. -/
theorem gm4_base_asymptotic_n3 :
    (fun n ↦ (8 : ℝ) ^ (n - 4) * (SimpleGraph.unlabeledGraphCount (n - 4) : ℝ)) ~[atTop]
      fun n ↦ (1 / 8 : ℝ) * (n : ℝ) ^ 3 * (SimpleGraph.unlabeledGraphCount (n - 1) : ℝ) := by
  let ob : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k.choose 2 / (k.factorial : ℝ)
  have h4 := nonisomorphic_graphs_asymptotic.comp_tendsto (Filter.tendsto_sub_atTop_nat 4)
  have h1 := nonisomorphic_graphs_asymptotic.comp_tendsto (Filter.tendsto_sub_atTop_nat 1)
  have hfac : ∀ c : ℝ, Tendsto (fun n : ℕ ↦ 1 - c / (n : ℝ)) atTop (nhds 1) := fun c ↦ by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (nhds 0))
  have hratio : Tendsto
      (fun n : ℕ ↦ ((n - 1 : ℝ) * (n - 2) * (n - 3)) / (n : ℝ) ^ 3) atTop (nhds 1) := by
    have hp := ((hfac 1).mul (hfac 2)).mul (hfac 3)
    norm_num at hp
    refine hp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hob_equiv : (fun n : ℕ ↦ (8 : ℝ) ^ (n - 4) * ob (n - 4)) ~[atTop]
      fun n ↦ (1 / 8 : ℝ) * (n : ℝ) ^ 3 * ob (n - 1) := by
    refine Asymptotics.isEquivalent_of_tendsto_one (hratio.congr' ?_)
    filter_upwards [eventually_ge_atTop 4] with n hn
    set k := n - 4
    have hn1 : n - 1 = k + 3 := by omega
    have hn4 : n - 4 = k := rfl
    have hkr : (k : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub hn]; norm_num
    have hfact_eq : ((k + 3).factorial : ℝ) =
        ((n - 1 : ℝ) * (n - 2) * (n - 3)) * (k.factorial : ℝ) := by
      have hnat : (k + 3).factorial = (k + 3) * (k + 2) * (k + 1) * k.factorial := by
        simp only [Nat.factorial_succ]; ring
      have hcast : ((k + 3).factorial : ℝ) =
          ((k + 3 : ℝ) * (k + 2) * (k + 1)) * (k.factorial : ℝ) := by exact_mod_cast hnat
      rw [hcast, hkr]; ring
    have hpow_eq : (2 : ℝ) ^ (k + 3).choose 2 = 8 * (8 : ℝ) ^ k * (2 : ℝ) ^ k.choose 2 := by
      rw [choose_two_add_three k, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
      simp only [pow_add]
      norm_num; ring
    have hr : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hkf0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2c : (2 : ℝ) ^ k.choose 2 ≠ 0 := by positivity
    have h8 : (8 : ℝ) ^ k ≠ 0 := by positivity
    dsimp [ob]
    rw [hn1, hn4, hfact_eq, hpow_eq]
    field_simp [hn0, hkf0, h2c, h8]
  have hlhs := (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (8 : ℝ) ^ (n - 4))).mul h4
  have hrhs := (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (1 / 8 : ℝ) * (n : ℝ) ^ 3)).mul h1
  exact (hlhs.trans hob_equiv).trans hrhs.symm

/-- **Corollary 20 (`GM_4`-switching, lines 730–735)**:
`qMateCount (qGM 2) n ~ (1 / 24) * n^3 * g_{n - 1}` as `n → ∞`. -/
theorem gm4_asymptotic_n3 :
    (fun n ↦ (qMateCount (qGM 2) n : ℝ)) ~[atTop]
      fun n ↦ (1 / 24 : ℝ) * (n : ℝ) ^ 3 * (SimpleGraph.unlabeledGraphCount (n - 1) : ℝ) := by
  have h1 : (fun n : ℕ ↦ (1 / 3 : ℝ) * ((8 : ℝ) ^ (n - 4) *
      (SimpleGraph.unlabeledGraphCount (n - 4) : ℝ))) ~[atTop]
      fun n : ℕ ↦ (1 / 3 : ℝ) * ((1 / 8 : ℝ) * (n : ℝ) ^ 3 *
        (SimpleGraph.unlabeledGraphCount (n - 1) : ℝ)) :=
    (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (1 / 3 : ℝ))).mul gm4_base_asymptotic_n3
  have heq1 : (fun n : ℕ ↦ (1 / 3 : ℝ) * (8 : ℝ) ^ (n - 4) *
      (SimpleGraph.unlabeledGraphCount (n - 4) : ℝ)) =
      fun n : ℕ ↦ (1 / 3 : ℝ) * ((8 : ℝ) ^ (n - 4) *
        (SimpleGraph.unlabeledGraphCount (n - 4) : ℝ)) := funext fun n ↦ by ring
  have heq2 : (fun n : ℕ ↦ (1 / 3 : ℝ) * ((1 / 8 : ℝ) * (n : ℝ) ^ 3 *
      (SimpleGraph.unlabeledGraphCount (n - 1) : ℝ))) =
      fun n : ℕ ↦ (1 / 24 : ℝ) * (n : ℝ) ^ 3 *
        (SimpleGraph.unlabeledGraphCount (n - 1) : ℝ) := funext fun n ↦ by ring
  rw [← heq2]
  exact gm4_asymptotic.trans (by rwa [heq1])

/-- Corollary 20 expressed in terms of `qWQH 2`. -/
theorem wqh4_asymptotic_n3 :
    (fun n ↦ (qMateCount (qWQH 2) n : ℝ)) ~[atTop]
      fun n ↦ (1 / 24 : ℝ) * (n : ℝ) ^ 3 * (SimpleGraph.unlabeledGraphCount (n - 1) : ℝ) := by
  simpa only [qMateCount_qWQH_two_eq_qGM_two] using gm4_asymptotic_n3

/-- Corollary 20 expressed in terms of `Matrix.qGM4`. -/
theorem qGM4_asymptotic_n3 :
    (fun n ↦ (qMateCount Matrix.qGM4 n : ℝ)) ~[atTop]
      fun n ↦ (1 / 24 : ℝ) * (n : ℝ) ^ 3 * (SimpleGraph.unlabeledGraphCount (n - 1) : ℝ) := by
  simpa only [← qMateCount_qGM_two_eq_qGM4] using gm4_asymptotic_n3

private lemma lowerBound_n3_of_asymptotic {u : ℕ → ℕ}
    (hu : (fun n ↦ (u n : ℝ)) ~[atTop]
      fun n ↦ (1 / 24 : ℝ) * (n : ℝ) ^ 3 * (SimpleGraph.unlabeledGraphCount (n - 1) : ℝ)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ n : ℕ,
      (n : ℝ) ^ 3 * (SimpleGraph.unlabeledGraphCount (n - 1) : ℝ) * (1 / 24 - ε n) ≤ (u n : ℝ) := by
  let w : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 3 * (SimpleGraph.unlabeledGraphCount (n - 1) : ℝ)
  have hw_pos : ∀ᶠ n in atTop, w n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg0 : (SimpleGraph.unlabeledGraphCount (n - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (SimpleGraph.unlabeledGraphCount_pos (n - 1)).ne'
    exact mul_ne_zero (pow_ne_zero 3 hn0) hg0
  have hv_pos : ∀ᶠ n in atTop, (1 / 24 : ℝ) * w n ≠ 0 :=
    hw_pos.mono fun n hn ↦ mul_ne_zero (by norm_num) hn
  have htend1 : Tendsto (fun n ↦ (u n : ℝ) / ((1 / 24 : ℝ) * w n)) atTop (nhds 1) :=
    (isEquivalent_iff_tendsto_one hv_pos).mp (by simpa [w, mul_assoc] using hu)
  have htend_div : Tendsto (fun n ↦ (u n : ℝ) / w n) atTop (nhds (1 / 24 : ℝ)) := by
    have hmul := (tendsto_const_nhds (x := (1 / 24 : ℝ))).mul htend1
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hw_pos] with n hn
    field_simp [hn]
  let ε : ℕ → ℝ := fun n ↦ max 0 (1 / 24 - (u n : ℝ) / w n)
  refine ⟨ε, ?_, fun n ↦ ?_⟩
  · have hsub : Tendsto (fun n ↦ 1 / 24 - (u n : ℝ) / w n) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 24 : ℝ))).sub htend_div
    simpa [ε, max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max hsub
  · by_cases hn0 : n = 0
    · subst hn0; simp [Nat.cast_nonneg]
    · have hwn_pos : 0 < w n := by
        have h1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have h2 : (0 : ℝ) < (SimpleGraph.unlabeledGraphCount (n - 1) : ℝ) :=
          Nat.cast_pos.mpr (SimpleGraph.unlabeledGraphCount_pos (n - 1))
        exact mul_pos (pow_pos h1 3) h2
      have hle : 1 / 24 - (u n : ℝ) / w n ≤ ε n := le_max_right _ _
      have h1 : 1 / 24 - ε n ≤ (u n : ℝ) / w n := by linarith
      calc w n * (1 / 24 - ε n)
          ≤ w n * ((u n : ℝ) / w n) := mul_le_mul_of_nonneg_left h1 hwn_pos.le
        _ = (u n : ℝ) := by field_simp [hwn_pos.ne']

/-- **Theorem 1 (`\label{thm:gmcount}`, `GM_4`-switching form, lines 111–115)**:
there are at least `n^3 * g_{n - 1} * (1 / 24 - o(1))` unlabeled `n`-vertex graphs with a
cospectral mate via `GM_4`-switching. -/
theorem gm4_lowerBound_n3 :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ n : ℕ,
      (n : ℝ) ^ 3 * (SimpleGraph.unlabeledGraphCount (n - 1) : ℝ) * (1 / 24 - ε n) ≤
        (qMateCount (qGM 2) n : ℝ) :=
  lowerBound_n3_of_asymptotic gm4_asymptotic_n3

/-- **Theorem 1 (`\label{thm:gmcount}`, general form, lines 111–113)**:
there are at least `n^3 * g_{n - 1} * (1 / 24 - o(1))` unlabeled `n`-vertex graphs with a
cospectral mate. -/
theorem cospectralMateCount_lowerBound_n3 :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ n : ℕ,
      (n : ℝ) ^ 3 * (SimpleGraph.unlabeledGraphCount (n - 1) : ℝ) * (1 / 24 - ε n) ≤
        (cospectralMateCount n : ℝ) := by
  obtain ⟨ε, hlim, hle⟩ := gm4_lowerBound_n3
  exact ⟨ε, hlim, fun n ↦ (hle n).trans (Nat.cast_le.mpr (qMateCount_le_cospectralMateCount _ n))⟩

/-! ### 4. Corollary 21 (Six-Vertex Switching: `WQH_6` and `GM_6`) -/

/-- **Corollary 21 (`WQH_6` item, line 832)**:
`qMateCount (qWQH 3) n ~ (43 / 18) * 22^(n - 6) * g_{n - 6}` as `n → ∞`. -/
theorem wqh6_asymptotic :
    (fun n ↦ (qMateCount (qWQH 3) n : ℝ)) ~[atTop]
      fun n ↦ (43 / 18 : ℝ) * (22 : ℝ) ^ (n - 6) *
        (SimpleGraph.unlabeledGraphCount (n - 6) : ℝ) := by
  have h := qMateCount_qWQH_eq_card_div (k := 3) (le_refl 3)
  rw [card_switchingGraphs_qWQH_three] at h
  have hsum : (4 : ℝ) + ∑ i ∈ Finset.Ico 1 3, ((3 : ℕ).choose i : ℝ) ^ 2 = 22 := by
    rw [show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) from by decide, Finset.sum_pair (by decide)]
    norm_num
  have hdiv : (172 : ℝ) / (2 * (Nat.factorial 3 : ℝ) ^ 2) = 43 / 18 := by
    rw [show Nat.factorial 3 = 6 from rfl]; norm_num
  simpa only [show 2 * 3 = 6 from rfl, hsum, Nat.cast_ofNat, hdiv] using h

/-- **Corollary 21 (`GM_6` item, line 833)**:
`qMateCount (qGM 3) n ~ (43 / 180) * 22^(n - 6) * g_{n - 6}` as `n → ∞`. -/
theorem gm6_asymptotic :
    (fun n ↦ (qMateCount (qGM 3) n : ℝ)) ~[atTop]
      fun n ↦ (43 / 180 : ℝ) * (22 : ℝ) ^ (n - 6) *
        (SimpleGraph.unlabeledGraphCount (n - 6) : ℝ) := by
  have h := qMateCount_qGM_eq_card_div (k := 3) (by decide : 2 ≤ 3)
  rw [card_switchingGraphs_qGM_three] at h
  have hsum : (4 : ℝ) + ∑ i ∈ Finset.Ico 1 3, ((3 : ℕ).choose i : ℝ) ^ 2 = 22 := by
    rw [show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) from by decide, Finset.sum_pair (by decide)]
    norm_num
  have hdiv : (172 : ℝ) / (Nat.factorial 6 : ℝ) = 43 / 180 := by
    rw [show Nat.factorial 6 = 720 from rfl]; norm_num
  simpa only [show 2 * 3 = 6 from rfl, hsum, Nat.cast_ofNat, hdiv] using h

/-! ### 5. Corollary 22 (Eight-Vertex Switching: `GM_8` and Repaired `WQH_8`) and Erratum 3a -/

/-- **Corollary 22 (`GM_8` item, line 941)**:
`qMateCount (qGM 4) n ~ (319 / 280) * 72^(n - 8) * g_{n - 8}` as `n → ∞`. -/
theorem gm8_asymptotic :
    (fun n ↦ (qMateCount (qGM 4) n : ℝ)) ~[atTop]
      fun n ↦ (319 / 280 : ℝ) * (72 : ℝ) ^ (n - 8) *
        (SimpleGraph.unlabeledGraphCount (n - 8) : ℝ) := by
  have h := qMateCount_qGM_eq_card_div (k := 4) (by decide : 2 ≤ 4)
  rw [card_switchingGraphs_qGM_four] at h
  have hsum : (4 : ℝ) + ∑ i ∈ Finset.Ico 1 4, ((4 : ℕ).choose i : ℝ) ^ 2 = 72 := by
    rw [show Finset.Ico 1 4 = ({1, 2, 3} : Finset ℕ) from by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show Nat.choose 4 2 = 6 from rfl]
    norm_num
  have hdiv : (45936 : ℝ) / (Nat.factorial 8 : ℝ) = 319 / 280 := by
    rw [show Nat.factorial 8 = 40320 from rfl]; norm_num
  simpa only [show 2 * 4 = 8 from rfl, hsum, Nat.cast_ofNat, hdiv] using h

/-- **Corollary 22 (`WQH_8` repaired, line 940 and Table 1 line 607)**:
`qMateCount (qWQH 4) n ~ (319 / 8) * 72^(n - 8) * g_{n - 8}` as `n → ∞`
(`45936 / (2 * 4!^2) = 45936 / 1152 = 319 / 8 = 22968 / 576`). -/
theorem wqh8_asymptotic_sharp :
    (fun n ↦ (qMateCount (qWQH 4) n : ℝ)) ~[atTop]
      fun n ↦ (319 / 8 : ℝ) * (72 : ℝ) ^ (n - 8) *
        (SimpleGraph.unlabeledGraphCount (n - 8) : ℝ) := by
  have h := qMateCount_qWQH_eq_card_div (k := 4) (by decide : 3 ≤ 4)
  rw [card_switchingGraphs_qWQH_four] at h
  have hsum : (4 : ℝ) + ∑ i ∈ Finset.Ico 1 4, ((4 : ℕ).choose i : ℝ) ^ 2 = 72 := by
    rw [show Finset.Ico 1 4 = ({1, 2, 3} : Finset ℕ) from by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show Nat.choose 4 2 = 6 from rfl]
    norm_num
  have hdiv : (45936 : ℝ) / (2 * (Nat.factorial 4 : ℝ) ^ 2) = 319 / 8 := by
    rw [show Nat.factorial 4 = 24 from rfl]; norm_num
  simpa only [show 2 * 4 = 8 from rfl, hsum, Nat.cast_ofNat, hdiv] using h

/-- **Erratum 3a (`WQH_8` coefficient, Table 1 line 607 & Corollary 22 line 940)**:
disproves the source paper's claimed coefficient `20213 / 576` for `WQH_8`-switching
(`319 / 8 = 22968 / 576 ≠ 20213 / 576`). -/
theorem not_wqh8_asymptotic_20213_576 :
    ¬ ((fun n ↦ (qMateCount (qWQH 4) n : ℝ)) ~[atTop]
      fun n ↦ (20213 / 576 : ℝ) * (72 : ℝ) ^ (n - 8) *
        (SimpleGraph.unlabeledGraphCount (n - 8) : ℝ)) := by
  intro hbad
  have heq : (fun n : ℕ ↦ (319 / 8 : ℝ) * (72 : ℝ) ^ (n - 8) *
        (SimpleGraph.unlabeledGraphCount (n - 8) : ℝ)) ~[atTop]
      fun n : ℕ ↦ (20213 / 576 : ℝ) * (72 : ℝ) ^ (n - 8) *
        (SimpleGraph.unlabeledGraphCount (n - 8) : ℝ) :=
    wqh8_asymptotic_sharp.symm.trans hbad
  have hpos : ∀ n : ℕ, (20213 / 576 : ℝ) * (72 : ℝ) ^ (n - 8) *
      (SimpleGraph.unlabeledGraphCount (n - 8) : ℝ) ≠ 0 := fun n ↦ by
    have hg : (SimpleGraph.unlabeledGraphCount (n - 8) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (SimpleGraph.unlabeledGraphCount_pos (n - 8)).ne'
    positivity
  have htend1 := (isEquivalent_iff_tendsto_one (Eventually.of_forall hpos)).mp heq
  have hconst : (fun n : ℕ ↦ ((319 / 8 : ℝ) * (72 : ℝ) ^ (n - 8) *
      (SimpleGraph.unlabeledGraphCount (n - 8) : ℝ)) /
      ((20213 / 576 : ℝ) * (72 : ℝ) ^ (n - 8) *
        (SimpleGraph.unlabeledGraphCount (n - 8) : ℝ))) =
      fun _ ↦ (319 / 8 : ℝ) / (20213 / 576 : ℝ) := by
    ext n
    have hg : (SimpleGraph.unlabeledGraphCount (n - 8) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (SimpleGraph.unlabeledGraphCount_pos (n - 8)).ne'
    have h72 : (72 : ℝ) ^ (n - 8) ≠ 0 := by positivity
    field_simp [hg, h72]
  rw [Pi.div_def, hconst, tendsto_const_nhds_iff] at htend1
  norm_num at htend1

end Papers.arxiv_2503_08627
