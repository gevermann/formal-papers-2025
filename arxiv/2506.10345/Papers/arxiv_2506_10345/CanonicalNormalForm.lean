module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bär, Moe T. Wynn, Sander J. J.
   Leemans, "Technical Report with Proofs for A Full Picture in Conformance Checking:
   Efficiently Summarizing All Optimal Alignments", arXiv:2506.10345 (v1),
   https://arxiv.org/abs/2506.10345v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10345.Reduction
public import Papers.arxiv_2506_10345.TransformConfluence

/-!
# Coinciding Skip Alignments and Unique Coinciding Normal Form (Lemma 13)

This module completes Section 4.4 (*A Canonical Normal Form for Skip Alignments*) of
`arXiv:2506.10345v1` under standard Lean axioms, establishing Lemma 13
non-circularly from the confluence of `ModelTransformStep` up to parallel skip swaps
(`TransformConfluence`) and the termination and confluence of `ReductionStep` (`Reduction`).

## Main declarations
* `Papers.arxiv_2506_10345.CommuteStep`, `Papers.arxiv_2506_10345.CoincidingSkipAlignments`:
  independent-move commutations and the coinciding equivalence relation on skip alignments.
* `Papers.arxiv_2506_10345.coincidingSkipAlignments_iff_eqvGen_reductionStep`:
  coinciding skip alignments coincide with the conversion closure of `ReductionStep`.
* `Papers.arxiv_2506_10345.coincidingSkipAlignments_iff_nonSkipProj_eq_and_skipParallelPerm`:
  exact characterization of `CoincidingSkipAlignments` via equal `nonSkipProj` and
  `SkipParallelPerm` on `modelProj`.
* `Papers.arxiv_2506_10345.isReducible_r1_of_first_diff_log`,
  `Papers.arxiv_2506_10345.exists_last_skip_before_sync_of_first_diff_sync`,
  `Papers.arxiv_2506_10345.isReducible_r3_or_r3_of_areParallel`,
  `Papers.arxiv_2506_10345.isReducible_or_isReducible_of_first_diff_skip`:
  first-difference reducibility analysis corresponding to the three bullets of Lemma 13.
* `Papers.arxiv_2506_10345.CorrespondingSkipAlignments`:
  the set $\mathcal{C}(\gamma) = \{\delta \mid \text{HasNormalForm}(\text{TransformStep } N,
  \gamma', \delta)\}$ of all skip alignments obtained by exhaustively applying the transformation
  rules `(L1–L4, C1–C2)` to `toMixAlignment γ`.
* `Papers.arxiv_2506_10345.CoincidesWithAlignment`,
  `Papers.arxiv_2506_10345.canonicalSkipAlignment`,
  `Papers.arxiv_2506_10345.coincidingSkipAlignments_of_mem_correspondingSkipAlignments`,
  `Papers.arxiv_2506_10345.hasNormalForm_canonicalSkipAlignment_of_mem_corresponding`,
  `Papers.arxiv_2506_10345.existsUnique_normalForm_coincidesWithAlignment`:
  Lemma 13 proving that every alignment coincides with a unique
  normal-form skip alignment, to which every $\delta \in \mathcal{C}(\gamma)$ reduces.

## Source correspondence
* `sections/proofs.tex`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2506_10345

variable {A : Type*}

/-! ### 1. Independent-Move Commutations and Coinciding Skip Alignments -/

/-- Single adjacent independent-move commutation step `CommuteStep N` on skip alignments:
swapping a skip move with an adjacent log move, a parallel synchronous move, or a parallel skip
move. -/
inductive CommuteStep (N : SBWFNet A) :
    List (SkipAlignMove A) → List (SkipAlignMove A) → Prop where
  | skip_log (pre suf : List (SkipAlignMove A)) (p : BlockAddr) (e : A) :
      CommuteStep N (pre ++ [.skip p, .log e] ++ suf) (pre ++ [.log e, .skip p] ++ suf)
  | log_skip (pre suf : List (SkipAlignMove A)) (p : BlockAddr) (e : A) :
      CommuteStep N (pre ++ [.log e, .skip p] ++ suf) (pre ++ [.skip p, .log e] ++ suf)
  | skip_sync (pre suf : List (SkipAlignMove A)) (p t : BlockAddr) (e : A) :
      AreParallel N p t →
      CommuteStep N (pre ++ [.skip p, .sync e t] ++ suf) (pre ++ [.sync e t, .skip p] ++ suf)
  | sync_skip (pre suf : List (SkipAlignMove A)) (p t : BlockAddr) (e : A) :
      AreParallel N p t →
      CommuteStep N (pre ++ [.sync e t, .skip p] ++ suf) (pre ++ [.skip p, .sync e t] ++ suf)
  | skip_skip (pre suf : List (SkipAlignMove A)) (p₁ p₂ : BlockAddr) :
      AreParallel N p₁ p₂ →
      CommuteStep N (pre ++ [.skip p₁, .skip p₂] ++ suf) (pre ++ [.skip p₂, .skip p₁] ++ suf)

/-- `CommuteStep N` is symmetric. -/
theorem CommuteStep.symm {N : SBWFNet A} {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : CommuteStep N δ₁ δ₂) : CommuteStep N δ₂ δ₁ := by
  cases h with
  | skip_log pre suf p e => exact .log_skip pre suf p e
  | log_skip pre suf p e => exact .skip_log pre suf p e
  | skip_sync pre suf p t e hpar => exact .sync_skip pre suf p t e hpar
  | sync_skip pre suf p t e hpar => exact .skip_sync pre suf p t e hpar
  | skip_skip pre suf p₁ p₂ hpar => exact .skip_skip pre suf p₂ p₁ hpar.symm

/-- `CommuteStep N` is closed under left list append. -/
theorem CommuteStep.append_left {N : SBWFNet A} (pre₀ : List (SkipAlignMove A))
    {δ₁ δ₂ : List (SkipAlignMove A)} (h : CommuteStep N δ₁ δ₂) :
    CommuteStep N (pre₀ ++ δ₁) (pre₀ ++ δ₂) := by
  cases h with
  | skip_log pre suf p e =>
    simpa [List.append_assoc] using CommuteStep.skip_log (N := N) (pre₀ ++ pre) suf p e
  | log_skip pre suf p e =>
    simpa [List.append_assoc] using CommuteStep.log_skip (N := N) (pre₀ ++ pre) suf p e
  | skip_sync pre suf p t e hpar =>
    simpa [List.append_assoc] using CommuteStep.skip_sync (pre₀ ++ pre) suf p t e hpar
  | sync_skip pre suf p t e hpar =>
    simpa [List.append_assoc] using CommuteStep.sync_skip (pre₀ ++ pre) suf p t e hpar
  | skip_skip pre suf p₁ p₂ hpar =>
    simpa [List.append_assoc] using CommuteStep.skip_skip (pre₀ ++ pre) suf p₁ p₂ hpar

/-- `CommuteStep N` is closed under right list append. -/
theorem CommuteStep.append_right {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)} (h : CommuteStep N δ₁ δ₂) (suf₀ : List (SkipAlignMove A)) :
    CommuteStep N (δ₁ ++ suf₀) (δ₂ ++ suf₀) := by
  cases h with
  | skip_log pre suf p e =>
    simpa [List.append_assoc] using CommuteStep.skip_log (N := N) pre (suf ++ suf₀) p e
  | log_skip pre suf p e =>
    simpa [List.append_assoc] using CommuteStep.log_skip (N := N) pre (suf ++ suf₀) p e
  | skip_sync pre suf p t e hpar =>
    simpa [List.append_assoc] using CommuteStep.skip_sync pre (suf ++ suf₀) p t e hpar
  | sync_skip pre suf p t e hpar =>
    simpa [List.append_assoc] using CommuteStep.sync_skip pre (suf ++ suf₀) p t e hpar
  | skip_skip pre suf p₁ p₂ hpar =>
    simpa [List.append_assoc] using CommuteStep.skip_skip pre (suf ++ suf₀) p₁ p₂ hpar

/-- Every `CommuteStep N` lies in `Relation.EqvGen (ReductionStep N)`. -/
theorem CommuteStep.eqvGen_reductionStep {N : SBWFNet A} {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : CommuteStep N δ₁ δ₂) : Relation.EqvGen (ReductionStep N) δ₁ δ₂ := by
  cases h with
  | skip_log pre suf p e => exact .rel _ _ (.r1 pre suf p e)
  | log_skip pre suf p e => exact .symm _ _ (.rel _ _ (.r1 pre suf p e))
  | skip_sync pre suf p t e hpar =>
    exact .rel _ _ (by simpa using ReductionStep.r2 pre suf p t [] e hpar (by simp))
  | sync_skip pre suf p t e hpar =>
    exact .symm _ _ (.rel _ _ (by simpa using ReductionStep.r2 pre suf p t [] e hpar (by simp)))
  | skip_skip pre suf p₁ p₂ hpar =>
    rcases blockLt_trichotomy p₁ p₂ with hlt | rfl | hlt
    · exact .symm _ _ (.rel _ _ (.r3 pre suf p₂ p₁ hpar.symm hlt))
    · exact False.elim (hpar.ne rfl)
    · exact .rel _ _ (.r3 pre suf p₁ p₂ hpar hlt)

/-- Two skip alignments `δ₁` and `δ₂` are coinciding (`CoincidingSkipAlignments N δ₁ δ₂`) if they
differ by a sequence of valid independent commutations `CommuteStep N`. -/
def CoincidingSkipAlignments (N : SBWFNet A) :
    List (SkipAlignMove A) → List (SkipAlignMove A) → Prop :=
  Relation.ReflTransGen (CommuteStep N)

/-- Definitional expansion of `CoincidingSkipAlignments`. -/
theorem coincidingSkipAlignments_def (N : SBWFNet A) :
    CoincidingSkipAlignments N = Relation.ReflTransGen (CommuteStep N) := by rfl

/-- `CoincidingSkipAlignments N` is reflexive. -/
theorem CoincidingSkipAlignments.refl {N : SBWFNet A} (δ : List (SkipAlignMove A)) :
    CoincidingSkipAlignments N δ δ := Relation.ReflTransGen.refl

/-- `CoincidingSkipAlignments N` is symmetric. -/
theorem CoincidingSkipAlignments.symm {N : SBWFNet A} {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : CoincidingSkipAlignments N δ₁ δ₂) : CoincidingSkipAlignments N δ₂ δ₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

/-- `CoincidingSkipAlignments N` is transitive. -/
theorem CoincidingSkipAlignments.trans {N : SBWFNet A} {δ₁ δ₂ δ₃ : List (SkipAlignMove A)}
    (h₁₂ : CoincidingSkipAlignments N δ₁ δ₂) (h₂₃ : CoincidingSkipAlignments N δ₂ δ₃) :
    CoincidingSkipAlignments N δ₁ δ₃ := Relation.ReflTransGen.trans h₁₂ h₂₃

/-- `CoincidingSkipAlignments N` is closed under left list append. -/
theorem CoincidingSkipAlignments.append_left {N : SBWFNet A} (pre : List (SkipAlignMove A))
    {δ₁ δ₂ : List (SkipAlignMove A)} (h : CoincidingSkipAlignments N δ₁ δ₂) :
    CoincidingSkipAlignments N (pre ++ δ₁) (pre ++ δ₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (hstep.append_left pre)

/-- `CoincidingSkipAlignments N` is closed under right list append. -/
theorem CoincidingSkipAlignments.append_right {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)} (h : CoincidingSkipAlignments N δ₁ δ₂)
    (suf : List (SkipAlignMove A)) :
    CoincidingSkipAlignments N (δ₁ ++ suf) (δ₂ ++ suf) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (hstep.append_right suf)

/-- Every `ReductionStep N` step produces a coinciding skip alignment. -/
theorem ReductionStep.coincidingSkipAlignments {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)} (h : ReductionStep N δ₁ δ₂) :
    CoincidingSkipAlignments N δ₁ δ₂ := by
  cases h with
  | r1 pre suf p e => exact .single (.skip_log pre suf p e)
  | r3 pre suf p₁ p₂ hpar _ => exact .single (.skip_skip pre suf p₁ p₂ hpar)
  | r2 pre suf p t ws e hpt hws =>
    induction ws generalizing pre with
    | nil => exact .single (by simpa using CommuteStep.skip_sync pre suf p t e hpt)
    | cons q ws ih =>
      have h1 : CommuteStep N
          (pre ++ [.skip p] ++ (q :: ws).map SkipAlignMove.skip ++ [.sync e t] ++ suf)
          ((pre ++ [.skip q]) ++ [.skip p] ++ ws.map SkipAlignMove.skip ++ [.sync e t] ++ suf) := by
        have hstep := CommuteStep.skip_skip pre
          (ws.map SkipAlignMove.skip ++ [.sync e t] ++ suf) p q (hws q List.mem_cons_self)
        have heq₁ : pre ++ [.skip p, .skip q] ++
            (ws.map SkipAlignMove.skip ++ [.sync e t] ++ suf) =
            pre ++ [.skip p] ++ (q :: ws).map SkipAlignMove.skip ++ [.sync e t] ++ suf := by
          simp [List.append_assoc]
        have heq₂ : pre ++ [.skip q, .skip p] ++
            (ws.map SkipAlignMove.skip ++ [.sync e t] ++ suf) =
            (pre ++ [.skip q]) ++ [.skip p] ++ ws.map SkipAlignMove.skip ++ [.sync e t] ++ suf := by
          simp [List.append_assoc]
        rw [← heq₁, ← heq₂]
        exact hstep
      have h2 := ih (pre ++ [.skip q]) (fun r hr ↦ hws r (List.mem_cons_of_mem q hr))
      have heq₃ : (pre ++ [.skip q]) ++ ws.map SkipAlignMove.skip ++ [.sync e t, .skip p] ++ suf =
          pre ++ (q :: ws).map SkipAlignMove.skip ++ [.sync e t, .skip p] ++ suf := by
        simp [List.append_assoc]
      rw [← heq₃]
      exact Relation.ReflTransGen.head h1 h2

/-- Multi-step reduction `ReflTransGen (ReductionStep N)` implies `CoincidingSkipAlignments N`. -/
theorem coincidingSkipAlignments_of_reflTransGen_reductionStep {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : Relation.ReflTransGen (ReductionStep N) δ₁ δ₂) :
    CoincidingSkipAlignments N δ₁ δ₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.trans hstep.coincidingSkipAlignments

/-- `CoincidingSkipAlignments N δ₁ δ₂` holds if and only if `δ₁` and `δ₂` lie in the same
conversion class under `Relation.EqvGen (ReductionStep N)`. -/
theorem coincidingSkipAlignments_iff_eqvGen_reductionStep {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)} :
    CoincidingSkipAlignments N δ₁ δ₂ ↔ Relation.EqvGen (ReductionStep N) δ₁ δ₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ hstep ih => exact .trans _ _ _ ih hstep.eqvGen_reductionStep
  · intro h
    induction h with
    | rel _ _ hstep => exact hstep.coincidingSkipAlignments
    | refl _ => exact Relation.ReflTransGen.refl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma CommuteStep.properties {N : SBWFNet A} {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : CommuteStep N δ₁ δ₂) :
    δ₁.Perm δ₂ ∧
      nonSkipProj δ₁ = nonSkipProj δ₂ ∧
      SkipParallelPerm N (modelProj δ₁) (modelProj δ₂) := by
  cases h with
  | skip_log pre suf p e =>
    refine ⟨((List.Perm.swap (.log e) (.skip p) []).append_left pre).append_right suf,
      by simp [nonSkipProj_append], ?_⟩
    simpa [skipParallelPerm_def, modelProj_append] using SkipParallelPermAt.refl _
  | log_skip pre suf p e =>
    refine ⟨((List.Perm.swap (.skip p) (.log e) []).append_left pre).append_right suf,
      by simp [nonSkipProj_append], ?_⟩
    simpa [skipParallelPerm_def, modelProj_append] using SkipParallelPermAt.refl _
  | skip_sync pre suf p t e hpar =>
    refine ⟨((List.Perm.swap (.sync e t) (.skip p) []).append_left pre).append_right suf,
      by simp [nonSkipProj_append], ?_⟩
    simpa [skipParallelPerm_def, skipParallelPermAt_def, modelProj_append] using
      Relation.ReflTransGen.single
        (SkipParallelSwapAt.swap (N := N) (pref := []) (modelProj pre) (modelProj suf)
          (.skip p) (.sync t e) (by simpa using hpar) (Or.inl rfl))
  | sync_skip pre suf p t e hpar =>
    refine ⟨((List.Perm.swap (.skip p) (.sync e t) []).append_left pre).append_right suf,
      by simp [nonSkipProj_append], ?_⟩
    simpa [skipParallelPerm_def, skipParallelPermAt_def, modelProj_append] using
      Relation.ReflTransGen.single
        (SkipParallelSwapAt.swap (N := N) (pref := []) (modelProj pre) (modelProj suf)
          (.sync t e) (.skip p) (by simpa using hpar.symm) (Or.inr rfl))
  | skip_skip pre suf p₁ p₂ hpar =>
    refine ⟨((List.Perm.swap (.skip p₂) (.skip p₁) []).append_left pre).append_right suf,
      by simp [nonSkipProj_append], ?_⟩
    simpa [skipParallelPerm_def, skipParallelPermAt_def, modelProj_append] using
      Relation.ReflTransGen.single
        (SkipParallelSwapAt.swap (N := N) (pref := []) (modelProj pre) (modelProj suf)
          (.skip p₁) (.skip p₂) (by simpa using hpar) (Or.inl rfl))

/-- `CoincidingSkipAlignments N` preserves move permutation (`δ₁.Perm δ₂`), `nonSkipProj`,
`logProj`, `SkipParallelPerm N` on `modelProj`, and `IsSkipAlignment N σ`. -/
theorem CoincidingSkipAlignments.properties {N : SBWFNet A} {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : CoincidingSkipAlignments N δ₁ δ₂) :
    δ₁.Perm δ₂ ∧
      nonSkipProj δ₁ = nonSkipProj δ₂ ∧
      logProj δ₁ = logProj δ₂ ∧
      SkipParallelPerm N (modelProj δ₁) (modelProj δ₂) ∧
      (∀ σ, IsSkipAlignment N σ δ₁ ↔ IsSkipAlignment N σ δ₂) := by
  induction h with
  | refl => exact ⟨List.Perm.refl _, rfl, rfl, SkipParallelPermAt.refl _, fun _ ↦ Iff.rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨hperm, hns, _, hmod, hskip⟩
    rcases hstep.properties with ⟨hp', hns', hmod'⟩
    have hns_all := hns.trans hns'
    have hmod_all := hmod.trans hmod'
    refine ⟨hperm.trans hp', hns_all, logProj_eq_of_nonSkipProj_eq hns_all, hmod_all, fun σ ↦ ?_⟩
    rw [hskip σ]
    simp only [isSkipAlignment_iff, logProj_eq_of_nonSkipProj_eq hns', hmod'.mem_skipLang_iff]

/-! ### 2. Projection Characterization of Coinciding Skip Alignments -/

private lemma coinciding_move_log_left (N : SBWFNet A) (ps : List BlockAddr) (e : A)
    (rest : List (SkipAlignMove A)) :
    CoincidingSkipAlignments N (ps.map SkipAlignMove.skip ++ .log e :: rest)
      (.log e :: (ps.map SkipAlignMove.skip ++ rest)) := by
  induction ps with
  | nil => exact CoincidingSkipAlignments.refl _
  | cons p ps ih =>
    have h1 : CoincidingSkipAlignments N
        (.skip p :: (ps.map SkipAlignMove.skip ++ .log e :: rest))
        (.skip p :: (.log e :: (ps.map SkipAlignMove.skip ++ rest))) := by
      simpa using ih.append_left [.skip p]
    have h2 : CommuteStep N
        (.skip p :: .log e :: (ps.map SkipAlignMove.skip ++ rest))
        (.log e :: .skip p :: (ps.map SkipAlignMove.skip ++ rest)) := by
      simpa using CommuteStep.skip_log (N := N) [] (ps.map SkipAlignMove.skip ++ rest) p e
    exact h1.trans (.single h2)

private lemma coinciding_move_skip_left (N : SBWFNet A) (es : List A) (p : BlockAddr)
    (rest : List (SkipAlignMove A)) :
    CoincidingSkipAlignments N (es.map SkipAlignMove.log ++ .skip p :: rest)
      (.skip p :: (es.map SkipAlignMove.log ++ rest)) := by
  induction es with
  | nil => exact CoincidingSkipAlignments.refl _
  | cons e es ih =>
    have h1 : CoincidingSkipAlignments N
        (.log e :: (es.map SkipAlignMove.log ++ .skip p :: rest))
        (.log e :: (.skip p :: (es.map SkipAlignMove.log ++ rest))) := by
      simpa using ih.append_left [.log e]
    have h2 : CommuteStep N
        (.log e :: .skip p :: (es.map SkipAlignMove.log ++ rest))
        (.skip p :: .log e :: (es.map SkipAlignMove.log ++ rest)) := by
      simpa using CommuteStep.log_skip (N := N) [] (es.map SkipAlignMove.log ++ rest) p e
    exact h1.trans (.single h2)

private lemma split_first_log_of_nonSkipProj_cons {δ : List (SkipAlignMove A)} {e : A}
    {ns : List (SkipAlignMove A)} (h : nonSkipProj δ = .log e :: ns) :
    ∃ (ps : List BlockAddr) (rest : List (SkipAlignMove A)),
      δ = ps.map SkipAlignMove.skip ++ .log e :: rest := by
  induction δ with
  | nil => simp at h
  | cons m r ih =>
    cases m with
    | log e' =>
      simp only [nonSkipProj_cons_log, List.cons.injEq, SkipAlignMove.log.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact ⟨[], r, rfl⟩
    | sync _ _ => simp at h
    | skip p =>
      simp only [nonSkipProj_cons_skip] at h
      rcases ih h with ⟨ps, rest, rfl⟩
      exact ⟨p :: ps, rest, by simp⟩

private lemma modelProj_map_log (es : List A) :
    modelProj (es.map SkipAlignMove.log) = [] := by
  induction es with | nil => rfl | cons _ _ ih => simpa using ih

private lemma split_first_skip_of_modelProj_cons {δ : List (SkipAlignMove A)} {p : BlockAddr}
    {ms : List (ModelStep A)} (h : modelProj δ = .skip p :: ms) :
    ∃ (es : List A) (rest : List (SkipAlignMove A)),
      δ = es.map SkipAlignMove.log ++ .skip p :: rest := by
  induction δ with
  | nil => simp at h
  | cons m r ih =>
    cases m with
    | log e =>
      rcases ih h with ⟨es, rest, rfl⟩
      exact ⟨e :: es, rest, by simp⟩
    | sync _ _ => simp at h
    | skip p' =>
      cases h
      exact ⟨[], r, rfl⟩

/-- Any two skip alignments with identical `nonSkipProj` and identical `modelProj` are coinciding
(differing solely by adjacent `.skip`/`.log` commutations). -/
theorem coincidingSkipAlignments_of_nonSkipProj_eq_of_modelProj_eq {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)}
    (hns : nonSkipProj δ₁ = nonSkipProj δ₂) (hmod : modelProj δ₁ = modelProj δ₂) :
    CoincidingSkipAlignments N δ₁ δ₂ := by
  induction δ₁ generalizing δ₂ with
  | nil =>
    cases δ₂ with
    | nil => exact CoincidingSkipAlignments.refl []
    | cons m r => cases m <;> simp at hns hmod
  | cons m r₁ ih =>
    cases m with
    | log e =>
      rcases split_first_log_of_nonSkipProj_cons hns.symm with ⟨ps, rest, rfl⟩
      have hcomm := coinciding_move_log_left N ps e rest
      rcases hcomm.properties with ⟨_, hns_c, _, _, _⟩
      have hmod_c : modelProj (ps.map SkipAlignMove.skip ++ .log e :: rest) =
          modelProj (.log e :: (ps.map SkipAlignMove.skip ++ rest)) := by
        simp [modelProj_append]
      have hns' : nonSkipProj r₁ = nonSkipProj (ps.map SkipAlignMove.skip ++ rest) := by
        have h1 : nonSkipProj (.log e :: r₁) =
            nonSkipProj (.log e :: (ps.map SkipAlignMove.skip ++ rest)) := hns.trans hns_c
        simpa using h1
      have hmod' : modelProj r₁ = modelProj (ps.map SkipAlignMove.skip ++ rest) := by
        have h1 : modelProj (.log e :: r₁) =
            modelProj (.log e :: (ps.map SkipAlignMove.skip ++ rest)) := hmod.trans hmod_c
        simpa using h1
      exact ((ih hns' hmod').append_left [.log e]).trans hcomm.symm
    | skip p =>
      rcases split_first_skip_of_modelProj_cons hmod.symm with ⟨es, rest, rfl⟩
      have hcomm := coinciding_move_skip_left N es p rest
      rcases hcomm.properties with ⟨_, hns_c, _, _, _⟩
      have hmod_c : modelProj (es.map SkipAlignMove.log ++ .skip p :: rest) =
          modelProj (.skip p :: (es.map SkipAlignMove.log ++ rest)) := by
        simp [modelProj_append, modelProj_map_log]
      have hns' : nonSkipProj r₁ = nonSkipProj (es.map SkipAlignMove.log ++ rest) := by
        have h1 : nonSkipProj (.skip p :: r₁) =
            nonSkipProj (.skip p :: (es.map SkipAlignMove.log ++ rest)) := hns.trans hns_c
        simpa using h1
      have hmod' : modelProj r₁ = modelProj (es.map SkipAlignMove.log ++ rest) := by
        have h1 : modelProj (.skip p :: r₁) =
            modelProj (.skip p :: (es.map SkipAlignMove.log ++ rest)) := hmod.trans hmod_c
        simpa using h1
      exact ((ih hns' hmod').append_left [.skip p]).trans hcomm.symm
    | sync e t =>
      cases δ₂ with
      | nil => simp at hns
      | cons m₂ r₂ =>
        cases m₂ with
        | log _ => simp at hns
        | skip _ => simp at hmod
        | sync e₂ t₂ =>
          simp only [nonSkipProj_cons_sync, List.cons.injEq, SkipAlignMove.sync.injEq] at hns
          rcases hns with ⟨⟨rfl, rfl⟩, hns'⟩
          exact (ih hns' (List.cons.inj hmod).2).append_left [.sync e t]

private lemma split_modelProj_append {δ : List (SkipAlignMove A)}
    {u₁ u₂ : List (ModelStep A)} (h : modelProj δ = u₁ ++ u₂) :
    ∃ d₁ d₂ : List (SkipAlignMove A),
      δ = d₁ ++ d₂ ∧ modelProj d₁ = u₁ ∧ modelProj d₂ = u₂ := by
  induction δ generalizing u₁ with
  | nil =>
    cases u₁ with
    | nil => exact ⟨[], [], rfl, rfl, by simpa using h⟩
    | cons _ _ => simp at h
  | cons m r ih =>
    cases m with
    | log e =>
      rcases ih h with ⟨d₁, d₂, rfl, h1, h2⟩
      exact ⟨.log e :: d₁, d₂, rfl, by simpa using h1, h2⟩
    | sync e t =>
      cases u₁ with
      | nil => exact ⟨[], .sync e t :: r, rfl, rfl, by simpa using h⟩
      | cons x xs =>
        rcases List.cons.inj h with ⟨hxeq, hr⟩
        subst hxeq
        rcases ih hr with ⟨d₁, d₂, rfl, h1, h2⟩
        exact ⟨.sync e t :: d₁, d₂, rfl, by simpa using h1, h2⟩
    | skip p =>
      cases u₁ with
      | nil => exact ⟨[], .skip p :: r, rfl, rfl, by simpa using h⟩
      | cons x xs =>
        rcases List.cons.inj h with ⟨hxeq, hr⟩
        subst hxeq
        rcases ih hr with ⟨d₁, d₂, rfl, h1, h2⟩
        exact ⟨.skip p :: d₁, d₂, rfl, by simpa using h1, h2⟩

private lemma split_first_model_step {δ : List (SkipAlignMove A)} {m : ModelStep A}
    {ms : List (ModelStep A)} (h : modelProj δ = m :: ms) :
    ∃ (es : List A) (x : SkipAlignMove A) (rest : List (SkipAlignMove A)),
      δ = es.map SkipAlignMove.log ++ x :: rest ∧
      modelProj [x] = [m] ∧
      modelProj rest = ms := by
  induction δ with
  | nil => simp at h
  | cons a r ih =>
    cases a with
    | log e =>
      rcases ih h with ⟨es, x, rest, rfl, hx, hr⟩
      exact ⟨e :: es, x, rest, by simp, hx, hr⟩
    | sync e t =>
      cases h
      exact ⟨[], .sync e t, r, rfl, rfl, rfl⟩
    | skip p =>
      cases h
      exact ⟨[], .skip p, r, rfl, rfl, rfl⟩

private lemma exists_coinciding_of_skipParallelSwap {N : SBWFNet A}
    {δ₁ : List (SkipAlignMove A)} {u₂ : List (ModelStep A)}
    (hswap : SkipParallelSwapAt N [] (modelProj δ₁) u₂) :
    ∃ δ₂ : List (SkipAlignMove A),
      CoincidingSkipAlignments N δ₁ δ₂ ∧
      nonSkipProj δ₂ = nonSkipProj δ₁ ∧
      modelProj δ₂ = u₂ := by
  generalize hu : modelProj δ₁ = u₁ at hswap
  cases hswap with
  | swap pre suf m₁ m₂ hpar hns =>
    have heq : modelProj δ₁ = pre ++ (m₁ :: m₂ :: suf) := by
      simpa [List.append_assoc] using hu
    rcases split_modelProj_append heq with ⟨d₁, d_rest, rfl, hd₁, hd_rest⟩
    rcases split_first_model_step hd_rest with ⟨es₁, x₁, r₁, rfl, hx₁, hr₁⟩
    rcases split_first_model_step hr₁ with ⟨es₂, x₂, r₂, rfl, hx₂, hr₂⟩
    have hpar' : AreParallel N m₁.addr m₂.addr := by simpa using hpar
    cases x₁ with
    | log _ => simp at hx₁
    | skip p₁ =>
      cases hx₁
      have hmove : CoincidingSkipAlignments N
          (.skip p₁ :: (es₂.map SkipAlignMove.log ++ x₂ :: r₂))
          (es₂.map SkipAlignMove.log ++ (.skip p₁ :: x₂ :: r₂)) :=
        (coinciding_move_skip_left N es₂ p₁ (x₂ :: r₂)).symm
      cases x₂ with
      | log _ => simp at hx₂
      | skip p₂ =>
        cases hx₂
        have hsw : CommuteStep N
            (es₂.map SkipAlignMove.log ++ [.skip p₁, .skip p₂] ++ r₂)
            (es₂.map SkipAlignMove.log ++ [.skip p₂, .skip p₁] ++ r₂) :=
          .skip_skip (es₂.map SkipAlignMove.log) r₂ p₁ p₂ hpar'
        have hstep : CoincidingSkipAlignments N
            (d₁ ++ es₁.map SkipAlignMove.log ++ (.skip p₁ :: (es₂.map SkipAlignMove.log ++
              .skip p₂ :: r₂)))
            (d₁ ++ es₁.map SkipAlignMove.log ++
              (es₂.map SkipAlignMove.log ++ [.skip p₂, .skip p₁] ++ r₂)) :=
          (hmove.trans (.single (by simpa [List.append_assoc] using hsw))).append_left
            (d₁ ++ es₁.map SkipAlignMove.log)
        refine ⟨_, by simpa [List.append_assoc] using hstep,
          by simp, ?_⟩
        simp [modelProj_append, hd₁, hr₂, modelProj_map_log, List.append_assoc]
      | sync e₂ t₂ =>
        cases hx₂
        have hsw : CommuteStep N
            (es₂.map SkipAlignMove.log ++ [.skip p₁, .sync e₂ t₂] ++ r₂)
            (es₂.map SkipAlignMove.log ++ [.sync e₂ t₂, .skip p₁] ++ r₂) :=
          .skip_sync (es₂.map SkipAlignMove.log) r₂ p₁ t₂ e₂ hpar'
        have hstep : CoincidingSkipAlignments N
            (d₁ ++ es₁.map SkipAlignMove.log ++ (.skip p₁ :: (es₂.map SkipAlignMove.log ++
              .sync e₂ t₂ :: r₂)))
            (d₁ ++ es₁.map SkipAlignMove.log ++
              (es₂.map SkipAlignMove.log ++ [.sync e₂ t₂, .skip p₁] ++ r₂)) :=
          (hmove.trans (.single (by simpa [List.append_assoc] using hsw))).append_left
            (d₁ ++ es₁.map SkipAlignMove.log)
        refine ⟨_, by simpa [List.append_assoc] using hstep,
          by simp, ?_⟩
        simp [modelProj_append, hd₁, hr₂, modelProj_map_log, List.append_assoc]
    | sync e₁ t₁ =>
      cases hx₁
      cases x₂ with
      | log _ => simp at hx₂
      | sync e₂ t₂ =>
        cases hx₂
        simp at hns
      | skip p₂ =>
        cases hx₂
        have hmove : CoincidingSkipAlignments N
            (.sync e₁ t₁ :: (es₂.map SkipAlignMove.log ++ .skip p₂ :: r₂))
            (.sync e₁ t₁ :: (.skip p₂ :: (es₂.map SkipAlignMove.log ++ r₂))) :=
          (coinciding_move_skip_left N es₂ p₂ r₂).append_left [.sync e₁ t₁]
        have hsw : CommuteStep N
            ([] ++ [.sync e₁ t₁, .skip p₂] ++ (es₂.map SkipAlignMove.log ++ r₂))
            ([] ++ [.skip p₂, .sync e₁ t₁] ++ (es₂.map SkipAlignMove.log ++ r₂)) :=
          .sync_skip [] (es₂.map SkipAlignMove.log ++ r₂) p₂ t₁ e₁ hpar'.symm
        have hstep : CoincidingSkipAlignments N
            (d₁ ++ es₁.map SkipAlignMove.log ++ (.sync e₁ t₁ :: (es₂.map SkipAlignMove.log ++
              .skip p₂ :: r₂)))
            (d₁ ++ es₁.map SkipAlignMove.log ++
              (.skip p₂ :: .sync e₁ t₁ :: (es₂.map SkipAlignMove.log ++ r₂))) :=
          (hmove.trans (.single (by simpa [List.append_assoc] using hsw))).append_left
            (d₁ ++ es₁.map SkipAlignMove.log)
        refine ⟨_, by simpa [List.append_assoc] using hstep,
          by simp, ?_⟩
        simp [modelProj_append, hd₁, hr₂, modelProj_map_log, List.append_assoc]

/-- Any two skip alignments with equal `nonSkipProj` and `SkipParallelPerm N`-equivalent
`modelProj` are coinciding (`CoincidingSkipAlignments N`). -/
theorem coincidingSkipAlignments_of_nonSkipProj_eq_of_skipParallelPerm {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)}
    (hns : nonSkipProj δ₁ = nonSkipProj δ₂)
    (hperm : SkipParallelPerm N (modelProj δ₁) (modelProj δ₂)) :
    CoincidingSkipAlignments N δ₁ δ₂ := by
  have hlift : ∀ u₂, SkipParallelPerm N (modelProj δ₁) u₂ →
      ∃ δ₁', CoincidingSkipAlignments N δ₁ δ₁' ∧
        nonSkipProj δ₁' = nonSkipProj δ₁ ∧ modelProj δ₁' = u₂ := by
    intro u₂ hp
    induction hp with
    | refl => exact ⟨δ₁, CoincidingSkipAlignments.refl δ₁, rfl, rfl⟩
    | tail _ hswap ih =>
      rcases ih with ⟨δm, hcm, hnsm, hmodm⟩
      rcases exists_coinciding_of_skipParallelSwap (hmodm ▸ hswap) with ⟨δm', hcm', hnsm', hmodm'⟩
      exact ⟨δm', hcm.trans hcm', hnsm'.trans hnsm, hmodm'⟩
  rcases hlift (modelProj δ₂) hperm with ⟨δ₁', hcoinc, hns', hmod'⟩
  exact hcoinc.trans
    (coincidingSkipAlignments_of_nonSkipProj_eq_of_modelProj_eq (hns'.trans hns) hmod')

/-- Exact projection characterization of `CoincidingSkipAlignments N`: two skip alignments coincide
if and only if they have the same `nonSkipProj` and `SkipParallelPerm N`-equivalent `modelProj`. -/
theorem coincidingSkipAlignments_iff_nonSkipProj_eq_and_skipParallelPerm {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)} :
    CoincidingSkipAlignments N δ₁ δ₂ ↔
      nonSkipProj δ₁ = nonSkipProj δ₂ ∧ SkipParallelPerm N (modelProj δ₁) (modelProj δ₂) :=
  ⟨fun h ↦ ⟨h.properties.2.1, h.properties.2.2.2.1⟩,
   fun ⟨hns, hperm⟩ ↦ coincidingSkipAlignments_of_nonSkipProj_eq_of_skipParallelPerm hns hperm⟩

/-! ### 3. First-Difference Reducibility Analysis (Lemma 13, Bullets 1–3) -/

/-- **First-difference case 1 (Lemma 13, first bullet)**: if two skip alignments with equal
`nonSkipProj` first differ at `.skip p₁` versus `.log e`, then `(R1)` is applicable to the first
alignment. -/
theorem isReducible_r1_of_first_diff_log (N : SBWFNet A)
    {pre s₁ s₂ : List (SkipAlignMove A)} {p₁ : BlockAddr} {e : A}
    (hns : nonSkipProj (pre ++ (.skip p₁ :: s₁)) = nonSkipProj (pre ++ (.log e :: s₂))) :
    Relation.IsReducible (ReductionStep N) (pre ++ (.skip p₁ :: s₁)) := by
  simp only [nonSkipProj_append, List.append_cancel_left_eq, nonSkipProj_cons_skip,
    nonSkipProj_cons_log] at hns
  induction s₁ generalizing pre p₁ with
  | nil => simp at hns
  | cons m rest ih =>
    cases m with
    | log e' =>
      exact ⟨pre ++ [.log e', .skip p₁] ++ rest,
        by simpa [List.append_assoc] using ReductionStep.r1 pre rest p₁ e'⟩
    | sync e' t => simp at hns
    | skip q =>
      simp only [nonSkipProj_cons_skip] at hns
      rcases ih (pre := pre ++ [.skip p₁]) (p₁ := q) hns with ⟨δ', hδ'⟩
      exact ⟨δ', by simpa [List.append_assoc] using hδ'⟩

/-- **First-difference case 2 (Lemma 13, second bullet)**: if two skip alignments with equal
`nonSkipProj` first differ at `.skip p₁` versus `.sync e t`, then the suffix `.skip p₁ :: s₁`
begins with a non-empty block of skip moves followed immediately by `.sync e t`, so `(R2)` is
applicable whenever the last skip move `.skip b` before `.sync e t` satisfies
`AreParallel N b t`. -/
theorem exists_last_skip_before_sync_of_first_diff_sync (N : SBWFNet A)
    {pre s₁ s₂ : List (SkipAlignMove A)} {p₁ : BlockAddr} {e : A} {t : BlockAddr}
    (hns : nonSkipProj (pre ++ (.skip p₁ :: s₁)) = nonSkipProj (pre ++ (.sync e t :: s₂))) :
    ∃ preSkips : List BlockAddr, ∃ b : BlockAddr, ∃ rest : List (SkipAlignMove A),
      .skip p₁ :: s₁ = preSkips.map SkipAlignMove.skip ++ [.skip b, .sync e t] ++ rest ∧
      (AreParallel N b t → Relation.IsReducible (ReductionStep N) (pre ++ (.skip p₁ :: s₁))) := by
  simp only [nonSkipProj_append, List.append_cancel_left_eq, nonSkipProj_cons_skip,
    nonSkipProj_cons_sync] at hns
  induction s₁ generalizing pre p₁ with
  | nil => simp at hns
  | cons m rest ih =>
    cases m with
    | log e' => simp at hns
    | sync e' t' =>
      simp only [nonSkipProj_cons_sync, List.cons.injEq, SkipAlignMove.sync.injEq] at hns
      rcases hns with ⟨⟨rfl, rfl⟩, _⟩
      refine ⟨[], p₁, rest, by simp, fun hpar ↦ ⟨pre ++ [.sync e' t', .skip p₁] ++ rest, ?_⟩⟩
      simpa [List.append_assoc] using ReductionStep.r2 pre rest p₁ t' [] e' hpar (by simp)
    | skip q =>
      simp only [nonSkipProj_cons_skip] at hns
      rcases ih (pre := pre ++ [.skip p₁]) (p₁ := q) hns with ⟨preSkips, b, rest', heq, hred⟩
      refine ⟨p₁ :: preSkips, b, rest', ?_, fun hpar ↦ ?_⟩
      · simp only [List.map_cons, List.cons_append]
        exact congrArg (SkipAlignMove.skip p₁ :: ·) heq
      · rcases hred hpar with ⟨δ', hδ'⟩
        exact ⟨δ', by simpa [List.append_assoc] using hδ'⟩

/-- If `p₁` and `p₂` are parallel block addresses in `N`, then for any prefixes and suffixes, at
least one of `pre ++ [.skip p₁, .skip p₂] ++ suf₁` or `pre ++ [.skip p₂, .skip p₁] ++ suf₂` is
reducible via rule `(R3)`. -/
theorem isReducible_r3_or_r3_of_areParallel {N : SBWFNet A}
    {p₁ p₂ : BlockAddr} (hpar : AreParallel N p₁ p₂)
    (pre suf₁ suf₂ : List (SkipAlignMove A)) :
    Relation.IsReducible (ReductionStep N) (pre ++ [.skip p₁, .skip p₂] ++ suf₁) ∨
      Relation.IsReducible (ReductionStep N) (pre ++ [.skip p₂, .skip p₁] ++ suf₂) := by
  rcases blockLt_trichotomy p₁ p₂ with hlt | rfl | hlt
  · exact Or.inr ⟨pre ++ [.skip p₁, .skip p₂] ++ suf₂, .r3 pre suf₂ p₂ p₁ hpar.symm hlt⟩
  · exact False.elim (hpar.ne rfl)
  · exact Or.inl ⟨pre ++ [.skip p₂, .skip p₁] ++ suf₁, .r3 pre suf₁ p₁ p₂ hpar hlt⟩

/-- If a skip move `.skip p₁` is followed by a block of skip moves and then a log move `.log e`,
rule `(R1)` is applicable to the last skip move before `.log e`. -/
theorem isReducible_r1_of_skip_block_log (N : SBWFNet A)
    (pre : List (SkipAlignMove A)) (p₁ : BlockAddr) (ws : List BlockAddr)
    (e : A) (suf : List (SkipAlignMove A)) :
    Relation.IsReducible (ReductionStep N)
      (pre ++ (.skip p₁ :: (ws.map SkipAlignMove.skip ++ (.log e :: suf)))) := by
  induction ws generalizing pre p₁ with
  | nil =>
    exact ⟨pre ++ [.log e, .skip p₁] ++ suf,
      by simpa [List.append_assoc] using ReductionStep.r1 pre suf p₁ e⟩
  | cons q ws ih =>
    rcases ih (pre ++ [.skip p₁]) q with ⟨δ', hδ'⟩
    exact ⟨δ', by simpa [List.append_assoc] using hδ'⟩

/-- **Core Uniqueness Theorem of Lemma 13**: Any two `ReductionStep N`-normal
forms `δ₁` and `δ₂` satisfying `CoincidingSkipAlignments N δ₁ δ₂` are equal. -/
theorem eq_of_coincidingSkipAlignments_of_isNormalForm {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)}
    (hcoinc : CoincidingSkipAlignments N δ₁ δ₂)
    (hnf₁ : Relation.IsNormalForm (ReductionStep N) δ₁)
    (hnf₂ : Relation.IsNormalForm (ReductionStep N) δ₂) : δ₁ = δ₂ :=
  Relation.eq_of_eqvGen_of_isNormalForm_of_isConfluent
    (isConfluent_reductionStep N)
    (coincidingSkipAlignments_iff_eqvGen_reductionStep.mp hcoinc)
    hnf₁ hnf₂

/-- Any two distinct coinciding skip alignments cannot both be in `ReductionStep N`-normal form:
at least one of them is reducible under `ReductionStep N`. -/
theorem isReducible_or_isReducible_of_coincidingSkipAlignments_of_ne {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)}
    (hcoinc : CoincidingSkipAlignments N δ₁ δ₂) (hne : δ₁ ≠ δ₂) :
    Relation.IsReducible (ReductionStep N) δ₁ ∨ Relation.IsReducible (ReductionStep N) δ₂ := by
  by_contra h
  push Not at h
  rcases h with ⟨h₁, h₂⟩
  rw [← Relation.isNormalForm_iff_not_isReducible] at h₁ h₂
  exact hne (eq_of_coincidingSkipAlignments_of_isNormalForm hcoinc h₁ h₂)

/-- **First-difference case 3 (Lemma 13, third bullet)**: if two coinciding skip alignments first
differ at two distinct skip moves `.skip p₁` and `.skip p₂` (`p₁ ≠ p₂`), then `.skip p₂` occurs in
`s₁`, `.skip p₁` occurs in `s₂`, and at least one of the two alignments is reducible under
`ReductionStep N`. -/
theorem isReducible_or_isReducible_of_first_diff_skip {N : SBWFNet A}
    {pre s₁ s₂ : List (SkipAlignMove A)} {p₁ p₂ : BlockAddr}
    (hcoinc : CoincidingSkipAlignments N (pre ++ (.skip p₁ :: s₁)) (pre ++ (.skip p₂ :: s₂)))
    (hne : p₁ ≠ p₂) :
    SkipAlignMove.skip p₂ ∈ s₁ ∧
      SkipAlignMove.skip p₁ ∈ s₂ ∧
      (Relation.IsReducible (ReductionStep N) (pre ++ (.skip p₁ :: s₁)) ∨
        Relation.IsReducible (ReductionStep N) (pre ++ (.skip p₂ :: s₂))) := by
  have hperm : (SkipAlignMove.skip p₁ :: s₁).Perm (SkipAlignMove.skip p₂ :: s₂) :=
    (List.perm_append_left_iff pre).mp hcoinc.properties.1
  have hm₂ : SkipAlignMove.skip p₂ ∈ s₁ := by
    have hmem : SkipAlignMove.skip p₂ ∈ SkipAlignMove.skip p₁ :: s₁ :=
      hperm.symm.subset List.mem_cons_self
    rcases List.mem_cons.mp hmem with h | h
    · exact False.elim (hne (SkipAlignMove.skip.inj h).symm)
    · exact h
  have hm₁ : SkipAlignMove.skip p₁ ∈ s₂ := by
    have hmem : SkipAlignMove.skip p₁ ∈ SkipAlignMove.skip p₂ :: s₂ :=
      hperm.subset List.mem_cons_self
    rcases List.mem_cons.mp hmem with h | h
    · exact False.elim (hne (SkipAlignMove.skip.inj h))
    · exact h
  have hne_list : pre ++ (.skip p₁ :: s₁) ≠ pre ++ (.skip p₂ :: s₂) := by
    intro heq
    have hcons := List.append_cancel_left heq
    exact hne (SkipAlignMove.skip.inj (List.cons.inj hcons).1)
  exact ⟨hm₂, hm₁, isReducible_or_isReducible_of_coincidingSkipAlignments_of_ne hcoinc hne_list⟩

/-! ### 4. Corresponding Skip Alignments $\mathcal{C}(\gamma)$ and Lemma 13 -/

/-- The set $\mathcal{C}(\gamma)$ (`CorrespondingSkipAlignments N γ`) of corresponding skip
alignments of an alignment $\gamma$ on an SBWF-net $N$: every `TransformStep N`-normal form
reachable from the mix alignment `toMixAlignment γ`. -/
def CorrespondingSkipAlignments (N : SBWFNet A) (γ : List (AlignMove A)) :
    Set (List (SkipAlignMove A)) :=
  {δ | Relation.HasNormalForm (TransformStep N) (toMixAlignment γ) δ}

/-- Definitional expansion of `CorrespondingSkipAlignments`. -/
theorem correspondingSkipAlignments_def (N : SBWFNet A) (γ : List (AlignMove A)) :
    CorrespondingSkipAlignments N γ =
      {δ | Relation.HasNormalForm (TransformStep N) (toMixAlignment γ) δ} := by rfl

/-- Membership characterization for `CorrespondingSkipAlignments`. -/
@[simp, grind =] theorem mem_correspondingSkipAlignments_iff {N : SBWFNet A}
    {γ : List (AlignMove A)} {δ : List (SkipAlignMove A)} :
    δ ∈ CorrespondingSkipAlignments N γ ↔
      Relation.HasNormalForm (TransformStep N) (toMixAlignment γ) δ := by rfl

/-- A skip alignment `δ` coincides with an alignment `γ` on an SBWF-net `N`
(`CoincidesWithAlignment N γ δ`) if `δ` coincides (`CoincidingSkipAlignments N`) with a
corresponding skip alignment `δ₀ ∈ CorrespondingSkipAlignments N γ`. -/
def CoincidesWithAlignment (N : SBWFNet A) (γ : List (AlignMove A))
    (δ : List (SkipAlignMove A)) : Prop :=
  ∃ δ₀ ∈ CorrespondingSkipAlignments N γ, CoincidingSkipAlignments N δ₀ δ

/-- Definitional expansion of `CoincidesWithAlignment`. -/
theorem coincidesWithAlignment_def (N : SBWFNet A) (γ : List (AlignMove A))
    (δ : List (SkipAlignMove A)) :
    CoincidesWithAlignment N γ δ =
      (∃ δ₀ ∈ CorrespondingSkipAlignments N γ, CoincidingSkipAlignments N δ₀ δ) := by rfl

/-- Characterization of `CoincidesWithAlignment`. -/
@[simp, grind =] theorem coincidesWithAlignment_iff {N : SBWFNet A} {γ : List (AlignMove A)}
    {δ : List (SkipAlignMove A)} :
    CoincidesWithAlignment N γ δ ↔
      ∃ δ₀ ∈ CorrespondingSkipAlignments N γ, CoincidingSkipAlignments N δ₀ δ := by rfl

/-- Every corresponding skip alignment `δ ∈ CorrespondingSkipAlignments N γ` coincides with `γ`. -/
theorem coincidesWithAlignment_of_mem_correspondingSkipAlignments {N : SBWFNet A}
    {γ : List (AlignMove A)} {δ : List (SkipAlignMove A)}
    (hδ : δ ∈ CorrespondingSkipAlignments N γ) : CoincidesWithAlignment N γ δ :=
  ⟨δ, hδ, CoincidingSkipAlignments.refl δ⟩

/-- A chosen `TransformStep N`-normal form of `toMixAlignment γ`. -/
noncomputable def transformSkipAlignment (N : SBWFNet A) (γ : List (AlignMove A)) :
    List (SkipAlignMove A) :=
  (isTerminating_transformStep N).normalForm (toMixAlignment γ)

/-- Definitional expansion of `transformSkipAlignment`. -/
theorem transformSkipAlignment_def (N : SBWFNet A) (γ : List (AlignMove A)) :
    transformSkipAlignment N γ =
      (isTerminating_transformStep N).normalForm (toMixAlignment γ) := by rfl

/-- `transformSkipAlignment N γ` belongs to `CorrespondingSkipAlignments N γ`. -/
theorem transformSkipAlignment_mem_correspondingSkipAlignments (N : SBWFNet A)
    (γ : List (AlignMove A)) :
    transformSkipAlignment N γ ∈ CorrespondingSkipAlignments N γ :=
  (isTerminating_transformStep N).hasNormalForm_normalForm (toMixAlignment γ)

/-- Every `δ ∈ CorrespondingSkipAlignments N γ` for an alignment `γ` (`IsAlignment N σ γ`) is a
valid skip alignment for `σ` on `N` preserving `nonSkipProj`. -/
theorem isSkipAlignment_of_mem_correspondingSkipAlignments {N : SBWFNet A} {σ : Trace A}
    {γ : List (AlignMove A)} {δ : List (SkipAlignMove A)}
    (hγ : IsAlignment N σ γ) (hδ : δ ∈ CorrespondingSkipAlignments N γ) :
    IsSkipAlignment N σ δ ∧ nonSkipProj δ = nonSkipProj (toMixAlignment γ) :=
  isSkipAlignment_of_hasNormalForm_transformStep hγ hδ

/-- **Non-circular confluence bridge for $\mathcal{C}(\gamma)$**: for any alignment `γ` for `σ` on
`N`, any two corresponding skip alignments `δ₁, δ₂ ∈ CorrespondingSkipAlignments N γ` are
coinciding (`CoincidingSkipAlignments N δ₁ δ₂`). -/
theorem coincidingSkipAlignments_of_mem_correspondingSkipAlignments {N : SBWFNet A} {σ : Trace A}
    {γ : List (AlignMove A)} {δ₁ δ₂ : List (SkipAlignMove A)} (hγ : IsAlignment N σ γ)
    (h₁ : δ₁ ∈ CorrespondingSkipAlignments N γ) (h₂ : δ₂ ∈ CorrespondingSkipAlignments N γ) :
    CoincidingSkipAlignments N δ₁ δ₂ := by
  have hmix := isMixAlignment_toMixAlignment hγ
  rcases isMixAlignment_and_nonSkipProj_of_reflTransGen_transformStep hmix h₁.1 with
    ⟨_, hns₁, hmod₁⟩
  rcases isMixAlignment_and_nonSkipProj_of_reflTransGen_transformStep hmix h₂.1 with
    ⟨_, hns₂, hmod₂⟩
  have hnf₁ : Relation.HasNormalForm (ModelTransformStep N) (modelProj (toMixAlignment γ))
      (modelProj δ₁) :=
    ⟨hmod₁, isNormalForm_modelTransformStep_of_transformNormalForm h₁.2⟩
  have hnf₂ : Relation.HasNormalForm (ModelTransformStep N) (modelProj (toMixAlignment γ))
      (modelProj δ₂) :=
    ⟨hmod₂, isNormalForm_modelTransformStep_of_transformNormalForm h₂.2⟩
  have hperm := skipParallelPerm_of_hasNormalForm_modelTransformStep hmix.2 hnf₁ hnf₂
  exact coincidingSkipAlignments_of_nonSkipProj_eq_of_skipParallelPerm (hns₁.trans hns₂.symm) hperm

/-- Any two skip alignments coinciding with the same valid alignment `γ` coincide with each
other. -/
theorem coincidingSkipAlignments_of_coincidesWithAlignment {N : SBWFNet A} {σ : Trace A}
    {γ : List (AlignMove A)} {δ₁ δ₂ : List (SkipAlignMove A)} (hγ : IsAlignment N σ γ)
    (h₁ : CoincidesWithAlignment N γ δ₁) (h₂ : CoincidesWithAlignment N γ δ₂) :
    CoincidingSkipAlignments N δ₁ δ₂ := by
  rcases h₁ with ⟨d₁, hd₁, hc₁⟩
  rcases h₂ with ⟨d₂, hd₂, hc₂⟩
  exact hc₁.symm.trans
    ((coincidingSkipAlignments_of_mem_correspondingSkipAlignments hγ hd₁ hd₂).trans hc₂)

/-- Every skip alignment coinciding with a valid alignment `γ` is a valid skip alignment for `σ`
on `N` preserving `nonSkipProj`. -/
theorem isSkipAlignment_of_coincidesWithAlignment {N : SBWFNet A} {σ : Trace A}
    {γ : List (AlignMove A)} {δ : List (SkipAlignMove A)}
    (hγ : IsAlignment N σ γ) (hδ : CoincidesWithAlignment N γ δ) :
    IsSkipAlignment N σ δ ∧ nonSkipProj δ = nonSkipProj (toMixAlignment γ) := by
  rcases hδ with ⟨δ₀, hδ₀, hcoinc⟩
  rcases isSkipAlignment_of_mem_correspondingSkipAlignments hγ hδ₀ with ⟨hskip₀, hns₀⟩
  rcases hcoinc.properties with ⟨_, hns, _, _, hskip_iff⟩
  exact ⟨(hskip_iff σ).mp hskip₀, hns.symm.trans hns₀⟩

/-- `CoincidesWithAlignment N γ` is closed under `Relation.ReflTransGen (ReductionStep N)`. -/
theorem coincidesWithAlignment_of_reflTransGen_reductionStep {N : SBWFNet A}
    {γ : List (AlignMove A)} {δ₁ δ₂ : List (SkipAlignMove A)}
    (h₁ : CoincidesWithAlignment N γ δ₁)
    (hsteps : Relation.ReflTransGen (ReductionStep N) δ₁ δ₂) :
    CoincidesWithAlignment N γ δ₂ := by
  rcases h₁ with ⟨δ₀, hδ₀, hcoinc⟩
  exact ⟨δ₀, hδ₀, hcoinc.trans (coincidingSkipAlignments_of_reflTransGen_reductionStep hsteps)⟩

/-- Canonical normal-form skip alignment coinciding with an alignment $\gamma$ on an SBWF-net
$N$. -/
noncomputable def canonicalSkipAlignment (N : SBWFNet A) (γ : List (AlignMove A)) :
    List (SkipAlignMove A) :=
  (isTerminating_reductionStep N).normalForm (transformSkipAlignment N γ)

/-- Definitional expansion of `canonicalSkipAlignment`. -/
theorem canonicalSkipAlignment_def (N : SBWFNet A) (γ : List (AlignMove A)) :
    canonicalSkipAlignment N γ =
      (isTerminating_reductionStep N).normalForm (transformSkipAlignment N γ) := by rfl

/-- `canonicalSkipAlignment N γ` is the `ReductionStep N`-normal form of
`transformSkipAlignment N γ` and coincides with `γ`. -/
theorem canonicalSkipAlignment_spec (N : SBWFNet A) (γ : List (AlignMove A)) :
    Relation.HasNormalForm (ReductionStep N)
      (transformSkipAlignment N γ) (canonicalSkipAlignment N γ) ∧
      CoincidesWithAlignment N γ (canonicalSkipAlignment N γ) := by
  have hnf := (isTerminating_reductionStep N).hasNormalForm_normalForm (transformSkipAlignment N γ)
  exact ⟨hnf, coincidesWithAlignment_of_reflTransGen_reductionStep
    (coincidesWithAlignment_of_mem_correspondingSkipAlignments
      (transformSkipAlignment_mem_correspondingSkipAlignments N γ)) hnf.1⟩

/-- Every corresponding skip alignment `δ ∈ CorrespondingSkipAlignments N γ` of a valid alignment
`γ` reduces under `ReductionStep N` to `canonicalSkipAlignment N γ`. -/
theorem hasNormalForm_canonicalSkipAlignment_of_mem_corresponding
    {N : SBWFNet A} {σ : Trace A} {γ : List (AlignMove A)} {δ : List (SkipAlignMove A)}
    (hγ : IsAlignment N σ γ) (hδ : δ ∈ CorrespondingSkipAlignments N γ) :
    Relation.HasNormalForm (ReductionStep N) δ (canonicalSkipAlignment N γ) := by
  rcases Relation.exists_hasNormalForm_of_isTerminating (isTerminating_reductionStep N) δ with
    ⟨δ', hδ'⟩
  have hδ'_coinc : CoincidesWithAlignment N γ δ' :=
    coincidesWithAlignment_of_reflTransGen_reductionStep
      (coincidesWithAlignment_of_mem_correspondingSkipAlignments hδ) hδ'.1
  rcases canonicalSkipAlignment_spec N γ with ⟨hcan_nf, hcan_coinc⟩
  have heq : δ' = canonicalSkipAlignment N γ :=
    eq_of_coincidingSkipAlignments_of_isNormalForm
      (coincidingSkipAlignments_of_coincidesWithAlignment hγ hδ'_coinc hcan_coinc)
      hδ'.2 hcan_nf.2
  exact heq ▸ hδ'

/-- **Lemma 13 (`\label{lem:unique}`: Unique Coinciding Normal Form)**: Every alignment $\gamma$
for a trace $\sigma$ on an SBWF-net $N$ coincides with a unique skip alignment in
`ReductionStep N`-normal form, which is a valid skip alignment for $\sigma$ on $N$ and is the
unique reduction normal form of every $\delta \in \mathcal{C}(\gamma)$. -/
theorem existsUnique_normalForm_coincidesWithAlignment
    {N : SBWFNet A} {σ : Trace A} {γ : List (AlignMove A)} (hγ : IsAlignment N σ γ) :
    (∃! δ', CoincidesWithAlignment N γ δ' ∧ Relation.IsNormalForm (ReductionStep N) δ') ∧
      IsSkipAlignment N σ (canonicalSkipAlignment N γ) ∧
      (∀ δ ∈ CorrespondingSkipAlignments N γ,
        Relation.HasNormalForm (ReductionStep N) δ (canonicalSkipAlignment N γ)) := by
  rcases canonicalSkipAlignment_spec N γ with ⟨hcan_nf, hcan_coinc⟩
  refine ⟨⟨canonicalSkipAlignment N γ, ⟨hcan_coinc, hcan_nf.2⟩, ?_⟩,
    (isSkipAlignment_of_coincidesWithAlignment hγ hcan_coinc).1,
    fun _ hδ ↦ hasNormalForm_canonicalSkipAlignment_of_mem_corresponding hγ hδ⟩
  rintro δ' ⟨hδ'_coinc, hδ'_nf⟩
  exact eq_of_coincidingSkipAlignments_of_isNormalForm
    (coincidingSkipAlignments_of_coincidesWithAlignment hγ hδ'_coinc hcan_coinc)
    hδ'_nf hcan_nf.2

end Papers.arxiv_2506_10345

end
