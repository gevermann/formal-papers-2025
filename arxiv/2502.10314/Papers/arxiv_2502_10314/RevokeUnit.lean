module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christodoulos Karavasilis, "Interval
   Selection with Binary Predictions", arXiv:2502.10314, https://arxiv.org/abs/2502.10314.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10314.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interval Selection with Binary Predictions — Revocable Unit Weights

Formalization of Algorithm 2 (`Revoke-Unit`, `alg:unw-revoke`, `main.tex:321-338`), Theorem 4.1
(`main.tex:341-348`), Lemma 4.2 (`main.tex:352-354`), and the positive robustness companion bounds
(`(6k)`-robustness for `Revoke-Unit` and `(2k)`-competitiveness for `BK2K`) for Christodoulos
Karavasilis, *Interval Selection with Binary Predictions* (`arXiv:2502.10314`).

The refutation of Theorem 4.3 (`theo:unw-rev-robust`) and Corollary 4.4 lives in
`Papers.arxiv_2502_10314.RevokeUnitRefutation`.

## Main definitions

- `RevokeUnitState`, `revokeUnitBranch1`, `revokeUnitBranch2`, `revokeUnitStep`,
  `revokeUnitState`, `revokeUnitAlg`: Algorithm 2 (`Revoke-Unit`).

## Main results

- `revokeUnitAlg_performance`: Theorem 4.1 (`main.tex:341-348`), `ALG ≥ OPT - η`.
- `revokeUnitAlg_one_consistent`: `Revoke-Unit` is `1`-consistent.
- `revokeUnitAlg_tight_instance`, `revokeUnitAlg_not_better_than_opt_sub_error`: Lemma 4.2
  (`main.tex:352-354`).
- `revokeUnitAlg_six_mul_robust`, `revokeUnitAlg_tradeoff_six_mul`: positive companion showing
  that `Revoke-Unit` is `(6k)`-robust and achieves `ALG ≥ max (OPT - η) (OPT / (6k))`.
- `bk2k_two_mul_competitive`: when all predictions are `false`, `Revoke-Unit` reduces to `BK2K`
  and is `(2k)`-competitive.
-/

public section

namespace Papers.arxiv_2502_10314

/-! ### Algorithm 2: `Revoke-Unit` -/

/-- Internal state of Algorithm `Revoke-Unit` (`alg:unw-revoke`, `main.tex:321-338`):
current solution set `sol` and set `marked` of intervals accepted via or descended from a
partial-conflict replacement. -/
@[ext]
public structure RevokeUnitState where
  /-- Current independent solution set `S`. -/
  sol : Finset RealInterval
  /-- Set `M` of marked intervals. -/
  marked : Finset RealInterval

/-- Branch-1 acceptance condition of `Revoke-Unit`: either `I` has no conflict in `S`, or `I`
conflicts with a single `I' ∈ S` that properly subsumes `I` (`main.tex:328`). -/
public def revokeUnitBranch1 (S : Finset RealInterval) (I : RealInterval) : Prop :=
  (∀ J ∈ S, ¬ Conflicts I J) ∨
    ∃ I' ∈ S, Subsumes I' I ∧ ∀ J ∈ S, Conflicts I J → J = I'

/-- Characterization of `revokeUnitBranch1`. -/
public theorem revokeUnitBranch1_iff {S : Finset RealInterval} {I : RealInterval} :
    revokeUnitBranch1 S I ↔
      (∀ J ∈ S, ¬ Conflicts I J) ∨
        ∃ I' ∈ S, Subsumes I' I ∧ ∀ J ∈ S, Conflicts I J → J = I' := by
  rfl

/-- Branch-2 acceptance condition of `Revoke-Unit`: `I` conflicts with at least one interval in `S`,
every conflict is a partial conflict, `p = true`, and no conflicting interval is marked
(`main.tex:333`). -/
public def revokeUnitBranch2 (S M : Finset RealInterval) (I : RealInterval) (p : Bool) : Prop :=
  (∃ J ∈ S, Conflicts I J) ∧
    (∀ J ∈ S, Conflicts I J → PartialConflict I J) ∧
    p = true ∧
    (∀ J ∈ S, Conflicts I J → J ∉ M)

/-- Characterization of `revokeUnitBranch2`. -/
public theorem revokeUnitBranch2_iff {S M : Finset RealInterval} {I : RealInterval} {p : Bool} :
    revokeUnitBranch2 S M I p ↔
      (∃ J ∈ S, Conflicts I J) ∧
        (∀ J ∈ S, Conflicts I J → PartialConflict I J) ∧
        p = true ∧
        (∀ J ∈ S, Conflicts I J → J ∉ M) := by
  rfl

/-- One-step state transition of `Revoke-Unit`. -/
public noncomputable def revokeUnitStep (st : RevokeUnitState) (x : RealInterval × Bool) :
    RevokeUnitState := by
  classical
  let I := x.1
  let p := x.2
  if revokeUnitBranch1 st.sol I then
    let sol' := insert I (st.sol.filter fun J ↦ ¬ Conflicts I J)
    let marked' := if ∃ J ∈ st.sol, Conflicts I J ∧ J ∈ st.marked
      then insert I st.marked else st.marked
    exact ⟨sol', marked'⟩
  else if revokeUnitBranch2 st.sol st.marked I p then
    exact ⟨insert I (st.sol.filter fun J ↦ ¬ Conflicts I J), insert I st.marked⟩
  else
    exact st

/-- Transition equation when Branch 1 fires. -/
public theorem revokeUnitStep_of_branch1 {st : RevokeUnitState} {I : RealInterval} {p : Bool}
    (hb1 : revokeUnitBranch1 st.sol I)
    [DecidableEq RealInterval] [DecidablePred fun J ↦ ¬ Conflicts I J]
    [Decidable (∃ J ∈ st.sol, Conflicts I J ∧ J ∈ st.marked)] :
    revokeUnitStep st (I, p) =
      ⟨insert I (st.sol.filter fun J ↦ ¬ Conflicts I J),
        if ∃ J ∈ st.sol, Conflicts I J ∧ J ∈ st.marked
        then insert I st.marked else st.marked⟩ := by
  classical
  unfold revokeUnitStep
  dsimp only
  simp only [hb1, ↓reduceDIte]
  ext K
  · simp
  · split_ifs <;> simp

/-- Transition equation when Branch 1 fails and Branch 2 fires. -/
public theorem revokeUnitStep_of_branch2 {st : RevokeUnitState} {I : RealInterval} {p : Bool}
    (hnb1 : ¬ revokeUnitBranch1 st.sol I) (hb2 : revokeUnitBranch2 st.sol st.marked I p)
    [DecidableEq RealInterval] [DecidablePred fun J ↦ ¬ Conflicts I J] :
    revokeUnitStep st (I, p) =
      ⟨insert I (st.sol.filter fun J ↦ ¬ Conflicts I J), insert I st.marked⟩ := by
  classical
  unfold revokeUnitStep
  dsimp only
  simp only [hnb1, hb2, ↓reduceDIte]
  ext K <;> simp

/-- Transition equation when both Branch 1 and Branch 2 fail. -/
public theorem revokeUnitStep_of_reject {st : RevokeUnitState} {I : RealInterval} {p : Bool}
    (hnb1 : ¬ revokeUnitBranch1 st.sol I) (hnb2 : ¬ revokeUnitBranch2 st.sol st.marked I p) :
    revokeUnitStep st (I, p) = st := by
  classical
  unfold revokeUnitStep
  dsimp only
  simp only [hnb1, hnb2, ↓reduceDIte]

/-- Folded state `(S, M)` of `Revoke-Unit` after processing stream `xs`. -/
public noncomputable def revokeUnitState (xs : List (RealInterval × Bool)) : RevokeUnitState :=
  xs.foldl revokeUnitStep ⟨∅, ∅⟩

/-- Empty stream gives empty `Revoke-Unit` state. -/
@[simp]
public theorem revokeUnitState_nil : revokeUnitState [] = ⟨∅, ∅⟩ := by
  rfl

/-- Appending a stream folds `revokeUnitStep` from the prefix state. -/
public theorem revokeUnitState_append (xs ys : List (RealInterval × Bool)) :
    revokeUnitState (xs ++ ys) = ys.foldl revokeUnitStep (revokeUnitState xs) := by
  simp [revokeUnitState]

/-- Algorithm 2 (`Revoke-Unit`, `alg:unw-revoke`, `main.tex:321-338`) as an `OnlineAlg`. -/
public noncomputable def revokeUnitAlg : OnlineAlg where
  decide hist I p := by
    classical
    let st := revokeUnitState hist
    exact decide (revokeUnitBranch1 st.sol I ∨ revokeUnitBranch2 st.sol st.marked I p)

/-- The solution maintained by `revokeUnitAlg.run` equals `(revokeUnitState xs).sol`. -/
public theorem revokeUnitAlg_run_eq_sol (xs : List (RealInterval × Bool)) :
    revokeUnitAlg.run xs = (revokeUnitState xs).sol := by
  classical
  induction xs using List.reverseRecOn with
  | nil => simp [revokeUnitState]
  | append_singleton hist x ih =>
    rcases x with ⟨I, p⟩
    have hfold : revokeUnitState (hist ++ [(I, p)]) =
        revokeUnitStep (revokeUnitState hist) (I, p) := by
      simp [revokeUnitState]
    rw [hfold]
    ext J
    rw [OnlineAlg.mem_run_append_singleton, ih]
    have hdec : revokeUnitAlg.decide hist I p = true ↔
        revokeUnitBranch1 (revokeUnitState hist).sol I ∨
          revokeUnitBranch2 (revokeUnitState hist).sol (revokeUnitState hist).marked I p := by
      change decide _ = true ↔ _
      exact decide_eq_true_iff
    by_cases hb1 : revokeUnitBranch1 (revokeUnitState hist).sol I
    · have hd : revokeUnitAlg.decide hist I p = true := hdec.mpr (Or.inl hb1)
      rw [revokeUnitStep_of_branch1 hb1]
      simp [hd]
    · by_cases hb2 : revokeUnitBranch2 (revokeUnitState hist).sol (revokeUnitState hist).marked I p
      · have hd : revokeUnitAlg.decide hist I p = true := hdec.mpr (Or.inr hb2)
        rw [revokeUnitStep_of_branch2 hb1 hb2]
        simp [hd]
      · have hd : ¬ (revokeUnitAlg.decide hist I p = true) := fun h ↦ by
          rcases hdec.mp h with h1 | h2
          · exact hb1 h1
          · exact hb2 h2
        rw [revokeUnitStep_of_reject hb1 hb2]
        simp [hd]

/-! ### Theorem 4.1: `Revoke-Unit` Achieves `ALG ≥ OPT - η` -/

/-- Auxiliary tracked execution recording Branch-2 origins for the proof of Theorem 4.1. -/
private structure RevokeUnitTrace where
  st : RevokeUnitState
  b2 : Finset RealInterval
  origin : RealInterval → RealInterval

private noncomputable def revokeUnitTraceStep (tr : RevokeUnitTrace) (x : RealInterval × Bool) :
    RevokeUnitTrace := by
  classical
  let I := x.1
  let p := x.2
  if revokeUnitBranch1 tr.st.sol I then
    let st' := revokeUnitStep tr.st x
    let orig' : RealInterval → RealInterval :=
      if hm : ∃ J ∈ tr.st.sol, Conflicts I J ∧ J ∈ tr.st.marked then
        Function.update tr.origin I (tr.origin (Classical.choose hm))
      else tr.origin
    exact ⟨st', tr.b2, orig'⟩
  else if revokeUnitBranch2 tr.st.sol tr.st.marked I p then
    exact ⟨revokeUnitStep tr.st x, insert I tr.b2, Function.update tr.origin I I⟩
  else
    exact ⟨revokeUnitStep tr.st x, tr.b2, tr.origin⟩

private noncomputable def revokeUnitTraceFold (xs : List (RealInterval × Bool)) :
    RevokeUnitTrace :=
  xs.foldl revokeUnitTraceStep ⟨⟨∅, ∅⟩, ∅, id⟩

private theorem revokeUnitTraceFold_st (xs : List (RealInterval × Bool)) :
    (revokeUnitTraceFold xs).st = revokeUnitState xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton hist x ih =>
    simp only [revokeUnitTraceFold, revokeUnitState, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    dsimp only [revokeUnitTraceStep]
    split_ifs <;> simp [ih]

private theorem revokeUnitTrace_invariants [DecidableEq RealInterval] (seq : List RealInterval)
    (hnodup : seq.Nodup) (opt : Finset RealInterval) (prd : RealInterval → Bool) :
    let tr := revokeUnitTraceFold (stream seq prd)
    let inst := intervalFinset seq
    IsIndependent tr.st.sol ∧
    tr.st.sol ⊆ inst ∧
    tr.st.marked ⊆ inst ∧
    tr.b2 ⊆ inst ∧
    (∀ X ∈ tr.b2, prd X = true) ∧
    (∀ Y ∈ tr.st.sol, Y ∈ tr.st.marked →
      tr.origin Y ∈ tr.b2 ∧ Y.toSet ⊆ (tr.origin Y).toSet) ∧
    tr.b2.card = (tr.st.sol ∩ tr.st.marked).card ∧
    (∀ J ∈ opt, J ∈ inst →
      (∃ U ∈ tr.st.sol, U ∉ tr.st.marked ∧ U.toSet ⊆ J.toSet) ∨
      (∃ X ∈ tr.b2, Conflicts X J) ∨
      prd J = false) := by
  classical
  induction seq using List.reverseRecOn with
  | nil =>
    simp only [stream_nil, intervalFinset_nil, revokeUnitTraceFold, List.foldl_nil]
    refine ⟨isIndependent_empty, Finset.empty_subset _, Finset.empty_subset _,
      Finset.empty_subset _, ?_, ?_, ?_, ?_⟩
    · intro _ h; simp at h
    · intro _ h; simp at h
    · simp
    · intro _ _ h; simp at h
  | append_singleton pre I ih =>
    have hpre_nodup : pre.Nodup := (List.nodup_append.mp hnodup).1
    have hInot_pre : I ∉ pre := by
      intro hmem
      exact (List.nodup_append.mp hnodup).2.2 I hmem I (List.mem_singleton_self I) rfl
    obtain ⟨hS_ind, hS_sub, hM_sub, hB_sub, hB_prd, hOrig, hCard, hCov⟩ := ih hpre_nodup
    set tr := revokeUnitTraceFold (stream pre prd)
    set tr' := revokeUnitTraceFold (stream (pre ++ [I]) prd)
    have hstep : tr' = revokeUnitTraceStep tr (I, prd I) := by
      simp [tr', tr, revokeUnitTraceFold]
    have hinst_mem : ∀ K, K ∈ intervalFinset (pre ++ [I]) ↔ K ∈ intervalFinset pre ∨ K = I := by
      intro K; simp
    have hInot_inst : I ∉ intervalFinset pre := by simpa using hInot_pre
    have hInot_S : I ∉ tr.st.sol := fun h ↦ hInot_inst (hS_sub h)
    have hInot_M : I ∉ tr.st.marked := fun h ↦ hInot_inst (hM_sub h)
    have hInot_B : I ∉ tr.b2 := fun h ↦ hInot_inst (hB_sub h)
    have hS'_ind : IsIndependent tr'.st.sol := by
      have hst : tr'.st.sol = revokeUnitAlg.run (stream (pre ++ [I]) prd) := by
        rw [revokeUnitAlg_run_eq_sol, ← revokeUnitTraceFold_st]
      rw [hst]
      exact revokeUnitAlg.run_isIndependent _
    by_cases hb1 : revokeUnitBranch1 tr.st.sol I
    · -- Branch 1
      have hst' : tr'.st = revokeUnitStep tr.st (I, prd I) := by
        rw [hstep]; dsimp [revokeUnitTraceStep]; simp [hb1]
      have hsol' : tr'.st.sol = insert I (tr.st.sol.filter fun J ↦ ¬ Conflicts I J) := by
        rw [hst', revokeUnitStep_of_branch1 hb1]
      have hmarked' : tr'.st.marked =
          if ∃ J ∈ tr.st.sol, Conflicts I J ∧ J ∈ tr.st.marked
          then insert I tr.st.marked else tr.st.marked := by
        rw [hst', revokeUnitStep_of_branch1 hb1]
      have hb2' : tr'.b2 = tr.b2 := by rw [hstep]; dsimp [revokeUnitTraceStep]; simp [hb1]
      have hS'_sub : tr'.st.sol ⊆ intervalFinset (pre ++ [I]) := by
        intro K hK; rw [hsol', Finset.mem_insert, Finset.mem_filter] at hK; rw [hinst_mem]
        rcases hK with rfl | ⟨hKS, _⟩
        · exact Or.inr rfl
        · exact Or.inl (hS_sub hKS)
      have hM'_sub : tr'.st.marked ⊆ intervalFinset (pre ++ [I]) := by
        intro K hK; rw [hmarked'] at hK; rw [hinst_mem]
        split_ifs at hK
        · rcases Finset.mem_insert.mp hK with rfl | hKM
          · exact Or.inr rfl
          · exact Or.inl (hM_sub hKM)
        · exact Or.inl (hM_sub hK)
      have hB'_sub : tr'.b2 ⊆ intervalFinset (pre ++ [I]) := by
        rw [hb2']; intro K hK; rw [hinst_mem]; exact Or.inl (hB_sub hK)
      have hB'_prd : ∀ X ∈ tr'.b2, prd X = true := by rw [hb2']; exact hB_prd
      have hOrig' : ∀ Y ∈ tr'.st.sol, Y ∈ tr'.st.marked →
          tr'.origin Y ∈ tr'.b2 ∧ Y.toSet ⊆ (tr'.origin Y).toSet := by
        intro Y hYS' hYM'
        rw [hb2']
        by_cases hYI : Y = I
        · subst hYI
          have hm : ∃ J ∈ tr.st.sol, Conflicts Y J ∧ J ∈ tr.st.marked := by
            rw [hmarked'] at hYM'
            split_ifs at hYM' with h
            · exact h
            · exact (hInot_M hYM').elim
          have horig_eq : tr'.origin Y = tr.origin (Classical.choose hm) := by
            rw [hstep]; dsimp only [revokeUnitTraceStep]
            simp only [hb1, hm, ↓reduceDIte, Function.update_self]
          rw [horig_eq]
          have hch := Classical.choose_spec hm
          have hsub : Y.toSet ⊆ (Classical.choose hm).toSet := by
            rcases hb1 with hno | ⟨I', hI'S, hsubI', huniq⟩
            · exact (hno _ hch.1 hch.2.1).elim
            · have heq := huniq _ hch.1 hch.2.1
              rw [heq]; exact hsubI'.toSet_subset
          have ⟨h1, h2⟩ := hOrig _ hch.1 hch.2.2
          exact ⟨h1, hsub.trans h2⟩
        · have hYS : Y ∈ tr.st.sol := by
            rw [hsol', Finset.mem_insert, Finset.mem_filter] at hYS'
            exact (hYS'.resolve_left hYI).1
          have hYM : Y ∈ tr.st.marked := by
            rw [hmarked'] at hYM'
            split_ifs at hYM'
            · exact (Finset.mem_insert.mp hYM').resolve_left hYI
            · exact hYM'
          have horig_eq : tr'.origin Y = tr.origin Y := by
            rw [hstep]; dsimp only [revokeUnitTraceStep]
            simp only [hb1, ↓reduceDIte]
            split_ifs
            · simp [Function.update, hYI]
            · rfl
          rw [horig_eq]
          exact hOrig Y hYS hYM
      have hCard' : tr'.b2.card = (tr'.st.sol ∩ tr'.st.marked).card := by
        rw [hb2', hCard]
        rcases hb1 with hno | ⟨I', hI'S, hsubI', huniq⟩
        · have hm : ¬ ∃ J ∈ tr.st.sol, Conflicts I J ∧ J ∈ tr.st.marked := by
            rintro ⟨J, hJS, hc, _⟩; exact hno J hJS hc
          have heq : tr'.st.sol ∩ tr'.st.marked = tr.st.sol ∩ tr.st.marked := by
            ext K
            rw [Finset.mem_inter, Finset.mem_inter, hsol', hmarked']
            simp only [hm, ↓reduceIte, Finset.mem_insert, Finset.mem_filter]
            constructor
            · rintro ⟨h1, hKM⟩
              rcases h1 with rfl | ⟨hKS, _⟩
              · exact (hInot_M hKM).elim
              · exact ⟨hKS, hKM⟩
            · rintro ⟨hKS, hKM⟩
              exact ⟨Or.inr ⟨hKS, hno K hKS⟩, hKM⟩
          rw [heq]
        · have hI'c : Conflicts I I' := conflicts_symm (subsumes_imp_conflicts hsubI')
          by_cases hI'M : I' ∈ tr.st.marked
          · have hm : ∃ J ∈ tr.st.sol, Conflicts I J ∧ J ∈ tr.st.marked :=
              ⟨I', hI'S, hI'c, hI'M⟩
            have heq : tr'.st.sol ∩ tr'.st.marked =
                insert I ((tr.st.sol ∩ tr.st.marked).erase I') := by
              ext K
              rw [Finset.mem_inter, hsol', hmarked']
              simp only [hm, ↓reduceIte, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase,
                Finset.mem_inter]
              constructor
              · rintro ⟨h1, h2⟩
                rcases h1 with rfl | ⟨hKS, hnc⟩
                · exact Or.inl rfl
                · rcases h2 with rfl | hKM
                  · exact (hInot_S hKS).elim
                  · refine Or.inr ⟨?_, hKS, hKM⟩
                    rintro rfl; exact hnc hI'c
              · rintro (rfl | ⟨hne, hKS, hKM⟩)
                · exact ⟨Or.inl rfl, Or.inl rfl⟩
                · exact ⟨Or.inr ⟨hKS, fun hc ↦ hne (huniq K hKS hc)⟩, Or.inr hKM⟩
            have hnotm : I ∉ (tr.st.sol ∩ tr.st.marked).erase I' := fun h ↦
              hInot_S (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).1
            have hI'mem : I' ∈ tr.st.sol ∩ tr.st.marked := Finset.mem_inter.mpr ⟨hI'S, hI'M⟩
            rw [heq, Finset.card_insert_of_notMem hnotm, Finset.card_erase_of_mem hI'mem]
            have hpos := Finset.card_pos.mpr ⟨I', hI'mem⟩
            omega
          · have hm : ¬ ∃ J ∈ tr.st.sol, Conflicts I J ∧ J ∈ tr.st.marked := by
              rintro ⟨J, hJS, hc, hJM⟩
              rw [huniq J hJS hc] at hJM
              exact hI'M hJM
            have heq : tr'.st.sol ∩ tr'.st.marked = tr.st.sol ∩ tr.st.marked := by
              ext K
              rw [Finset.mem_inter, Finset.mem_inter, hsol', hmarked']
              simp only [hm, ↓reduceIte, Finset.mem_insert, Finset.mem_filter]
              constructor
              · rintro ⟨h1, hKM⟩
                rcases h1 with rfl | ⟨hKS, _⟩
                · exact (hInot_M hKM).elim
                · exact ⟨hKS, hKM⟩
              · rintro ⟨hKS, hKM⟩
                refine ⟨Or.inr ⟨hKS, fun hc ↦ ?_⟩, hKM⟩
                rw [huniq K hKS hc] at hKM
                exact hI'M hKM
            rw [heq]
      have hCov' : ∀ J ∈ opt, J ∈ intervalFinset (pre ++ [I]) →
          (∃ U ∈ tr'.st.sol, U ∉ tr'.st.marked ∧ U.toSet ⊆ J.toSet) ∨
          (∃ X ∈ tr'.b2, Conflicts X J) ∨ prd J = false := by
        intro J hJopt hJinst
        rw [hinst_mem] at hJinst
        rcases hJinst with hJpre | rfl
        · rcases hCov J hJopt hJpre with ⟨U, hUS, hUnM, hUsub⟩ | ⟨X, hXB, hXc⟩ | hp
          · by_cases hc : Conflicts I U
            · rcases hb1 with hno | ⟨I', hI'S, hsubI', huniq⟩
              · exact (hno U hUS hc).elim
              · have hUI' : U = I' := huniq U hUS hc
                subst hUI'
                have hm : ¬ ∃ K ∈ tr.st.sol, Conflicts I K ∧ K ∈ tr.st.marked := by
                  rintro ⟨K, hKS, hKc, hKM⟩
                  rw [huniq K hKS hKc] at hKM
                  exact hUnM hKM
                left
                refine ⟨I, by rw [hsol']; exact Finset.mem_insert_self _ _, ?_,
                  hsubI'.toSet_subset.trans hUsub⟩
                rw [hmarked']; simp [hm, hInot_M]
            · left
              have hUsol' : U ∈ tr'.st.sol := by
                rw [hsol']
                exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hUS, hc⟩)
              refine ⟨U, hUsol', ?_, hUsub⟩
              rw [hmarked']
              split_ifs
              · intro hmU
                rcases Finset.mem_insert.mp hmU with rfl | hUM
                · exact hInot_S hUS
                · exact hUnM hUM
              · exact hUnM
          · right; left; exact ⟨X, by rw [hb2']; exact hXB, hXc⟩
          · right; right; exact hp
        · by_cases hIM' : J ∈ tr'.st.marked
          · right; left
            have ⟨h1, h2⟩ := hOrig' J (by rw [hsol']; exact Finset.mem_insert_self _ _) hIM'
            exact ⟨tr'.origin J, h1, conflicts_of_subset_left h2 (conflicts_refl J)⟩
          · left
            exact ⟨J, by rw [hsol']; exact Finset.mem_insert_self _ _, hIM', Set.Subset.rfl⟩
      exact ⟨hS'_ind, hS'_sub, hM'_sub, hB'_sub, hB'_prd, hOrig', hCard', hCov'⟩
    · by_cases hb2 : revokeUnitBranch2 tr.st.sol tr.st.marked I (prd I)
      · -- Branch 2
        have hst' : tr'.st = revokeUnitStep tr.st (I, prd I) := by
          rw [hstep]; dsimp only [revokeUnitTraceStep]; simp only [hb1, hb2, ↓reduceDIte]
        have hsol' : tr'.st.sol = insert I (tr.st.sol.filter fun J ↦ ¬ Conflicts I J) := by
          rw [hst', revokeUnitStep_of_branch2 hb1 hb2]
        have hmarked' : tr'.st.marked = insert I tr.st.marked := by
          rw [hst', revokeUnitStep_of_branch2 hb1 hb2]
        have hb2' : tr'.b2 = insert I tr.b2 := by
          rw [hstep]; dsimp only [revokeUnitTraceStep]
          simp only [hb1, hb2, ↓reduceDIte]; ext K; simp
        have horig' : tr'.origin = Function.update tr.origin I I := by
          rw [hstep]; dsimp only [revokeUnitTraceStep]; simp only [hb1, hb2, ↓reduceDIte]
          funext K; by_cases h : K = I <;> simp [h]
        have hS'_sub : tr'.st.sol ⊆ intervalFinset (pre ++ [I]) := by
          intro K hK; rw [hsol', Finset.mem_insert, Finset.mem_filter] at hK; rw [hinst_mem]
          rcases hK with rfl | ⟨hKS, _⟩
          · exact Or.inr rfl
          · exact Or.inl (hS_sub hKS)
        have hM'_sub : tr'.st.marked ⊆ intervalFinset (pre ++ [I]) := by
          intro K hK; rw [hmarked', Finset.mem_insert] at hK; rw [hinst_mem]
          rcases hK with rfl | hKM
          · exact Or.inr rfl
          · exact Or.inl (hM_sub hKM)
        have hB'_sub : tr'.b2 ⊆ intervalFinset (pre ++ [I]) := by
          intro K hK; rw [hb2', Finset.mem_insert] at hK; rw [hinst_mem]
          rcases hK with rfl | hKB
          · exact Or.inr rfl
          · exact Or.inl (hB_sub hKB)
        have hB'_prd : ∀ X ∈ tr'.b2, prd X = true := by
          intro X hX; rw [hb2', Finset.mem_insert] at hX
          rcases hX with rfl | hXB
          · exact hb2.2.2.1
          · exact hB_prd X hXB
        have hOrig' : ∀ Y ∈ tr'.st.sol, Y ∈ tr'.st.marked →
            tr'.origin Y ∈ tr'.b2 ∧ Y.toSet ⊆ (tr'.origin Y).toSet := by
          intro Y hYS' hYM'
          rw [horig', hb2']
          by_cases hYI : Y = I
          · subst hYI
            simp [Function.update_self]
          · rw [Function.update_of_ne hYI]
            have hYS : Y ∈ tr.st.sol := by
              rw [hsol', Finset.mem_insert, Finset.mem_filter] at hYS'
              exact (hYS'.resolve_left hYI).1
            have hYM : Y ∈ tr.st.marked := by
              rw [hmarked', Finset.mem_insert] at hYM'
              exact hYM'.resolve_left hYI
            have ⟨h1, h2⟩ := hOrig Y hYS hYM
            exact ⟨Finset.mem_insert_of_mem h1, h2⟩
        have hCard' : tr'.b2.card = (tr'.st.sol ∩ tr'.st.marked).card := by
          have hinter : tr'.st.sol ∩ tr'.st.marked = insert I (tr.st.sol ∩ tr.st.marked) := by
            ext K
            rw [Finset.mem_inter, hsol', hmarked']
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_inter]
            constructor
            · rintro ⟨h1, h2⟩
              rcases h1 with rfl | ⟨hKS, _⟩
              · exact Or.inl rfl
              · rcases h2 with rfl | hKM
                · exact (hInot_S hKS).elim
                · exact Or.inr ⟨hKS, hKM⟩
            · rintro (rfl | ⟨hKS, hKM⟩)
              · exact ⟨Or.inl rfl, Or.inl rfl⟩
              · refine ⟨Or.inr ⟨hKS, fun hc ↦ hb2.2.2.2 K hKS hc hKM⟩, Or.inr hKM⟩
          rw [hb2', hinter, Finset.card_insert_of_notMem hInot_B,
            Finset.card_insert_of_notMem (fun h ↦ hInot_S (Finset.mem_inter.mp h).1), hCard]
        have hCov' : ∀ J ∈ opt, J ∈ intervalFinset (pre ++ [I]) →
            (∃ U ∈ tr'.st.sol, U ∉ tr'.st.marked ∧ U.toSet ⊆ J.toSet) ∨
            (∃ X ∈ tr'.b2, Conflicts X J) ∨ prd J = false := by
          intro J hJopt hJinst
          rw [hinst_mem] at hJinst
          rcases hJinst with hJpre | rfl
          · rcases hCov J hJopt hJpre with ⟨U, hUS, hUnM, hUsub⟩ | ⟨X, hXB, hXc⟩ | hp
            · by_cases hc : Conflicts I U
              · right; left
                exact ⟨I, by rw [hb2']; exact Finset.mem_insert_self _ _,
                  conflicts_of_subset_right hUsub hc⟩
              · left
                have hUsol' : U ∈ tr'.st.sol := by
                  rw [hsol']
                  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hUS, hc⟩)
                refine ⟨U, hUsol', ?_, hUsub⟩
                rw [hmarked', Finset.mem_insert]
                rintro (rfl | hUM)
                · exact hInot_S hUS
                · exact hUnM hUM
            · right; left; exact ⟨X, by rw [hb2']; exact Finset.mem_insert_of_mem hXB, hXc⟩
            · right; right; exact hp
          · right; left
            exact ⟨J, by rw [hb2']; exact Finset.mem_insert_self _ _, conflicts_refl J⟩
        exact ⟨hS'_ind, hS'_sub, hM'_sub, hB'_sub, hB'_prd, hOrig', hCard', hCov'⟩
      · -- Reject
        have htr' : tr' = tr := by
          rw [hstep]; dsimp only [revokeUnitTraceStep]
          simp only [hb1, hb2, ↓reduceDIte, revokeUnitStep_of_reject hb1 hb2]
        have hS'_sub : tr'.st.sol ⊆ intervalFinset (pre ++ [I]) := by
          rw [htr']; intro K hK; rw [hinst_mem]; exact Or.inl (hS_sub hK)
        have hM'_sub : tr'.st.marked ⊆ intervalFinset (pre ++ [I]) := by
          rw [htr']; intro K hK; rw [hinst_mem]; exact Or.inl (hM_sub hK)
        have hB'_sub : tr'.b2 ⊆ intervalFinset (pre ++ [I]) := by
          rw [htr']; intro K hK; rw [hinst_mem]; exact Or.inl (hB_sub hK)
        refine ⟨hS'_ind, hS'_sub, hM'_sub, hB'_sub, by rw [htr']; exact hB_prd,
          by rw [htr']; exact hOrig, by rw [htr']; exact hCard, ?_⟩
        intro J hJopt hJinst
        rw [hinst_mem] at hJinst
        rcases hJinst with hJpre | rfl
        · rw [htr']; exact hCov J hJopt hJpre
        · rw [htr']
          by_cases hp : prd J = false
          · exact Or.inr (Or.inr hp)
          · have hpt : prd J = true := Bool.eq_true_of_not_eq_false hp
            have hex : ∃ Y ∈ tr.st.sol, Conflicts J Y := by
              by_contra hno
              push Not at hno
              exact hb1 (Or.inl hno)
            by_cases hmark : ∃ Y ∈ tr.st.sol, Conflicts J Y ∧ Y ∈ tr.st.marked
            · obtain ⟨Y, hYS, hc, hYM⟩ := hmark
              have ⟨h1, h2⟩ := hOrig Y hYS hYM
              right; left
              exact ⟨tr.origin Y, h1, conflicts_of_subset_left h2 (conflicts_symm hc)⟩
            · push Not at hmark
              have hnotpart : ∃ Y ∈ tr.st.sol, Conflicts J Y ∧ ¬ PartialConflict J Y := by
                by_contra hall
                push Not at hall
                exact hb2 ⟨hex, hall, hpt, hmark⟩
              obtain ⟨Y, hYS, hc, hnp⟩ := hnotpart
              have hne : J ≠ Y := fun heq ↦ hInot_S (heq ▸ hYS)
              rcases conflicts_trichotomy hc hne with hpc | hJY | hYJ
              · exact (hnp hpc).elim
              · left
                exact ⟨Y, hYS, hmark Y hYS hc, hJY.toSet_subset⟩
              · exfalso
                apply hb1
                right
                refine ⟨Y, hYS, hYJ, fun Z hZS hZc ↦ ?_⟩
                by_contra hZY
                exact hS_ind.not_conflicts hZS hYS hZY
                  (conflicts_symm (conflicts_of_subset_left hYJ.toSet_subset hZc))

/-- **Theorem 4.1** (`main.tex:341-348`): Algorithm `Revoke-Unit` achieves `ALG ≥ OPT - η` on
every `Nodup` unit-weight instance. -/
public theorem revokeUnitAlg_performance (seq : List RealInterval) (hnodup : seq.Nodup)
    (opt : Finset RealInterval) (prd : RealInterval → Bool)
    (hopt : IsOptimal unitWeight (intervalFinset seq) opt) :
    totalWeight unitWeight opt - totalError unitWeight (intervalFinset seq) opt prd ≤
      totalWeight unitWeight (revokeUnitAlg.run (stream seq prd)) := by
  classical
  set inst := intervalFinset seq
  set tr := revokeUnitTraceFold (stream seq prd)
  have hrun : revokeUnitAlg.run (stream seq prd) = tr.st.sol := by
    rw [revokeUnitAlg_run_eq_sol, ← revokeUnitTraceFold_st]
  obtain ⟨_, _, _, hB_sub, hB_prd, _, hCard, hCov⟩ :=
    revokeUnitTrace_invariants seq hnodup opt prd
  let b1 := opt.filter fun J ↦ ∃ U ∈ tr.st.sol, U ∉ tr.st.marked ∧ U.toSet ⊆ J.toSet
  let b2set := opt.filter fun J ↦ ∃ X ∈ tr.b2, Conflicts X J
  let b3 := opt.filter fun J ↦ prd J = false
  have hopt_sub : opt ⊆ b1 ∪ b2set ∪ b3 := by
    intro J hJ
    simp only [Finset.mem_union, b1, b2set, b3, Finset.mem_filter]
    rcases hCov J hJ (hopt.subset hJ) with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hJ, h1⟩)
    · exact Or.inl (Or.inr ⟨hJ, h2⟩)
    · exact Or.inr ⟨hJ, h3⟩
  have hb1_card : (b1.card : ℝ) ≤ ((tr.st.sol \ tr.st.marked).card : ℝ) := by
    have hnat : b1.card ≤ (tr.st.sol \ tr.st.marked).card := by
      let f : RealInterval → RealInterval := fun J ↦
        if h : ∃ U ∈ tr.st.sol, U ∉ tr.st.marked ∧ U.toSet ⊆ J.toSet
        then Classical.choose h else J
      apply Finset.card_le_card_of_injOn f
      · intro J hJ
        have hcond := (Finset.mem_filter.mp hJ).2
        have hspec := Classical.choose_spec hcond
        change f J ∈ tr.st.sol \ tr.st.marked
        rw [Finset.mem_sdiff]
        simp only [f, hcond, ↓reduceDIte]
        exact ⟨hspec.1, hspec.2.1⟩
      · intro J₁ hJ₁ J₂ hJ₂ hfeq
        have hc1 := (Finset.mem_filter.mp hJ₁).2
        have hc2 := (Finset.mem_filter.mp hJ₂).2
        simp only [f, hc1, hc2, ↓reduceDIte] at hfeq
        have hs1 := (Classical.choose_spec hc1).2.2
        have hs2 := (Classical.choose_spec hc2).2.2
        rw [← hfeq] at hs2
        by_contra hne
        obtain ⟨x, hx⟩ := (Classical.choose hc1).toSet_nonempty
        exact hopt.isIndependent.not_conflicts (Finset.mem_filter.mp hJ₁).1
          (Finset.mem_filter.mp hJ₂).1 hne (conflicts_of_mem_toSet (hs1 hx) (hs2 hx))
    exact_mod_cast hnat
  have hb2_le : (b2set.card : ℝ) ≤
      (tr.b2.card : ℝ) + ∑ X ∈ tr.b2, intervalError unitWeight opt prd X := by
    have hb2_sub : b2set ⊆ tr.b2.biUnion fun X ↦ opt.filter fun J ↦ Conflicts X J := by
      intro J hJ
      obtain ⟨hJopt, X, hXB, hc⟩ := Finset.mem_filter.mp hJ
      exact Finset.mem_biUnion.mpr ⟨X, hXB, Finset.mem_filter.mpr ⟨hJopt, hc⟩⟩
    calc (b2set.card : ℝ)
        = ∑ J ∈ b2set, unitWeight J := by simp [Finset.sum_const]
      _ ≤ ∑ J ∈ tr.b2.biUnion (fun X ↦ opt.filter fun J ↦ Conflicts X J), unitWeight J :=
          Finset.sum_le_sum_of_subset_of_nonneg hb2_sub fun J _ _ ↦ unitWeight_nonneg J
      _ ≤ ∑ X ∈ tr.b2, ∑ J ∈ opt.filter (fun J ↦ Conflicts X J), unitWeight J :=
          sum_biUnion_le_sum unitWeight_nonneg
      _ = ∑ X ∈ tr.b2, (unitWeight X + intervalError unitWeight opt prd X) := by
          apply Finset.sum_congr rfl
          intro X hXB
          exact (weight_add_intervalError_of_prd_true hopt.isIndependent (hB_prd X hXB)).symm
      _ = (tr.b2.card : ℝ) + ∑ X ∈ tr.b2, intervalError unitWeight opt prd X := by
          rw [Finset.sum_add_distrib]; simp
  have hb3_eq : (b3.card : ℝ) = ∑ J ∈ b3, intervalError unitWeight opt prd J := by
    have h : ∑ J ∈ b3, intervalError unitWeight opt prd J = ∑ _J ∈ b3, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro J hJ
      have ⟨hJopt, hp⟩ := Finset.mem_filter.mp hJ
      rw [intervalError_of_mem hJopt, hp]; simp
    rw [h]; simp
  have hdisj_b2_b3 : Disjoint tr.b2 b3 := by
    rw [Finset.disjoint_left]
    intro X hXB hXb3
    have h1 := hB_prd X hXB
    have h2 := (Finset.mem_filter.mp hXb3).2
    rw [h1] at h2; cases h2
  have herr_le : (∑ X ∈ tr.b2, intervalError unitWeight opt prd X) +
      (∑ J ∈ b3, intervalError unitWeight opt prd J) ≤ totalError unitWeight inst opt prd := by
    rw [totalError_eq_sum, ← Finset.sum_union hdisj_b2_b3]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.union_subset hB_sub ((Finset.filter_subset _ _).trans hopt.subset)
    · intro K hK _; exact intervalError_nonneg unitWeight_nonneg hopt hK
  have hsol_split : ((tr.st.sol \ tr.st.marked).card : ℝ) + (tr.b2.card : ℝ) =
      (tr.st.sol.card : ℝ) := by
    rw [hCard]
    have hnat : (tr.st.sol \ tr.st.marked).card + (tr.st.sol ∩ tr.st.marked).card =
        tr.st.sol.card := by
      rw [add_comm]
      exact Finset.card_inter_add_card_sdiff tr.st.sol tr.st.marked
    exact_mod_cast hnat
  have hopt_card_le : (opt.card : ℝ) ≤ (b1.card : ℝ) + (b2set.card : ℝ) + (b3.card : ℝ) := by
    have hnat : opt.card ≤ b1.card + b2set.card + b3.card :=
      (Finset.card_le_card hopt_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast hnat
  rw [hrun, totalWeight_unitWeight, totalWeight_unitWeight]
  linarith

/-- Corollary of Theorem 4.1 (`main.tex:318,341`): Algorithm `Revoke-Unit` is `1`-consistent. -/
public theorem revokeUnitAlg_one_consistent : IsConsistent revokeUnitAlg unitWeight 1 := by
  rw [isConsistent_iff]
  intro seq hnodup opt prd hopt hacc
  have hperf := revokeUnitAlg_performance seq hnodup opt prd hopt
  rw [totalError_eq_zero_of_isAccurate hacc] at hperf
  linarith

/-! ### Lemma 4.2: Tightness of `OPT - η` for `Revoke-Unit` -/

/-- **Lemma 4.2** (`main.tex:352-354`): Concrete 3-interval `Nodup` instance where `Revoke-Unit`
achieves exactly `ALG = OPT - η` with `η = 1 > 0` (`OPT = 2`, `ALG = 1`). -/
public theorem revokeUnitAlg_tight_instance :
    ∃ (seq : List RealInterval) (opt : Finset RealInterval) (prd : RealInterval → Bool),
      seq.Nodup ∧ IsOptimal unitWeight (intervalFinset seq) opt ∧
      totalError unitWeight (intervalFinset seq) opt prd = 1 ∧
      totalWeight unitWeight (revokeUnitAlg.run (stream seq prd)) =
        totalWeight unitWeight opt - totalError unitWeight (intervalFinset seq) opt prd := by
  classical
  let i1 : RealInterval := ⟨0, 4, by norm_num⟩
  let i2 : RealInterval := ⟨-2, 2, by norm_num⟩
  let i3 : RealInterval := ⟨2, 6, by norm_num⟩
  have hne12 : i1 ≠ i2 := fun h ↦ by have := congrArg RealInterval.start h; norm_num at this
  have hne13 : i1 ≠ i3 := fun h ↦ by have := congrArg RealInterval.start h; norm_num at this
  have hne23 : i2 ≠ i3 := fun h ↦ by have := congrArg RealInterval.start h; norm_num at this
  have h12 : Conflicts i1 i2 := conflicts_iff.mpr ⟨by norm_num, by norm_num⟩
  have h13 : Conflicts i1 i3 := conflicts_iff.mpr ⟨by norm_num, by norm_num⟩
  have h23 : ¬ Conflicts i2 i3 := by rw [conflicts_iff]; norm_num
  have hp31 : PartialConflict i3 i1 :=
    partialConflict_iff_left_or_right.mpr
      (Or.inl (leftPartialConflict_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩))
  let seq : List RealInterval := [i1, i2, i3]
  let opt : Finset RealInterval := {i2, i3}
  let prd : RealInterval → Bool := fun I ↦ decide (I = i3)
  have hnodup : seq.Nodup := by simp [seq, hne12, hne13, hne23]
  have hinst : intervalFinset seq = {i1, i2, i3} := by ext J; simp [seq]
  have hopt : IsOptimal unitWeight (intervalFinset seq) opt := by
    refine ⟨?_, isIndependent_pair h23, fun S hS hSi ↦ ?_⟩
    · intro J hJ; rw [hinst]
      simp only [opt, Finset.mem_insert, Finset.mem_singleton] at hJ ⊢
      rcases hJ with rfl | rfl <;> simp
    · rw [totalWeight_unitWeight, totalWeight_unitWeight, Finset.card_pair hne23]
      by_cases h1m : i1 ∈ S
      · have hSeq : S = {i1} := by
          ext J; simp only [Finset.mem_singleton]
          constructor
          · intro hJ; have := hS hJ; rw [hinst] at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · rfl
            · exact (hSi.not_conflicts h1m hJ hne12 h12).elim
            · exact (hSi.not_conflicts h1m hJ hne13 h13).elim
          · rintro rfl; exact h1m
        rw [hSeq]; norm_num
      · have hSsub : S ⊆ opt := by
          intro J hJ; have := hS hJ; rw [hinst] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact (h1m hJ).elim
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hcle := Finset.card_le_card hSsub
        rw [Finset.card_pair hne23] at hcle
        exact_mod_cast hcle
  have hst1 : revokeUnitStep ⟨∅, ∅⟩ (i1, false) = ⟨{i1}, ∅⟩ := by
    have hb1 : revokeUnitBranch1 ∅ i1 := Or.inl (by simp)
    rw [revokeUnitStep_of_branch1 hb1]
    simp
  have hst2 : revokeUnitStep ⟨{i1}, ∅⟩ (i2, false) = ⟨{i1}, ∅⟩ := by
    have hnb1 : ¬ revokeUnitBranch1 {i1} i2 := by
      rintro (hno | ⟨I', hI', hsub, _⟩)
      · exact hno i1 (Finset.mem_singleton_self _) (conflicts_symm h12)
      · rw [Finset.mem_singleton.mp hI'] at hsub
        have h := subsumes_iff.mp hsub
        norm_num [i1, i2] at h
    have hnb2 : ¬ revokeUnitBranch2 {i1} ∅ i2 false := fun h ↦ by cases h.2.2.1
    exact revokeUnitStep_of_reject hnb1 hnb2
  have hst3 : revokeUnitStep ⟨{i1}, ∅⟩ (i3, true) = ⟨{i3}, {i3}⟩ := by
    have hnb1 : ¬ revokeUnitBranch1 {i1} i3 := by
      rintro (hno | ⟨I', hI', hsub, _⟩)
      · exact hno i1 (Finset.mem_singleton_self _) (conflicts_symm h13)
      · rw [Finset.mem_singleton.mp hI'] at hsub
        have h := subsumes_iff.mp hsub
        norm_num [i1, i3] at h
    have hb2 : revokeUnitBranch2 {i1} ∅ i3 true := by
      refine ⟨⟨i1, Finset.mem_singleton_self _, conflicts_symm h13⟩, ?_, rfl, by simp⟩
      intro J hJ _; rw [Finset.mem_singleton.mp hJ]; exact hp31
    have hfilt : ({i1} : Finset RealInterval).filter (fun J ↦ ¬ Conflicts i3 J) = ∅ := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and, not_not]
      rintro rfl; exact conflicts_symm h13
    rw [revokeUnitStep_of_branch2 hnb1 hb2, hfilt]
    simp
  have hrun : revokeUnitAlg.run (stream seq prd) = {i3} := by
    rw [revokeUnitAlg_run_eq_sol]
    have hstr : stream seq prd = [(i1, false), (i2, false), (i3, true)] := by
      simp [seq, prd, hne13, hne23]
    rw [hstr, revokeUnitState]
    simp [hst1, hst2, hst3]
  have herr : totalError unitWeight (intervalFinset seq) opt prd = 1 := by
    rw [totalError_eq_sum, hinst, Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_pair hne23]
    have he1 : intervalError unitWeight opt prd i1 = 0 := by
      rw [intervalError_of_not_mem (by simp [opt, hne12, hne13])]; simp [prd, hne13]
    have he2 : intervalError unitWeight opt prd i2 = 1 := by
      rw [intervalError_of_mem (by simp [opt])]; simp [prd, hne23]
    have he3 : intervalError unitWeight opt prd i3 = 0 := by
      rw [intervalError_of_mem (by simp [opt])]; simp [prd]
    linarith
  refine ⟨seq, opt, prd, hnodup, hopt, herr, ?_⟩
  rw [hrun, herr, totalWeight_singleton, totalWeight_unitWeight, Finset.card_pair hne23]
  norm_num

/-- **Lemma 4.2** (`main.tex:352-354`): No factor `c < 1` on `η` holds for `Revoke-Unit`
(`ALG` cannot be guaranteed strictly better than `OPT - η`). -/
public theorem revokeUnitAlg_not_better_than_opt_sub_error (c : ℝ) (hc : c < 1) :
    ∃ (seq : List RealInterval) (opt : Finset RealInterval) (prd : RealInterval → Bool),
      seq.Nodup ∧ IsOptimal unitWeight (intervalFinset seq) opt ∧
      totalWeight unitWeight (revokeUnitAlg.run (stream seq prd)) <
        totalWeight unitWeight opt - c * totalError unitWeight (intervalFinset seq) opt prd := by
  obtain ⟨seq, opt, prd, hnodup, hopt, herr, heq⟩ := revokeUnitAlg_tight_instance
  refine ⟨seq, opt, prd, hnodup, hopt, ?_⟩
  nlinarith

/-! ### Positive Companion: `Revoke-Unit` Is `(6k)`-Robust and `BK2K` Is `(2k)`-Competitive -/

/-- Rank of an interval `I` among the distinct lengths `Lall`: the number of distinct lengths
`≥ I.length`. Properly contained intervals have strictly larger rank. -/
private noncomputable def lengthRank (Lall : Finset ℝ) (I : RealInterval) : ℕ := by
  classical
  exact (Lall.filter fun l ↦ I.length ≤ l).card

private theorem lengthRank_pos {Lall : Finset ℝ} {I : RealInterval} (hI : I.length ∈ Lall) :
    1 ≤ lengthRank Lall I := by
  classical
  exact Finset.card_pos.mpr ⟨I.length, Finset.mem_filter.mpr ⟨hI, le_rfl⟩⟩

private theorem lengthRank_le {Lall : Finset ℝ} (I : RealInterval) :
    lengthRank Lall I ≤ Lall.card := by
  classical
  exact Finset.card_filter_le _ _

private theorem lengthRank_lt_of_subsumes {Lall : Finset ℝ} {I J : RealInterval}
    (hJ : J.length ∈ Lall) (hsub : Subsumes I J) :
    lengthRank Lall I < lengthRank Lall J := by
  classical
  have hlt : J.length < I.length := length_lt_of_subsumes hsub
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun l hl ↦ ?_, fun heq ↦ ?_⟩
  · have ⟨hlL, hIl⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨hlL, le_trans (le_of_lt hlt) hIl⟩
  · have hmem : J.length ∈ Lall.filter (fun l ↦ J.length ≤ l) :=
      Finset.mem_filter.mpr ⟨hJ, le_rfl⟩
    rw [← heq] at hmem
    have hle := (Finset.mem_filter.mp hmem).2
    linarith

/-- Unified charging invariant proving `(6k)`-robustness for `Revoke-Unit` and
`(2k)`-competitiveness when all predictions are `false` (`BK2K`). -/
private theorem revokeUnit_charging_invariant [DecidableEq RealInterval] (Lall : Finset ℝ)
    (k : ℕ) (hk : Lall.card ≤ k) (opt : Finset RealInterval) (hopt : IsIndependent opt)
    (seq : List RealInterval) (hnodup : seq.Nodup) (prd : RealInterval → Bool)
    (hLall : ∀ I ∈ seq, I.length ∈ Lall) :
    let st := revokeUnitState (stream seq prd)
    ∃ (tc dc : RealInterval → Finset RealInterval),
      IsIndependent st.sol ∧
      st.sol ⊆ intervalFinset seq ∧
      (∀ I ∈ st.sol, ∀ J ∈ dc I, J ∈ opt ∧ (J = I ∨ (Conflicts I J ∧ ¬ Subsumes I J))) ∧
      (∀ I ∈ st.sol, (dc I).card ≤ 2) ∧
      (∀ I ∈ st.sol, (tc I).card ≤
        if I ∈ st.marked then 4 * k + 2 * (lengthRank Lall I - 1)
        else 2 * (lengthRank Lall I - 1)) ∧
      ((∀ I ∈ seq, prd I = false) → st.marked = ∅) ∧
      (∀ J ∈ opt, J ∈ intervalFinset seq → ∃ I ∈ st.sol, J ∈ tc I ∪ dc I) := by
  classical
  induction seq using List.reverseRecOn with
  | nil =>
    simp only [stream_nil, intervalFinset_nil, revokeUnitState_nil]
    refine ⟨fun _ ↦ ∅, fun _ ↦ ∅, isIndependent_empty, Finset.empty_subset _,
      ?_, ?_, ?_, fun _ ↦ trivial, ?_⟩
    · intro _ h; simp at h
    · intro _ h; simp at h
    · intro _ h; simp at h
    · intro _ _ h; simp at h
  | append_singleton pre I ih =>
    have hpre_nodup : pre.Nodup := (List.nodup_append.mp hnodup).1
    have hInot_pre : I ∉ pre := by
      intro hmem
      exact (List.nodup_append.mp hnodup).2.2 I hmem I (List.mem_singleton_self I) rfl
    have hInot_inst : I ∉ intervalFinset pre := by simpa using hInot_pre
    have hLall_pre : ∀ K ∈ pre, K.length ∈ Lall := fun K hK ↦
      hLall K (List.mem_append_left _ hK)
    have hIL : I.length ∈ Lall := hLall I (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨tc, dc, hS_ind, hS_sub, hdc_prop, hdc_card, htc_card, hM_empty, hCov⟩ :=
      ih hpre_nodup hLall_pre
    set st := revokeUnitState (stream pre prd)
    set st' := revokeUnitState (stream (pre ++ [I]) prd)
    have hstep : st' = revokeUnitStep st (I, prd I) := by simp [st', st, revokeUnitState]
    have hInot_S : I ∉ st.sol := fun h ↦ hInot_inst (hS_sub h)
    have hS'_ind : IsIndependent st'.sol := by
      rw [← revokeUnitAlg_run_eq_sol]
      exact revokeUnitAlg.run_isIndependent _
    have hinst_mem : ∀ K, K ∈ intervalFinset (pre ++ [I]) ↔ K ∈ intervalFinset pre ∨ K = I := by
      intro K; simp
    have hcard_le_two : ∀ (X : RealInterval) (D : Finset RealInterval),
        (∀ J ∈ D, J ∈ opt ∧ (J = X ∨ (Conflicts X J ∧ ¬ Subsumes X J))) → D.card ≤ 2 := by
      intro X D hD
      by_cases hXopt : X ∈ opt
      · have hDsub : D ⊆ {X} := by
          intro J hJ
          have ⟨hJopt, hcase⟩ := hD J hJ
          rw [Finset.mem_singleton]
          rcases hcase with rfl | ⟨hc, _⟩
          · rfl
          · by_contra hne
            exact hopt.not_conflicts hXopt hJopt (Ne.symm hne) hc
        exact (Finset.card_le_card hDsub).trans (by simp)
      · have hDsub : D ⊆ opt.filter (fun J ↦ Conflicts X J ∧ ¬ Subsumes X J) := by
          intro J hJ
          have ⟨hJopt, hcase⟩ := hD J hJ
          rcases hcase with rfl | h2
          · exact (hXopt hJopt).elim
          · exact Finset.mem_filter.mpr ⟨hJopt, h2⟩
        exact (Finset.card_le_card hDsub).trans
          (card_filter_conflicts_not_subsumed_le_two hopt X)
    by_cases hb1 : revokeUnitBranch1 st.sol I
    · -- Branch 1
      have hsol' : st'.sol = insert I (st.sol.filter fun J ↦ ¬ Conflicts I J) := by
        rw [hstep, revokeUnitStep_of_branch1 hb1]
      have hmarked' : st'.marked =
          if ∃ J ∈ st.sol, Conflicts I J ∧ J ∈ st.marked
          then insert I st.marked else st.marked := by
        rw [hstep, revokeUnitStep_of_branch1 hb1]
      let replaced := st.sol.filter fun J ↦ Conflicts I J
      let tc' := Function.update tc I (replaced.biUnion fun J ↦ tc J ∪ dc J)
      let dc' := Function.update dc I (if I ∈ opt then {I} else ∅)
      refine ⟨tc', dc', hS'_ind, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro K hK; rw [hsol', Finset.mem_insert, Finset.mem_filter] at hK; rw [hinst_mem]
        rcases hK with rfl | ⟨hKS, _⟩
        · exact Or.inr rfl
        · exact Or.inl (hS_sub hKS)
      · intro K hK J hJ
        by_cases hKI : K = I
        · subst hKI
          simp only [dc', Function.update_self] at hJ
          split_ifs at hJ with hIopt
          · rw [Finset.mem_singleton.mp hJ]; exact ⟨hIopt, Or.inl rfl⟩
          · simp at hJ
        · simp only [dc', Function.update_of_ne hKI] at hJ
          rw [hsol', Finset.mem_insert, Finset.mem_filter] at hK
          exact hdc_prop K (hK.resolve_left hKI).1 J hJ
      · intro K hK
        apply hcard_le_two K (dc' K)
        intro J hJ
        by_cases hKI : K = I
        · subst hKI; simp only [dc', Function.update_self] at hJ
          split_ifs at hJ with hIopt
          · rw [Finset.mem_singleton.mp hJ]; exact ⟨hIopt, Or.inl rfl⟩
          · simp at hJ
        · simp only [dc', Function.update_of_ne hKI] at hJ
          rw [hsol', Finset.mem_insert, Finset.mem_filter] at hK
          exact hdc_prop K (hK.resolve_left hKI).1 J hJ
      · intro K hK
        by_cases hKI : K = I
        · subst hKI
          simp only [tc', Function.update_self]
          rcases hb1 with hno | ⟨I', hI'S, hsubI', huniq⟩
          · have hrep : replaced = ∅ := by
              ext J; simp only [replaced, Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨hJS, hc⟩; exact hno J hJS hc
            simp [hrep]
          · have hrep : replaced = {I'} := by
              ext J; simp only [replaced, Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun ⟨hJS, hc⟩ ↦ huniq J hJS hc,
                fun h ↦ h ▸ ⟨hI'S, conflicts_symm (subsumes_imp_conflicts hsubI')⟩⟩
            have hlt : lengthRank Lall I' < lengthRank Lall K :=
              lengthRank_lt_of_subsumes hIL hsubI'
            have hpos' : 1 ≤ lengthRank Lall I' :=
              lengthRank_pos (hLall_pre I' (mem_intervalFinset.mp (hS_sub hI'S)))
            have hle_sum : (replaced.biUnion fun J ↦ tc J ∪ dc J).card ≤
                (tc I').card + (dc I').card := by
              have hbi : replaced.biUnion (fun J ↦ tc J ∪ dc J) = tc I' ∪ dc I' := by
                rw [hrep]; ext x; simp
              rw [hbi]
              exact Finset.card_union_le _ _
            have htcI' := htc_card I' hI'S
            have hdcI' := hdc_card I' hI'S
            by_cases hI'M : I' ∈ st.marked
            · have hKM : K ∈ st'.marked := by
                rw [hmarked']
                have hex : ∃ J ∈ st.sol, Conflicts K J ∧ J ∈ st.marked :=
                  ⟨I', hI'S, conflicts_symm (subsumes_imp_conflicts hsubI'), hI'M⟩
                simp [hex]
              simp only [hKM, ↓reduceIte]
              simp only [hI'M, ↓reduceIte] at htcI'
              omega
            · simp only [hI'M, ↓reduceIte] at htcI'
              split_ifs <;> omega
        · rw [hsol', Finset.mem_insert, Finset.mem_filter] at hK
          have hKS := (hK.resolve_left hKI).1
          simp only [tc', Function.update_of_ne hKI]
          have htcK := htc_card K hKS
          have hMsub : K ∈ st.marked → K ∈ st'.marked := by
            intro hKM; rw [hmarked']; split_ifs
            · exact Finset.mem_insert_of_mem hKM
            · exact hKM
          have hMback : K ∈ st'.marked → K ∈ st.marked := by
            intro hKM'; rw [hmarked'] at hKM'; split_ifs at hKM'
            · exact (Finset.mem_insert.mp hKM').resolve_left hKI
            · exact hKM'
          by_cases hKM : K ∈ st.marked
          · simp only [hKM, hMsub hKM, ↓reduceIte] at htcK ⊢; exact htcK
          · have hKnM' : K ∉ st'.marked := fun h ↦ hKM (hMback h)
            simp only [hKM, hKnM', ↓reduceIte] at htcK ⊢; exact htcK
      · intro hall
        have hMe := hM_empty (fun K hK ↦ hall K (List.mem_append_left _ hK))
        rw [hmarked', hMe]; simp
      · intro J hJopt hJinst
        rw [hinst_mem] at hJinst
        rcases hJinst with hJpre | rfl
        · obtain ⟨K, hKS, hJK⟩ := hCov J hJopt hJpre
          by_cases hc : Conflicts I K
          · refine ⟨I, by rw [hsol']; exact Finset.mem_insert_self _ _, ?_⟩
            apply Finset.mem_union_left
            simp only [tc', Function.update_self, Finset.mem_biUnion, replaced, Finset.mem_filter]
            exact ⟨K, ⟨hKS, hc⟩, hJK⟩
          · have hne : K ≠ I := fun h ↦ hInot_S (h ▸ hKS)
            have hKsol' : K ∈ st'.sol := by
              rw [hsol']
              exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hKS, hc⟩)
            refine ⟨K, hKsol', ?_⟩
            simp only [tc', dc', Function.update_of_ne hne]
            exact hJK
        · refine ⟨J, by rw [hsol']; exact Finset.mem_insert_self _ _, ?_⟩
          apply Finset.mem_union_right
          simp [dc', hJopt]
    · by_cases hb2 : revokeUnitBranch2 st.sol st.marked I (prd I)
      · -- Branch 2
        have hsol' : st'.sol = insert I (st.sol.filter fun J ↦ ¬ Conflicts I J) := by
          rw [hstep, revokeUnitStep_of_branch2 hb1 hb2]
        have hmarked' : st'.marked = insert I st.marked := by
          rw [hstep, revokeUnitStep_of_branch2 hb1 hb2]
        let replaced := st.sol.filter fun J ↦ Conflicts I J
        let tc' := Function.update tc I (replaced.biUnion fun J ↦ tc J ∪ dc J)
        let dc' := Function.update dc I (if I ∈ opt then {I} else ∅)
        refine ⟨tc', dc', hS'_ind, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro K hK; rw [hsol', Finset.mem_insert, Finset.mem_filter] at hK; rw [hinst_mem]
          rcases hK with rfl | ⟨hKS, _⟩
          · exact Or.inr rfl
          · exact Or.inl (hS_sub hKS)
        · intro K hK J hJ
          by_cases hKI : K = I
          · subst hKI; simp only [dc', Function.update_self] at hJ
            split_ifs at hJ with hIopt
            · rw [Finset.mem_singleton.mp hJ]; exact ⟨hIopt, Or.inl rfl⟩
            · simp at hJ
          · simp only [dc', Function.update_of_ne hKI] at hJ
            rw [hsol', Finset.mem_insert, Finset.mem_filter] at hK
            exact hdc_prop K (hK.resolve_left hKI).1 J hJ
        · intro K hK
          apply hcard_le_two K (dc' K)
          intro J hJ
          by_cases hKI : K = I
          · subst hKI; simp only [dc', Function.update_self] at hJ
            split_ifs at hJ with hIopt
            · rw [Finset.mem_singleton.mp hJ]; exact ⟨hIopt, Or.inl rfl⟩
            · simp at hJ
          · simp only [dc', Function.update_of_ne hKI] at hJ
            rw [hsol', Finset.mem_insert, Finset.mem_filter] at hK
            exact hdc_prop K (hK.resolve_left hKI).1 J hJ
        · intro K hK
          by_cases hKI : K = I
          · subst hKI
            have hKM : K ∈ st'.marked := by rw [hmarked']; exact Finset.mem_insert_self _ _
            simp only [tc', Function.update_self, hKM, ↓reduceIte]
            have hrep_card : replaced.card ≤ 2 := by
              have hsub : replaced ⊆ st.sol.filter (PartialConflict K) := by
                intro J hJ
                have ⟨hJS, hc⟩ := Finset.mem_filter.mp hJ
                exact Finset.mem_filter.mpr ⟨hJS, hb2.2.1 J hJS hc⟩
              exact (Finset.card_le_card hsub).trans (card_filter_partialConflict_le_two hS_ind K)
            have hbound_each : ∀ J ∈ replaced, (tc J ∪ dc J).card ≤ 2 * k := by
              intro J hJ
              have ⟨hJS, hc⟩ := Finset.mem_filter.mp hJ
              have hJnM : J ∉ st.marked := hb2.2.2.2 J hJS hc
              have htcJ := htc_card J hJS
              simp only [hJnM, ↓reduceIte] at htcJ
              have hdcJ := hdc_card J hJS
              have hrank : lengthRank Lall J ≤ k := (lengthRank_le J).trans hk
              have hpos : 1 ≤ lengthRank Lall J :=
                lengthRank_pos (hLall_pre J (mem_intervalFinset.mp (hS_sub hJS)))
              have hunion := Finset.card_union_le (tc J) (dc J)
              omega
            have hbi : (replaced.biUnion fun J ↦ tc J ∪ dc J).card ≤
                ∑ J ∈ replaced, (tc J ∪ dc J).card := Finset.card_biUnion_le
            have hsum : ∑ J ∈ replaced, (tc J ∪ dc J).card ≤ ∑ _J ∈ replaced, (2 * k) :=
              Finset.sum_le_sum hbound_each
            rw [Finset.sum_const, smul_eq_mul] at hsum
            have hmul : replaced.card * (2 * k) ≤ 2 * (2 * k) := Nat.mul_le_mul_right _ hrep_card
            omega
          · rw [hsol', Finset.mem_insert, Finset.mem_filter] at hK
            have hKS := (hK.resolve_left hKI).1
            simp only [tc', Function.update_of_ne hKI]
            have htcK := htc_card K hKS
            have hMiff : K ∈ st'.marked ↔ K ∈ st.marked := by
              rw [hmarked', Finset.mem_insert]; exact or_iff_right hKI
            by_cases hKM : K ∈ st.marked
            · simp only [hKM, hMiff.mpr hKM, ↓reduceIte] at htcK ⊢; exact htcK
            · have hKnM' : K ∉ st'.marked := fun h ↦ hKM (hMiff.mp h)
              simp only [hKM, hKnM', ↓reduceIte] at htcK ⊢; exact htcK
        · intro hall
          have hp := hall I (List.mem_append_right _ (List.mem_singleton_self _))
          rw [hb2.2.2.1] at hp; cases hp
        · intro J hJopt hJinst
          rw [hinst_mem] at hJinst
          rcases hJinst with hJpre | rfl
          · obtain ⟨K, hKS, hJK⟩ := hCov J hJopt hJpre
            by_cases hc : Conflicts I K
            · refine ⟨I, by rw [hsol']; exact Finset.mem_insert_self _ _, ?_⟩
              apply Finset.mem_union_left
              simp only [tc', Function.update_self, Finset.mem_biUnion, replaced, Finset.mem_filter]
              exact ⟨K, ⟨hKS, hc⟩, hJK⟩
            · have hne : K ≠ I := fun h ↦ hInot_S (h ▸ hKS)
              have hKsol' : K ∈ st'.sol := by
                rw [hsol']
                exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hKS, hc⟩)
              refine ⟨K, hKsol', ?_⟩
              simp only [tc', dc', Function.update_of_ne hne]
              exact hJK
          · refine ⟨J, by rw [hsol']; exact Finset.mem_insert_self _ _, ?_⟩
            apply Finset.mem_union_right
            simp [dc', hJopt]
      · -- Reject
        have hst' : st' = st := by rw [hstep, revokeUnitStep_of_reject hb1 hb2]
        have hS'_sub : st'.sol ⊆ intervalFinset (pre ++ [I]) := by
          rw [hst']; intro K hK; rw [hinst_mem]; exact Or.inl (hS_sub hK)
        by_cases hIopt : I ∈ opt
        · have hex : ∃ K ∈ st.sol, Conflicts I K := by
            by_contra hno; push Not at hno; exact hb1 (Or.inl hno)
          obtain ⟨K0, hK0S, hc0⟩ := hex
          have hns0 : ¬ Subsumes K0 I := by
            intro hsub
            apply hb1; right
            refine ⟨K0, hK0S, hsub, fun Z hZS hZc ↦ ?_⟩
            by_contra hne
            exact hS_ind.not_conflicts hZS hK0S hne
              (conflicts_symm (conflicts_of_subset_left hsub.toSet_subset hZc))
          let dc' := Function.update dc K0 (insert I (dc K0))
          have hdc'_prop : ∀ K ∈ st'.sol, ∀ J ∈ dc' K,
              J ∈ opt ∧ (J = K ∨ (Conflicts K J ∧ ¬ Subsumes K J)) := by
            rw [hst']
            intro K hKS J hJ
            by_cases hKK0 : K = K0
            · subst hKK0; simp only [dc', Function.update_self, Finset.mem_insert] at hJ
              rcases hJ with rfl | hJold
              · exact ⟨hIopt, Or.inr ⟨conflicts_symm hc0, hns0⟩⟩
              · exact hdc_prop K hKS J hJold
            · simp only [dc', Function.update_of_ne hKK0] at hJ
              exact hdc_prop K hKS J hJ
          refine ⟨tc, dc', hS'_ind, hS'_sub, hdc'_prop,
            fun K hK ↦ hcard_le_two K (dc' K) (hdc'_prop K hK),
            by rw [hst']; exact htc_card,
            fun hall ↦ by rw [hst']; exact hM_empty (fun K hK ↦ hall K (List.mem_append_left _ hK)),
            ?_⟩
          rw [hst']
          intro J hJopt hJinst
          rw [hinst_mem] at hJinst
          rcases hJinst with hJpre | rfl
          · obtain ⟨K, hKS, hJK⟩ := hCov J hJopt hJpre
            refine ⟨K, hKS, ?_⟩
            rcases Finset.mem_union.mp hJK with h1 | h2
            · exact Finset.mem_union_left _ h1
            · apply Finset.mem_union_right
              by_cases hKK0 : K = K0
              · subst hKK0; simp only [dc', Function.update_self]
                exact Finset.mem_insert_of_mem h2
              · simp only [dc', Function.update_of_ne hKK0]; exact h2
          · refine ⟨K0, hK0S, ?_⟩
            apply Finset.mem_union_right
            simp [dc']
        · refine ⟨tc, dc, hS'_ind, hS'_sub, by rw [hst']; exact hdc_prop,
            by rw [hst']; exact hdc_card, by rw [hst']; exact htc_card,
            fun hall ↦ by rw [hst']; exact hM_empty (fun K hK ↦ hall K (List.mem_append_left _ hK)),
            ?_⟩
          rw [hst']
          intro J hJopt hJinst
          rw [hinst_mem] at hJinst
          rcases hJinst with hJpre | rfl
          · exact hCov J hJopt hJpre
          · exact (hIopt hJopt).elim

/-- Positive companion to Theorem 4.3: with at most `k` distinct interval lengths, Algorithm
`Revoke-Unit` is `(6k)`-robust. -/
public theorem revokeUnitAlg_six_mul_robust (k : ℕ) :
    IsRobustBoundedLengths revokeUnitAlg k ((6 * k : ℕ) : ℝ) := by
  classical
  rw [isRobustBoundedLengths_iff]
  intro seq hnodup hlen opt prd hopt
  let Lall := (intervalFinset seq).image RealInterval.length
  have hk : Lall.card ≤ k := by rwa [← distinctLengthCount_eq_card]
  have hLall : ∀ I ∈ seq, I.length ∈ Lall := fun I hI ↦
    Finset.mem_image.mpr ⟨I, mem_intervalFinset.mpr hI, rfl⟩
  obtain ⟨tc, dc, _, hS_sub, _, hdc_card, htc_card, _, hCov⟩ :=
    revokeUnit_charging_invariant Lall k hk opt hopt.isIndependent seq hnodup prd hLall
  set st := revokeUnitState (stream seq prd)
  have hopt_sub : opt ⊆ st.sol.biUnion fun I ↦ tc I ∪ dc I := by
    intro J hJ
    obtain ⟨I, hIS, hJI⟩ := hCov J hJ (hopt.subset hJ)
    exact Finset.mem_biUnion.mpr ⟨I, hIS, hJI⟩
  have hcard_nat : opt.card ≤ 6 * k * st.sol.card := by
    calc opt.card
        ≤ (st.sol.biUnion fun I ↦ tc I ∪ dc I).card := Finset.card_le_card hopt_sub
      _ ≤ ∑ I ∈ st.sol, (tc I ∪ dc I).card := Finset.card_biUnion_le
      _ ≤ ∑ _I ∈ st.sol, (6 * k) := by
          apply Finset.sum_le_sum
          intro I hIS
          have htc := htc_card I hIS
          have hdc := hdc_card I hIS
          have hrank : lengthRank Lall I ≤ k := (lengthRank_le I).trans hk
          have hpos : 1 ≤ lengthRank Lall I :=
            lengthRank_pos (hLall I (mem_intervalFinset.mp (hS_sub hIS)))
          have hunion := Finset.card_union_le (tc I) (dc I)
          split_ifs at htc <;> omega
      _ = st.sol.card * (6 * k) := by simp
      _ = 6 * k * st.sol.card := mul_comm _ _
  rw [revokeUnitAlg_run_eq_sol, totalWeight_unitWeight, totalWeight_unitWeight]
  have hreal : (opt.card : ℝ) ≤ ((6 * k * st.sol.card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
  push_cast at hreal ⊢
  linarith

/-- Positive companion to Corollary 4.4: with at most `k ≥ 1` distinct lengths and error `η`,
Algorithm `Revoke-Unit` achieves `ALG ≥ max (OPT - η) (OPT / (6k))`. -/
public theorem revokeUnitAlg_tradeoff_six_mul (k : ℕ) (hk : 1 ≤ k) (seq : List RealInterval)
    (hnodup : seq.Nodup) (hlen : distinctLengthCount (intervalFinset seq) ≤ k)
    (opt : Finset RealInterval) (prd : RealInterval → Bool)
    (hopt : IsOptimal unitWeight (intervalFinset seq) opt) :
    max (totalWeight unitWeight opt - totalError unitWeight (intervalFinset seq) opt prd)
      (totalWeight unitWeight opt / ((6 * k : ℕ) : ℝ)) ≤
      totalWeight unitWeight (revokeUnitAlg.run (stream seq prd)) := by
  apply max_le
  · exact revokeUnitAlg_performance seq hnodup opt prd hopt
  · have hpos : (0 : ℝ) < ((6 * k : ℕ) : ℝ) := by
      have : 0 < 6 * k := by omega
      exact_mod_cast this
    rw [div_le_iff₀ hpos, mul_comm]
    exact (isRobustBoundedLengths_iff.mp (revokeUnitAlg_six_mul_robust k))
      seq hnodup hlen opt prd hopt

/-- Background result (`BK2K`, Borodin & Karavasilis 2023, `main.tex:318,362`): when all
predictions are `false`, `Revoke-Unit` reduces to `BK2K` and is `(2k)`-competitive on unit-weight
instances with at most `k` distinct interval lengths. -/
public theorem bk2k_two_mul_competitive (k : ℕ) (seq : List RealInterval) (hnodup : seq.Nodup)
    (hlen : distinctLengthCount (intervalFinset seq) ≤ k) (opt : Finset RealInterval)
    (hopt : IsOptimal unitWeight (intervalFinset seq) opt) :
    totalWeight unitWeight opt ≤
      ((2 * k : ℕ) : ℝ) *
        totalWeight unitWeight (revokeUnitAlg.run (stream seq (fun _ ↦ false))) := by
  classical
  let Lall := (intervalFinset seq).image RealInterval.length
  have hk : Lall.card ≤ k := by rwa [← distinctLengthCount_eq_card]
  have hLall : ∀ I ∈ seq, I.length ∈ Lall := fun I hI ↦
    Finset.mem_image.mpr ⟨I, mem_intervalFinset.mpr hI, rfl⟩
  obtain ⟨tc, dc, _, hS_sub, _, hdc_card, htc_card, hM_empty, hCov⟩ :=
    revokeUnit_charging_invariant Lall k hk opt hopt.isIndependent seq hnodup (fun _ ↦ false) hLall
  set st := revokeUnitState (stream seq (fun _ ↦ false))
  have hMe : st.marked = ∅ := hM_empty (fun _ _ ↦ rfl)
  have hopt_sub : opt ⊆ st.sol.biUnion fun I ↦ tc I ∪ dc I := by
    intro J hJ
    obtain ⟨I, hIS, hJI⟩ := hCov J hJ (hopt.subset hJ)
    exact Finset.mem_biUnion.mpr ⟨I, hIS, hJI⟩
  have hcard_nat : opt.card ≤ 2 * k * st.sol.card := by
    calc opt.card
        ≤ (st.sol.biUnion fun I ↦ tc I ∪ dc I).card := Finset.card_le_card hopt_sub
      _ ≤ ∑ I ∈ st.sol, (tc I ∪ dc I).card := Finset.card_biUnion_le
      _ ≤ ∑ _I ∈ st.sol, (2 * k) := by
          apply Finset.sum_le_sum
          intro I hIS
          have htc := htc_card I hIS
          rw [hMe] at htc; simp only [Finset.notMem_empty, ↓reduceIte] at htc
          have hdc := hdc_card I hIS
          have hrank : lengthRank Lall I ≤ k := (lengthRank_le I).trans hk
          have hpos : 1 ≤ lengthRank Lall I :=
            lengthRank_pos (hLall I (mem_intervalFinset.mp (hS_sub hIS)))
          have hunion := Finset.card_union_le (tc I) (dc I)
          omega
      _ = st.sol.card * (2 * k) := by simp
      _ = 2 * k * st.sol.card := mul_comm _ _
  rw [revokeUnitAlg_run_eq_sol, totalWeight_unitWeight, totalWeight_unitWeight]
  have hreal : (opt.card : ℝ) ≤ ((2 * k * st.sol.card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
  push_cast at hreal ⊢
  linarith

end Papers.arxiv_2502_10314

end
