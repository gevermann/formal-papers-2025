module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "On
   Repetitive Finite Automata with Translucent Words", arXiv:2507.15315,
   https://arxiv.org/abs/2507.15315, DOI: https://doi.org/10.4204/EPTCS.422.5. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15315.Defs
public import Papers.arxiv_2507_15315.EncodedRDFAwtw
public import Mathlib.Computability.DFA
public import Mathlib.Computability.Reduce

import Papers.arxiv_2507_15315.EncodedPCP
import Papers.arxiv_2507_15315.PCPReduction
import Cslib.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.PostCorrespondence.Undecidable
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Undecidable Decision Problems for `RDFAwtw`s

Formalizes Section 4 of František Mráz and Friedrich Otto,
*On Repetitive Finite Automata with Translucent Words* (`arXiv:2507.15315`), proving undecidability
via primitive recursive many-one reductions from Post's Correspondence Problem over `Bool`
(`Cslib.PostCorrespondence.not_computablePred_solvable_bool`):

* `Papers.arxiv_2507_15315.thmUndec`: Theorem `ThmUndec` (`main.tex:824-826`),
  undecidability of the emptiness problem for `RDFAwtw`s.
* `Papers.arxiv_2507_15315.corUndec2`: Corollary `CorUndec2` (`main.tex:899-901`),
  undecidability of the finiteness problem for `RDFAwtw`s.
* `Papers.arxiv_2507_15315.corUndec3`: Corollary `CorUndec3` (`main.tex:906-908`),
  undecidability of the inclusion and equivalence problems for `RDFAwtw`s.
* `Papers.arxiv_2507_15315.corUndec4`: Corollary `CorUndec4` (`main.tex:932-934`),
  undecidability of the regularity problem for `RDFAwtw`s.
* `Papers.arxiv_2507_15315.corUndec5`: Corollary `CorUndec5` (`main.tex:945-947`),
  undecidability of the boundedness problem for `RDFAwtw`s.
-/

public section

namespace Papers.arxiv_2507_15315

open Cslib.PostCorrespondence
open scoped Computability

/-! ### Decision problems on valid finite `RDFAwtw` descriptions -/

/-- The emptiness problem for `RDFAwtw`s: `L(M) = ∅`. -/
def IsEmptyRDFAwtw (M : FinRDFAwtw) : Prop :=
  M.language = 0

/-- The finiteness problem for `RDFAwtw`s: `L(M)` is finite. -/
def IsFiniteRDFAwtw (M : FinRDFAwtw) : Prop :=
  (M.language : Set (List (Fin M.raw.numLetters))).Finite

/-- The inclusion problem for `RDFAwtw`s over a common alphabet: `L(M₁) ⊆ L(M₂)`. -/
def IsSubsetRDFAwtw (p : FinRDFAwtwPair) : Prop :=
  p.fst.langNat ≤ p.snd.langNat

/-- The equivalence problem for `RDFAwtw`s over a common alphabet: `L(M₁) = L(M₂)`. -/
def IsEquivRDFAwtw (p : FinRDFAwtwPair) : Prop :=
  p.fst.langNat = p.snd.langNat

/-- The regularity problem for `RDFAwtw`s: `L(M)` is regular. -/
def IsRegularRDFAwtw (M : FinRDFAwtw) : Prop :=
  M.language.IsRegular

/-- The boundedness problem for `RDFAwtw`s: `L(M)` is bounded (`main.tex:936-940`). -/
def IsBoundedRDFAwtw (M : FinRDFAwtw) : Prop :=
  IsBoundedLanguage M.language

theorem isEmptyRDFAwtw_iff (M : FinRDFAwtw) : IsEmptyRDFAwtw M ↔ M.language = 0 := Iff.rfl

theorem isFiniteRDFAwtw_iff (M : FinRDFAwtw) :
    IsFiniteRDFAwtw M ↔ (M.language : Set (List (Fin M.raw.numLetters))).Finite := Iff.rfl

theorem isSubsetRDFAwtw_iff (p : FinRDFAwtwPair) :
    IsSubsetRDFAwtw p ↔ p.fst.langNat ≤ p.snd.langNat := Iff.rfl

theorem isEquivRDFAwtw_iff (p : FinRDFAwtwPair) :
    IsEquivRDFAwtw p ↔ p.fst.langNat = p.snd.langNat := Iff.rfl

theorem isRegularRDFAwtw_iff (M : FinRDFAwtw) :
    IsRegularRDFAwtw M ↔ M.language.IsRegular := Iff.rfl

theorem isBoundedRDFAwtw_iff (M : FinRDFAwtw) :
    IsBoundedRDFAwtw M ↔ IsBoundedLanguage M.language := Iff.rfl

/-! ### Emptiness, finiteness, inclusion, and equivalence (`ThmUndec`, `CorUndec2`, `CorUndec3`) -/

private theorem pcpToFinRDFAwtw_empty_iff (P : List (Domino Bool)) :
    IsEmptyRDFAwtw (pcpToFinRDFAwtw P) ↔ ¬ Solvable P := by
  rw [isEmptyRDFAwtw_iff, solvable_iff_exists_indices]
  constructor
  · rintro h0 ⟨is, hne, hsol⟩
    have hw := pcp_solution_word_mem P hne hsol
    rw [h0] at hw
    exact Language.notMem_zero _ hw
  · intro hno
    ext w
    simp only [Language.notMem_zero, iff_false]
    intro hw
    obtain ⟨hne, _, _, hsol⟩ := pcpToFinRDFAwtw_sound P hw
    exact hno ⟨_, hne, hsol⟩

private theorem pcpToFinRDFAwtw_finite_iff (P : List (Domino Bool)) :
    IsFiniteRDFAwtw (pcpToFinRDFAwtw P) ↔ ¬ Solvable P := by
  rw [isFiniteRDFAwtw_iff]
  constructor
  · intro hfin hsol
    rcases (solvable_iff_exists_indices P).mp hsol with ⟨is, hne, heq⟩
    have hinf : ((pcpToFinRDFAwtw P).language :
        Set (List (Fin (pcpToFinRDFAwtw P).raw.numLetters))).Infinite := by
      let f : ℕ → List (Fin (pcpToFinRDFAwtw P).raw.numLetters) := fun k ↦
        let js := (List.replicate (k + 1) is).flatten
        encodeSigma (by rw [pcpToFinRDFAwtw_numLetters]) js ++
        encodePsi2 (by rw [pcpToFinRDFAwtw_numLetters]; omega) (tops (js.map P.get))
      refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
      · intro k₁ k₂ hfk
        have hlen := congrArg (fun l ↦ (projSigma P.length (l.map Fin.val)).length) hfk
        have hsig_f : ∀ k,
            (projSigma P.length ((f k).map Fin.val)).length = (k + 1) * is.length := by
          intro k
          have h2 : projSigma P.length
              ((encodePsi2 (n := (pcpToFinRDFAwtw P).raw.numLetters)
                (by rw [pcpToFinRDFAwtw_numLetters]; omega)
                (tops ((List.replicate (k + 1) is).flatten.map P.get))).map Fin.val) = [] :=
            projSigma_eq_nil_of_forall_lt_four fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
              exact encodePsi2_lt_four _ _ c hc
          have h1 : projSigma P.length ((f k).map Fin.val) =
              (List.replicate (k + 1) is).flatten := by
            dsimp only [f]
            rw [List.map_append, projSigma_append, h2, List.append_nil]
            exact projSigma_encodeSigma _ _
          rw [h1, ← (pcp_repeat_solution hne heq k).2.2]
        rw [hsig_f k₁, hsig_f k₂] at hlen
        have his_pos : 0 < is.length := List.length_pos_iff.mpr hne
        have := Nat.eq_of_mul_eq_mul_right his_pos hlen
        omega
      · intro k
        obtain ⟨hjne, hjsol, _⟩ := pcp_repeat_solution hne heq k
        exact pcp_solution_word_mem P hjne hjsol
    exact hinf hfin
  · intro hno
    have h0 : (pcpToFinRDFAwtw P).language = 0 := (pcpToFinRDFAwtw_empty_iff P).mpr hno
    rw [h0]
    exact Set.finite_empty

/-- **Theorem `ThmUndec`** (`main.tex:824-826`): the emptiness problem is undecidable for
`RDFAwtw`s. -/
theorem thmUndec : ¬ ComputablePred IsEmptyRDFAwtw := by
  intro hdec
  have hred : (Solvable : List (Domino Bool) → Prop) ≤₀ fun M ↦ ¬ IsEmptyRDFAwtw M :=
    ⟨pcpToFinRDFAwtw, primrec_pcpToFinRDFAwtw.to_comp, fun P ↦ by
      dsimp only
      rw [pcpToFinRDFAwtw_empty_iff, not_not]⟩
  exact not_computablePred_solvable_bool
    (ComputablePred.computable_of_manyOneReducible hred hdec.not)

/-- **Corollary `CorUndec2`** (`main.tex:899-901`): the finiteness problem is undecidable for
`RDFAwtw`s. -/
theorem corUndec2 : ¬ ComputablePred IsFiniteRDFAwtw := by
  intro hdec
  have hred : (Solvable : List (Domino Bool) → Prop) ≤₀ fun M ↦ ¬ IsFiniteRDFAwtw M :=
    ⟨pcpToFinRDFAwtw, primrec_pcpToFinRDFAwtw.to_comp, fun P ↦ by
      dsimp only
      rw [pcpToFinRDFAwtw_finite_iff, not_not]⟩
  exact not_computablePred_solvable_bool
    (ComputablePred.computable_of_manyOneReducible hred hdec.not)

/-- **Corollary `CorUndec3`** (`main.tex:906-908`): the inclusion problem and the equivalence
problem are undecidable for `RDFAwtw`s. -/
theorem corUndec3 : ¬ ComputablePred IsSubsetRDFAwtw ∧ ¬ ComputablePred IsEquivRDFAwtw := by
  let pairWithEmpty : FinRDFAwtw → FinRDFAwtwPair := fun M ↦
    ⟨M, FinRDFAwtw.empty M.raw.numLetters, rfl⟩
  have hprim : Primrec pairWithEmpty :=
    FinRDFAwtwPair.primrec_mk Primrec.id
      (primrec_finRDFAwtw_empty.comp (primrec_raw_numLetters.comp FinRDFAwtw.primrec_raw))
  have hsub_iff : ∀ M : FinRDFAwtw, IsEmptyRDFAwtw M ↔ IsSubsetRDFAwtw (pairWithEmpty M) := by
    intro M
    rw [isEmptyRDFAwtw_iff, isSubsetRDFAwtw_iff, ← M.langNat_eq_zero_iff]
    have hempty : (FinRDFAwtw.empty M.raw.numLetters).langNat = 0 :=
      (FinRDFAwtw.empty M.raw.numLetters).langNat_eq_zero_iff.mpr (FinRDFAwtw.empty_language _)
    dsimp only [pairWithEmpty]
    rw [hempty]
    exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (bot_le : (0 : Language ℕ) ≤ _)⟩
  have heq_iff : ∀ M : FinRDFAwtw, IsEmptyRDFAwtw M ↔ IsEquivRDFAwtw (pairWithEmpty M) := by
    intro M
    rw [isEmptyRDFAwtw_iff, isEquivRDFAwtw_iff, ← M.langNat_eq_zero_iff]
    have hempty : (FinRDFAwtw.empty M.raw.numLetters).langNat = 0 :=
      (FinRDFAwtw.empty M.raw.numLetters).langNat_eq_zero_iff.mpr (FinRDFAwtw.empty_language _)
    dsimp only [pairWithEmpty]
    rw [hempty]
  refine ⟨fun hdec ↦ thmUndec (ComputablePred.computable_of_manyOneReducible
      ⟨pairWithEmpty, hprim.to_comp, hsub_iff⟩ hdec),
    fun hdec ↦ thmUndec (ComputablePred.computable_of_manyOneReducible
      ⟨pairWithEmpty, hprim.to_comp, heq_iff⟩ hdec)⟩

/-! ### Corollary `CorUndec4`: undecidability of regularity (`main.tex:910-934`) -/

private theorem pcpToFinRDFAwtw_not_regular_of_nonempty_sol {P : List (Domino Bool)}
    {is : List (Fin P.length)} (hne : is ≠ [])
    (hsol : tops (is.map P.get) = bottoms (is.map P.get))
    (htop_ne : tops (is.map P.get) ≠ []) :
    ¬ (pcpToFinRDFAwtw P).language.IsRegular := by
  intro hreg
  let M := pcpToFinRDFAwtw P
  let uSig : List (Fin M.raw.numLetters) :=
    encodeSigma (by rw [pcpToFinRDFAwtw_numLetters]) is
  let vPsi : List (Fin M.raw.numLetters) :=
    encodePsi2 (by rw [pcpToFinRDFAwtw_numLetters]; omega) (tops (is.map P.get))
  have h1 : ∀ k, encodeSigma (n := M.raw.numLetters) (by rw [pcpToFinRDFAwtw_numLetters])
      (List.replicate k is).flatten = wordPow uSig k := by
    intro k
    induction k with
    | zero => rw [List.replicate_zero, List.flatten_nil, encodeSigma_nil, wordPow_zero]
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, encodeSigma_append, ih, wordPow_succ]
  have h2 : ∀ k, encodePsi2 (n := M.raw.numLetters) (by rw [pcpToFinRDFAwtw_numLetters]; omega)
      (tops ((List.replicate k is).flatten.map P.get)) = wordPow vPsi k := by
    intro k
    induction k with
    | zero =>
      rw [List.replicate_zero, List.flatten_nil, List.map_nil, show tops ([] : List (Domino Bool)) =
        [] from rfl, encodePsi2_nil, wordPow_zero]
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.map_append, tops_append,
        encodePsi2_append, ih, wordPow_succ]
  have hmem_pow : ∀ k : ℕ, wordPow uSig (k + 1) ++ wordPow vPsi (k + 1) ∈ M.language := by
    intro k
    obtain ⟨hjne, hjsol, _⟩ := pcp_repeat_solution hne hsol k
    have hw := pcp_solution_word_mem P hjne hjsol
    rwa [h1 (k + 1), h2 (k + 1)] at hw
  rcases hreg with ⟨Q, hQ, D, hD⟩
  obtain ⟨k₁, k₂, hne_k, heval⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (f := fun k : Fin (Fintype.card Q + 1) ↦ D.eval (wordPow uSig (k.1 + 1))) (by simp)
  have hmix : wordPow uSig (k₂.1 + 1) ++ wordPow vPsi (k₁.1 + 1) ∈ M.language := by
    rw [← hD, DFA.mem_accepts, DFA.eval, D.evalFrom_of_append]
    change D.evalFrom (D.eval (wordPow uSig (k₂.1 + 1))) (wordPow vPsi (k₁.1 + 1)) ∈ D.accept
    rw [← heval]
    have h1 := hmem_pow k₁.1
    rw [← hD, DFA.mem_accepts, DFA.eval, D.evalFrom_of_append] at h1
    exact h1
  obtain ⟨_, hunp, _, _⟩ := pcpToFinRDFAwtw_sound P hmix
  have hsig_u : ∀ k, projSigma P.length ((wordPow uSig k).map Fin.val) =
      (List.replicate k is).flatten := by
    intro k
    induction k with
    | zero =>
      rw [wordPow_zero, List.map_nil, projSigma_nil, List.replicate_zero, List.flatten_nil]
    | succ k ih =>
      rw [wordPow_succ, List.map_append, projSigma_append, ih, List.replicate_succ,
        List.flatten_cons]
      congr 1
      exact projSigma_encodeSigma _ _
  have hsig_v : ∀ k, projSigma P.length ((wordPow vPsi k).map Fin.val) = [] := by
    intro k
    refine projSigma_eq_nil_of_forall_lt_four fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    clear hx
    induction k with
    | zero => rw [wordPow_zero] at hc; cases hc
    | succ k ih =>
      rw [wordPow_succ] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact encodePsi2_lt_four _ _ c h1
      · exact ih h2
  have hunp_u : ∀ k, projUnprimed ((wordPow uSig k).map Fin.val) = [] := by
    intro k
    refine projUnprimed_eq_nil_of_forall_ge_two fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    clear hx
    induction k with
    | zero => rw [wordPow_zero] at hc; cases hc
    | succ k ih =>
      rw [wordPow_succ] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · have := encodeSigma_mem_ge_four _ is c h1; omega
      · exact ih h2
  have hunp_v : ∀ k, (projUnprimed ((wordPow vPsi k).map Fin.val)).length =
      k * (tops (is.map P.get)).length := by
    intro k
    induction k with
    | zero => rw [wordPow_zero, List.map_nil, projUnprimed_nil, List.length_nil, zero_mul]
    | succ k ih =>
      rw [wordPow_succ, List.map_append, projUnprimed_append, List.length_append, ih,
        projUnprimed_encodePsi2, Nat.succ_mul, Nat.add_comm]
  have htops_rep : ∀ k, (tops ((List.replicate k is).flatten.map P.get)).length =
      k * (tops (is.map P.get)).length := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.map_append, tops_append, List.length_append,
        ih, Nat.succ_mul, Nat.add_comm]
  have hlen := congrArg List.length hunp
  rw [List.map_append, projUnprimed_append, hunp_u, List.nil_append, hunp_v,
    projSigma_append, hsig_u, hsig_v, List.append_nil, htops_rep] at hlen
  have hpos : 0 < (tops (is.map P.get)).length := List.length_pos_iff.mpr htop_ne
  have heq_k : k₁.1 + 1 = k₂.1 + 1 := Nat.eq_of_mul_eq_mul_right hpos hlen
  exact hne_k (Fin.ext (by omega))

private theorem pcpToFinRDFAwtwReg_regular_iff (P : List (Domino Bool)) :
    IsRegularRDFAwtw (pcpToFinRDFAwtwReg P) ↔ ¬ Solvable P := by
  by_cases hemp : (P.any fun d ↦ d.top.isEmpty && d.bottom.isEmpty) = true
  · have hM : pcpToFinRDFAwtwReg P = pcpToFinRDFAwtw [⟨[false], [false]⟩] :=
      pcpToFinRDFAwtwReg_of_any hemp
    rw [hM, isRegularRDFAwtw_iff]
    have hsolP : Solvable P := by
      rcases List.any_eq_true.mp hemp with ⟨d, hdP, hd⟩
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hd
      exact ⟨[d], List.cons_ne_nil _ _, fun x hx ↦ (List.mem_singleton.mp hx) ▸ hdP, by
        simp [hd.1, hd.2]⟩
    have hnotreg : ¬ (pcpToFinRDFAwtw [⟨[false], [false]⟩]).language.IsRegular :=
      pcpToFinRDFAwtw_not_regular_of_nonempty_sol (is := [⟨0, by decide⟩]) (by decide)
        (by decide) (by decide)
    exact ⟨fun h ↦ absurd h hnotreg, fun h ↦ absurd hsolP h⟩
  · have hM : pcpToFinRDFAwtwReg P = pcpToFinRDFAwtw P :=
      pcpToFinRDFAwtwReg_of_not_any hemp
    rw [hM, isRegularRDFAwtw_iff]
    constructor
    · intro hreg hsol
      rcases (solvable_iff_exists_indices P).mp hsol with ⟨is, hne, heq⟩
      have htop_ne : tops (is.map P.get) ≠ [] := by
        cases is with
        | nil => exact absurd rfl hne
        | cons i t =>
          intro hnil
          have hnil' : (P.get i).top ++ tops (t.map P.get) = [] := by simpa [tops_cons] using hnil
          have htop0 : (P.get i).top = [] := (List.append_eq_nil_iff.mp hnil').1
          have hbot_nil : (P.get i).bottom ++ bottoms (t.map P.get) = [] := by
            have := heq.symm.trans hnil; simpa [bottoms_cons] using this
          have hbot0 : (P.get i).bottom = [] := (List.append_eq_nil_iff.mp hbot_nil).1
          apply hemp
          exact List.any_eq_true.mpr ⟨P.get i, List.get_mem P i,
            by simp only [Bool.and_eq_true, List.isEmpty_iff, htop0, hbot0, and_self]⟩
      exact pcpToFinRDFAwtw_not_regular_of_nonempty_sol hne heq htop_ne hreg
    · intro hno
      have h0 : (pcpToFinRDFAwtw P).language = 0 := (pcpToFinRDFAwtw_empty_iff P).mpr hno
      rw [h0]
      exact Cslib.Language.IsRegular.zero

/-- **Corollary `CorUndec4`** (`main.tex:932-934`): the regularity problem is undecidable for
`RDFAwtw`s. -/
theorem corUndec4 : ¬ ComputablePred IsRegularRDFAwtw := by
  intro hdec
  have hred : (Solvable : List (Domino Bool) → Prop) ≤₀ fun M ↦ ¬ IsRegularRDFAwtw M :=
    ⟨pcpToFinRDFAwtwReg, primrec_pcpToFinRDFAwtwReg.to_comp, fun P ↦ by
      dsimp only
      rw [pcpToFinRDFAwtwReg_regular_iff, not_not]⟩
  exact not_computablePred_solvable_bool
    (ComputablePred.computable_of_manyOneReducible hred hdec.not)

/-! ### Corollary `CorUndec5`: undecidability of boundedness (`main.tex:945-981`) -/

private theorem pcpToFinRDFAwtwBounded_sound (P : List (Domino Bool))
    {w : List (Fin (pcpToFinRDFAwtwBounded P).raw.numLetters)}
    (hw : w ∈ (pcpToFinRDFAwtwBounded P).language) : Solvable P := by
  let M := pcpToFinRDFAwtwBounded P
  let A := M.toRNFAwtw
  let B := pcpStride P
  let q3 := 3 + 2 * P.length * B
  have hrem3T : pcpRemTop P B q3 = [] := pcpRemTop_of_q3 P
  have hrem3B : pcpRemBot P B q3 = [] := pcpRemBot_of_q3 P
  have hsteps_inv : ∀ (t : ℕ) (q : Fin M.raw.numStates) (x : List (Fin M.raw.numLetters)),
      q.1 ≠ 0 → A.StepsN t (.state q x) .accept →
      projUnprimed (x.map Fin.val) =
        pcpRemTop P B q.1 ++ tops ((projSigma P.length (x.map Fin.val)).map P.get) ∧
      projPrimed (x.map Fin.val) =
        pcpRemBot P B q.1 ++ bottoms ((projSigma P.length (x.map Fin.val)).map P.get) := by
    intro t
    induction t with
    | zero => intro q x _ h; rw [RNFAwtw.stepsN_zero_iff] at h; cases h
    | succ t ih =>
      intro q x hq0 h
      rw [RNFAwtw.stepsN_succ_iff] at h
      rcases h with ⟨cfg, hstep, ht⟩
      cases hstep with
      | @read _ q' _ u v c hx hu hq' =>
        subst hx
        have hq_lt : q.1 < q3 + 1 := q.2
        have hc_lt : c.1 < P.length + 6 := c.2
        have htau_eq : M.raw.tau.getD q.1 [] = pcpBoundedTauRow P B q.1 :=
          pcpToFinRDFAwtwBounded_tau_getD P hq_lt
        have hdelta_eq : (M.raw.delta.getD q.1 []).getD c.1 none =
            pcpBoundedDeltaCell P B q.1 c.1 :=
          pcpToFinRDFAwtwBounded_delta_getD P hq_lt hc_lt
        have hcell : pcpBoundedDeltaCell P B q.1 c.1 = some q'.1 := by
          rw [M.toRNFAwtw_delta, hdelta_eq] at hq'
          cases hcd : pcpBoundedDeltaCell P B q.1 c.1 with
          | none => rw [hcd] at hq'; exact hq'.elim
          | some r => rw [hcd] at hq'; exact congrArg some hq'.symm
        by_cases hq_q3 : q.1 = q3 ∨ (q.1 = 2 ∧ P.length + 4 ≤ c.1)
        · have hc_ge : P.length + 4 ≤ c.1 := by
            rcases hq_q3 with h | ⟨_, hc⟩
            · by_contra hlt
              rw [h, pcpBoundedDeltaCell_q3_lt P B (by omega)] at hcell
              cases hcell
            · exact hc
          have hq'3 : q'.1 = q3 := by
            rcases hq_q3 with h | ⟨h2, _⟩
            · rw [h, pcpBoundedDeltaCell_q3_ge P B hc_ge] at hcell
              exact (Option.some.inj hcell).symm
            · rw [h2, pcpBoundedDeltaCell_two_ge P B hc_ge] at hcell
              exact (Option.some.inj hcell).symm
          have htau0 : pcpBoundedTauRow P B q.1 = [] := by
            rcases hq_q3 with h | ⟨h2, _⟩
            · exact pcpBoundedTauRow_of_ge P B (by omega)
            · rw [h2, pcpBoundedTauRow_of_pos_lt P B (by omega) (by omega),
                pcpTauRow_of_pos_lt_three P B (by omega) (by omega)]
          have hu0 : u = [] := by
            rcases Language.mem_kstar.mp hu with ⟨S, rfl, hS⟩
            cases S with
            | nil => rfl
            | cons y _ =>
              have hy : y.map Fin.val ∈ M.raw.tau.getD q.1 [] := hS y List.mem_cons_self
              rw [htau_eq, htau0] at hy; cases hy
          subst hu0
          obtain ⟨ihT, ihB⟩ := ih q' ([] ++ v) (by omega) ht
          have hremqT : pcpRemTop P B q.1 = [] := by
            rcases hq_q3 with h | ⟨h2, _⟩
            · rw [h]; exact hrem3T
            · rw [h2]; exact pcpRemTop_of_lt_three P B (by omega)
          have hremqB : pcpRemBot P B q.1 = [] := by
            rcases hq_q3 with h | ⟨h2, _⟩
            · rw [h]; exact hrem3B
            · rw [h2]; exact pcpRemBot_of_lt_three P B (by omega)
          rw [List.nil_append, hq'3, hrem3T, List.nil_append] at ihT
          rw [List.nil_append, hq'3, hrem3B, List.nil_append] at ihB
          have hc_unp : projUnprimed (c.1 :: v.map Fin.val) = projUnprimed (v.map Fin.val) := by
            match hcv : c.1 with | 0 | 1 => omega | _ + 2 => rfl
          have hc_prm : projPrimed (c.1 :: v.map Fin.val) = projPrimed (v.map Fin.val) := by
            match hcv : c.1 with | 0 | 1 | 2 | 3 => omega | _ + 4 => rfl
          have hc_sig : projSigma P.length (c.1 :: v.map Fin.val) =
              projSigma P.length (v.map Fin.val) :=
            projSigma_cons_of_not_mem _ (by omega)
          rw [List.nil_append, List.map_cons, hc_unp, hc_prm, hc_sig, hremqT, hremqB,
            List.nil_append]
          exact ⟨ihT, ihB⟩
        · have hq_lt_q3 : q.1 < 3 + 2 * P.length * B := by
            have : q.1 ≠ q3 := fun h ↦ hq_q3 (Or.inl h)
            omega
          have hc_lt_base : c.1 < P.length + 4 := by
            by_contra hge
            have hge' : P.length + 4 ≤ c.1 := by omega
            have hne2 : q.1 ≠ 2 := fun h2 ↦ hq_q3 (Or.inr ⟨h2, hge'⟩)
            rw [pcpBoundedDeltaCell_other_ge P B hne2 (by omega) hge'] at hcell
            cases hcell
          have hcell_base : pcpDeltaCell P B q.1 c.1 = some q'.1 := by
            by_cases h2 : q.1 = 2
            · rw [h2, pcpBoundedDeltaCell_two_lt P B hc_lt_base] at hcell
              rwa [h2]
            · rwa [pcpBoundedDeltaCell_other_lt P B h2 (by omega) hc_lt_base] at hcell
          have htau_base : pcpBoundedTauRow P B q.1 = pcpTauRow P B q.1 :=
            pcpBoundedTauRow_of_pos_lt P B hq0 hq_lt_q3
          obtain ⟨ihT, ihB⟩ := ih q' (u ++ v) (pcpDeltaCell_ne_zero hcell_base) ht
          have hu' : u ∈ (langOfNatList M.raw.numLetters (pcpTauRow P B q.1))∗ := by
            rwa [toRNFAwtw_tau_eq_langOfNatList, htau_eq, htau_base] at hu
          exact pcp_core_read_step_sound hq0 hu' hcell_base ihT ihB
      | rejectRead _ _ _ _ =>
        cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨t, ht⟩)
      | acceptSentinel hx_ks hacc =>
        have hq_lt : q.1 < q3 + 1 := q.2
        have hsent_eq : M.raw.sentinel.getD q.1 .reject = pcpBoundedSentinelCell q3 q.1 :=
          pcpToFinRDFAwtwBounded_sentinel_getD P hq_lt
        have hqq3 : q.1 = q3 := by
          rw [M.toRNFAwtw_sentinel, hsent_eq] at hacc
          by_cases h2 : q.1 = 2
          · rw [h2, pcpBoundedSentinelCell_two] at hacc; cases hacc
          · by_cases h3 : q.1 = q3
            · exact h3
            · rw [pcpBoundedSentinelCell_other hq0 h2 h3] at hacc; cases hacc
        have htau0 : M.raw.tau.getD q.1 [] = [] := by
          rw [pcpToFinRDFAwtwBounded_tau_getD P hq_lt, hqq3,
            pcpBoundedTauRow_of_ge P B le_rfl]
        have hx0 : x = [] := by
          rcases Language.mem_kstar.mp hx_ks with ⟨S, rfl, hS⟩
          cases S with
          | nil => rfl
          | cons y _ =>
            have hy : y.map Fin.val ∈ M.raw.tau.getD q.1 [] := hS y List.mem_cons_self
            rw [htau0] at hy; cases hy
        subst hx0
        rw [hqq3, hrem3T, hrem3B, List.map_nil, projUnprimed_nil, projPrimed_nil, projSigma_nil,
          List.map_nil, show tops ([] : List (Domino Bool)) = [] from rfl,
          show bottoms ([] : List (Domino Bool)) = [] from rfl, List.nil_append]
        exact ⟨rfl, rfl⟩
      | rejectSentinel _ _ =>
        cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨t, ht⟩)
      | @gotoSentinel _ q' _ _ hx_ks hgoto hq' =>
        have hq_lt : q.1 < q3 + 1 := q.2
        have hsent_eq : M.raw.sentinel.getD q.1 .reject = pcpBoundedSentinelCell q3 q.1 :=
          pcpToFinRDFAwtwBounded_sentinel_getD P hq_lt
        have hq2 : q.1 = 2 ∧ q'.1 = q3 := by
          rw [M.toRNFAwtw_sentinel, hsent_eq] at hgoto
          by_cases h2 : q.1 = 2
          · rw [h2, pcpBoundedSentinelCell_two] at hgoto
            cases hgoto; exact ⟨h2, hq'⟩
          · by_cases h3 : q.1 = q3
            · rw [h3, pcpBoundedSentinelCell_q3 (by omega) (by omega)] at hgoto; cases hgoto
            · rw [pcpBoundedSentinelCell_other hq0 h2 h3] at hgoto; cases hgoto
        have htau0 : M.raw.tau.getD q.1 [] = [] := by
          rw [pcpToFinRDFAwtwBounded_tau_getD P hq_lt, hq2.1,
            pcpBoundedTauRow_of_pos_lt P B (by omega) (by omega),
            pcpTauRow_of_pos_lt_three P B (by omega) (by omega)]
        have hx0 : x = [] := by
          rcases Language.mem_kstar.mp hx_ks with ⟨S, rfl, hS⟩
          cases S with
          | nil => rfl
          | cons y _ =>
            have hy : y.map Fin.val ∈ M.raw.tau.getD q.1 [] := hS y List.mem_cons_self
            rw [htau0] at hy; cases hy
        subst hx0
        rw [hq2.1, pcpRemTop_of_lt_three P B (by omega), pcpRemBot_of_lt_three P B (by omega),
          List.map_nil, projUnprimed_nil, projPrimed_nil, projSigma_nil, List.map_nil,
          show tops ([] : List (Domino Bool)) = [] from rfl,
          show bottoms ([] : List (Domino Bool)) = [] from rfl, List.nil_append]
        exact ⟨rfl, rfl⟩
  rw [FinRDFAwtw.mem_language_iff] at hw
  rcases (RNFAwtw.mem_language_iff A).mp hw with ⟨q₀, hq₀, hst⟩
  have hq₀0 : q₀.1 = 0 := congrArg Fin.val hq₀
  rw [RNFAwtw.steps_iff_exists_stepsN] at hst
  rcases hst with ⟨t, ht⟩
  cases t with
  | zero => rw [RNFAwtw.stepsN_zero_iff] at ht; cases ht
  | succ t₁ =>
    rw [RNFAwtw.stepsN_succ_iff] at ht
    rcases ht with ⟨cfg₁, hs₁, ht₁⟩
    cases hs₁ with
    | @read _ _ _ _ _ c _ _ hq' =>
      have hc_lt : c.1 < P.length + 6 := c.2
      rw [M.toRNFAwtw_delta, pcpToFinRDFAwtwBounded_delta_getD P (by omega) hc_lt, hq₀0] at hq'
      by_cases hc4 : c.1 < P.length + 4
      · rw [pcpBoundedDeltaCell_other_lt P _ (by omega) (by omega) hc4,
          pcpDeltaCell_zero] at hq'
        exact hq'.elim
      · rw [pcpBoundedDeltaCell_other_ge P _ (by omega) (by omega) (by omega)] at hq'
        exact hq'.elim
    | rejectRead _ _ _ _ =>
      cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨t₁, ht₁⟩)
    | acceptSentinel _ hacc =>
      rw [M.toRNFAwtw_sentinel, pcpToFinRDFAwtwBounded_sentinel_getD P (by omega), hq₀0,
        pcpBoundedSentinelCell_zero] at hacc
      cases hacc
    | rejectSentinel _ _ =>
      cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨t₁, ht₁⟩)
    | @gotoSentinel _ q₁ _ _ hw_ks hgoto hq₁ =>
      have hq₁1 : q₁.1 = 1 := by
        rw [M.toRNFAwtw_sentinel, pcpToFinRDFAwtwBounded_sentinel_getD P (by omega), hq₀0,
          pcpBoundedSentinelCell_zero] at hgoto
        cases hgoto; exact hq₁
      have hproj_eq : projUnprimed (w.map Fin.val) = projPrimed (w.map Fin.val) := by
        have htau0 : M.raw.tau.getD q₀.1 [] = pcpBoundedTauRow P B 0 := by
          rw [pcpToFinRDFAwtwBounded_tau_getD P (by omega), hq₀0]
        refine projUnprimed_eq_projPrimed_of_kstar (L := pcpBoundedTauRow P B 0) ?_ ?_
        · intro g hg
          rw [pcpBoundedTauRow_zero, pcpTauRow_zero] at hg
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
            List.mem_range] at hg
          rcases hg with ((rfl | rfl) | ⟨r, _, rfl⟩) | (rfl | rfl)
          · rfl
          · rfl
          · rw [Nat.add_comm 4 r]; rfl
          · rfl
          · rfl
        · rwa [toRNFAwtw_tau_eq_langOfNatList, htau0] at hw_ks
      obtain ⟨hT, hB_inv⟩ := hsteps_inv t₁ q₁ w (by omega) ht₁
      rw [hq₁1, pcpRemTop_of_lt_three P B (by omega), List.nil_append] at hT
      rw [hq₁1, pcpRemBot_of_lt_three P B (by omega), List.nil_append] at hB_inv
      have hsig_ne : projSigma P.length (w.map Fin.val) ≠ [] := by
        cases t₁ with
        | zero => rw [RNFAwtw.stepsN_zero_iff] at ht₁; cases ht₁
        | succ t₂ =>
          rw [RNFAwtw.stepsN_succ_iff] at ht₁
          rcases ht₁ with ⟨cfg₂, hs₂, ht₂⟩
          cases hs₂ with
          | @read _ _ _ u v c hw_eq hu hq₂ =>
            have hc_lt : c.1 < P.length + 6 := c.2
            have htau1 : M.raw.tau.getD q₁.1 [] = [] := by
              rw [pcpToFinRDFAwtwBounded_tau_getD P (by omega), hq₁1,
                pcpBoundedTauRow_of_pos_lt P _ (by omega) (by omega),
                pcpTauRow_of_pos_lt_three P _ (by omega) (by omega)]
            have hu0 : u = [] := by
              rcases Language.mem_kstar.mp hu with ⟨S, rfl, hS⟩
              cases S with
              | nil => rfl
              | cons y _ =>
                have hy : y.map Fin.val ∈ M.raw.tau.getD q₁.1 [] := hS y List.mem_cons_self
                rw [htau1] at hy; cases hy
            subst hu0
            have h4 : 4 ≤ c.1 ∧ c.1 - 4 < P.length := by
              rw [M.toRNFAwtw_delta, pcpToFinRDFAwtwBounded_delta_getD P (by omega) hc_lt,
                hq₁1] at hq₂
              by_cases hc4 : c.1 < P.length + 4
              · rw [pcpBoundedDeltaCell_other_lt P _ (by omega) (by omega) hc4] at hq₂
                by_contra hnot
                rw [pcpDeltaCell_of_pos_lt_three_none P _ (by omega) (by omega) hnot] at hq₂
                exact hq₂.elim
              · rw [pcpBoundedDeltaCell_other_ge P _ (by omega) (by omega) (by omega)] at hq₂
                exact hq₂.elim
            rw [hw_eq, List.nil_append, List.map_cons, projSigma_cons_of_mem _ h4]
            exact List.cons_ne_nil _ _
          | rejectRead _ _ _ _ =>
            cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨t₂, ht₂⟩)
          | acceptSentinel _ hacc =>
            rw [M.toRNFAwtw_sentinel, pcpToFinRDFAwtwBounded_sentinel_getD P (by omega), hq₁1,
              pcpBoundedSentinelCell_other (by omega) (by omega) (by omega)] at hacc
            cases hacc
          | rejectSentinel _ _ =>
            cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨t₂, ht₂⟩)
          | gotoSentinel _ hgoto _ =>
            rw [M.toRNFAwtw_sentinel, pcpToFinRDFAwtwBounded_sentinel_getD P (by omega), hq₁1,
              pcpBoundedSentinelCell_other (by omega) (by omega) (by omega)] at hgoto
            cases hgoto
      exact (solvable_iff_exists_indices P).mpr
        ⟨projSigma P.length (w.map Fin.val), hsig_ne, hT.symm.trans (hproj_eq.trans hB_inv)⟩

/-- Lift a read-only run of `A_P` (from `q₁` to `q₂ []`) into `A'_P` with an arbitrary `{c, d}*`
suffix appended on the right (`main.tex:975-977`). -/
private theorem pcpToFinRDFAwtwBounded_mem_of_solution (P : List (Domino Bool))
    {is : List (Fin P.length)} (hne : is ≠ [])
    (hsol : tops (is.map P.get) = bottoms (is.map P.get)) :
    let M := pcpToFinRDFAwtwBounded P
    let u₀ : List (Fin M.raw.numLetters) :=
      encodeSigma (by rw [pcpToFinRDFAwtwBounded_numLetters]; omega) is ++
      encodePsi2 (by rw [pcpToFinRDFAwtwBounded_numLetters]; omega) (tops (is.map P.get))
    ∀ (z : List Bool),
      u₀ ++ z.map (fun b ↦ ⟨if b then P.length + 5 else P.length + 4,
        by rw [pcpToFinRDFAwtwBounded_numLetters]; split_ifs <;> omega⟩) ∈
          M.language := by
  intro M u₀ z
  let M0 := pcpToFinRDFAwtw P
  let A0 := M0.toRNFAwtw
  let A := M.toRNFAwtw
  let q3 := 3 + 2 * P.length * pcpStride P
  let liftQ : Fin M0.raw.numStates → Fin M.raw.numStates := fun q ↦ ⟨q.1, by
    have hq : q.1 < 3 + 2 * P.length * pcpStride P := q.2
    rw [pcpToFinRDFAwtwBounded_numStates]; omega⟩
  let liftC : Fin M0.raw.numLetters → Fin M.raw.numLetters := fun c ↦ ⟨c.1, by
    have hc : c.1 < P.length + 4 := c.2
    rw [pcpToFinRDFAwtwBounded_numLetters]; omega⟩
  let cd : List (Fin M.raw.numLetters) :=
    z.map fun b ↦ ⟨if b then P.length + 5 else P.length + 4,
      by rw [pcpToFinRDFAwtwBounded_numLetters]; cases b <;> simp⟩
  have hstep_lift : ∀ {q₁ q₂ : Fin M0.raw.numStates} {x₁ x₂ : List (Fin M0.raw.numLetters)},
      q₁.1 ≠ 0 → A0.Step (.state q₁ x₁) (.state q₂ x₂) →
      A.Step (.state (liftQ q₁) (x₁.map liftC ++ cd)) (.state (liftQ q₂) (x₂.map liftC ++ cd)) := by
    intro q₁ q₂ x₁ x₂ hq₁0 hst
    cases hst with
    | @read _ _ _ u v c hx hu hq₂ =>
      have hq₁_lt : q₁.1 < 3 + 2 * P.length * pcpStride P := q₁.2
      have hc_lt : c.1 < P.length + 4 := c.2
      have hu_lift : u.map liftC ∈ (A.tau (liftQ q₁))∗ := by
        have htau : M.raw.tau.getD (liftQ q₁).1 [] = M0.raw.tau.getD q₁.1 [] := by
          dsimp only [liftQ]
          rw [pcpToFinRDFAwtwBounded_tau_getD P (by omega),
            pcpBoundedTauRow_of_pos_lt P _ hq₁0 hq₁_lt, pcpToFinRDFAwtw_tau_getD P hq₁_lt]
        rcases Language.mem_kstar.mp hu with ⟨S, rfl, hS⟩
        rw [List.map_flatten, Language.mem_kstar]
        refine ⟨S.map (List.map liftC), rfl, ?_⟩
        intro y hy
        rcases List.mem_map.mp hy with ⟨y₀, hy₀, rfl⟩
        change (y₀.map liftC).map Fin.val ∈ M.raw.tau.getD (liftQ q₁).1 []
        rw [htau, List.map_map]
        exact hS y₀ hy₀
      have hq₂_lift : liftQ q₂ ∈ A.delta (liftQ q₁) (liftC c) := by
        have hdelta : (M.raw.delta.getD (liftQ q₁).1 []).getD (liftC c).1 none =
            (M0.raw.delta.getD q₁.1 []).getD c.1 none := by
          dsimp only [liftQ, liftC]
          rw [pcpToFinRDFAwtwBounded_delta_getD P (by omega) (by omega),
            pcpToFinRDFAwtw_delta_getD P hq₁_lt hc_lt]
          by_cases h2 : q₁.1 = 2
          · rw [h2, pcpBoundedDeltaCell_two_lt P _ hc_lt]
          · exact pcpBoundedDeltaCell_other_lt P _ h2 (by omega) hc_lt
        rw [M0.toRNFAwtw_delta] at hq₂
        rw [M.toRNFAwtw_delta, hdelta]
        cases hcd : (M0.raw.delta.getD q₁.1 []).getD c.1 none with
        | none => rw [hcd] at hq₂; exact hq₂.elim
        | some r => rw [hcd] at hq₂; exact hq₂
      have hw : x₁.map liftC ++ cd = u.map liftC ++ liftC c :: (v.map liftC ++ cd) := by
        rw [hx, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
      have hres : u.map liftC ++ (v.map liftC ++ cd) = (u ++ v).map liftC ++ cd := by
        rw [List.map_append, List.append_assoc]
      rw [← hres]
      exact RNFAwtw.Step.read hw hu_lift hq₂_lift
    | gotoSentinel _ hgoto _ =>
      have hq₁_lt : q₁.1 < 3 + 2 * P.length * pcpStride P := q₁.2
      rw [M0.toRNFAwtw_sentinel, pcpToFinRDFAwtw_sentinel_getD P hq₁_lt] at hgoto
      by_cases h2 : q₁.1 = 2
      · rw [h2, pcpSentinelCell_two] at hgoto; cases hgoto
      · rw [pcpSentinelCell_other hq₁0 h2] at hgoto; cases hgoto
  have hsteps_lift :
      ∀ (t : ℕ) (q₁ q₂ : Fin M0.raw.numStates) (x₁ x₂ : List (Fin M0.raw.numLetters)),
        q₁.1 ≠ 0 → A0.StepsN t (.state q₁ x₁) (.state q₂ x₂) →
        A.Steps (.state (liftQ q₁) (x₁.map liftC ++ cd))
          (.state (liftQ q₂) (x₂.map liftC ++ cd)) := by
    intro t
    induction t with
    | zero =>
      intro q₁ q₂ x₁ x₂ _ h
      rw [RNFAwtw.stepsN_zero_iff] at h; cases h; exact A.steps_refl _
    | succ t ih =>
      intro q₁ q₂ x₁ x₂ hq₁0 h
      rw [RNFAwtw.stepsN_succ_iff] at h
      rcases h with ⟨cfg, hst, ht⟩
      cases cfg with
      | accept =>
        cases (A0.steps_from_accept_iff).mp ((A0.steps_iff_exists_stepsN).mpr ⟨t, ht⟩)
      | reject =>
        cases (A0.steps_from_reject_iff).mp ((A0.steps_iff_exists_stepsN).mpr ⟨t, ht⟩)
      | state q' x' =>
        have hq'0 : q'.1 ≠ 0 := by
          cases hst with
          | @read _ _ _ _ _ c _ _ hq' =>
            have hq₁_lt : q₁.1 < 3 + 2 * P.length * pcpStride P := q₁.2
            have hc_lt : c.1 < P.length + 4 := c.2
            rw [M0.toRNFAwtw_delta, pcpToFinRDFAwtw_delta_getD P hq₁_lt hc_lt] at hq'
            cases hcd : pcpDeltaCell P (pcpStride P) q₁.1 c.1 with
            | none => rw [hcd] at hq'; exact hq'.elim
            | some r =>
              rw [hcd] at hq'
              have hr : q'.1 = r := hq'
              rw [hr]
              exact pcpDeltaCell_ne_zero hcd
          | gotoSentinel _ hgoto _ =>
            have hq₁_lt : q₁.1 < 3 + 2 * P.length * pcpStride P := q₁.2
            rw [M0.toRNFAwtw_sentinel, pcpToFinRDFAwtw_sentinel_getD P hq₁_lt] at hgoto
            by_cases h2 : q₁.1 = 2
            · rw [h2, pcpSentinelCell_two] at hgoto; cases hgoto
            · rw [pcpSentinelCell_other hq₁0 h2] at hgoto; cases hgoto
        exact A.steps_head (hstep_lift hq₁0 hst) (ih q' q₂ x' x₂ hq'0 ht)
  let w₀ : List (Fin M0.raw.numLetters) :=
    encodeSigma (by rw [pcpToFinRDFAwtw_numLetters]) is ++
    encodePsi2 (by rw [pcpToFinRDFAwtw_numLetters]; omega) (tops (is.map P.get))
  have hw₀_map : w₀.map liftC = u₀ := by
    dsimp only [w₀, u₀]
    rw [List.map_append, encodeSigma_map_lift _ _ liftC (fun _ ↦ rfl),
      encodePsi2_map_lift _ _ liftC (fun _ ↦ rfl)]
  have hrun0 := pcp_run_solution_to_q2 P hne hsol
  rw [RNFAwtw.steps_iff_exists_stepsN] at hrun0
  rcases hrun0 with ⟨t₀, ht₀⟩
  have hrun_q2 : A.Steps
      (.state ⟨1, by rw [pcpToFinRDFAwtwBounded_numStates]; omega⟩ (u₀ ++ cd))
      (.state ⟨2, by rw [pcpToFinRDFAwtwBounded_numStates]; omega⟩ cd) := by
    have h := hsteps_lift t₀ ⟨1, by rw [pcpToFinRDFAwtw_numStates]; omega⟩
      ⟨2, by rw [pcpToFinRDFAwtw_numStates]; omega⟩ w₀ [] (show (1 : ℕ) ≠ 0 by decide) ht₀
    simpa only [hw₀_map, List.map_nil, List.nil_append, liftQ] using h
  have hq3_drain : ∀ (zs : List Bool),
      A.Steps (.state ⟨q3, by rw [pcpToFinRDFAwtwBounded_numStates]; omega⟩
        (zs.map fun b ↦ ⟨if b then P.length + 5 else P.length + 4,
          by rw [pcpToFinRDFAwtwBounded_numLetters]; cases b <;> simp⟩))
        .accept := by
    intro zs
    induction zs with
    | nil =>
      refine A.steps_single (RNFAwtw.Step.acceptSentinel (Language.nil_mem_kstar _) ?_)
      rw [M.toRNFAwtw_sentinel, pcpToFinRDFAwtwBounded_sentinel_getD P (by dsimp only; omega),
        pcpBoundedSentinelCell_q3 (by omega) (by omega)]
    | cons b zs' ih =>
      let ch : Fin M.raw.numLetters := ⟨if b then P.length + 5 else P.length + 4,
        by rw [pcpToFinRDFAwtwBounded_numLetters]; split_ifs <;> omega⟩
      have hmem : (⟨q3, by rw [pcpToFinRDFAwtwBounded_numStates]; omega⟩ :
          Fin M.raw.numStates) ∈ A.delta
          ⟨q3, by rw [pcpToFinRDFAwtwBounded_numStates]; omega⟩ ch := by
        have hch_lt : ch.1 < P.length + 6 := ch.2
        have hch_ge : P.length + 4 ≤ ch.1 := by dsimp only [ch]; split_ifs <;> omega
        rw [M.toRNFAwtw_delta,
          pcpToFinRDFAwtwBounded_delta_getD P (by dsimp only; omega) hch_lt,
          pcpBoundedDeltaCell_q3_ge P _ hch_ge]
        rfl
      exact A.steps_head (RNFAwtw.Step.read (u := []) rfl (Language.nil_mem_kstar _) hmem) ih
  have hq2_acc :
      A.Steps (.state ⟨2, by rw [pcpToFinRDFAwtwBounded_numStates]; omega⟩ cd)
        .accept := by
    cases z with
    | nil =>
      have hgoto :
          A.Step (.state ⟨2, by rw [pcpToFinRDFAwtwBounded_numStates]; omega⟩ [])
            (.state ⟨q3, by rw [pcpToFinRDFAwtwBounded_numStates]; omega⟩ []) := by
        refine RNFAwtw.Step.gotoSentinel (S := { q₂ | q₂.1 = q3 }) (Language.nil_mem_kstar _) ?_ rfl
        rw [M.toRNFAwtw_sentinel, pcpToFinRDFAwtwBounded_sentinel_getD P (by dsimp only; omega),
          pcpBoundedSentinelCell_two]
      exact A.steps_head hgoto (hq3_drain [])
    | cons b z' =>
      let ch : Fin M.raw.numLetters := ⟨if b then P.length + 5 else P.length + 4,
        by rw [pcpToFinRDFAwtwBounded_numLetters]; split_ifs <;> omega⟩
      have hmem : (⟨q3, by rw [pcpToFinRDFAwtwBounded_numStates]; omega⟩ :
          Fin M.raw.numStates) ∈ A.delta
          ⟨2, by rw [pcpToFinRDFAwtwBounded_numStates]; omega⟩ ch := by
        have hch_lt : ch.1 < P.length + 6 := ch.2
        have hch_ge : P.length + 4 ≤ ch.1 := by dsimp only [ch]; split_ifs <;> omega
        rw [M.toRNFAwtw_delta,
          pcpToFinRDFAwtwBounded_delta_getD P (by dsimp only; omega) hch_lt,
          pcpBoundedDeltaCell_two_ge P _ hch_ge]
        rfl
      exact A.steps_head (RNFAwtw.Step.read (u := []) rfl (Language.nil_mem_kstar _) hmem)
        (hq3_drain z')
  have htau0 : M.raw.tau.getD 0 [] =
      ([[0, 2], [1, 3]] ++ (List.range P.length).map fun r ↦ [4 + r]) ++
        [[P.length + 4], [P.length + 5]] := by
    rw [pcpToFinRDFAwtwBounded_tau_getD P (by omega), pcpBoundedTauRow_zero, pcpTauRow_zero]
  have hu₀_cd_ks : u₀ ++ cd ∈ (A.tau ⟨0, M.valid.1⟩)∗ := by
    have hsig : ∀ js : List (Fin P.length), encodeSigma (n := M.raw.numLetters)
        (by rw [pcpToFinRDFAwtwBounded_numLetters]; omega) js ∈
          (A.tau ⟨0, M.valid.1⟩)∗ := by
      intro js
      induction js with
      | nil => exact Language.nil_mem_kstar _
      | cons i t ih =>
        have hi_mem : [⟨4 + i.1, by rw [pcpToFinRDFAwtwBounded_numLetters]; omega⟩] ∈
            A.tau ⟨0, M.valid.1⟩ := by
          change [4 + i.1] ∈ M.raw.tau.getD 0 []
          rw [htau0]; simp only [List.mem_append, List.mem_map, List.mem_range]
          exact Or.inl (Or.inr ⟨i.1, i.2, rfl⟩)
        exact append_mem_kstar (mem_kstar_of_mem hi_mem) ih
    have hpsi : ∀ bs : List Bool, encodePsi2 (n := M.raw.numLetters)
        (by rw [pcpToFinRDFAwtwBounded_numLetters]; omega) bs ∈
          (A.tau ⟨0, M.valid.1⟩)∗ := by
      intro bs
      induction bs with
      | nil => exact Language.nil_mem_kstar _
      | cons b t ih =>
        cases b
        · have h02 : [⟨0, by rw [pcpToFinRDFAwtwBounded_numLetters]; omega⟩,
              ⟨2, by rw [pcpToFinRDFAwtwBounded_numLetters]; omega⟩] ∈
                A.tau ⟨0, M.valid.1⟩ := by
            change [0, 2] ∈ M.raw.tau.getD 0 []; rw [htau0]; simp
          exact append_mem_kstar (mem_kstar_of_mem h02) ih
        · have h13 : [⟨1, by rw [pcpToFinRDFAwtwBounded_numLetters]; omega⟩,
              ⟨3, by rw [pcpToFinRDFAwtwBounded_numLetters]; omega⟩] ∈
                A.tau ⟨0, M.valid.1⟩ := by
            change [1, 3] ∈ M.raw.tau.getD 0 []; rw [htau0]; simp
          exact append_mem_kstar (mem_kstar_of_mem h13) ih
    have hcd : ∀ zs : List Bool, (zs.map fun b ↦ ⟨if b then P.length + 5 else P.length + 4,
        by rw [pcpToFinRDFAwtwBounded_numLetters]; split_ifs <;> omega⟩) ∈
          (A.tau ⟨0, M.valid.1⟩)∗ := by
      intro zs
      induction zs with
      | nil => exact Language.nil_mem_kstar _
      | cons b t ih =>
        have hb : [⟨if b then P.length + 5 else P.length + 4,
            by rw [pcpToFinRDFAwtwBounded_numLetters]; split_ifs <;> omega⟩] ∈
            A.tau ⟨0, M.valid.1⟩ := by
          change [if b then P.length + 5 else P.length + 4] ∈ M.raw.tau.getD 0 []
          rw [htau0]; cases b <;> simp
        exact append_mem_kstar (mem_kstar_of_mem hb) ih
    exact append_mem_kstar (append_mem_kstar (hsig is) (hpsi _)) (hcd z)
  rw [FinRDFAwtw.mem_language_iff, RNFAwtw.mem_language_iff]
  refine ⟨⟨0, M.valid.1⟩, rfl, ?_⟩
  have hgoto0 : A.Step (.state ⟨0, M.valid.1⟩ (u₀ ++ cd))
      (.state ⟨1, by rw [pcpToFinRDFAwtwBounded_numStates]; omega⟩ (u₀ ++ cd)) := by
    refine RNFAwtw.Step.gotoSentinel (S := { q₂ | q₂.1 = 1 }) hu₀_cd_ks ?_ rfl
    rw [M.toRNFAwtw_sentinel, pcpToFinRDFAwtwBounded_sentinel_getD P (by dsimp only; omega),
      pcpBoundedSentinelCell_zero]
  exact A.steps_head hgoto0 (A.steps_trans hrun_q2 hq2_acc)

/-- Counting lemma: any language containing `{ u₀ ++ z | z ∈ {c, d}* }` for distinct letters `c ≠ d`
is unbounded (since `2^M` beats `(N + 1)^k`). -/
private theorem not_isBoundedLanguage_of_binary_tail {Γ : Type*} {L : Language Γ}
    (u₀ : List Γ) {c d : Γ} (hcd : c ≠ d)
    (hsub : ∀ z : List Bool, u₀ ++ z.map (fun b ↦ if b then d else c) ∈ L) :
    ¬ IsBoundedLanguage L := by
  intro hbd
  rcases (isBoundedLanguage_iff).mp hbd with ⟨ws, hne, hle⟩
  have hmem_fold : ∀ (ls : List (List Γ)) (w : List Γ),
      (∀ x ∈ ls, x ≠ []) →
      w ∈ ls.foldr (fun x acc ↦ ({x} : Language Γ)∗ * acc) (1 : Language Γ) →
      ∃ e : Fin ls.length → ℕ,
        (∀ i, e i ≤ w.length) ∧
        w = (List.finRange ls.length).flatMap fun i ↦ wordPow (ls.get i) (e i) := by
    intro ls
    induction ls with
    | nil =>
      intro w _ hw
      simp only [List.foldr_nil, Language.mem_one] at hw
      exact ⟨Fin.elim0, fun i ↦ i.elim0, by simpa using hw⟩
    | cons x ls' ih =>
      intro w hne' hw
      simp only [List.foldr_cons, Language.mem_mul] at hw
      rcases hw with ⟨u, hu, v, hv, rfl⟩
      have hxne : x ≠ [] := hne' x List.mem_cons_self
      obtain ⟨e₀, rfl⟩ : ∃ e₀, u = wordPow x e₀ := by
        rcases Language.mem_kstar.mp hu with ⟨S, rfl, hS⟩
        clear hu
        refine ⟨S.length, ?_⟩
        induction S with
        | nil => rw [List.flatten_nil, List.length_nil, wordPow_zero]
        | cons y S' ihS =>
          have hy : y = x := hS y List.mem_cons_self
          subst hy
          rw [List.flatten_cons, List.length_cons, wordPow_succ,
            ihS fun z hz ↦ hS z (List.mem_cons_of_mem _ hz)]
      obtain ⟨e', he'_le, hv_eq⟩ := ih v (fun y hy ↦ hne' y (List.mem_cons_of_mem x hy)) hv
      refine ⟨Fin.cons e₀ e', ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero, List.length_append]
          have hpow_len : ∀ k, (wordPow x k).length = k * x.length := by
            intro k
            induction k with
            | zero => simp [wordPow_zero]
            | succ k ihk => rw [wordPow_succ, List.length_append, ihk, Nat.succ_mul, Nat.add_comm]
          have hxpos : 1 ≤ x.length := List.length_pos_iff.mpr hxne
          have h1 : e₀ * 1 ≤ e₀ * x.length := Nat.mul_le_mul_left e₀ hxpos
          rw [hpow_len e₀]
          omega
        · intro j
          simp only [Fin.cons_succ, List.length_append]
          exact le_trans (he'_le j) (Nat.le_add_left _ _)
      · simp only [List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
          Fin.cons_zero, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero]
        congr 1
  have hsq_lt : ∀ t : ℕ, 5 ≤ t → t * t < 2 ^ t := by
    intro t ht
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 5 := ⟨t - 5, by omega⟩
    induction m with
    | zero => decide
    | succ m ih =>
      have ih' := ih (by omega)
      rw [show m + 1 + 5 = (m + 5) + 1 by omega, pow_succ']
      nlinarith
  let k := ws.length
  let s := max 6 (2 * k + u₀.length + 2)
  let M := 2 ^ s
  let N := u₀.length + M
  have hpow_lt : (N + 1) ^ k < 2 ^ M := by
    have hM_ge : u₀.length + 1 ≤ M := by
      have : s < 2 ^ s := Nat.lt_two_pow_self
      omega
    have hle1 : (N + 1) ^ k ≤ (2 ^ (s + 1)) ^ k := by
      refine Nat.pow_le_pow_left ?_ k
      rw [pow_succ']
      omega
    have hexp_lt : (s + 1) * k < M := by
      have hs6 : 6 ≤ s := le_max_left _ _
      have hsk : 2 * k + 2 ≤ s := le_trans (by omega) (le_max_right _ _)
      have hsq := hsq_lt s (by omega)
      have h1 : (s + 1) * k < s * s := by nlinarith
      exact lt_trans h1 hsq
    calc (N + 1) ^ k ≤ (2 ^ (s + 1)) ^ k := hle1
      _ = 2 ^ ((s + 1) * k) := (Nat.pow_mul 2 (s + 1) k).symm
      _ < 2 ^ M := Nat.pow_lt_pow_right (by omega) hexp_lt
  let enc (g : Fin M → Bool) : List Γ :=
    u₀ ++ (List.ofFn g).map (fun b ↦ if b then d else c)
  have hmap_ex : ∀ g : Fin M → Bool,
      ∃ e : Fin k → Fin (N + 1),
        enc g = (List.finRange k).flatMap fun i ↦ wordPow (ws.get i) (e i).1 := by
    intro g
    have hmem : enc g ∈ ws.foldr (fun x acc ↦ ({x} : Language Γ)∗ * acc) (1 : Language Γ) :=
      hle (hsub (List.ofFn g))
    obtain ⟨e, he_le, he_eq⟩ := hmem_fold ws (enc g) hne hmem
    have hlen_g : (enc g).length = N := by
      simp [enc, N, List.length_ofFn]
    refine ⟨fun i ↦ ⟨e i, by have := he_le i; omega⟩, he_eq⟩
  let φ : (Fin M → Bool) → (Fin k → Fin (N + 1)) := fun g ↦ (hmap_ex g).choose
  have hcard_lt : Fintype.card (Fin k → Fin (N + 1)) < Fintype.card (Fin M → Bool) := by
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hpow_lt
  obtain ⟨g₁, g₂, hne_g, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt (f := φ) hcard_lt
  have henc_eq : enc g₁ = enc g₂ := by
    rw [(hmap_ex g₁).choose_spec, (hmap_ex g₂).choose_spec]
    change ((List.finRange k).flatMap fun i ↦ wordPow (ws.get i) (φ g₁ i).1) =
      ((List.finRange k).flatMap fun i ↦ wordPow (ws.get i) (φ g₂ i).1)
    rw [hφeq]
  have hmap_eq : (List.ofFn g₁).map (fun b ↦ if b then d else c) =
      (List.ofFn g₂).map (fun b ↦ if b then d else c) := List.append_cancel_left henc_eq
  have hbool_inj : Function.Injective (fun b : Bool ↦ if b then d else c) := by
    intro b₁ b₂ h
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd h hcd
    · exact absurd h.symm hcd
    · rfl
  have hfn_eq : List.ofFn g₁ = List.ofFn g₂ := (List.map_injective_iff.mpr hbool_inj) hmap_eq
  exact hne_g (List.ofFn_injective hfn_eq)

private theorem pcpToFinRDFAwtwBounded_bounded_iff (P : List (Domino Bool)) :
    IsBoundedRDFAwtw (pcpToFinRDFAwtwBounded P) ↔ ¬ Solvable P := by
  rw [isBoundedRDFAwtw_iff]
  constructor
  · intro hbd hsol
    rcases (solvable_iff_exists_indices P).mp hsol with ⟨is, hne, heq⟩
    let M := pcpToFinRDFAwtwBounded P
    let c : Fin M.raw.numLetters :=
      ⟨P.length + 4, by rw [pcpToFinRDFAwtwBounded_numLetters]; omega⟩
    let d : Fin M.raw.numLetters :=
      ⟨P.length + 5, by rw [pcpToFinRDFAwtwBounded_numLetters]; omega⟩
    have hcd : c ≠ d := by
      intro h; have := congrArg Fin.val h; dsimp only [c, d] at this; omega
    have hsub := pcpToFinRDFAwtwBounded_mem_of_solution P hne heq
    refine not_isBoundedLanguage_of_binary_tail
      (u₀ := encodeSigma (by rw [pcpToFinRDFAwtwBounded_numLetters]; omega) is ++
        encodePsi2 (by rw [pcpToFinRDFAwtwBounded_numLetters]; omega) (tops (is.map P.get)))
      hcd ?_ hbd
    intro z
    have hz := hsub z
    have hmap : z.map (fun b ↦ if b then d else c) =
        z.map (fun b ↦ ⟨if b then P.length + 5 else P.length + 4,
          by rw [pcpToFinRDFAwtwBounded_numLetters]; split_ifs <;> omega⟩) := by
      congr 1; funext b; cases b <;> rfl
    rwa [hmap]
  · intro hno
    have h0 : (pcpToFinRDFAwtwBounded P).language = 0 := by
      ext w
      simp only [Language.notMem_zero, iff_false]
      intro hw
      exact hno (pcpToFinRDFAwtwBounded_sound P hw)
    rw [h0, isBoundedLanguage_iff]
    exact ⟨[], by simp, bot_le⟩

/-- **Corollary `CorUndec5`** (`main.tex:945-947`): the boundedness problem is undecidable for
`RDFAwtw`s. -/
theorem corUndec5 : ¬ ComputablePred IsBoundedRDFAwtw := by
  intro hdec
  have hred : (Solvable : List (Domino Bool) → Prop) ≤₀ fun M ↦ ¬ IsBoundedRDFAwtw M :=
    ⟨pcpToFinRDFAwtwBounded, primrec_pcpToFinRDFAwtwBounded.to_comp, fun P ↦ by
      dsimp only
      rw [pcpToFinRDFAwtwBounded_bounded_iff, not_not]⟩
  exact not_computablePred_solvable_bool
    (ComputablePred.computable_of_manyOneReducible hred hdec.not)

/-! ### Non-vacuity witnesses for `FinRDFAwtw` and `FinRDFAwtwPair` -/

/-- Non-degenerate witness: `pcpToFinRDFAwtw [⟨[false], [false]⟩]` is a valid `FinRDFAwtw` with
nonempty, infinite, non-regular language. -/
theorem witness_finRDFAwtw_nonempty :
    ∃ M : FinRDFAwtw, ¬ IsEmptyRDFAwtw M ∧ ¬ IsFiniteRDFAwtw M ∧ ¬ IsRegularRDFAwtw M := by
  let P : List (Domino Bool) := [⟨[false], [false]⟩]
  have hsol : Solvable P := ⟨[⟨[false], [false]⟩], by decide, by simp [P], by decide⟩
  refine ⟨pcpToFinRDFAwtw P, ?_, ?_, ?_⟩
  · rw [pcpToFinRDFAwtw_empty_iff]; exact not_not.mpr hsol
  · rw [pcpToFinRDFAwtw_finite_iff]; exact not_not.mpr hsol
  · exact pcpToFinRDFAwtw_not_regular_of_nonempty_sol (is := [⟨0, by decide⟩])
      (by decide) (by decide) (by decide)

/-- Non-degenerate witness: `pcpToFinRDFAwtwBounded [⟨[false], [false]⟩]` is a valid `FinRDFAwtw`
with unbounded language, and `FinRDFAwtw.empty 5` has empty, finite, regular, bounded language. -/
theorem witness_finRDFAwtw_unbounded_and_pair :
    (∃ M : FinRDFAwtw, ¬ IsBoundedRDFAwtw M) ∧
    (∃ p : FinRDFAwtwPair, ¬ IsSubsetRDFAwtw p ∧ ¬ IsEquivRDFAwtw p) := by
  let P : List (Domino Bool) := [⟨[false], [false]⟩]
  have hsol : Solvable P := ⟨[⟨[false], [false]⟩], by decide, by simp [P], by decide⟩
  refine ⟨⟨pcpToFinRDFAwtwBounded P, by
      rw [pcpToFinRDFAwtwBounded_bounded_iff]; exact not_not.mpr hsol⟩,
    ⟨⟨pcpToFinRDFAwtw P, FinRDFAwtw.empty (pcpToFinRDFAwtw P).raw.numLetters, rfl⟩, ?_, ?_⟩⟩
  · intro hsub
    have hne : (pcpToFinRDFAwtw P).language ≠ 0 :=
      (pcpToFinRDFAwtw_empty_iff P).not.mpr (not_not.mpr hsol)
    have hnat : (pcpToFinRDFAwtw P).langNat = 0 :=
      le_antisymm (by
        have he : (FinRDFAwtw.empty (pcpToFinRDFAwtw P).raw.numLetters).langNat = 0 :=
          (FinRDFAwtw.empty _).langNat_eq_zero_iff.mpr (FinRDFAwtw.empty_language _)
        rwa [isSubsetRDFAwtw_iff, he] at hsub) bot_le
    exact hne ((pcpToFinRDFAwtw P).langNat_eq_zero_iff.mp hnat)
  · intro heq
    have hne : (pcpToFinRDFAwtw P).language ≠ 0 :=
      (pcpToFinRDFAwtw_empty_iff P).not.mpr (not_not.mpr hsol)
    have he : (FinRDFAwtw.empty (pcpToFinRDFAwtw P).raw.numLetters).langNat = 0 :=
      (FinRDFAwtw.empty _).langNat_eq_zero_iff.mpr (FinRDFAwtw.empty_language _)
    rw [isEquivRDFAwtw_iff, he] at heq
    exact hne ((pcpToFinRDFAwtw P).langNat_eq_zero_iff.mp heq)

end Papers.arxiv_2507_15315
