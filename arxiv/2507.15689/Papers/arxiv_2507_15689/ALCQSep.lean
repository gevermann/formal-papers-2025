module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Christoph Jung, Jędrzej Kołodziejski,
   Frank Wolter, "Computation of Interpolants for Description Logic Concepts in Hard Cases",
   arXiv:2507.15689, https://arxiv.org/abs/2507.15689. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15689.ALCQModel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Tauto

/-!
# ALCQ General Separators, Lemma 10 (Counterexample and Repair), and Criterion Lemma

This module completes the model-theoretic framework of Section 4 (`main.tex:547--608`):
* Polyadic type separators (`IsPartialSeparatorALCQ`) and general `ALC(Σ)` separators
  (`IsGeneralALCSeparatorALCQ`) for sets of ALCQ mosaics.
* Modal nabla operator `nablaRole r B = (⊓_{C ∈ B} ∃r.C) ⊓ ∀r.(⊔_{C ∈ B} C)`, together with
  both the literal nonempty-`B` disjunction `deltaRoleNonempty` (`main.tex:567--571`) and the
  repaired disjunction `deltaRole` allowing `B = ∅`.
* **Lemma 10 (`lem:sepalcq`, `main.tex:567--574`)**:
  - `lemma_sepalcq_literal_counterexample`: public disproof showing that restricting `B ⊆ V⁺` to
    nonempty subsets (`main.tex:567`) causes `O ⊭ t ⊑ sep(t)` when `t` forces zero `r`-successors.
  - `lemma_sepalcq`: sharp repair allowing `B = ∅`, establishing that `sep` is an `ALC(Σ)`
    separator for every mosaic `T` violating existential saturation.
* Inductive mosaic elimination `alcqElim`, fixed-point property, and existence of a general
  `ALC(Σ)` separator for all eliminated mosaics (`alcqElim_general_separator`).
* Partial-vs-complete separability for ALCQ (`lemma_partial_vs_complete_alcq`), **Lemma 1 for
  ALCQ (`lemma_criterion_alcq`)**, and the unified **Lemma 1 (`lemma_criterion`)** covering both
  ALCH and ALCQ.

## Main results

* `Papers.arxiv_2507_15689.lemma_sepalcq_literal_counterexample`: literal counterexample to
  `main.tex:567--574` under the nonempty-`B` restriction.
* `Papers.arxiv_2507_15689.lemma_sepalcq`: repaired Lemma 10 (`lem:sepalcq`).
* `Papers.arxiv_2507_15689.alcqElim_general_separator`: inductive general `ALC(Σ)` separator
  construction for all eliminated ALCQ mosaics.
* `Papers.arxiv_2507_15689.lemma_criterion_alcq`: Lemma 1 (`lem:criterion`) for ALCQ.
* `Papers.arxiv_2507_15689.lemma_criterion`: unified Lemma 1 (`lem:criterion`) for ALCH and ALCQ.
-/

public section

namespace Papers.arxiv_2507_15689

universe u uC uR

variable {NC : Type uC} {NR : Type uR}

/-! ### Polyadic Type Separators and General Separators for ALCQ -/

/-- An `ALC(sig)` separator for a finite set of types (or partial types) `T` under an ALCQ
ontology `O`. -/
structure IsPartialSeparatorALCQ (O : ALCQOntology NC NR) (sig : Signature NC NR)
    (T : Finset (Finset (Concept NC NR)))
    (sep : Finset (Concept NC NR) → Concept NC NR) : Prop where
  /-- Every separator concept belongs to `ALC(sig)`. -/
  isALCSig : ∀ t ∈ T, (sep t).IsALCSig sig
  /-- `O ⊨ typeConj t ⊑ sep t` for every `t ∈ T`. -/
  entails : ∀ t ∈ T, EntailsALCQ.{u} O (typeConj t) (sep t)
  /-- `O ⊨ ⊓_{t ∈ T} sep t ⊑ ⊥`. -/
  inconsistent : ∀ (I : Interpretation.{u} NC NR), I.ModelsALCQ O →
    ∀ d : I.Domain, ¬ ∀ t ∈ T, d ∈ (sep t).eval I

/-- A general `ALC(sig)` separator for a set of ALCQ mosaics `Eset` (`main.tex:550--552`): a single
assignment `sep` of `ALC(sig)` concepts to types whose restriction to every `T ∈ Eset` is an
`ALC(sig)` separator for `T`. -/
structure IsGeneralALCSeparatorALCQ (O : ALCQOntology NC NR) (sig : Signature NC NR)
    (Eset : Finset (Finset (Finset (Concept NC NR))))
    (sep : Finset (Concept NC NR) → Concept NC NR) : Prop where
  /-- Every `sep t` belongs to `ALC(sig)` (defaulting to `⊤` for types not in any `T ∈ Eset`). -/
  isALCSig : ∀ t, (sep t).IsALCSig sig
  /-- `O ⊨ typeConj t ⊑ sep t` for every type `t` (`main.tex:562`). -/
  entails_all : ∀ t, EntailsALCQ.{u} O (typeConj t) (sep t)
  /-- The restriction of `sep` to every mosaic `T ∈ Eset` is an `ALC(sig)` separator for `T`. -/
  separates : ∀ T ∈ Eset, IsPartialSeparatorALCQ.{u} O sig T sep

/-! ### Modal Nabla Operator, `V⁺`, and `δ_r(t)` (`main.tex:566--571`) -/

/-- Modal nabla concept `∇_r(B) = (⊓_{C ∈ B} ∃r.C) ⊓ ∀r.(⊔_{C ∈ B} C)` (`main.tex:569`), valid
for BOTH nonempty and empty `B` (when `B = ∅`, `∇_r(∅) = ⊤ ⊓ ∀r.⊥`). -/
noncomputable def nablaRole (r : NR) (B : Finset (Concept NC NR)) : Concept NC NR :=
  Concept.and (Concept.bigAnd (B.toList.map (Concept.existsRole r)))
    (Concept.forallRole r (Concept.bigOr B.toList))

theorem nablaRole_isALCSig {sig : Signature NC NR} {r : NR} (hr : r ∈ sig.roles)
    {B : Finset (Concept NC NR)} (hB : ∀ C ∈ B, C.IsALCSig sig) :
    (nablaRole r B).IsALCSig sig := by
  refine ⟨?_, ?_⟩
  · refine Concept.isALC_and_iff.mpr ⟨Concept.isALC_bigAnd ?_, Concept.isALC_forallRole.mpr
      (Concept.isALC_bigOr ?_)⟩
    · intro E hE
      rcases List.mem_map.mp hE with ⟨C, hC, rfl⟩
      exact Concept.isALC_existsRole.mpr (hB C (Finset.mem_toList.mp hC)).isALC
    · intro C hC
      exact (hB C (Finset.mem_toList.mp hC)).isALC
  · refine Concept.inSignature_and_iff.mpr ⟨Concept.inSignature_bigAnd ?_,
      Concept.inSignature_forallRole_iff.mpr ⟨hr, Concept.inSignature_bigOr ?_⟩⟩
    · intro E hE
      rcases List.mem_map.mp hE with ⟨C, hC, rfl⟩
      exact Concept.inSignature_existsRole_iff.mpr
        ⟨hr, (hB C (Finset.mem_toList.mp hC)).inSignature⟩
    · intro C hC
      exact (hB C (Finset.mem_toList.mp hC)).inSignature

theorem mem_eval_nablaRole {I : Interpretation.{u} NC NR} {r : NR}
    {B : Finset (Concept NC NR)} {d : I.Domain} :
    d ∈ (nablaRole r B).eval I ↔
      (∀ C ∈ B, ∃ e : I.Domain, I.interpR r d e ∧ e ∈ C.eval I) ∧
      (∀ e : I.Domain, I.interpR r d e → ∃ C ∈ B, e ∈ C.eval I) := by
  simp only [nablaRole, Concept.eval_and, Set.mem_inter_iff, Concept.mem_eval_bigAnd,
    List.mem_map, Finset.mem_toList, Concept.mem_eval_forallRole, Concept.mem_eval_bigOr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun C hC => ?_, h2⟩
    have hEx := h1 (.existsRole r C) ⟨C, hC, rfl⟩
    exact Concept.mem_eval_existsRole.mp hEx
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rintro E ⟨C, hC, rfl⟩
    exact Concept.mem_eval_existsRole.mpr (h1 C hC)

/-- Complete boolean type conjunction `conjOfMask sep Ttypes P = ⊓_{t ∈ Ttypes} L_t` where
`L_t = sep t` if `t ∈ P` and `L_t = ¬ sep t` otherwise (`main.tex:566`). -/
noncomputable def vPlusAtom [DecidableEq NC] [DecidableEq NR]
    (Ttypes : Finset (Finset (Concept NC NR))) (sep : Finset (Concept NC NR) → Concept NC NR)
    (P : Finset (Finset (Concept NC NR))) : Concept NC NR := by
  classical
  exact Concept.bigAnd (Ttypes.toList.map fun t => if t ∈ P then sep t else Concept.neg (sep t))

theorem vPlusAtom_isALCSig [DecidableEq NC] [DecidableEq NR] {sig : Signature NC NR}
    {Ttypes P : Finset (Finset (Concept NC NR))}
    {sep : Finset (Concept NC NR) → Concept NC NR}
    (hsep : ∀ t ∈ Ttypes, (sep t).IsALCSig sig) :
    (vPlusAtom Ttypes sep P).IsALCSig sig := by
  classical
  refine ⟨Concept.isALC_bigAnd ?_, Concept.inSignature_bigAnd ?_⟩
  · intro E hE
    rcases List.mem_map.mp hE with ⟨t, ht, rfl⟩
    split_ifs
    · exact (hsep t (Finset.mem_toList.mp ht)).isALC
    · exact Concept.isALC_neg.mpr (hsep t (Finset.mem_toList.mp ht)).isALC
  · intro E hE
    rcases List.mem_map.mp hE with ⟨t, ht, rfl⟩
    split_ifs
    · exact (hsep t (Finset.mem_toList.mp ht)).inSignature
    · exact Concept.inSignature_neg.mpr (hsep t (Finset.mem_toList.mp ht)).inSignature

theorem mem_eval_vPlusAtom [DecidableEq NC] [DecidableEq NR]
    {Ttypes P : Finset (Finset (Concept NC NR))}
    {sep : Finset (Concept NC NR) → Concept NC NR}
    {I : Interpretation.{u} NC NR} {d : I.Domain} :
    d ∈ (vPlusAtom Ttypes sep P).eval I ↔
      ∀ t ∈ Ttypes, (t ∈ P → d ∈ (sep t).eval I) ∧ (t ∉ P → d ∉ (sep t).eval I) := by
  classical
  simp only [vPlusAtom, Concept.mem_eval_bigAnd, List.mem_map, Finset.mem_toList]
  constructor
  · intro h t ht
    have ht' := h _ ⟨t, ht, rfl⟩
    by_cases hP : t ∈ P
    · simp only [hP, ite_true] at ht'
      exact ⟨fun _ => ht', fun hn => False.elim (hn hP)⟩
    · simp only [hP, ite_false, Concept.eval_neg, Set.mem_compl_iff] at ht'
      exact ⟨fun hp => False.elim (hP hp), fun _ => ht'⟩
  · intro h E ⟨t, ht, hEq⟩
    subst hEq
    by_cases hP : t ∈ P
    · simp only [hP, ite_true]; exact (h t ht).1 hP
    · simp only [hP, ite_false, Concept.eval_neg, Set.mem_compl_iff]; exact (h t ht).2 hP

/-- The set `V⁺` of all complete boolean combinations over `{sep t | t ∈ Ttypes}`
(`main.tex:566`). -/
noncomputable def vPlusSet [DecidableEq NC] [DecidableEq NR]
    (Ttypes : Finset (Finset (Concept NC NR))) (sep : Finset (Concept NC NR) → Concept NC NR) :
    Finset (Concept NC NR) :=
  Ttypes.powerset.image (vPlusAtom Ttypes sep)

/-- Membership characterization for `vPlusSet`. -/
theorem mem_vPlusSet_iff [DecidableEq NC] [DecidableEq NR]
    {Ttypes : Finset (Finset (Concept NC NR))} {sep : Finset (Concept NC NR) → Concept NC NR}
    {C : Concept NC NR} :
    C ∈ vPlusSet Ttypes sep ↔ ∃ P ⊆ Ttypes, vPlusAtom Ttypes sep P = C := by
  simp only [vPlusSet, Finset.mem_image, Finset.mem_powerset]

theorem vPlusSet_partition [DecidableEq NC] [DecidableEq NR]
    (Ttypes : Finset (Finset (Concept NC NR))) (sep : Finset (Concept NC NR) → Concept NC NR)
    (I : Interpretation.{u} NC NR) (d : I.Domain) :
    ∃ C ∈ vPlusSet Ttypes sep, d ∈ C.eval I := by
  classical
  let P := Ttypes.filter fun t => d ∈ (sep t).eval I
  refine ⟨vPlusAtom Ttypes sep P,
    Finset.mem_image.mpr ⟨P, Finset.mem_powerset.mpr (Finset.filter_subset _ Ttypes), rfl⟩, ?_⟩
  rw [mem_eval_vPlusAtom]
  intro t ht
  simp [P, ht]

theorem vPlusSet_disjoint [DecidableEq NC] [DecidableEq NR]
    {Ttypes : Finset (Finset (Concept NC NR))} {sep : Finset (Concept NC NR) → Concept NC NR}
    {I : Interpretation.{u} NC NR} {d : I.Domain} {C₁ C₂ : Concept NC NR}
    (hC₁ : C₁ ∈ vPlusSet Ttypes sep) (hC₂ : C₂ ∈ vPlusSet Ttypes sep)
    (hd₁ : d ∈ C₁.eval I) (hd₂ : d ∈ C₂.eval I) : C₁ = C₂ := by
  rcases Finset.mem_image.mp hC₁ with ⟨P₁, hP₁, rfl⟩
  rcases Finset.mem_image.mp hC₂ with ⟨P₂, hP₂, rfl⟩
  have hP1Sub : P₁ ⊆ Ttypes := Finset.mem_powerset.mp hP₁
  have hP2Sub : P₂ ⊆ Ttypes := Finset.mem_powerset.mp hP₂
  have h1 := mem_eval_vPlusAtom.mp hd₁
  have h2 := mem_eval_vPlusAtom.mp hd₂
  have hPeq : P₁ = P₂ := by
    ext t
    constructor
    · intro ht
      have htT := hP1Sub ht
      by_contra hnot
      exact (h2 t htT).2 hnot ((h1 t htT).1 ht)
    · intro ht
      have htT := hP2Sub ht
      by_contra hnot
      exact (h1 t htT).2 hnot ((h2 t htT).1 ht)
  rw [hPeq]

/-- Repaired `δ_r(t)` allowing ALL `B ⊆ V⁺` (including `B = ∅`): disjunction of `∇_r(B)` over
subsets `B ⊆ V⁺` for which `t ⊓ ∇_r(B)` is satisfiable under `O`. -/
noncomputable def deltaRole [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (Ttypes : Finset (Finset (Concept NC NR))) (sep : Finset (Concept NC NR) → Concept NC NR)
    (r : NR) (t : Finset (Concept NC NR)) : Concept NC NR := by
  classical
  let goodB := (vPlusSet Ttypes sep).powerset.filter fun B =>
    SatisfiableALCQ.{u} O (Concept.and (typeConj t) (nablaRole r B))
  exact Concept.bigOr (goodB.toList.map (nablaRole r))

/-- Literal `δ_r^{≠∅}(t)` from `main.tex:567--571` restricting `B ⊆ V⁺` to **nonempty** subsets. -/
noncomputable def deltaRoleNonempty [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (Ttypes : Finset (Finset (Concept NC NR))) (sep : Finset (Concept NC NR) → Concept NC NR)
    (r : NR) (t : Finset (Concept NC NR)) : Concept NC NR := by
  classical
  let goodB := ((vPlusSet Ttypes sep).powerset.filter Finset.Nonempty).filter fun B =>
    SatisfiableALCQ.{u} O (Concept.and (typeConj t) (nablaRole r B))
  exact Concept.bigOr (goodB.toList.map (nablaRole r))

/-! ### Lemma 10 Counterexample (`main.tex:567--574`, Literal Nonempty-`B` Formulation) -/

/-- **Counterexample to the literal nonempty-`B` formulation of Lemma 10 (`main.tex:567--574`)**:
With `O = ∅`, `sig = (∅, {0})`, `C₀ = ∃0.⊤`, `D₀ = ¬∃0.⊤`, `E_n = ∅`
(general separator `sep_n ≡ ⊤`), and the mosaic `T = {t₀, t₁}` where `t₀` contains `¬∃0.⊤`
(zero `0`-successors) and `t₁` contains `∃0.⊤` (at least one `0`-successor):
1. `T` is a valid ALCQ mosaic satisfying atomic consistency and violating existential saturation
   at role `0 ∈ sig.roles` in `M_n = allMosaicsALCQ`.
2. Choosing `t_pick = t₁ ∈ T`, the literal definition `sep(t_pick) = ¬ ⊓_{t ≠ t_pick} δ_0^{≠∅}(t)`
   and `sep(t) = δ_0^{≠∅}(t)` (`t ≠ t_pick`) restricts `B ⊆ V⁺` to nonempty sets (`main.tex:567`),
   which makes `δ_0^{≠∅}(t₀) = ⊥`, violating `O ⊨ t₀ ⊑ sep(t₀)`!
Therefore the literal nonempty-`B` construction fails to produce an `ALC(sig)` separator for `T`. -/
theorem lemma_sepalcq_literal_counterexample :
    let O : ALCQOntology ℕ ℕ := ⟨∅⟩
    let sig : Signature ℕ ℕ := ⟨∅, {0}⟩
    let C₀ : Concept ℕ ℕ := Concept.existsRole 0 Concept.top
    let S := alcqSub O C₀ (Concept.neg C₀)
    let Ttypes := allRealizableTypesALCQ.{0} O S
    let sepN : Finset (Concept ℕ ℕ) → Concept ℕ ℕ := fun _ => Concept.top
    let Eset : Finset (Finset (Finset (Concept ℕ ℕ))) := ∅
    let Mset := allMosaicsALCQ.{0} O S
    ∃ (T : Finset (Finset (Concept ℕ ℕ))) (tPick : Finset (Concept ℕ ℕ)),
      IsGeneralALCSeparatorALCQ.{0} O sig Eset sepN ∧
      IsMosaicALCQ.{0} O S T ∧
      SatisfiesAtomicConsistencyALCQ sig T ∧
      ¬ SatisfiesExistentialSaturationALCQ.{0} O S sig Mset T ∧
      tPick ∈ T ∧
      let sepLit : Finset (Concept ℕ ℕ) → Concept ℕ ℕ := fun t =>
        if t = tPick then
          Concept.neg (Concept.bigAnd
            ((T.erase tPick).toList.map (deltaRoleNonempty.{0} O Ttypes sepN 0)))
        else deltaRoleNonempty.{0} O Ttypes sepN 0 t
      ¬ IsPartialSeparatorALCQ.{0} O sig T sepLit := by
  classical
  dsimp only
  set O : ALCQOntology ℕ ℕ := ⟨∅⟩
  set sig : Signature ℕ ℕ := ⟨∅, {0}⟩
  set C₀ : Concept ℕ ℕ := Concept.existsRole 0 Concept.top
  set S := alcqSub O C₀ (Concept.neg C₀)
  set Ttypes := allRealizableTypesALCQ.{0} O S
  set sepN : Finset (Concept ℕ ℕ) → Concept ℕ ℕ := fun _ => Concept.top
  -- Two concrete 1-point models of `O = ∅`: `I0` has no `0`-edges, `I1` has a `0`-self-loop.
  let I0 : Interpretation.{0} ℕ ℕ :=
    { Domain := Unit, nonempty := ⟨()⟩, interpC := fun _ => ∅, interpR := fun _ _ _ => False }
  let I1 : Interpretation.{0} ℕ ℕ :=
    { Domain := Unit, nonempty := ⟨()⟩, interpC := fun _ => ∅, interpR := fun _ _ _ => True }
  have hI0 : I0.ModelsALCQ O := ⟨fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  have hI1 : I1.ModelsALCQ O := ⟨fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  let t0 := typeOf S I0 ()
  let t1 := typeOf S I1 ()
  have hC0S : C₀ ∈ S := mem_alcqSub_left O C₀ (Concept.neg C₀)
  have hnC0S : Concept.neg C₀ ∈ S := mem_alcqSub_right O C₀ (Concept.neg C₀)
  have hC0_not_t0 : C₀ ∉ t0 := by
    intro h
    have hev := (mem_typeOf_iff.mp h).2
    rcases Concept.mem_eval_existsRole.mp hev with ⟨_, hr, _⟩
    exact hr
  have hnC0_t0 : Concept.neg C₀ ∈ t0 := by
    rw [mem_typeOf_iff]
    refine ⟨hnC0S, ?_⟩
    rw [Concept.eval_neg, Set.mem_compl_iff, Concept.mem_eval_existsRole]
    rintro ⟨_, hr, _⟩; exact hr
  have hC0_t1 : C₀ ∈ t1 := by
    rw [mem_typeOf_iff]
    refine ⟨hC0S, Concept.mem_eval_existsRole.mpr ⟨(), trivial, by simp⟩⟩
  have ht01 : t0 ≠ t1 := fun h => hC0_not_t0 (h ▸ hC0_t1)
  refine ⟨{t0, t1}, t1, ?_, ?_, ?_, ?_, by simp, ?_⟩
  · exact ⟨fun _ => ⟨Concept.isALC_top, Concept.inSignature_top⟩,
      fun _ => entailsALCQ_iff.mpr fun _ _ _ _ => by rw [Concept.eval_top]; trivial,
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  · rw [isMosaicALCQ_iff]
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact isRealizableTypeALCQ_iff.mpr ⟨I0, (), hI0, rfl⟩
    · exact isRealizableTypeALCQ_iff.mpr ⟨I1, (), hI1, rfl⟩
  · rw [satisfiesAtomicConsistencyALCQ_iff]
    intro _ _ _ _ A hA; exact False.elim hA
  · intro hSat
    rw [satisfiesExistentialSaturationALCQ_iff] at hSat
    obtain ⟨w, hw, Spart, _, hPart⟩ := hSat 0 (by simp [sig])
    obtain ⟨a, haSub, haNon, _, haCov, haCard⟩ := isMosaicPartitionALCQ_iff.mp hPart
    have hC0At : Concept.atLeast 1 0 Concept.top ∈ S := by
      rw [Concept.atLeast_one_eq_existsRole]; exact hC0S
    -- `t1` contains `∃0.⊤ = ≥1 0.⊤`, so `∑ w t1 t' ≥ 1`, hence some `t'` has `0 < w t1 t'`.
    have hsumPos : (1 : ℕ∞) ≤ ∑ t' ∈ Ttypes.filter (fun t' => Concept.top ∈ t'), w t1 t' :=
      ((hw t1 (by simp)).card_iff 1 Concept.top hC0At).mp (by
        rw [Concept.atLeast_one_eq_existsRole]; exact hC0_t1)
    have hexPos : ∃ t' ∈ Ttypes.filter (fun t' => Concept.top ∈ t'), 0 < w t1 t' := by
      by_contra hall
      push Not at hall
      have h0 : (∑ t' ∈ Ttypes.filter (fun t' => Concept.top ∈ t'), w t1 t') = 0 :=
        Finset.sum_eq_zero fun t' ht' => nonpos_iff_eq_zero.mp (hall t' ht')
      rw [h0] at hsumPos
      exact absurd hsumPos (by decide)
    rcases hexPos with ⟨t', _, hpos1⟩
    obtain ⟨T', hT'a⟩ := haNon t1 (by simp) t' hpos1
    have hT'S : T' ∈ Spart := haSub t1 (by simp) t' hT'a
    -- Since `T' ∈ Spart` and `t0 ∈ {t0, t1}`, there exists `u'` with `0 < w t0 u'`.
    obtain ⟨u', _, hpos0, _⟩ := haCov T' hT'S t0 (by simp)
    -- Yet `u'` is realizable, so `⊤ ∈ u'`, hence `1 ≤ ∑ w t0` and `C₀ ∈ t0`, contradiction!
    have hu'Real := (hw t0 (by simp)).support_realizable u' hpos0
    have hTopS : Concept.top ∈ S := alcqSub_atLeast_sub hC0At
    have hTopU' : Concept.top ∈ u' := by
      rcases isRealizableTypeALCQ_iff.mp hu'Real with ⟨J, e, _, rfl⟩
      exact mem_typeOf_iff.mpr ⟨hTopS, by simp⟩
    have hu'Filt : u' ∈ Ttypes.filter (fun t' => Concept.top ∈ t') :=
      Finset.mem_filter.mpr ⟨mem_allRealizableTypesALCQ_iff.mpr hu'Real, hTopU'⟩
    have h1le : (1 : ℕ∞) ≤ w t0 u' := Order.one_le_iff_pos.mpr hpos0
    have hsum0 : (1 : ℕ∞) ≤ ∑ t' ∈ Ttypes.filter (fun t' => Concept.top ∈ t'), w t0 t' :=
      h1le.trans (Finset.single_le_sum (f := w t0) (fun _ _ => bot_le) hu'Filt)
    have hAt0 : Concept.atLeast 1 0 Concept.top ∈ t0 :=
      ((hw t0 (by simp)).card_iff 1 Concept.top hC0At).mpr hsum0
    rw [Concept.atLeast_one_eq_existsRole] at hAt0
    exact hC0_not_t0 hAt0
  · intro hSep
    have hEnt := entailsALCQ_iff.mp (hSep.entails t0 (by simp)) I0 hI0 ()
      (mem_eval_typeConj_typeOf S I0 ())
    simp only [ht01, ite_false] at hEnt
    simp only [deltaRoleNonempty, Concept.mem_eval_bigOr, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_powerset] at hEnt
    rcases hEnt with ⟨_, ⟨B, ⟨⟨_, ⟨C, hCB⟩⟩, _⟩, rfl⟩, hNab⟩
    obtain ⟨e, hr, _⟩ := (mem_eval_nablaRole.mp hNab).1 C hCB
    exact hr

/-! ### Repaired Lemma 10 (`lem:sepalcq`, `main.tex:567--574`) -/

/-- If `sepN` is a general `ALC(sig)` separator for `Eset`, `T` is a nonempty ALCQ mosaic, and
there exists `B ⊆ vPlusSet Ttypes sepN` such that `typeConj t ⊓ ∇_r(B)` is satisfiable under `O`
for every `t ∈ T`, then `T` admits witnessing functions and a mosaic partition inside
`allMosaicsALCQ O S \ Eset` at role `r`. -/
theorem exists_mosaicPartition_of_nabla_sat [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {C₀ D₀ : Concept NC NR} {sig : Signature NC NR}
    {Eset : Finset (Finset (Finset (Concept NC NR)))}
    {sepN : Finset (Concept NC NR) → Concept NC NR}
    (hGen : IsGeneralALCSeparatorALCQ.{u} O sig Eset sepN)
    {T : Finset (Finset (Concept NC NR))}
    (hMos : IsMosaicALCQ.{u} O (alcqSub O C₀ D₀) T)
    (hTne : T.Nonempty)
    {r : NR}
    {B : Finset (Concept NC NR)}
    (hBsub : B ⊆ vPlusSet (allRealizableTypesALCQ.{u} O (alcqSub O C₀ D₀)) sepN)
    (hSatAll : ∀ t ∈ T, SatisfiableALCQ.{u} O (Concept.and (typeConj t) (nablaRole r B))) :
    ∃ w : Finset (Concept NC NR) → Finset (Concept NC NR) → ℕ∞,
      (∀ t ∈ T, IsWitnessingFunALCQ.{u} O (alcqSub O C₀ D₀) r t (w t)) ∧
      ∃ Spart ⊆ allMosaicsALCQ.{u} O (alcqSub O C₀ D₀) \ Eset,
        IsMosaicPartitionALCQ T w Spart := by
  classical
  set S := alcqSub O C₀ D₀
  set Ttypes := allRealizableTypesALCQ.{u} O S
  obtain ⟨t₀, ht₀⟩ := hTne
  -- Combine witnesses `(I_t, d_t)` for all `t ∈ T` into a single model `I` via `iDisjUnion`.
  have hSatAll' : ∀ t ∈ T, ∃ (J : Interpretation.{u} NC NR),
      J.ModelsALCQ O ∧ ∃ d : J.Domain, d ∈ (Concept.and (typeConj t) (nablaRole r B)).eval J :=
    fun t ht => satisfiableALCQ_iff.mp (hSatAll t ht)
  have hkPos : 0 < T.toList.length := List.length_pos_of_mem (Finset.mem_toList.mpr ht₀)
  let fam : Fin T.toList.length → Interpretation.{u} NC NR := fun i =>
    (hSatAll' T.toList[i] (Finset.mem_toList.mp (List.getElem_mem i.2))).choose
  have hfamMod : ∀ i, (fam i).ModelsALCQ O := fun i =>
    (hSatAll' T.toList[i] (Finset.mem_toList.mp (List.getElem_mem i.2))).choose_spec.1
  let I : Interpretation.{u} NC NR := Interpretation.iDisjUnion hkPos fam
  have hIMod : I.ModelsALCQ O := Interpretation.modelsALCQ_iDisjUnion hkPos hfamMod
  -- For each `t ∈ T`, pick `dPt t : I.Domain` realizing `t` and `∇_r(B)`.
  have hPtExists : ∀ t ∈ T, ∃ d : I.Domain, typeOf S I d = t ∧ d ∈ (nablaRole r B).eval I := by
    intro t htT
    obtain ⟨idx, hidx, htEq⟩ := List.getElem_of_mem (Finset.mem_toList.mpr htT)
    let fi : Fin T.toList.length := ⟨idx, hidx⟩
    have hspec := (hSatAll' T.toList[fi]
      (Finset.mem_toList.mp (List.getElem_mem fi.2))).choose_spec
    obtain ⟨d, hdAnd⟩ := hspec.2
    rw [Concept.eval_and] at hdAnd
    rcases hdAnd with ⟨hdConj, hdNab⟩
    let x : I.Domain := Interpretation.iDisjUnionMk hkPos fam fi d
    have hxConj : x ∈ (typeConj t).eval I := by
      rw [← htEq]
      exact (Interpretation.mem_eval_iDisjUnion hkPos fam (typeConj T.toList[fi]) fi d).mpr hdConj
    have hxNab : x ∈ (nablaRole r B).eval I :=
      (Interpretation.mem_eval_iDisjUnion hkPos fam (nablaRole r B) fi d).mpr hdNab
    have htpEq : typeOf S I x = t := by
      rcases isRealizableTypeALCQ_iff.mp (isMosaicALCQ_iff.mp hMos t htT) with ⟨J, eJ, _, hteJ⟩
      ext E
      rw [mem_typeOf_iff]
      constructor
      · rintro ⟨hES, hxE⟩
        by_contra hEt
        have hdnS : Concept.dotNeg E ∈ S := by
          dsimp only [S] at hES ⊢
          rw [alcqSub_eq] at hES ⊢
          exact Concept.dotNeg_mem_negClosure_of_closed
            (fun F hF => alcqRawSub_sub hF (Concept.mem_rawSubconcepts_neg F)) hES
        have hdnT : Concept.dotNeg E ∈ t := by
          rw [hteJ, mem_typeOf_iff] at hEt ⊢
          refine ⟨hdnS, ?_⟩
          rw [Concept.mem_eval_dotNeg]
          exact fun he => hEt ⟨hES, he⟩
        have hxDn : x ∈ (Concept.dotNeg E).eval I := (mem_eval_typeConj.mp hxConj) _ hdnT
        rw [Concept.mem_eval_dotNeg] at hxDn
        exact hxDn hxE
      · intro hEt
        exact ⟨isRealizableTypeALCQ_subset (isMosaicALCQ_iff.mp hMos t htT) hEt,
          (mem_eval_typeConj.mp hxConj) E hEt⟩
    exact ⟨x, htpEq, hxNab⟩
  let dPt : Finset (Concept NC NR) → I.Domain := fun t =>
    if h : t ∈ T then (hPtExists t h).choose else I.nonempty.some
  have hdPt : ∀ t (ht : t ∈ T), typeOf S I (dPt t) = t ∧ dPt t ∈ (nablaRole r B).eval I := by
    intro t ht; simp only [dPt, ht, dite_true]; exact (hPtExists t ht).choose_spec
  let w : Finset (Concept NC NR) → Finset (Concept NC NR) → ℕ∞ :=
    fun t => modelWitnessingFun S I r (dPt t)
  have hw : ∀ t ∈ T, IsWitnessingFunALCQ.{u} O S r t (w t) := by
    intro t ht
    have htp : typeOf S I (dPt t) = t := (hdPt t ht).1
    have h := modelWitnessingFun_isWitnessingFun (C₀ := C₀) (D₀ := D₀) hIMod r (dPt t)
    dsimp only [S] at htp
    rwa [htp] at h
  let TC : Concept NC NR → Finset (Finset (Concept NC NR)) := fun C =>
    Ttypes.filter fun t' => ∃ t ∈ T, ∃ e : I.Domain,
      I.interpR r (dPt t) e ∧ e ∈ C.eval I ∧ typeOf S I e = t'
  have hTC_mem : ∀ C t', t' ∈ TC C ↔
      ∃ t ∈ T, ∃ e : I.Domain, I.interpR r (dPt t) e ∧ e ∈ C.eval I ∧ typeOf S I e = t' := by
    intro C t'
    simp only [TC, Finset.mem_filter, Ttypes, mem_allRealizableTypesALCQ_iff]
    exact ⟨fun h => h.2, fun ⟨t, ht, e, hre, hCe, hte⟩ =>
      ⟨isRealizableTypeALCQ_iff.mpr ⟨I, e, hIMod, hte.symm⟩, t, ht, e, hre, hCe, hte⟩⟩
  let Spart : Finset (Finset (Finset (Concept NC NR))) := B.image TC
  have hSpartSub : Spart ⊆ allMosaicsALCQ.{u} O S \ Eset := by
    intro T' hT'
    rcases Finset.mem_image.mp hT' with ⟨C, hCB, rfl⟩
    rw [Finset.mem_sdiff, mem_allMosaicsALCQ_iff]
    refine ⟨?_, ?_⟩
    · rw [isMosaicALCQ_iff]
      intro t' ht'
      rcases (hTC_mem C t').mp ht' with ⟨_, _, e, _, _, rfl⟩
      exact isRealizableTypeALCQ_iff.mpr ⟨I, e, hIMod, rfl⟩
    · intro hInE
      obtain ⟨e₀, _, hCe₀⟩ := (mem_eval_nablaRole.mp (hdPt t₀ ht₀).2).1 C hCB
      rcases Finset.mem_image.mp (hBsub hCB) with ⟨P, _, hCeq⟩
      refine (hGen.separates (TC C) hInE).inconsistent I hIMod e₀ fun u hu => ?_
      rcases (hTC_mem C u).mp hu with ⟨_, _, e, _, hCe, hte⟩
      have huT : u ∈ Ttypes :=
        mem_allRealizableTypesALCQ_iff.mpr (isRealizableTypeALCQ_iff.mpr ⟨I, e, hIMod, hte.symm⟩)
      have heSep : e ∈ (sepN u).eval I :=
        entailsALCQ_iff.mp ((hGen.separates (TC C) hInE).entails u hu) I hIMod e
          (hte ▸ mem_eval_typeConj_typeOf S I e)
      have huP : u ∈ P := by
        rw [← hCeq, mem_eval_vPlusAtom] at hCe
        by_contra hnot
        exact (hCe u huT).2 hnot heSep
      rw [← hCeq, mem_eval_vPlusAtom] at hCe₀
      exact (hCe₀ u huT).1 huP
  refine ⟨w, hw, Spart, hSpartSub, isMosaicPartitionALCQ_iff.mpr ?_⟩
  let a : Finset (Concept NC NR) → Finset (Concept NC NR) →
      Finset (Finset (Finset (Concept NC NR))) := fun t t' =>
    (B.filter fun C => ∃ e : I.Domain,
      I.interpR r (dPt t) e ∧ e ∈ C.eval I ∧ typeOf S I e = t').image TC
  refine ⟨a, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ t'
    exact Finset.image_subset_image (Finset.filter_subset _ B)
  · intro t ht t' hpos
    obtain ⟨e, hre, hte⟩ := modelWitnessingFun_pos_iff.mp hpos
    obtain ⟨C, hCB, hCe⟩ := (mem_eval_nablaRole.mp (hdPt t ht).2).2 e hre
    exact ⟨TC C, Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hCB, e, hre, hCe, hte⟩, rfl⟩⟩
  · intro t ht t' T' hT'
    rcases Finset.mem_image.mp hT' with ⟨C, hCf, rfl⟩
    rcases (Finset.mem_filter.mp hCf).2 with ⟨e, hre, hCe, hte⟩
    exact (hTC_mem C t').mpr ⟨t, ht, e, hre, hCe, hte⟩
  · intro T' hT' t ht
    rcases Finset.mem_image.mp hT' with ⟨C, hCB, rfl⟩
    obtain ⟨e, hre, hCe⟩ := (mem_eval_nablaRole.mp (hdPt t ht).2).1 C hCB
    refine ⟨typeOf S I e, (hTC_mem C _).mpr ⟨t, ht, e, hre, hCe, rfl⟩,
      modelWitnessingFun_pos_iff.mpr ⟨e, hre, rfl⟩,
      Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hCB, e, hre, hCe, rfl⟩, rfl⟩⟩
  · intro t _ t'
    set c := ENat.card {e : I.Domain // I.interpR r (dPt t) e ∧ typeOf S I e = t'}
    have hle_c : ((a t t').card : ℕ∞) ≤ c := by
      let Bf := B.filter fun C => ∃ e : I.Domain,
        I.interpR r (dPt t) e ∧ e ∈ C.eval I ∧ typeOf S I e = t'
      have hcardImg : (a t t').card ≤ Bf.card := Finset.card_image_le
      let pick : {C // C ∈ Bf} →
          {e : I.Domain // I.interpR r (dPt t) e ∧ typeOf S I e = t'} := fun x =>
        let h := (Finset.mem_filter.mp x.2).2
        ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩
      have hinj : Function.Injective pick := by
        intro x y hxy
        have hxC := (Finset.mem_filter.mp x.2).1
        have hyC := (Finset.mem_filter.mp y.2).1
        have hxe := (Finset.mem_filter.mp x.2).2.choose_spec.2.1
        have hye := (Finset.mem_filter.mp y.2).2.choose_spec.2.1
        have hval : (pick x).1 = (pick y).1 := congrArg Subtype.val hxy
        dsimp only [pick] at hval
        rw [← hval] at hye
        exact Subtype.ext (vPlusSet_disjoint (hBsub hxC) (hBsub hyC) hxe hye)
      have h1 : ENat.card {C // C ∈ Bf} ≤ c := ENat.card_le_card_of_injective hinj
      have h2 : (Bf.card : ℕ∞) ≤ c := by
        simpa [ENat.card_eq_coe_fintype_card, Fintype.card_coe] using h1
      exact (Nat.cast_le.mpr hcardImg).trans h2
    exact hle_c.trans (card_le_modelWitnessingFun S I r (dPt t) t')

/-- **Lemma 10 (`lem:sepalcq`, `main.tex:567--574`, repaired allowing `B = ∅`)**:
If `sepN` is a general `ALC(sig)` separator for `Eset`, `T` is a mosaic violating existential
saturation at role `r ∈ sig.roles` in `Mset = allMosaicsALCQ O S \ Eset`, and `t₀ ∈ T`, then
setting `sep(t₀) = ¬ ⊓_{t ∈ T \ {t₀}} δ_r(t)` and `sep(t) = δ_r(t)` (`t ≠ t₀`) yields an
`ALC(sig)` separator for `T`. -/
theorem lemma_sepalcq [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {C₀ D₀ : Concept NC NR} {sig : Signature NC NR}
    {Eset : Finset (Finset (Finset (Concept NC NR)))}
    {sepN : Finset (Concept NC NR) → Concept NC NR}
    (hGen : IsGeneralALCSeparatorALCQ.{u} O sig Eset sepN)
    {T : Finset (Finset (Concept NC NR))}
    (hMos : IsMosaicALCQ.{u} O (alcqSub O C₀ D₀) T)
    {r : NR} (hr : r ∈ sig.roles)
    (hNoSat : ∀ w : Finset (Concept NC NR) → Finset (Concept NC NR) → ℕ∞,
      (∀ t ∈ T, IsWitnessingFunALCQ.{u} O (alcqSub O C₀ D₀) r t (w t)) →
      ∀ Spart ⊆ allMosaicsALCQ.{u} O (alcqSub O C₀ D₀) \ Eset,
        ¬ IsMosaicPartitionALCQ T w Spart)
    {t₀ : Finset (Concept NC NR)} (ht₀ : t₀ ∈ T) :
    let S := alcqSub O C₀ D₀
    let Ttypes := allRealizableTypesALCQ.{u} O S
    let sep : Finset (Concept NC NR) → Concept NC NR := fun t =>
      if t = t₀ then
        Concept.neg (Concept.bigAnd ((T.erase t₀).toList.map (deltaRole.{u} O Ttypes sepN r)))
      else deltaRole.{u} O Ttypes sepN r t
    IsPartialSeparatorALCQ.{u} O sig T sep := by
  classical
  dsimp only
  set S := alcqSub O C₀ D₀
  set Ttypes := allRealizableTypesALCQ.{u} O S
  -- Every `δ_r(t)` is in `ALC(sig)`.
  have hDeltaSig : ∀ t, (deltaRole.{u} O Ttypes sepN r t).IsALCSig sig := by
    intro t
    have hVplusSig : ∀ C ∈ vPlusSet Ttypes sepN, C.IsALCSig sig := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨P, _, rfl⟩
      exact vPlusAtom_isALCSig (fun u _ => hGen.isALCSig u)
    refine ⟨Concept.isALC_bigOr ?_, Concept.inSignature_bigOr ?_⟩
    · intro E hE
      rcases List.mem_map.mp hE with ⟨B, hB, rfl⟩
      have hBsub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hB)).1
      exact (nablaRole_isALCSig hr (fun C hC => hVplusSig C (hBsub hC))).isALC
    · intro E hE
      rcases List.mem_map.mp hE with ⟨B, hB, rfl⟩
      have hBsub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hB)).1
      exact (nablaRole_isALCSig hr (fun C hC => hVplusSig C (hBsub hC))).inSignature
  -- Every realizable type `t` satisfies `O ⊨ t ⊑ δ_r(t)` (repaired: `B = ∅` is included!).
  have hEntDelta : ∀ t, EntailsALCQ.{u} O (typeConj t) (deltaRole.{u} O Ttypes sepN r t) := by
    intro t
    rw [entailsALCQ_iff]
    intro I hI d hdt
    let B : Finset (Concept NC NR) :=
      (vPlusSet Ttypes sepN).filter fun C => ∃ e : I.Domain, I.interpR r d e ∧ e ∈ C.eval I
    have hBsub : B ⊆ vPlusSet Ttypes sepN := Finset.filter_subset _ _
    have hNab : d ∈ (nablaRole r B).eval I := by
      rw [mem_eval_nablaRole]
      refine ⟨fun C hC => (Finset.mem_filter.mp hC).2, fun e hre => ?_⟩
      obtain ⟨C, hCV, hCe⟩ := vPlusSet_partition Ttypes sepN I e
      exact ⟨C, Finset.mem_filter.mpr ⟨hCV, e, hre, hCe⟩, hCe⟩
    have hSatB : SatisfiableALCQ.{u} O (Concept.and (typeConj t) (nablaRole r B)) :=
      satisfiableALCQ_iff.mpr ⟨I, hI, d, by rw [Concept.eval_and]; exact ⟨hdt, hNab⟩⟩
    rw [deltaRole, Concept.mem_eval_bigOr]
    refine ⟨nablaRole r B, List.mem_map.mpr ⟨B, Finset.mem_toList.mpr ?_, rfl⟩, hNab⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBsub, hSatB⟩
  refine ⟨?_, ?_, ?_⟩
  · -- `isALCSig`
    intro t _
    split_ifs
    · refine ⟨Concept.isALC_neg.mpr (Concept.isALC_bigAnd ?_),
        Concept.inSignature_neg.mpr (Concept.inSignature_bigAnd ?_)⟩
      · intro E hE
        rcases List.mem_map.mp hE with ⟨u, _, rfl⟩
        exact (hDeltaSig u).isALC
      · intro E hE
        rcases List.mem_map.mp hE with ⟨u, _, rfl⟩
        exact (hDeltaSig u).inSignature
    · exact hDeltaSig t
  · -- `entails`
    intro t ht
    by_cases hEq : t = t₀
    · simp only [hEq, ite_true]
      subst t
      rw [entailsALCQ_iff]
      intro I0 hI0 d0 hd0t0
      rw [Concept.eval_neg, Set.mem_compl_iff]
      intro hAllDelta
      -- Pick the unique `B ⊆ V⁺` realized at `d0`.
      let B : Finset (Concept NC NR) :=
        (vPlusSet Ttypes sepN).filter fun C => ∃ e : I0.Domain, I0.interpR r d0 e ∧ e ∈ C.eval I0
      have hBsub : B ⊆ vPlusSet Ttypes sepN := Finset.filter_subset _ _
      have hNab0 : d0 ∈ (nablaRole r B).eval I0 := by
        rw [mem_eval_nablaRole]
        refine ⟨fun C hC => (Finset.mem_filter.mp hC).2, fun e hre => ?_⟩
        obtain ⟨C, hCV, hCe⟩ := vPlusSet_partition Ttypes sepN I0 e
        exact ⟨C, Finset.mem_filter.mpr ⟨hCV, e, hre, hCe⟩, hCe⟩
      -- Any `B' ⊆ V⁺` with `d0 ∈ ∇_r(B')^I0` must equal `B` (since `V⁺` is pairwise disjoint).
      have hBuniq : ∀ B' ⊆ vPlusSet Ttypes sepN, d0 ∈ (nablaRole r B').eval I0 → B' = B := by
        intro B' hB'sub hNab'
        ext C
        constructor
        · intro hCB'
          obtain ⟨e, hre, hCe⟩ := (mem_eval_nablaRole.mp hNab').1 C hCB'
          exact Finset.mem_filter.mpr ⟨hB'sub hCB', e, hre, hCe⟩
        · intro hCB
          obtain ⟨e, hre, hCe⟩ := (Finset.mem_filter.mp hCB).2
          obtain ⟨C', hC'B', hC'e⟩ := (mem_eval_nablaRole.mp hNab').2 e hre
          have hCC' : C = C' := vPlusSet_disjoint (hBsub hCB) (hB'sub hC'B') hCe hC'e
          exact hCC' ▸ hC'B'
      -- Therefore `t ⊓ ∇_r(B)` is satisfiable under `O` for EVERY `t ∈ T`.
      have hSatAll : ∀ u ∈ T, SatisfiableALCQ.{u} O (Concept.and (typeConj u) (nablaRole r B)) := by
        intro u huT
        by_cases huEq : u = t₀
        · subst u
          exact satisfiableALCQ_iff.mpr
            ⟨I0, hI0, d0, by rw [Concept.eval_and]; exact ⟨hd0t0, hNab0⟩⟩
        · have hdt : d0 ∈ (deltaRole.{u} O Ttypes sepN r u).eval I0 := by
            rw [Concept.mem_eval_bigAnd] at hAllDelta
            exact hAllDelta _ (List.mem_map.mpr
              ⟨u, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨huEq, huT⟩), rfl⟩)
          rw [deltaRole, Concept.mem_eval_bigOr] at hdt
          rcases hdt with ⟨_, hmem, hNab'⟩
          rcases List.mem_map.mp hmem with ⟨B', hB'mem, rfl⟩
          have hB'f := Finset.mem_filter.mp (Finset.mem_toList.mp hB'mem)
          have hEqB : B' = B := hBuniq B' (Finset.mem_powerset.mp hB'f.1) hNab'
          exact hEqB ▸ hB'f.2
      obtain ⟨w, hw, Spart, hSpartSub, hPart⟩ :=
        exists_mosaicPartition_of_nabla_sat hGen hMos ⟨t₀, ht₀⟩ hBsub hSatAll
      exact hNoSat w hw Spart hSpartSub hPart
    · simp only [hEq, ite_false]
      exact hEntDelta t
  · -- `inconsistent`
    intro I hI d hall
    have hdt₀ := hall t₀ ht₀
    simp only [ite_true, Concept.eval_neg, Set.mem_compl_iff] at hdt₀
    apply hdt₀
    rw [Concept.mem_eval_bigAnd]
    intro E hE
    rcases List.mem_map.mp hE with ⟨u, hu, rfl⟩
    have hu' := Finset.mem_erase.mp (Finset.mem_toList.mp hu)
    have hdu := hall u hu'.2
    simpa [hu'.1] using hdu

/-! ### Inductive ALCQ Mosaic Elimination and General Separators (`main.tex:556--604`) -/

/-- One round of ALCQ mosaic elimination: discard all bad mosaics from `M`. -/
noncomputable def alcqElimStep [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (S : Finset (Concept NC NR)) (sig : Signature NC NR)
    (M : Finset (Finset (Finset (Concept NC NR)))) :
    Finset (Finset (Finset (Concept NC NR))) := by
  classical
  exact M.filter fun T => ¬ IsBadMosaicALCQ.{u} O S sig M T

/-- `k`-step ALCQ mosaic elimination starting from `allMosaicsALCQ O S`. -/
noncomputable def alcqElim [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (S : Finset (Concept NC NR)) (sig : Signature NC NR) :
    ℕ → Finset (Finset (Finset (Concept NC NR)))
  | 0 => allMosaicsALCQ.{u} O S
  | k + 1 => alcqElimStep.{u} O S sig (alcqElim O S sig k)

theorem alcqElimStep_subset [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (S : Finset (Concept NC NR)) (sig : Signature NC NR)
    (M : Finset (Finset (Finset (Concept NC NR)))) :
    alcqElimStep.{u} O S sig M ⊆ M := by
  classical
  exact Finset.filter_subset _ M

theorem alcqElim_succ_subset [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (S : Finset (Concept NC NR)) (sig : Signature NC NR) (k : ℕ) :
    alcqElim.{u} O S sig (k + 1) ⊆ alcqElim.{u} O S sig k :=
  alcqElimStep_subset O S sig _

theorem alcqElim_subset_all [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (S : Finset (Concept NC NR)) (sig : Signature NC NR) (k : ℕ) :
    alcqElim.{u} O S sig k ⊆ allMosaicsALCQ.{u} O S := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih => exact (alcqElim_succ_subset O S sig k).trans ih

theorem alcqElim_fixedPoint [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (S : Finset (Concept NC NR)) (sig : Signature NC NR) :
    ∀ T ∈ alcqElim.{u} O S sig (allMosaicsALCQ.{u} O S).card,
      ¬ IsBadMosaicALCQ.{u} O S sig (alcqElim.{u} O S sig (allMosaicsALCQ.{u} O S).card) T := by
  classical
  set N := (allMosaicsALCQ.{u} O S).card
  have hstab : ∃ k ≤ N, alcqElim.{u} O S sig (k + 1) = alcqElim.{u} O S sig k := by
    by_contra hall
    push Not at hall
    have hlt : ∀ k ≤ N, (alcqElim.{u} O S sig (k + 1)).card < (alcqElim.{u} O S sig k).card := by
      intro k hk
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨alcqElim_succ_subset O S sig k, hall k hk⟩)
    have hdrop : ∀ k ≤ N + 1, (alcqElim.{u} O S sig k).card + k ≤ N := by
      intro k
      induction k with
      | zero => intro _; simp [alcqElim, N]
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hlt k (by omega)
        omega
    have hfin := hdrop (N + 1) le_rfl
    omega
  rcases hstab with ⟨k, hk, hEq⟩
  have hconst : ∀ j, alcqElim.{u} O S sig (k + j) = alcqElim.{u} O S sig k := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc, alcqElim, ih]
      exact hEq
  have hN : alcqElim.{u} O S sig N = alcqElim.{u} O S sig k := by
    have := hconst (N - k)
    rwa [Nat.add_sub_cancel' hk] at this
  intro T hT
  rw [hN, ← hEq] at hT
  have hT' := (Finset.mem_filter.mp hT).2
  rwa [hN]

/-- Adding a single newly separated mosaic `T` extends a general `ALC(sig)` separator
(`main.tex:602--603`). -/
theorem isGeneralALCSeparatorALCQ_insert [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {sig : Signature NC NR}
    {Eset : Finset (Finset (Finset (Concept NC NR)))}
    {sepN : Finset (Concept NC NR) → Concept NC NR}
    (hGen : IsGeneralALCSeparatorALCQ.{u} O sig Eset sepN)
    {T : Finset (Finset (Concept NC NR))}
    {sepT : Finset (Concept NC NR) → Concept NC NR}
    (hSepT : IsPartialSeparatorALCQ.{u} O sig T sepT) :
    let sepNext : Finset (Concept NC NR) → Concept NC NR := fun t =>
      if t ∈ T then Concept.and (sepT t) (sepN t) else sepN t
    IsGeneralALCSeparatorALCQ.{u} O sig (insert T Eset) sepNext := by
  classical
  dsimp only
  have hEntNext : ∀ t, EntailsALCQ.{u} O
      (if t ∈ T then Concept.and (sepT t) (sepN t) else sepN t) (sepN t) := by
    intro t
    rw [entailsALCQ_iff]
    intro I hI d hd
    split_ifs at hd with h
    · exact (Concept.eval_and I (sepT t) (sepN t) ▸ hd).2
    · exact hd
  refine ⟨?_, ?_, ?_⟩
  · intro t
    split_ifs with h
    · exact ⟨Concept.isALC_and_iff.mpr ⟨(hSepT.isALCSig t h).isALC, (hGen.isALCSig t).isALC⟩,
        Concept.inSignature_and_iff.mpr
          ⟨(hSepT.isALCSig t h).inSignature, (hGen.isALCSig t).inSignature⟩⟩
    · exact hGen.isALCSig t
  · intro t
    rw [entailsALCQ_iff]
    intro I hI d hd
    split_ifs with h
    · rw [Concept.eval_and]
      exact ⟨entailsALCQ_iff.mp (hSepT.entails t h) I hI d hd,
        entailsALCQ_iff.mp (hGen.entails_all t) I hI d hd⟩
    · exact entailsALCQ_iff.mp (hGen.entails_all t) I hI d hd
  · intro U hU
    rcases Finset.mem_insert.mp hU with rfl | hUE
    · refine ⟨fun t ht => ?_, fun t ht => entailsALCQ_iff.mpr fun I hI d hd => ?_,
        fun I hI d hall => ?_⟩
      · simp only [ht, ite_true]
        exact ⟨Concept.isALC_and_iff.mpr ⟨(hSepT.isALCSig t ht).isALC, (hGen.isALCSig t).isALC⟩,
          Concept.inSignature_and_iff.mpr
            ⟨(hSepT.isALCSig t ht).inSignature, (hGen.isALCSig t).inSignature⟩⟩
      · simp only [ht, ite_true, Concept.eval_and]
        exact ⟨entailsALCQ_iff.mp (hSepT.entails t ht) I hI d hd,
          entailsALCQ_iff.mp (hGen.entails_all t) I hI d hd⟩
      · exact hSepT.inconsistent I hI d fun t ht => by
          have hdt := hall t ht
          simp only [ht, ite_true, Concept.eval_and] at hdt
          exact hdt.1
    · refine ⟨fun t _ => ?_, fun t ht => entailsALCQ_iff.mpr fun I hI d hd => ?_,
        fun I hI d hall => ?_⟩
      · split_ifs with h
        · exact ⟨Concept.isALC_and_iff.mpr ⟨(hSepT.isALCSig t h).isALC, (hGen.isALCSig t).isALC⟩,
            Concept.inSignature_and_iff.mpr
              ⟨(hSepT.isALCSig t h).inSignature, (hGen.isALCSig t).inSignature⟩⟩
        · exact hGen.isALCSig t
      · split_ifs with h
        · rw [Concept.eval_and]
          exact ⟨entailsALCQ_iff.mp (hSepT.entails t h) I hI d hd,
            entailsALCQ_iff.mp ((hGen.separates U hUE).entails t ht) I hI d hd⟩
        · exact entailsALCQ_iff.mp ((hGen.separates U hUE).entails t ht) I hI d hd
      · exact (hGen.separates U hUE).inconsistent I hI d fun t ht =>
          entailsALCQ_iff.mp (hEntNext t) I hI d (hall t ht)

/-- Every mosaic eliminated by `alcqElim` admits a general `ALC(sig)` separator
(`main.tex:556--604`). -/
theorem alcqElim_general_separator [DecidableEq NC] [DecidableEq NR]
    (O : ALCQOntology NC NR) (C₀ D₀ : Concept NC NR) (sig : Signature NC NR) (k : ℕ) :
    ∃ sep, IsGeneralALCSeparatorALCQ.{u} O sig
      (allMosaicsALCQ.{u} O (alcqSub O C₀ D₀) \ alcqElim.{u} O (alcqSub O C₀ D₀) sig k) sep := by
  classical
  set S := alcqSub O C₀ D₀
  induction k with
  | zero =>
    simp only [alcqElim, Finset.sdiff_self]
    exact ⟨fun _ => Concept.top, ⟨fun _ => ⟨by simp, by simp⟩,
      fun _ => entailsALCQ_iff.mpr fun _ _ _ _ => by simp,
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩⟩
  | succ k ih =>
    rcases ih with ⟨sepK, hGenK⟩
    set E_k := allMosaicsALCQ.{u} O S \ alcqElim.{u} O S sig k
    set newlyElim := alcqElim.{u} O S sig k \ alcqElim.{u} O S sig (k + 1)
    have hE_succ : allMosaicsALCQ.{u} O S \ alcqElim.{u} O S sig (k + 1) = newlyElim ∪ E_k := by
      ext T
      simp only [newlyElim, E_k, Finset.mem_sdiff, Finset.mem_union]
      have hsub := alcqElim_succ_subset.{u} O S sig k
      have hall := alcqElim_subset_all.{u} O S sig k
      exact ⟨fun ⟨hAll, hNotS⟩ => if hK : T ∈ alcqElim.{u} O S sig k then Or.inl ⟨hK, hNotS⟩
          else Or.inr ⟨hAll, hK⟩,
        fun h => h.elim (fun ⟨hK, hNotS⟩ => ⟨hall hK, hNotS⟩)
          (fun ⟨hAll, hNotK⟩ => ⟨hAll, fun hS => hNotK (hsub hS)⟩)⟩
    have hNewBad : ∀ T ∈ newlyElim,
        IsMosaicALCQ.{u} O S T ∧ IsBadMosaicALCQ.{u} O S sig (alcqElim.{u} O S sig k) T := by
      intro T hT
      rcases Finset.mem_sdiff.mp hT with ⟨hK, hNotS⟩
      refine ⟨mem_allMosaicsALCQ_iff.mp (alcqElim_subset_all.{u} O S sig k hK), ?_⟩
      by_contra hNotBad
      exact hNotS (Finset.mem_filter.mpr ⟨hK, hNotBad⟩)
    -- Insert each newly eliminated mosaic one by one using `isGeneralALCSeparatorALCQ_insert`.
    suffices h : ∀ D : Finset (Finset (Finset (Concept NC NR))), D ⊆ newlyElim →
        ∃ sep, IsGeneralALCSeparatorALCQ.{u} O sig (D ∪ E_k) sep by
      rw [hE_succ]
      exact h newlyElim (Finset.Subset.refl _)
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _; simpa using ⟨sepK, hGenK⟩
    | @insert T D hTD ihD =>
      intro hSub
      have hSubD : D ⊆ newlyElim := fun U hU => hSub (Finset.mem_insert_of_mem hU)
      obtain ⟨sepD, hGenD⟩ := ihD hSubD
      have ⟨hMosT, hBadT⟩ := hNewBad T (hSub (Finset.mem_insert_self T D))
      -- Construct a separator `sepT` for `T` depending on which condition `T` violates.
      have hSepT : ∃ sepT, IsPartialSeparatorALCQ.{u} O sig T sepT := by
        rcases isBadMosaicALCQ_iff.mp hBadT with hAt | hEx
        · -- Violates Atomic Consistency: pick `A ∈ sig.concepts` distinguishing two types in `T`.
          have hexA : ∃ A ∈ sig.concepts,
              (∃ t ∈ T, Concept.atom A ∈ t) ∧ (∃ t ∈ T, Concept.atom A ∉ t) := by
            by_contra hno
            apply hAt
            rw [satisfiesAtomicConsistencyALCQ_iff]
            intro t₁ ht₁ t₂ ht₂ A hA
            constructor
            · intro h1
              by_contra h2
              exact hno ⟨A, hA, ⟨t₁, ht₁, h1⟩, ⟨t₂, ht₂, h2⟩⟩
            · intro h2
              by_contra h1
              exact hno ⟨A, hA, ⟨t₂, ht₂, h2⟩, ⟨t₁, ht₁, h1⟩⟩
          rcases hexA with ⟨A, hA, ⟨t₁, ht₁, hAt₁⟩, ⟨t₂, ht₂, hnAt₂⟩⟩
          have hAtomS : Concept.atom A ∈ S :=
            isRealizableTypeALCQ_subset (isMosaicALCQ_iff.mp hMosT t₁ ht₁) hAt₁
          have hNegAtomS : Concept.neg (Concept.atom A) ∈ S := by
            have hA' : Concept.atom A ∈ Concept.negClosure (alcqRawSub O C₀ D₀) := by
              rw [← alcqSub_eq O C₀ D₀]; exact hAtomS
            have := Concept.dotNeg_mem_negClosure_of_closed
              (fun F hF => alcqRawSub_sub hF (Concept.mem_rawSubconcepts_neg F)) hA'
            simpa [S, alcqSub_eq] using this
          let sepA : Finset (Concept NC NR) → Concept NC NR := fun t =>
            if Concept.atom A ∈ t then Concept.atom A else Concept.neg (Concept.atom A)
          refine ⟨sepA, ?_, ?_, ?_⟩
          · intro t _
            dsimp only [sepA]
            split_ifs
            · exact ⟨by simp, by simpa using hA⟩
            · exact ⟨by simp, by simpa using hA⟩
          · intro t ht
            rw [entailsALCQ_iff]
            intro I hI d hdt
            dsimp only [sepA]
            split_ifs with hAt
            · exact (mem_eval_typeConj.mp hdt) (Concept.atom A) hAt
            · rcases isRealizableTypeALCQ_iff.mp (isMosaicALCQ_iff.mp hMosT t ht) with
                ⟨J, eJ, _, hteJ⟩
              have hNegMem : Concept.neg (Concept.atom A) ∈ t := by
                rw [hteJ, mem_typeOf_iff] at hAt ⊢
                refine ⟨hNegAtomS, ?_⟩
                rw [Concept.eval_neg, Set.mem_compl_iff]
                exact fun he => hAt ⟨hAtomS, he⟩
              exact (mem_eval_typeConj.mp hdt) (Concept.neg (Concept.atom A)) hNegMem
          · intro I hI d hall
            have h1 := hall t₁ ht₁
            have h2 := hall t₂ ht₂
            dsimp only [sepA] at h1 h2
            simp only [hAt₁, ite_true, hnAt₂, ite_false, Concept.eval_neg,
              Set.mem_compl_iff] at h1 h2
            exact h2 h1
        · -- Violates Existential Saturation in `alcqElim O S sig k = allMosaics \ E_k`.
          -- Notice `D ∪ E_k ⊇ E_k`, so `allMosaics \ (D ∪ E_k) ⊆ alcqElim O S sig k`!
          have hSubK : allMosaicsALCQ.{u} O S \ (D ∪ E_k) ⊆ alcqElim.{u} O S sig k := by
            intro U hU
            rcases Finset.mem_sdiff.mp hU with ⟨hAll, hNotDE⟩
            by_contra hNotK
            exact hNotDE (Finset.mem_union_right D (Finset.mem_sdiff.mpr ⟨hAll, hNotK⟩))
          have hTne : T.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            subst hemp
            apply hEx
            rw [satisfiesExistentialSaturationALCQ_iff]
            intro r _
            refine ⟨fun _ _ => 0, fun _ h => False.elim (Finset.notMem_empty _ h),
              ∅, Finset.empty_subset _, isMosaicPartitionALCQ_iff.mpr ⟨fun _ _ => ∅,
                fun _ h => False.elim (Finset.notMem_empty _ h),
                fun _ h => False.elim (Finset.notMem_empty _ h),
                fun _ h => False.elim (Finset.notMem_empty _ h),
                fun _ h => False.elim (Finset.notMem_empty _ h),
                fun _ h => False.elim (Finset.notMem_empty _ h)⟩⟩
          obtain ⟨t₀, ht₀⟩ := hTne
          have hexR : ∃ r ∈ sig.roles,
              ∀ w : Finset (Concept NC NR) → Finset (Concept NC NR) → ℕ∞,
                (∀ t ∈ T, IsWitnessingFunALCQ.{u} O S r t (w t)) →
                ∀ Spart ⊆ allMosaicsALCQ.{u} O S \ (D ∪ E_k),
                  ¬ IsMosaicPartitionALCQ T w Spart := by
            by_contra hno
            push Not at hno
            apply hEx
            rw [satisfiesExistentialSaturationALCQ_iff]
            intro r hr
            obtain ⟨w, hw, Spart, hSsub, hpart⟩ := hno r hr
            exact ⟨w, hw, Spart, hSsub.trans hSubK, hpart⟩
          rcases hexR with ⟨r, hr, hNoSat⟩
          exact ⟨_, lemma_sepalcq hGenD hMosT hr hNoSat ht₀⟩
      rcases hSepT with ⟨sepT, hSepT⟩
      rw [Finset.insert_union]
      exact ⟨_, isGeneralALCSeparatorALCQ_insert hGenD hSepT⟩

/-! ### Partial-vs-Complete Separability for ALCQ and Lemma 1 (`lem:criterion`) -/

/-- Partial-vs-complete separability for ALCQ concept sets (`main.tex:608`, analog of Lemma 6). -/
theorem lemma_partial_vs_complete_alcq [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {C₀ D₀ : Concept NC NR} {sig : Signature NC NR}
    {Cmc : Finset (Concept NC NR)} (hCmc : Cmc ⊆ alcqSub O C₀ D₀) :
    IsALCSeparableALCQ.{u} O sig Cmc ↔
      ∀ T, IsSetCompletionALCQ.{u} O (alcqSub O C₀ D₀) Cmc T →
        ∃ sepT, IsPartialSeparatorALCQ.{u} O sig T sepT := by
  classical
  set S := alcqSub O C₀ D₀
  constructor
  · intro hSep T hComp0
    rcases isSetCompletionALCQ_iff.mp hComp0 with ⟨_, hComp⟩
    rcases (isALCSeparableALCQ_iff.mp hSep) with ⟨sep, hsep⟩
    let sepT : Finset (Concept NC NR) → Concept NC NR := fun t =>
      Concept.bigAnd ((Cmc.filter fun C => C ∈ t).toList.map sep)
    refine ⟨sepT, ?_, ?_, ?_⟩
    · intro t _
      refine ⟨Concept.isALC_bigAnd ?_, Concept.inSignature_bigAnd ?_⟩
      · intro E hE
        rcases List.mem_map.mp hE with ⟨C, hC, rfl⟩
        exact (hsep.isALCSig C (Finset.mem_filter.mp (Finset.mem_toList.mp hC)).1).isALC
      · intro E hE
        rcases List.mem_map.mp hE with ⟨C, hC, rfl⟩
        exact (hsep.isALCSig C (Finset.mem_filter.mp (Finset.mem_toList.mp hC)).1).inSignature
    · intro t _
      rw [entailsALCQ_iff]
      intro I hI d hdt
      rw [Concept.mem_eval_bigAnd]
      intro E hE
      rcases List.mem_map.mp hE with ⟨C, hC, rfl⟩
      have hCf := Finset.mem_filter.mp (Finset.mem_toList.mp hC)
      exact entailsALCQ_iff.mp (hsep.entails C hCf.1) I hI d
        ((mem_eval_typeConj.mp hdt) C hCf.2)
    · intro I hI d hall
      refine hsep.inconsistent I hI d fun C hC => ?_
      obtain ⟨t, htT, hCt⟩ := hComp C hC
      have hdt := hall t htT
      rw [Concept.mem_eval_bigAnd] at hdt
      exact hdt (sep C) (List.mem_map.mpr
        ⟨C, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hC, hCt⟩), rfl⟩)
  · intro hAll
    let compMosaics := (allMosaicsALCQ.{u} O S).filter fun T => ∀ C ∈ Cmc, ∃ t ∈ T, C ∈ t
    have hCompSpec : ∀ T ∈ compMosaics, ∃ sepT, IsPartialSeparatorALCQ.{u} O sig T sepT := by
      intro T hT
      have hTf := Finset.mem_filter.mp hT
      exact hAll T (isSetCompletionALCQ_iff.mpr ⟨mem_allMosaicsALCQ_iff.mp hTf.1, hTf.2⟩)
    let pickSep : Finset (Finset (Concept NC NR)) → Finset (Concept NC NR) → Concept NC NR :=
      fun T => if h : T ∈ compMosaics then (hCompSpec T h).choose else fun _ => Concept.top
    have hpick : ∀ T (h : T ∈ compMosaics), IsPartialSeparatorALCQ.{u} O sig T (pickSep T) := by
      intro T h; simp only [pickSep, h, dite_true]; exact (hCompSpec T h).choose_spec
    let sepC : Concept NC NR → Concept NC NR := fun C =>
      Concept.bigOr (((allRealizableTypesALCQ.{u} O S).filter fun t => C ∈ t).toList.map fun t =>
        Concept.bigAnd ((compMosaics.filter fun T => t ∈ T).toList.map fun T => pickSep T t))
    refine isALCSeparableALCQ_iff.mpr ⟨sepC, ?_, ?_, ?_⟩
    · intro C _
      refine ⟨Concept.isALC_bigOr ?_, Concept.inSignature_bigOr ?_⟩
      · intro E hE
        rcases List.mem_map.mp hE with ⟨t, _, rfl⟩
        refine Concept.isALC_bigAnd ?_
        intro F hF
        rcases List.mem_map.mp hF with ⟨T, hT, rfl⟩
        have hTf := Finset.mem_filter.mp (Finset.mem_toList.mp hT)
        exact ((hpick T hTf.1).isALCSig t hTf.2).isALC
      · intro E hE
        rcases List.mem_map.mp hE with ⟨t, _, rfl⟩
        refine Concept.inSignature_bigAnd ?_
        intro F hF
        rcases List.mem_map.mp hF with ⟨T, hT, rfl⟩
        have hTf := Finset.mem_filter.mp (Finset.mem_toList.mp hT)
        exact ((hpick T hTf.1).isALCSig t hTf.2).inSignature
    · intro C hC
      rw [entailsALCQ_iff]
      intro I hI d hdC
      rw [Concept.mem_eval_bigOr]
      let t := typeOf S I d
      have htReal : IsRealizableTypeALCQ.{u} O S t := isRealizableTypeALCQ_iff.mpr ⟨I, d, hI, rfl⟩
      have hCt : C ∈ t := mem_typeOf_iff.mpr ⟨hCmc hC, hdC⟩
      refine ⟨Concept.bigAnd ((compMosaics.filter fun T => t ∈ T).toList.map fun T => pickSep T t),
        List.mem_map.mpr ⟨t, Finset.mem_toList.mpr (Finset.mem_filter.mpr
          ⟨mem_allRealizableTypesALCQ_iff.mpr htReal, hCt⟩), rfl⟩, ?_⟩
      rw [Concept.mem_eval_bigAnd]
      intro F hF
      rcases List.mem_map.mp hF with ⟨T, hT, rfl⟩
      have hTf := Finset.mem_filter.mp (Finset.mem_toList.mp hT)
      exact entailsALCQ_iff.mp ((hpick T hTf.1).entails t hTf.2) I hI d
        (mem_eval_typeConj_typeOf S I d)
    · intro I hI d hall
      have hexT : ∀ C ∈ Cmc, ∃ t ∈ allRealizableTypesALCQ.{u} O S, C ∈ t ∧
          ∀ T ∈ compMosaics, t ∈ T → d ∈ (pickSep T t).eval I := by
        intro C hC
        have hdC := hall C hC
        rw [Concept.mem_eval_bigOr] at hdC
        rcases hdC with ⟨_, hmem, hdAnd⟩
        rcases List.mem_map.mp hmem with ⟨t, htMem, rfl⟩
        have htf := Finset.mem_filter.mp (Finset.mem_toList.mp htMem)
        refine ⟨t, htf.1, htf.2, fun T hTM htT => ?_⟩
        rw [Concept.mem_eval_bigAnd] at hdAnd
        exact hdAnd (pickSep T t) (List.mem_map.mpr
          ⟨T, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hTM, htT⟩), rfl⟩)
      let T0 : Finset (Finset (Concept NC NR)) :=
        Cmc.attach.image fun x => (hexT x.1 x.2).choose
      have hT0Comp : T0 ∈ compMosaics := by
        refine Finset.mem_filter.mpr ⟨mem_allMosaicsALCQ_iff.mpr ?_, ?_⟩
        · rw [isMosaicALCQ_iff]
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨x, _, rfl⟩
          exact mem_allRealizableTypesALCQ_iff.mp (hexT x.1 x.2).choose_spec.1
        · intro C hC
          exact ⟨(hexT C hC).choose,
            Finset.mem_image.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, rfl⟩,
            (hexT C hC).choose_spec.2.1⟩
      refine (hpick T0 hT0Comp).inconsistent I hI d fun t ht => ?_
      rcases Finset.mem_image.mp ht with ⟨x, _, rfl⟩
      exact (hexT x.1 x.2).choose_spec.2.2 T0 hT0Comp ht

/-- **Lemma 1 (`lem:criterion`, `main.tex:255--265`) for ALCQ**: For any ALCQ ontology `O`,
ALCQ concepts `C, D`, and signature `sig`, an `ALC(sig)` interpolant for `O ⊨ C ⊑ D` exists iff
`C` and `¬D` are not jointly `~_{ALC, sig}`-consistent under `O`. -/
theorem lemma_criterion_alcq {O : ALCQOntology NC NR} {C D : Concept NC NR}
    {sig : Signature NC NR} :
    (∃ E : Concept NC NR, IsALCInterpolantALCQ.{u} O C D sig E) ↔
      ¬ JointlyBisimConsistentALCQ.{u} O C (Concept.neg D) sig := by
  classical
  constructor
  · rintro ⟨E, hE⟩
    exact not_jointlyBisimConsistentALCQ_of_interpolant hE
  · intro hNotCons
    set S := alcqSub O C (Concept.neg D)
    set N := (allMosaicsALCQ.{u} O S).card
    set Mstar := alcqElim.{u} O S sig N
    have hMstarMos : ∀ T ∈ Mstar, IsMosaicALCQ.{u} O S T :=
      fun T hT => mem_allMosaicsALCQ_iff.mp (alcqElim_subset_all.{u} O S sig N hT)
    have hMstarNoBad : ∀ T ∈ Mstar, ¬ IsBadMosaicALCQ.{u} O S sig Mstar T :=
      alcqElim_fixedPoint O S sig
    obtain ⟨sepGen, hGen⟩ := alcqElim_general_separator.{u} O C (Concept.neg D) sig N
    have hAllCompElim : ∀ T, IsSetCompletionALCQ.{u} O S {C, Concept.neg D} T →
        ∃ sepT, IsPartialSeparatorALCQ.{u} O sig T sepT := by
      intro T hTComp0
      rcases isSetCompletionALCQ_iff.mp hTComp0 with ⟨hTMos, hTComp⟩
      have hNotM : T ∉ Mstar := by
        intro hTM
        obtain ⟨t₁, ht₁, hCt₁⟩ := hTComp C (by simp)
        obtain ⟨t₂, ht₂, hnDt₂⟩ := hTComp (Concept.neg D) (by simp)
        exact hNotCons (lemma_alcq_joint_consistency.mpr
          ⟨Mstar, hMstarMos, hMstarNoBad, T, hTM, t₁, ht₁, t₂, ht₂, hCt₁, hnDt₂⟩)
      exact ⟨sepGen, hGen.separates T
        (Finset.mem_sdiff.mpr ⟨mem_allMosaicsALCQ_iff.mpr hTMos, hNotM⟩)⟩
    have hSub : ({C, Concept.neg D} : Finset (Concept NC NR)) ⊆ S := by
      intro E hE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with hEq | hEq
      · rw [hEq]; exact mem_alcqSub_left O C (Concept.neg D)
      · rw [hEq]; exact mem_alcqSub_right O C (Concept.neg D)
    have hSep := (lemma_partial_vs_complete_alcq hSub).mpr hAllCompElim
    rcases (isALCSeparableALCQ_iff.mp hSep) with ⟨sep, hsep⟩
    exact ⟨sep C, isALCInterpolantALCQ_of_separator hsep⟩

/-- **Unified Lemma 1 (`lem:criterion`, `main.tex:255--265`)**: Bisimulation criterion for the
existence of `ALC(sig)` interpolants under both ALCH ontologies (for ALC concepts) and ALCQ
ontologies (for arbitrary ALCQ concepts). -/
theorem lemma_criterion {O_H : ALCHOntology NC NR} {O_Q : ALCQOntology NC NR}
    {C_H D_H C_Q D_Q : Concept NC NR} (hCH : C_H.IsALC) (hDH : D_H.IsALC)
    {sig : Signature NC NR} :
    ((∃ E : Concept NC NR, IsALCInterpolantALCH.{u} O_H C_H D_H sig E) ↔
      ¬ JointlyBisimConsistentALCH.{u} O_H C_H (Concept.neg D_H) sig) ∧
    ((∃ E : Concept NC NR, IsALCInterpolantALCQ.{u} O_Q C_Q D_Q sig E) ↔
      ¬ JointlyBisimConsistentALCQ.{u} O_Q C_Q (Concept.neg D_Q) sig) :=
  ⟨lemma_criterion_alch hCH hDH, lemma_criterion_alcq⟩

end Papers.arxiv_2507_15689
