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

public import Papers.arxiv_2507_15689.Defs
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Tauto

/-!
# ALCH Mosaics, Polyadic Separators, and Criterion Lemma

This module formalizes the model-theoretic machinery of Section 3 (`sec:ALCH`, `main.tex:344--487`)
and the Appendix proof (`main.tex:643--665`):
* Syntactic role-hierarchy closure `EntailsRISyn` and its equivalence with semantic `EntailsRI`
  whenever `∃r.⊤` is satisfiable.
* Subconcept closure `alchSub`, types, realizability, ALCH type elimination, and mosaics.
* Lemma 5 (`lem:alc-joint-consistency`, `main.tex:375--379`, Appendix `main.tex:643--665`).
* Lemma 6 (`lem:partial vs complete`, `main.tex:402--429`), both for concept sets and partial-type
  sets.
* Inductive mosaic elimination and polyadic separator construction (`main.tex:431--485`).
* Lemma 1 (`lem:criterion`, `main.tex:255--265`) for ALCH ontologies and ALC concepts.

## Main results

* `Papers.arxiv_2507_15689.entailsRI_iff_entailsRISyn_of_sat`: equivalence of semantic and
  syntactic role entailment on satisfiable roles in ALCH.
* `Papers.arxiv_2507_15689.lemma_alc_joint_consistency`: Lemma 5 (`lem:alc-joint-consistency`).
* `Papers.arxiv_2507_15689.lemma_partial_vs_complete`: Lemma 6 (`lem:partial vs complete`).
* `Papers.arxiv_2507_15689.lemma_criterion_alch`: Lemma 1 (`lem:criterion`) for ALCH.
-/

public section

namespace Papers.arxiv_2507_15689

universe u uC uR

variable {NC : Type uC} {NR : Type uR}

/-! ### Role Hierarchy Closure -/

/-- Syntactic role-hierarchy entailment: reflexive-transitive closure of the RIs in `O`. -/
def EntailsRISyn (O : ALCHOntology NC NR) (r s : NR) : Prop :=
  Relation.ReflTransGen (fun a b => ⟨a, b⟩ ∈ O.ris) r s

theorem entailsRISyn_refl (O : ALCHOntology NC NR) (r : NR) : EntailsRISyn O r r :=
  Relation.ReflTransGen.refl

theorem entailsRISyn_trans {O : ALCHOntology NC NR} {r s t : NR}
    (h1 : EntailsRISyn O r s) (h2 : EntailsRISyn O s t) : EntailsRISyn O r t :=
  Relation.ReflTransGen.trans h1 h2

theorem entailsRISyn_of_mem {O : ALCHOntology NC NR} {r s : NR} (h : ⟨r, s⟩ ∈ O.ris) :
    EntailsRISyn O r s :=
  Relation.ReflTransGen.single h

theorem entailsRI_of_entailsRISyn {O : ALCHOntology NC NR} {r s : NR}
    (h : EntailsRISyn O r s) : EntailsRI.{u} O r s := by
  rw [entailsRI_iff]
  intro I hI
  induction h with
  | refl => intro _ _ hxy; exact hxy
  | tail _ hstep ih =>
    intro d e hxy
    exact (Interpretation.satisfiesRI_iff.mp (hI.ris _ hstep)) d e (ih d e hxy)

/-- Every role `s` with `EntailsRISyn O r s` lies in `{r} ∪ {ri.rhs | ri ∈ O.ris}`. -/
theorem mem_superRoles_bound [DecidableEq NR] {O : ALCHOntology NC NR} {r s : NR}
    (h : EntailsRISyn O r s) : s ∈ insert r (O.ris.image RoleInclusion.rhs) := by
  induction h with
  | refl => exact Finset.mem_insert_self r _
  | @tail b c _ hbc _ =>
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨b, c⟩, hbc, rfl⟩)

/-- Finite set of all syntactic superroles of `r` under `O`. -/
noncomputable def superRolesSyn [DecidableEq NR] (O : ALCHOntology NC NR) (r : NR) : Finset NR := by
  classical
  exact (insert r (O.ris.image RoleInclusion.rhs)).filter (fun s => EntailsRISyn O r s)

theorem mem_superRolesSyn_iff [DecidableEq NR] {O : ALCHOntology NC NR} {r s : NR} :
    s ∈ superRolesSyn O r ↔ EntailsRISyn O r s := by
  classical
  simp only [superRolesSyn, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_superRoles_bound h, h⟩⟩

/-- In ALCH, if `∃r.⊤` is satisfiable under `O`, then `O ⊨ r ⊑ s` iff `r ⊑*_O s`. -/
theorem entailsRI_iff_entailsRISyn_of_sat {O : ALCHOntology NC NR} {r s : NR}
    (hsat : SatisfiableALCH.{u} O (.existsRole r .top)) :
    EntailsRI.{u} O r s ↔ EntailsRISyn O r s := by
  refine ⟨fun hEnt => ?_, entailsRI_of_entailsRISyn⟩
  by_contra hnot
  rcases (satisfiableALCH_iff.mp hsat) with ⟨I, hI, d₀, hd₀⟩
  rw [Concept.mem_eval_existsRole] at hd₀
  rcases hd₀ with ⟨e₀, hre₀, _⟩
  classical
  -- Bit-flipping double cover: flips parity on roles `u` with `u ⊑*_O s`, unrestricted otherwise.
  let I' : Interpretation.{u} NC NR :=
    { Domain := I.Domain × Bool
      nonempty := ⟨(d₀, false)⟩
      interpC := fun A => {p | p.1 ∈ I.interpC A}
      interpR := fun u p q =>
        I.interpR u p.1 q.1 ∧ (EntailsRISyn O u s → p.2 ≠ q.2) }
  have hProj : ∀ (C : Concept NC NR), C.IsALC → ∀ (p : I'.Domain),
      p ∈ C.eval I' ↔ p.1 ∈ C.eval I := by
    intro C hALC
    induction C with
    | top => intro _; simp
    | atom A => intro _; simp [I']
    | neg C ih =>
      intro p
      simp [ih (Concept.isALC_neg.mp hALC) p]
    | and C D ihC ihD =>
      intro p
      have hCD := Concept.isALC_and_iff.mp hALC
      simp [ihC hCD.1 p, ihD hCD.2 p]
    | atLeast n u C ih =>
      obtain ⟨rfl, hCALC⟩ := Concept.isALC_atLeast_iff.mp hALC
      intro p
      rw [Concept.atLeast_one_eq_existsRole, Concept.mem_eval_existsRole,
        Concept.mem_eval_existsRole]
      constructor
      · rintro ⟨q, hq, hCq⟩
        exact ⟨q.1, hq.1, (ih hCALC q).mp hCq⟩
      · rintro ⟨y, huy, hCy⟩
        refine ⟨(y, !p.2), ⟨huy, fun _ => ?_⟩, (ih hCALC (y, !p.2)).mpr hCy⟩
        cases p.2 <;> simp
  have hI' : I'.ModelsALCH O := by
    refine ⟨fun ci hci => ?_, fun ri hri => ?_⟩
    · rw [Interpretation.satisfiesCI_iff]
      intro p hp
      have hALC := O.cis_isALC ci hci
      exact (hProj ci.rhs hALC.2 p).mpr
        ((Interpretation.satisfiesCI_iff.mp (hI.cis ci hci)) p.1 ((hProj ci.lhs hALC.1 p).mp hp))
    · rw [Interpretation.satisfiesRI_iff]
      intro p q ⟨hpq, hflip⟩
      refine ⟨(Interpretation.satisfiesRI_iff.mp (hI.ris ri hri)) p.1 q.1 hpq, fun hvs => ?_⟩
      exact hflip (entailsRISyn_trans (entailsRISyn_of_mem hri) hvs)
  have hr' : I'.interpR r (d₀, false) (e₀, false) :=
    ⟨hre₀, fun hrs => False.elim (hnot hrs)⟩
  have hs' := (entailsRI_iff.mp hEnt) I' hI' (d₀, false) (e₀, false) hr'
  exact hs'.2 (entailsRISyn_refl O s) rfl

theorem entailsRISyn_eq_or_mem_rhs {O : ALCHOntology NC NR} {r s : NR}
    (h : EntailsRISyn O r s) : s = r ∨ ∃ ri ∈ O.ris, ri.rhs = s := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail u v _ hmem _ => exact Or.inr ⟨⟨u, v⟩, hmem, rfl⟩

theorem entailsRISyn_closed {O : ALCHOntology NC NR} {r : NR} {P : NR → Prop}
    (hrefl : P r) (hstep : ∀ u v, P u → (⟨u, v⟩ : RoleInclusion NR) ∈ O.ris → P v)
    {s : NR} (h : EntailsRISyn O r s) : P s := by
  induction h with
  | refl => exact hrefl
  | @tail u v _ hmem ih => exact hstep u v ih hmem

/-! ### Subconcepts, Types, and Mosaics -/

/-- Raw subconcepts of `O`, `C₀`, and `D₀` (not closed under single negation). -/
def alchRawSub [DecidableEq NC] [DecidableEq NR] (O : ALCHOntology NC NR)
    (C₀ D₀ : Concept NC NR) : Finset (Concept NC NR) :=
  C₀.rawSubconcepts ∪ D₀.rawSubconcepts ∪
    O.cis.biUnion (fun ci => ci.lhs.rawSubconcepts ∪ ci.rhs.rawSubconcepts)

theorem alchRawSub_eq [DecidableEq NC] [DecidableEq NR] (O : ALCHOntology NC NR)
    (C₀ D₀ : Concept NC NR) :
    alchRawSub O C₀ D₀ = C₀.rawSubconcepts ∪ D₀.rawSubconcepts ∪
      O.cis.biUnion (fun ci => ci.lhs.rawSubconcepts ∪ ci.rhs.rawSubconcepts) := by
  simp [alchRawSub]

/-- Subconcept closure `sub(O, C₀, D₀)` closed under single negation. -/
def alchSub [DecidableEq NC] [DecidableEq NR] (O : ALCHOntology NC NR)
    (C₀ D₀ : Concept NC NR) : Finset (Concept NC NR) :=
  Concept.negClosure (alchRawSub O C₀ D₀)

theorem alchSub_eq [DecidableEq NC] [DecidableEq NR] (O : ALCHOntology NC NR)
    (C₀ D₀ : Concept NC NR) :
    alchSub O C₀ D₀ = Concept.negClosure (alchRawSub O C₀ D₀) := by
  simp [alchSub]

theorem mem_alchRawSub_left [DecidableEq NC] [DecidableEq NR]
    (O : ALCHOntology NC NR) (C₀ D₀ : Concept NC NR) :
    C₀ ∈ alchRawSub O C₀ D₀ := by
  simp [alchRawSub, Concept.self_mem_rawSubconcepts]

theorem mem_alchRawSub_right [DecidableEq NC] [DecidableEq NR]
    (O : ALCHOntology NC NR) (C₀ D₀ : Concept NC NR) :
    D₀ ∈ alchRawSub O C₀ D₀ := by
  simp [alchRawSub, Concept.self_mem_rawSubconcepts]

theorem alchRawSub_sub [DecidableEq NC] [DecidableEq NR] {O : ALCHOntology NC NR}
    {C₀ D₀ E F : Concept NC NR} (hE : E ∈ alchRawSub O C₀ D₀) (hF : F ∈ E.rawSubconcepts) :
    F ∈ alchRawSub O C₀ D₀ := by
  simp only [alchRawSub, Finset.mem_union, Finset.mem_biUnion] at hE ⊢
  rcases hE with (h | h) | ⟨ci, hci, h | h⟩
  · exact Or.inl (Or.inl (Concept.rawSubconcepts_sub h hF))
  · exact Or.inl (Or.inr (Concept.rawSubconcepts_sub h hF))
  · exact Or.inr ⟨ci, hci, Or.inl (Concept.rawSubconcepts_sub h hF)⟩
  · exact Or.inr ⟨ci, hci, Or.inr (Concept.rawSubconcepts_sub h hF)⟩

theorem alchRawSub_isALC [DecidableEq NC] [DecidableEq NR] {O : ALCHOntology NC NR}
    {C₀ D₀ : Concept NC NR} (hC₀ : C₀.IsALC) (hD₀ : D₀.IsALC) :
    ∀ E ∈ alchRawSub O C₀ D₀, E.IsALC := by
  intro E hE
  simp only [alchRawSub, Finset.mem_union, Finset.mem_biUnion] at hE
  rcases hE with (h | h) | ⟨ci, hci, h | h⟩
  · exact Concept.isALC_of_mem_rawSubconcepts hC₀ h
  · exact Concept.isALC_of_mem_rawSubconcepts hD₀ h
  · exact Concept.isALC_of_mem_rawSubconcepts (O.cis_isALC ci hci).1 h
  · exact Concept.isALC_of_mem_rawSubconcepts (O.cis_isALC ci hci).2 h

theorem alchSub_isALC [DecidableEq NC] [DecidableEq NR] {O : ALCHOntology NC NR}
    {C₀ D₀ : Concept NC NR} (hC₀ : C₀.IsALC) (hD₀ : D₀.IsALC) :
    ∀ E ∈ alchSub O C₀ D₀, E.IsALC := by
  intro E hE
  rcases Concept.mem_negClosure_iff.mp hE with h | ⟨F, hF, rfl⟩
  · exact alchRawSub_isALC hC₀ hD₀ E h
  · exact Concept.isALC_dotNeg.mpr (alchRawSub_isALC hC₀ hD₀ F hF)

theorem mem_alchSub_left [DecidableEq NC] [DecidableEq NR]
    (O : ALCHOntology NC NR) (C₀ D₀ : Concept NC NR) :
    C₀ ∈ alchSub O C₀ D₀ :=
  Concept.subset_negClosure _ (mem_alchRawSub_left O C₀ D₀)

theorem mem_alchSub_right [DecidableEq NC] [DecidableEq NR]
    (O : ALCHOntology NC NR) (C₀ D₀ : Concept NC NR) :
    D₀ ∈ alchSub O C₀ D₀ :=
  Concept.subset_negClosure _ (mem_alchRawSub_right O C₀ D₀)

theorem neg_mem_alchSub_right [DecidableEq NC] [DecidableEq NR]
    (O : ALCHOntology NC NR) (C₀ D₀ : Concept NC NR) :
    Concept.dotNeg D₀ ∈ alchSub O C₀ D₀ :=
  Concept.mem_negClosure_iff.mpr (Or.inr ⟨D₀, mem_alchRawSub_right O C₀ D₀, rfl⟩)

/-- Conjunction of a finite set of concepts `t`. -/
noncomputable def typeConj (t : Finset (Concept NC NR)) : Concept NC NR :=
  Concept.bigAnd t.toList

theorem mem_eval_typeConj {I : Interpretation.{u} NC NR} {t : Finset (Concept NC NR)}
    {d : I.Domain} :
    d ∈ (typeConj t).eval I ↔ ∀ E ∈ t, d ∈ E.eval I := by
  simp [typeConj, Concept.mem_eval_bigAnd]

/-- Type `tp_I(d)` of an element `d` in `I` with respect to concept set `S`. -/
noncomputable def typeOf (S : Finset (Concept NC NR))
    (I : Interpretation.{u} NC NR) (d : I.Domain) : Finset (Concept NC NR) := by
  classical
  exact S.filter (fun E => d ∈ E.eval I)

theorem mem_typeOf_iff {S : Finset (Concept NC NR)}
    {I : Interpretation.{u} NC NR} {d : I.Domain} {E : Concept NC NR} :
    E ∈ typeOf S I d ↔ E ∈ S ∧ d ∈ E.eval I := by
  classical
  simp [typeOf]

theorem typeOf_subset (S : Finset (Concept NC NR))
    (I : Interpretation.{u} NC NR) (d : I.Domain) :
    typeOf S I d ⊆ S := by
  intro E hE
  exact (mem_typeOf_iff.mp hE).1

theorem mem_eval_typeConj_typeOf
    (S : Finset (Concept NC NR)) (I : Interpretation.{u} NC NR) (d : I.Domain) :
    d ∈ (typeConj (typeOf S I d)).eval I := by
  rw [mem_eval_typeConj]
  intro E hE
  exact (mem_typeOf_iff.mp hE).2

/-- A subset `t ⊆ S` is a realizable type for an ALCH ontology `O` if `t = tp_I(d)` for some
model `I` of `O` and `d ∈ Δ^I`. -/
def IsRealizableTypeALCH (O : ALCHOntology NC NR)
    (S : Finset (Concept NC NR)) (t : Finset (Concept NC NR)) : Prop :=
  ∃ (I : Interpretation.{u} NC NR) (d : I.Domain), I.ModelsALCH O ∧ t = typeOf S I d

theorem isRealizableTypeALCH_iff {O : ALCHOntology NC NR}
    {S t : Finset (Concept NC NR)} :
    IsRealizableTypeALCH.{u} O S t ↔
      ∃ (I : Interpretation.{u} NC NR) (d : I.Domain), I.ModelsALCH O ∧ t = typeOf S I d :=
  Iff.rfl

theorem isRealizableTypeALCH_subset {O : ALCHOntology NC NR}
    {S t : Finset (Concept NC NR)} (ht : IsRealizableTypeALCH.{u} O S t) : t ⊆ S := by
  rcases ht with ⟨I, d, _, rfl⟩
  exact typeOf_subset S I d

/-- A mosaic for `O` is a finite set of realizable types for `O`. -/
def IsMosaicALCH (O : ALCHOntology NC NR)
    (S : Finset (Concept NC NR)) (T : Finset (Finset (Concept NC NR))) : Prop :=
  ∀ t ∈ T, IsRealizableTypeALCH.{u} O S t

theorem isMosaicALCH_iff {O : ALCHOntology NC NR}
    {S : Finset (Concept NC NR)} {T : Finset (Finset (Concept NC NR))} :
    IsMosaicALCH.{u} O S T ↔ ∀ t ∈ T, IsRealizableTypeALCH.{u} O S t := by
  simp [IsMosaicALCH]

/-- A type `t` is a completion of a concept `C` if `t` is realizable and `C ∈ t`. -/
def IsConceptCompletionALCH (O : ALCHOntology NC NR)
    (S : Finset (Concept NC NR)) (C : Concept NC NR) (t : Finset (Concept NC NR)) : Prop :=
  IsRealizableTypeALCH.{u} O S t ∧ C ∈ t

/-- A mosaic `T` is a completion of a concept set `Cmc` if `T` contains a completion of every
`C ∈ Cmc`. -/
def IsSetCompletionALCH (O : ALCHOntology NC NR)
    (S : Finset (Concept NC NR)) (Cmc : Finset (Concept NC NR))
    (T : Finset (Finset (Concept NC NR))) : Prop :=
  IsMosaicALCH.{u} O S T ∧ ∀ C ∈ Cmc, ∃ t ∈ T, C ∈ t

/-- A mosaic `T` is a completion of a partial-type set `Dmc` if `T` contains a realizable type
extending every `p ∈ Dmc`. -/
def IsPartialSetCompletionALCH (O : ALCHOntology NC NR)
    (S : Finset (Concept NC NR)) (Dmc : Finset (Finset (Concept NC NR)))
    (T : Finset (Finset (Concept NC NR))) : Prop :=
  IsMosaicALCH.{u} O S T ∧ ∀ p ∈ Dmc, ∃ t ∈ T, p ⊆ t

/-! ### Role-Successor Relation `t /_r`, `t ⇝_r t'`, and Bad Mosaics -/

/-- The projection `t_{/_r}`: single negations of concepts `C` for which `∃u.C ∈ S \ t` with
`r ⊑*_O u`. This accounts for role hierarchies and single-negation closure. -/
noncomputable def alchSlash [DecidableEq NC] [DecidableEq NR] (O : ALCHOntology NC NR)
    (S : Finset (Concept NC NR)) (t : Finset (Concept NC NR)) (r : NR) :
    Finset (Concept NC NR) := by
  classical
  exact (S.filter fun C =>
    ∃ u : NR, EntailsRISyn O r u ∧ Concept.existsRole u C ∈ S ∧ Concept.existsRole u C ∉ t).image
      Concept.dotNeg

theorem alchSlash_subset [DecidableEq NC] [DecidableEq NR] {O : ALCHOntology NC NR}
    {C₀ D₀ : Concept NC NR} {t : Finset (Concept NC NR)} {r : NR} :
    alchSlash O (alchSub O C₀ D₀) t r ⊆ alchSub O C₀ D₀ := by
  classical
  intro E hE
  simp only [alchSlash, Finset.mem_image, Finset.mem_filter] at hE
  rcases hE with ⟨F, ⟨hFS, _⟩, rfl⟩
  exact Concept.dotNeg_mem_negClosure_of_closed
    (fun D hD => alchRawSub_sub hD (Concept.mem_rawSubconcepts_neg D)) hFS

theorem alchSlash_mono_role [DecidableEq NC] [DecidableEq NR] {O : ALCHOntology NC NR}
    {S t : Finset (Concept NC NR)} {r u : NR} (hru : EntailsRISyn O r u) :
    alchSlash O S t u ⊆ alchSlash O S t r := by
  classical
  intro E hE
  simp only [alchSlash, Finset.mem_image, Finset.mem_filter] at hE ⊢
  rcases hE with ⟨F, ⟨hFS, v, huv, hvS, hvnt⟩, rfl⟩
  exact ⟨F, ⟨hFS, v, entailsRISyn_trans hru huv, hvS, hvnt⟩, rfl⟩

/-- Semantic soundness of `t_{/_r}`: if `d` realizes `t` and `(d, e) ∈ r^I`, then `e` realizes
`t_{/_r}`. -/
theorem alchSlash_subset_typeOf [DecidableEq NC] [DecidableEq NR] {O : ALCHOntology NC NR}
    {C₀ D₀ : Concept NC NR} {I : Interpretation.{u} NC NR} (hI : I.ModelsALCH O)
    {d e : I.Domain} {r : NR} (hr : I.interpR r d e) :
    alchSlash O (alchSub O C₀ D₀) (typeOf (alchSub O C₀ D₀) I d) r ⊆
      typeOf (alchSub O C₀ D₀) I e := by
  classical
  intro E hE
  have hES : E ∈ alchSub O C₀ D₀ := alchSlash_subset hE
  rw [mem_typeOf_iff]
  refine ⟨hES, ?_⟩
  simp only [alchSlash, Finset.mem_image, Finset.mem_filter] at hE
  rcases hE with ⟨F, ⟨_, u, hru, huS, hunt⟩, rfl⟩
  rw [Concept.mem_eval_dotNeg]
  intro hFe
  have hue : I.interpR u d e := (entailsRI_iff.mp (entailsRI_of_entailsRISyn hru)) I hI d e hr
  have hdEx : d ∈ (Concept.existsRole u F).eval I :=
    Concept.mem_eval_existsRole.mpr ⟨e, hue, hFe⟩
  exact hunt (mem_typeOf_iff.mpr ⟨huS, hdEx⟩)

/-- For any realizable type `t`, `O ⊨ t ⊑ ∀r. t_{/_r}`. -/
theorem entailsALCH_type_forall_alchSlash [DecidableEq NC] [DecidableEq NR] {O : ALCHOntology NC NR}
    {C₀ D₀ : Concept NC NR} {t : Finset (Concept NC NR)} (r : NR)
    (ht : IsRealizableTypeALCH.{u} O (alchSub O C₀ D₀) t) :
    EntailsALCH.{u} O (typeConj t)
      (.forallRole r (typeConj (alchSlash O (alchSub O C₀ D₀) t r))) := by
  rw [entailsALCH_iff]
  intro I hI d hd
  rw [Concept.mem_eval_forallRole]
  intro e hre
  rw [mem_eval_typeConj]
  intro E hE
  classical
  simp only [alchSlash, Finset.mem_image, Finset.mem_filter] at hE
  rcases hE with ⟨F, ⟨_, u, hru, huS, hunt⟩, rfl⟩
  -- Since `t` is realizable and `∃u.F ∈ S \ t`, its single negation `dotNeg (∃u.F) = ¬∃u.F ∈ t`.
  have hneg_mem : Concept.neg (.existsRole u F) ∈ t := by
    rcases ht with ⟨I₀, d₀, _, rfl⟩
    have hdot : Concept.dotNeg (.existsRole u F) ∈ alchSub O C₀ D₀ :=
      Concept.dotNeg_mem_negClosure_of_closed
        (fun D hD => alchRawSub_sub hD (Concept.mem_rawSubconcepts_neg D)) huS
    have hdot_eq : Concept.dotNeg (.existsRole u F) = Concept.neg (.existsRole u F) :=
      Concept.dotNeg_existsRole u F
    rw [hdot_eq] at hdot
    rw [mem_typeOf_iff] at hunt ⊢
    refine ⟨hdot, ?_⟩
    rw [Concept.eval_neg, Set.mem_compl_iff]
    intro hEx
    exact hunt ⟨huS, hEx⟩
  have hd_neg : d ∈ (Concept.neg (.existsRole u F)).eval I :=
    (mem_eval_typeConj.mp hd) _ hneg_mem
  rw [Concept.eval_neg, Set.mem_compl_iff, Concept.mem_eval_existsRole] at hd_neg
  rw [Concept.mem_eval_dotNeg]
  intro hFe
  have hue : I.interpR u d e := (entailsRI_iff.mp (entailsRI_of_entailsRISyn hru)) I hI d e hre
  exact hd_neg ⟨e, hue, hFe⟩

/-- Viable `r`-successor relation `t ⇝_r t'` between types: `t_{/_r} ⊆ t'`. -/
def alchViableSucc [DecidableEq NC] [DecidableEq NR] (O : ALCHOntology NC NR)
    (S : Finset (Concept NC NR)) (t : Finset (Concept NC NR)) (r : NR)
    (t' : Finset (Concept NC NR)) : Prop :=
  alchSlash O S t r ⊆ t'

theorem alchViableSucc_iff [DecidableEq NC] [DecidableEq NR] {O : ALCHOntology NC NR}
    {S t t' : Finset (Concept NC NR)} {r : NR} :
    alchViableSucc O S t r t' ↔ alchSlash O S t r ⊆ t' := by
  simp [alchViableSucc]

theorem mem_alchSlash_iff [DecidableEq NC] [DecidableEq NR] {O : ALCHOntology NC NR}
    {S t : Finset (Concept NC NR)} {r : NR} {E : Concept NC NR} :
    E ∈ alchSlash O S t r ↔
      ∃ F ∈ S, (∃ u, EntailsRISyn O r u ∧ Concept.existsRole u F ∈ S ∧
        Concept.existsRole u F ∉ t) ∧ Concept.dotNeg F = E := by
  classical
  simp [alchSlash, and_assoc]

/-- Viable `r`-successor relation `T ⇝_r T'` between mosaics. -/
def alchMosaicSucc [DecidableEq NC] [DecidableEq NR] (O : ALCHOntology NC NR)
    (S : Finset (Concept NC NR)) (r : NR)
    (T T' : Finset (Finset (Concept NC NR))) : Prop :=
  ∀ t ∈ T, ∃ t' ∈ T', alchViableSucc O S t r t'

theorem alchMosaicSucc_iff [DecidableEq NC] [DecidableEq NR] {O : ALCHOntology NC NR}
    {S : Finset (Concept NC NR)} {r : NR} {T T' : Finset (Finset (Concept NC NR))} :
    alchMosaicSucc O S r T T' ↔ ∀ t ∈ T, ∃ t' ∈ T', alchViableSucc O S t r t' := by
  simp [alchMosaicSucc]

/-- Atomic Consistency condition for a mosaic `T` with respect to `sig`. -/
def SatisfiesAtomicConsistency
    (sig : Signature NC NR) (T : Finset (Finset (Concept NC NR))) : Prop :=
  ∀ t ∈ T, ∀ t' ∈ T, ∀ A, A ∈ sig.concepts → (Concept.atom A ∈ t ↔ Concept.atom A ∈ t')

theorem satisfiesAtomicConsistency_iff
    {sig : Signature NC NR} {T : Finset (Finset (Concept NC NR))} :
    SatisfiesAtomicConsistency sig T ↔
      ∀ t ∈ T, ∀ t' ∈ T, ∀ A, A ∈ sig.concepts → (Concept.atom A ∈ t ↔ Concept.atom A ∈ t') := by
  simp [SatisfiesAtomicConsistency]

/-- Existential Saturation condition for a mosaic `T` in a mosaic set `M` (ALCH). -/
def SatisfiesExistentialSaturationALCH [DecidableEq NC] [DecidableEq NR]
    (O : ALCHOntology NC NR) (S : Finset (Concept NC NR)) (sig : Signature NC NR)
    (M : Finset (Finset (Finset (Concept NC NR))))
    (T : Finset (Finset (Concept NC NR))) : Prop :=
  ∀ t ∈ T, ∀ r C, Concept.existsRole r C ∈ t →
    ∃ T' ∈ M,
      (∃ t' ∈ T', C ∈ t' ∧ alchViableSucc O S t r t') ∧
      (∀ s, s ∈ sig.roles → EntailsRI.{u} O r s → alchMosaicSucc O S s T T')

theorem satisfiesExistentialSaturationALCH_iff [DecidableEq NC] [DecidableEq NR]
    {O : ALCHOntology NC NR} {S : Finset (Concept NC NR)} {sig : Signature NC NR}
    {M : Finset (Finset (Finset (Concept NC NR)))} {T : Finset (Finset (Concept NC NR))} :
    SatisfiesExistentialSaturationALCH.{u} O S sig M T ↔
      ∀ t ∈ T, ∀ r C, Concept.existsRole r C ∈ t →
        ∃ T' ∈ M,
          (∃ t' ∈ T', C ∈ t' ∧ alchViableSucc O S t r t') ∧
          (∀ s, s ∈ sig.roles → EntailsRI.{u} O r s → alchMosaicSucc O S s T T') := by
  simp [SatisfiesExistentialSaturationALCH]

/-- A mosaic `T` is bad in `M` if it violates Atomic Consistency or Existential Saturation. -/
def IsBadMosaicALCH [DecidableEq NC] [DecidableEq NR]
    (O : ALCHOntology NC NR) (S : Finset (Concept NC NR)) (sig : Signature NC NR)
    (M : Finset (Finset (Finset (Concept NC NR))))
    (T : Finset (Finset (Concept NC NR))) : Prop :=
  ¬ SatisfiesAtomicConsistency sig T ∨ ¬ SatisfiesExistentialSaturationALCH.{u} O S sig M T

theorem isBadMosaicALCH_iff [DecidableEq NC] [DecidableEq NR]
    {O : ALCHOntology NC NR} {S : Finset (Concept NC NR)} {sig : Signature NC NR}
    {M : Finset (Finset (Finset (Concept NC NR)))} {T : Finset (Finset (Concept NC NR))} :
    IsBadMosaicALCH.{u} O S sig M T ↔
      ¬ SatisfiesAtomicConsistency sig T ∨
        ¬ SatisfiesExistentialSaturationALCH.{u} O S sig M T := by
  simp [IsBadMosaicALCH]

/-- For any realizable type `t`, syntactic and semantic role entailment coincide in Existential
Saturation whenever `∃r.C ∈ t`. -/
theorem entailsRI_iff_entailsRISyn_of_exists_mem
    {O : ALCHOntology NC NR} {S t : Finset (Concept NC NR)}
    (ht : IsRealizableTypeALCH.{u} O S t) {r : NR} {C : Concept NC NR}
    (hEx : Concept.existsRole r C ∈ t) (s : NR) :
    EntailsRI.{u} O r s ↔ EntailsRISyn O r s := by
  refine entailsRI_iff_entailsRISyn_of_sat ?_
  rw [satisfiableALCH_iff]
  rcases ht with ⟨I, d, hI, rfl⟩
  have hd : d ∈ (Concept.existsRole r C).eval I := (mem_typeOf_iff.mp hEx).2
  rw [Concept.mem_eval_existsRole] at hd
  rcases hd with ⟨e, hre, _⟩
  exact ⟨I, hI, d, Concept.mem_eval_existsRole.mpr ⟨e, hre, by simp⟩⟩

/-! ### Lemma 5 (`lem:alc-joint-consistency`, `main.tex:375--379`, Appendix `main.tex:643--665`) -/

/-- **Lemma 5 (`lem:alc-joint-consistency`)**: `C₀` and `D₀` are jointly `~_{ALC, sig}`-consistent
under an ALCH ontology `O` iff there is a finite set `M*` of mosaics containing no bad mosaic and
containing some `T ∈ M*` with `t₁, t₂ ∈ T` such that `C₀ ∈ t₁` and `D₀ ∈ t₂`. -/
theorem lemma_alc_joint_consistency [DecidableEq NC] [DecidableEq NR]
    {O : ALCHOntology NC NR} {C₀ D₀ : Concept NC NR} (hC₀ : C₀.IsALC) (hD₀ : D₀.IsALC)
    {sig : Signature NC NR} :
    JointlyBisimConsistentALCH.{u} O C₀ D₀ sig ↔
      ∃ M : Finset (Finset (Finset (Concept NC NR))),
        (∀ T ∈ M, IsMosaicALCH.{u} O (alchSub O C₀ D₀) T) ∧
        (∀ T ∈ M, ¬ IsBadMosaicALCH.{u} O (alchSub O C₀ D₀) sig M T) ∧
        ∃ T ∈ M, ∃ t₁ ∈ T, ∃ t₂ ∈ T, C₀ ∈ t₁ ∧ D₀ ∈ t₂ := by
  classical
  set S := alchSub O C₀ D₀ with hS_def
  constructor
  · -- Forward direction: read off `M*` from `Σ`-bisimulation equivalence classes in a single model.
    intro hCons
    rcases jointlyBisimConsistentALCH_iff_single.mp hCons with ⟨I, d₁, d₂, hI, hC₁, hD₂, hB⟩
    let bisimClass : I.Domain → Finset (Finset (Concept NC NR)) := fun d =>
      S.powerset.filter (fun t => ∃ e : I.Domain, Bisimilar sig I d I e ∧ t = typeOf S I e)
    let M : Finset (Finset (Finset (Concept NC NR))) :=
      S.powerset.powerset.filter (fun T => ∃ d : I.Domain, T = bisimClass d)
    have hmemClass : ∀ d t, t ∈ bisimClass d ↔
        ∃ e : I.Domain, Bisimilar sig I d I e ∧ t = typeOf S I e := by
      intro d t
      simp only [bisimClass, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun ⟨e, hbe, hte⟩ => ⟨hte ▸ typeOf_subset S I e, e, hbe, hte⟩⟩
    have hmemM : ∀ T, T ∈ M ↔ ∃ d : I.Domain, T = bisimClass d := by
      intro T
      simp only [M, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · exact fun h => h.2
      · rintro ⟨d, rfl⟩
        refine ⟨fun t ht => Finset.mem_powerset.mpr ?_, d, rfl⟩
        rcases (hmemClass d t).mp ht with ⟨e, _, rfl⟩
        exact typeOf_subset S I e
    refine ⟨M, ?_, ?_, ?_⟩
    · intro T hT t ht
      rcases (hmemM T).mp hT with ⟨d, rfl⟩
      rcases (hmemClass d t).mp ht with ⟨e, _, rfl⟩
      exact ⟨I, e, hI, rfl⟩
    · intro T hT
      rcases (hmemM T).mp hT with ⟨d₀, rfl⟩
      intro hBad
      rcases hBad with hNotAtom | hNotSat
      · apply hNotAtom
        intro t ht t' ht' A hA
        rcases (hmemClass d₀ t).mp ht with ⟨e, hbe, rfl⟩
        rcases (hmemClass d₀ t').mp ht' with ⟨e', hbe', rfl⟩
        have hbee' : Bisimilar sig I e I e' := hbe.symm.trans hbe'
        rw [mem_typeOf_iff, mem_typeOf_iff]
        have hAtom := hbee'.eval_iff (Concept.isALC_atom A) ((Concept.inSignature_atom A).mpr hA)
        exact ⟨fun ⟨hAS, hAe⟩ => ⟨hAS, hAtom.mp hAe⟩, fun ⟨hAS, hAe'⟩ => ⟨hAS, hAtom.mpr hAe'⟩⟩
      · apply hNotSat
        intro t ht r C hEx
        rcases (hmemClass d₀ t).mp ht with ⟨d, hbd, rfl⟩
        have hdEx : d ∈ (Concept.existsRole r C).eval I := (mem_typeOf_iff.mp hEx).2
        rw [Concept.mem_eval_existsRole] at hdEx
        rcases hdEx with ⟨d', hrd', hCd'⟩
        refine ⟨bisimClass d', (hmemM _).mpr ⟨d', rfl⟩, ?_, ?_⟩
        · refine ⟨typeOf S I d', (hmemClass d' _).mpr ⟨d', Bisimilar.refl I d', rfl⟩, ?_, ?_⟩
          · rw [mem_typeOf_iff]
            have hExRaw : Concept.existsRole r C ∈ alchRawSub O C₀ D₀ := by
              have hExS := (mem_typeOf_iff.mp hEx).1
              exact Concept.mem_of_mem_negClosure_not_neg
                (fun D hD => alchRawSub_sub hD (Concept.mem_rawSubconcepts_neg D))
                (fun D h => by rw [← Concept.atLeast_one_eq_existsRole] at h; cases h) hExS
            have hCRaw : C ∈ alchRawSub O C₀ D₀ :=
              alchRawSub_sub hExRaw (Concept.mem_rawSubconcepts_existsRole r C)
            exact ⟨Concept.subset_negClosure _ hCRaw, hCd'⟩
          · exact alchSlash_subset_typeOf hI hrd'
        · intro s hs hEnt t₁ ht₁
          rcases (hmemClass d₀ t₁).mp ht₁ with ⟨e₁, hbe₁, rfl⟩
          have hde₁ : Bisimilar sig I d I e₁ := hbd.symm.trans hbe₁
          have hsd' : I.interpR s d d' := (entailsRI_iff.mp hEnt) I hI d d' hrd'
          rcases (bisimilar_iff.mp hde₁) with ⟨Z, hZ, hZde₁⟩
          obtain ⟨e₁', hse₁', hZd'e₁'⟩ := hZ.forth hZde₁ s hs d' hsd'
          refine ⟨typeOf S I e₁',
            (hmemClass d' _).mpr ⟨e₁', bisimilar_iff.mpr ⟨Z, hZ, hZd'e₁'⟩, rfl⟩, ?_⟩
          exact alchSlash_subset_typeOf hI hse₁'
    · refine ⟨bisimClass d₁, (hmemM _).mpr ⟨d₁, rfl⟩,
        typeOf S I d₁, (hmemClass d₁ _).mpr ⟨d₁, Bisimilar.refl I d₁, rfl⟩,
        typeOf S I d₂, (hmemClass d₁ _).mpr ⟨d₂, hB, rfl⟩,
        mem_typeOf_iff.mpr ⟨mem_alchSub_left O C₀ D₀, hC₁⟩,
        mem_typeOf_iff.mpr ⟨mem_alchSub_right O C₀ D₀, hD₂⟩⟩
  · -- Backward direction: canonical mosaic model on `{(t, T) | T ∈ M, t ∈ T}` lifted to `u`.
    rintro ⟨M, hMos, hNoBad, Tstar, hTstar, t₁, ht₁, t₂, ht₂, hC₀t₁, hD₀t₂⟩
    let DomFin : Finset (Finset (Concept NC NR) × Finset (Finset (Concept NC NR))) :=
      M.biUnion (fun T => T.image (fun t => (t, T)))
    have hDomMem : ∀ p : Finset (Concept NC NR) × Finset (Finset (Concept NC NR)),
        p ∈ DomFin ↔ p.2 ∈ M ∧ p.1 ∈ p.2 := by
      intro ⟨t, T⟩
      simp only [DomFin, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨T', hT'M, t', ht'T', rfl, rfl⟩
        exact ⟨hT'M, ht'T'⟩
      · rintro ⟨hTM, htT⟩
        exact ⟨T, hTM, t, htT, rfl, rfl⟩
    let Dom0 := {p : Finset (Concept NC NR) × Finset (Finset (Concept NC NR)) // p ∈ DomFin}
    have hDom0_mem2 : ∀ x : Dom0, x.1.2 ∈ M := fun x => ((hDomMem x.1).mp x.2).1
    have hDom0_mem1 : ∀ x : Dom0, x.1.1 ∈ x.1.2 := fun x => ((hDomMem x.1).mp x.2).2
    -- Embed `Dom0` via `Fin (Fintype.card Dom0)` to build a `Type 0` model, then `ulift` to `u`.
    let eFin : Dom0 ≃ Fin (Fintype.card Dom0) := Fintype.equivFin Dom0
    let I₀ : Interpretation.{0} NC NR :=
      { Domain := Fin (Fintype.card Dom0)
        nonempty := ⟨eFin ⟨(t₁, Tstar), (hDomMem _).mpr ⟨hTstar, ht₁⟩⟩⟩
        interpC := fun A => {x | Concept.atom A ∈ (eFin.symm x).1.1}
        interpR := fun r x y =>
          alchViableSucc O S (eFin.symm x).1.1 r (eFin.symm y).1.1 ∧
            ∀ s, s ∈ sig.roles → EntailsRISyn O r s →
              alchMosaicSucc O S s (eFin.symm x).1.2 (eFin.symm y).1.2 }
    -- Truth Lemma: for every `E ∈ alchRawSub O C₀ D₀` and every `x`, `x ∈ E.eval I₀ ↔ E ∈ t(x)`.
    have hTruthRaw : ∀ E ∈ alchRawSub O C₀ D₀, ∀ (x : I₀.Domain),
        x ∈ E.eval I₀ ↔ E ∈ (eFin.symm x).1.1 := by
      intro E
      induction E with
      | top =>
        intro hRaw x
        simp only [Concept.eval_top, Set.mem_univ, true_iff]
        have hReal := hMos _ (hDom0_mem2 (eFin.symm x)) _ (hDom0_mem1 (eFin.symm x))
        rcases hReal with ⟨J, d, _, hEq⟩
        rw [hEq, mem_typeOf_iff]
        exact ⟨Concept.subset_negClosure _ hRaw, by simp⟩
      | atom A =>
        intro _ x
        simp only [Concept.eval_atom, I₀]
        rfl
      | neg C ih =>
        intro hRaw x
        have hCRaw : C ∈ alchRawSub O C₀ D₀ :=
          alchRawSub_sub hRaw (Concept.mem_rawSubconcepts_neg C)
        rw [Concept.eval_neg, Set.mem_compl_iff, ih hCRaw x]
        have hReal := hMos _ (hDom0_mem2 (eFin.symm x)) _ (hDom0_mem1 (eFin.symm x))
        rcases hReal with ⟨J, d, _, hEq⟩
        rw [hEq, mem_typeOf_iff, mem_typeOf_iff]
        simp only [Concept.eval_neg, Set.mem_compl_iff]
        exact ⟨fun h => ⟨Concept.subset_negClosure _ hRaw,
            fun hC => h ⟨Concept.subset_negClosure _ hCRaw, hC⟩⟩,
          fun ⟨_, hnC⟩ ⟨_, hC⟩ => hnC hC⟩
      | and C D ihC ihD =>
        intro hRaw x
        have hCRaw := alchRawSub_sub hRaw (Concept.mem_rawSubconcepts_and_left C D)
        have hDRaw := alchRawSub_sub hRaw (Concept.mem_rawSubconcepts_and_right C D)
        rw [Concept.eval_and, Set.mem_inter_iff, ihC hCRaw x, ihD hDRaw x]
        have hReal := hMos _ (hDom0_mem2 (eFin.symm x)) _ (hDom0_mem1 (eFin.symm x))
        rcases hReal with ⟨J, d, _, hEq⟩
        rw [hEq, mem_typeOf_iff, mem_typeOf_iff, mem_typeOf_iff]
        simp only [Concept.eval_and, Set.mem_inter_iff]
        exact ⟨fun ⟨⟨_, hC⟩, ⟨_, hD⟩⟩ => ⟨Concept.subset_negClosure _ hRaw, hC, hD⟩,
          fun ⟨_, hC, hD⟩ => ⟨⟨Concept.subset_negClosure _ hCRaw, hC⟩,
            ⟨Concept.subset_negClosure _ hDRaw, hD⟩⟩⟩
      | atLeast n r C ih =>
        intro hRaw x
        have hALC := alchRawSub_isALC hC₀ hD₀ (.atLeast n r C) hRaw
        obtain ⟨rfl, _⟩ := Concept.isALC_atLeast_iff.mp hALC
        have hCRaw := alchRawSub_sub hRaw (Concept.mem_rawSubconcepts_atLeast 1 r C)
        rw [Concept.atLeast_one_eq_existsRole] at hRaw ⊢
        rw [Concept.mem_eval_existsRole]
        constructor
        · rintro ⟨y, ⟨hViable, _⟩, hCy⟩
          have hCt' : C ∈ (eFin.symm y).1.1 := (ih hCRaw y).mp hCy
          by_contra hnotEx
          have hdot : Concept.dotNeg C ∈ alchSlash O S (eFin.symm x).1.1 r := by
            simp only [alchSlash, Finset.mem_image, Finset.mem_filter]
            refine ⟨C, ⟨Concept.subset_negClosure _ hCRaw, r, entailsRISyn_refl O r,
              Concept.subset_negClosure _ hRaw, hnotEx⟩, rfl⟩
          have hdot_mem : Concept.dotNeg C ∈ (eFin.symm y).1.1 := hViable hdot
          have hReal := hMos _ (hDom0_mem2 (eFin.symm y)) _ (hDom0_mem1 (eFin.symm y))
          rcases hReal with ⟨J, d, _, hEq⟩
          rw [hEq] at hCt' hdot_mem
          have hdC := (mem_typeOf_iff.mp hCt').2
          have hdNotC := Concept.mem_eval_dotNeg.mp (mem_typeOf_iff.mp hdot_mem).2
          exact hdNotC hdC
        · intro hEx
          have hSat : SatisfiesExistentialSaturationALCH.{u} O S sig M (eFin.symm x).1.2 := by
            by_contra hns
            exact hNoBad _ (hDom0_mem2 (eFin.symm x)) (Or.inr hns)
          obtain ⟨T', hT'M, ⟨t', ht'T', hCt', hViable⟩, hMosSucc⟩ :=
            hSat _ (hDom0_mem1 (eFin.symm x)) r C hEx
          let y : I₀.Domain := eFin ⟨(t', T'), (hDomMem _).mpr ⟨hT'M, ht'T'⟩⟩
          refine ⟨y, ⟨?_, ?_⟩, ?_⟩
          · simpa [I₀, y] using hViable
          · intro s hs hSyn
            have hEnt := entailsRI_of_entailsRISyn.{u} hSyn
            simpa [I₀, y] using hMosSucc s hs hEnt
          · rw [ih hCRaw y]
            simpa [y] using hCt'
    -- `I₀` is a model of `O`.
    have hI₀ : I₀.ModelsALCH O := by
      refine ⟨fun ci hci => ?_, fun ri hri => ?_⟩
      · rw [Interpretation.satisfiesCI_iff]
        intro x hx
        have hL : ci.lhs ∈ alchRawSub O C₀ D₀ := by
          simp only [alchRawSub, Finset.mem_union, Finset.mem_biUnion]
          exact Or.inr ⟨ci, hci, Or.inl ci.lhs.self_mem_rawSubconcepts⟩
        have hR : ci.rhs ∈ alchRawSub O C₀ D₀ := by
          simp only [alchRawSub, Finset.mem_union, Finset.mem_biUnion]
          exact Or.inr ⟨ci, hci, Or.inr ci.rhs.self_mem_rawSubconcepts⟩
        have hxL : ci.lhs ∈ (eFin.symm x).1.1 := (hTruthRaw ci.lhs hL x).mp hx
        have hReal := hMos _ (hDom0_mem2 (eFin.symm x)) _ (hDom0_mem1 (eFin.symm x))
        rcases hReal with ⟨J, d, hJ, hEq⟩
        rw [hEq] at hxL
        have hdL : d ∈ ci.lhs.eval J := (mem_typeOf_iff.mp hxL).2
        have hdR : d ∈ ci.rhs.eval J := (Interpretation.satisfiesCI_iff.mp (hJ.cis ci hci)) d hdL
        have hxR : ci.rhs ∈ (eFin.symm x).1.1 := by
          rw [hEq, mem_typeOf_iff]
          exact ⟨Concept.subset_negClosure _ hR, hdR⟩
        exact (hTruthRaw ci.rhs hR x).mpr hxR
      · rw [Interpretation.satisfiesRI_iff]
        intro x y ⟨hViable, hMosSucc⟩
        have hSyn : EntailsRISyn O ri.lhs ri.rhs := entailsRISyn_of_mem hri
        refine ⟨(alchSlash_mono_role hSyn).trans hViable, fun s hs hsu => ?_⟩
        exact hMosSucc s hs (entailsRISyn_trans hSyn hsu)
    -- `Z = {(x, y) | T(x) = T(y)}` is a `sig`-bisimulation on `I₀`.
    let Z : I₀.Domain → I₀.Domain → Prop := fun x y => (eFin.symm x).1.2 = (eFin.symm y).1.2
    have hZ : IsBisimulation sig I₀ I₀ Z := by
      refine ⟨?_, ?_, ?_⟩
      · intro x y hxy A hA
        have hAtom : SatisfiesAtomicConsistency sig (eFin.symm x).1.2 := by
          by_contra hna
          exact hNoBad _ (hDom0_mem2 (eFin.symm x)) (Or.inl hna)
        have hyMem : (eFin.symm y).1.1 ∈ (eFin.symm x).1.2 := hxy ▸ hDom0_mem1 (eFin.symm y)
        exact hAtom _ (hDom0_mem1 (eFin.symm x)) _ hyMem A hA
      · intro x y hxy r hr x' ⟨_, hMosSucc⟩
        have hT : alchMosaicSucc O S r (eFin.symm x).1.2 (eFin.symm x').1.2 :=
          hMosSucc r hr (entailsRISyn_refl O r)
        have hyMem : (eFin.symm y).1.1 ∈ (eFin.symm x).1.2 := hxy ▸ hDom0_mem1 (eFin.symm y)
        obtain ⟨t', ht', hViable'⟩ := hT _ hyMem
        let y' : I₀.Domain :=
          eFin ⟨(t', (eFin.symm x').1.2), (hDomMem _).mpr ⟨hDom0_mem2 (eFin.symm x'), ht'⟩⟩
        refine ⟨y', ⟨?_, ?_⟩, ?_⟩
        · simpa [I₀, y'] using hViable'
        · intro s hs hrs
          have hTs := hMosSucc s hs hrs
          rw [hxy] at hTs
          simpa [I₀, y'] using hTs
        · simp [Z, y']
      · intro x y hxy r hr y' ⟨_, hMosSucc⟩
        have hT : alchMosaicSucc O S r (eFin.symm y).1.2 (eFin.symm y').1.2 :=
          hMosSucc r hr (entailsRISyn_refl O r)
        have hxMem : (eFin.symm x).1.1 ∈ (eFin.symm y).1.2 := hxy.symm ▸ hDom0_mem1 (eFin.symm x)
        obtain ⟨t', ht', hViable'⟩ := hT _ hxMem
        let x' : I₀.Domain :=
          eFin ⟨(t', (eFin.symm y').1.2), (hDomMem _).mpr ⟨hDom0_mem2 (eFin.symm y'), ht'⟩⟩
        refine ⟨x', ⟨?_, ?_⟩, ?_⟩
        · simpa [I₀, x'] using hViable'
        · intro s hs hrs
          have hTs := hMosSucc s hs hrs
          rw [← hxy] at hTs
          simpa [I₀, x'] using hTs
        · simp [Z, x']
    let x₁ : I₀.Domain := eFin ⟨(t₁, Tstar), (hDomMem _).mpr ⟨hTstar, ht₁⟩⟩
    let x₂ : I₀.Domain := eFin ⟨(t₂, Tstar), (hDomMem _).mpr ⟨hTstar, ht₂⟩⟩
    have hx₁ : x₁ ∈ C₀.eval I₀ :=
      (hTruthRaw C₀ (mem_alchRawSub_left O C₀ D₀) x₁).mpr (by simpa [x₁] using hC₀t₁)
    have hx₂ : x₂ ∈ D₀.eval I₀ :=
      (hTruthRaw D₀ (mem_alchRawSub_right O C₀ D₀) x₂).mpr (by simpa [x₂] using hD₀t₂)
    -- Lift `I₀` and `Z` from universe `0` to universe `u`.
    let I := Interpretation.ulift.{0, u} I₀
    have hB : Bisimilar sig I (Interpretation.uliftPt.{0, u} I₀ x₁)
        I (Interpretation.uliftPt.{0, u} I₀ x₂) := by
      rw [bisimilar_iff]
      refine ⟨fun a b => Z (Interpretation.uliftDown.{0, u} I₀ a)
          (Interpretation.uliftDown.{0, u} I₀ b), ⟨?_, ?_, ?_⟩, by
        dsimp only
        rw [Interpretation.uliftDown_uliftPt, Interpretation.uliftDown_uliftPt]
        simp [Z, x₁, x₂]⟩
      · intro a b hab A hA
        exact hZ.atom hab A hA
      · intro a b hab r hr a' ha'
        obtain ⟨b', hb', hZb'⟩ := hZ.forth hab r hr a'.down ha'
        exact ⟨Interpretation.uliftPt.{0, u} I₀ b', hb', hZb'⟩
      · intro a b hab r hr b' hb'
        obtain ⟨a', ha', hZa'⟩ := hZ.back hab r hr b'.down hb'
        exact ⟨Interpretation.uliftPt.{0, u} I₀ a', ha', hZa'⟩
    exact jointlyBisimConsistentALCH_iff_single.mpr
      ⟨I, Interpretation.uliftPt.{0, u} I₀ x₁, Interpretation.uliftPt.{0, u} I₀ x₂,
        Interpretation.modelsALCH_ulift hI₀,
        (Interpretation.mem_eval_uliftPt I₀ C₀ x₁).mpr hx₁,
        (Interpretation.mem_eval_uliftPt I₀ D₀ x₂).mpr hx₂, hB⟩

/-! ### Lemma 6 (`lem:partial vs complete`, `main.tex:402--429`) -/

/-- A polyadic `ALC(sig)` separator for a finite set of partial types (each a finite set of
concepts) under an ALCH ontology `O`. -/
structure IsPartialSeparatorALCH (O : ALCHOntology NC NR) (sig : Signature NC NR)
    (Dmc : Finset (Finset (Concept NC NR)))
    (sep : Finset (Concept NC NR) → Concept NC NR) : Prop where
  /-- Every separator concept is in `ALC(sig)`. -/
  isALCSig : ∀ p ∈ Dmc, (sep p).IsALCSig sig
  /-- `O ⊨ (⊓ p) ⊑ sep(p)` for every `p ∈ Dmc`. -/
  entails : ∀ p ∈ Dmc, EntailsALCH.{u} O (typeConj p) (sep p)
  /-- `O ⊨ ⊓_{p ∈ Dmc} sep(p) ⊑ ⊥`. -/
  inconsistent : ∀ (I : Interpretation.{u} NC NR), I.ModelsALCH O →
    ∀ d : I.Domain, ¬ ∀ p ∈ Dmc, d ∈ (sep p).eval I

/-- General partial-type form of Lemma 6 (`lem:partial vs complete`) used in the inductive step:
`Dmc` (a finite set of subsets of `S`) is `ALC(sig)`-separable iff every completion mosaic `T` of
`Dmc` is `ALC(sig)`-separable. -/
theorem partial_vs_complete_partialTypes
    {O : ALCHOntology NC NR} {S : Finset (Concept NC NR)} {sig : Signature NC NR}
    {Dmc : Finset (Finset (Concept NC NR))} (hDmc : ∀ p ∈ Dmc, p ⊆ S) :
    (∃ sep, IsPartialSeparatorALCH.{u} O sig Dmc sep) ↔
      ∀ T : Finset (Finset (Concept NC NR)), IsPartialSetCompletionALCH.{u} O S Dmc T →
        ∃ sepT, IsPartialSeparatorALCH.{u} O sig T sepT := by
  classical
  constructor
  · rintro ⟨sep, hsep⟩ T ⟨_, hComp⟩
    -- Assign `sepT(t) := ⊓_{p ∈ Dmc, p ⊆ t} sep(p)` to each type `t ∈ T`.
    let sepT : Finset (Concept NC NR) → Concept NC NR := fun t =>
      Concept.bigAnd ((Dmc.filter (fun p => p ⊆ t)).toList.map sep)
    refine ⟨sepT, ⟨?_, ?_, ?_⟩⟩
    · intro t _
      refine ⟨Concept.isALC_bigAnd fun E hE => ?_, Concept.inSignature_bigAnd fun E hE => ?_⟩
      · rcases List.mem_map.mp hE with ⟨p, hp, rfl⟩
        exact (hsep.isALCSig p (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1).isALC
      · rcases List.mem_map.mp hE with ⟨p, hp, rfl⟩
        exact (hsep.isALCSig p (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1).inSignature
    · intro t _
      rw [entailsALCH_iff]
      intro I hI d hd
      rw [Concept.mem_eval_bigAnd]
      intro E hE
      rcases List.mem_map.mp hE with ⟨p, hp, rfl⟩
      have hp' := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
      have hdp : d ∈ (typeConj p).eval I := by
        rw [mem_eval_typeConj]
        intro C hC
        exact (mem_eval_typeConj.mp hd) C (hp'.2 hC)
      exact (entailsALCH_iff.mp (hsep.entails p hp'.1)) I hI d hdp
    · intro I hI d hall
      refine hsep.inconsistent I hI d fun p hp => ?_
      obtain ⟨t, htT, hpt⟩ := hComp p hp
      have hdt := hall t htT
      rw [Concept.mem_eval_bigAnd] at hdt
      exact hdt (sep p) (List.mem_map.mpr
        ⟨p, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hp, hpt⟩), rfl⟩)
  · intro hAll
    let allTypes : Finset (Finset (Concept NC NR)) :=
      S.powerset.filter (fun t => IsRealizableTypeALCH.{u} O S t)
    let allComps : Finset (Finset (Finset (Concept NC NR))) :=
      allTypes.powerset.filter (fun T => IsPartialSetCompletionALCH.{u} O S Dmc T)
    let sepOf : Finset (Finset (Concept NC NR)) → Finset (Concept NC NR) → Concept NC NR :=
      fun T => if hT : IsPartialSetCompletionALCH.{u} O S Dmc T then
        Classical.choose (hAll T hT) else fun _ => .top
    -- Construct `sep(p) = ⊔_{t ∈ allTypes, p ⊆ t} ⊓_{T ∈ allComps, t ∈ T} sep_T(t)`.
    let sep : Finset (Concept NC NR) → Concept NC NR := fun p =>
      Concept.bigOr ((allTypes.filter (fun t => p ⊆ t)).toList.map fun t =>
        Concept.bigAnd ((allComps.filter (fun T => t ∈ T)).toList.map fun T => sepOf T t))
    refine ⟨sep, ⟨?_, ?_, ?_⟩⟩
    · intro p _
      refine ⟨Concept.isALC_bigOr fun E hE => ?_, Concept.inSignature_bigOr fun E hE => ?_⟩
      · rcases List.mem_map.mp hE with ⟨t, _, rfl⟩
        refine Concept.isALC_bigAnd fun F hF => ?_
        rcases List.mem_map.mp hF with ⟨T, hT, rfl⟩
        have hT' := Finset.mem_filter.mp (Finset.mem_toList.mp hT)
        have hTComp := (Finset.mem_filter.mp hT'.1).2
        dsimp only [sepOf]
        split_ifs
        exact ((Classical.choose_spec (hAll T hTComp)).isALCSig t hT'.2).isALC
      · rcases List.mem_map.mp hE with ⟨t, _, rfl⟩
        refine Concept.inSignature_bigAnd fun F hF => ?_
        rcases List.mem_map.mp hF with ⟨T, hT, rfl⟩
        have hT' := Finset.mem_filter.mp (Finset.mem_toList.mp hT)
        have hTComp := (Finset.mem_filter.mp hT'.1).2
        dsimp only [sepOf]
        split_ifs
        exact ((Classical.choose_spec (hAll T hTComp)).isALCSig t hT'.2).inSignature
    · intro p hp
      rw [entailsALCH_iff]
      intro I hI d hdp
      let t := typeOf S I d
      have htReal : IsRealizableTypeALCH.{u} O S t := ⟨I, d, hI, rfl⟩
      have hpt : p ⊆ t := by
        intro C hC
        exact mem_typeOf_iff.mpr ⟨hDmc p hp hC, (mem_eval_typeConj.mp hdp) C hC⟩
      have htMem : t ∈ (allTypes.filter (fun u => p ⊆ u)).toList := by
        rw [Finset.mem_toList, Finset.mem_filter]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (typeOf_subset S I d), htReal⟩, hpt⟩
      rw [Concept.mem_eval_bigOr]
      refine ⟨Concept.bigAnd ((allComps.filter (fun T => t ∈ T)).toList.map fun T => sepOf T t),
        List.mem_map.mpr ⟨t, htMem, rfl⟩, ?_⟩
      rw [Concept.mem_eval_bigAnd]
      intro F hF
      rcases List.mem_map.mp hF with ⟨T, hT, rfl⟩
      have hT' := Finset.mem_filter.mp (Finset.mem_toList.mp hT)
      have hTComp := (Finset.mem_filter.mp hT'.1).2
      dsimp only [sepOf]
      split_ifs
      have hSpec := Classical.choose_spec (hAll T hTComp)
      exact (entailsALCH_iff.mp (hSpec.entails t hT'.2)) I hI d (mem_eval_typeConj_typeOf S I d)
    · intro I hI d hall
      have hchoose : ∀ p ∈ Dmc, ∃ t ∈ allTypes, p ⊆ t ∧
          ∀ T ∈ allComps, t ∈ T → d ∈ (sepOf T t).eval I := by
        intro p hp
        have hdp := hall p hp
        rw [Concept.mem_eval_bigOr] at hdp
        rcases hdp with ⟨E, hE, hdE⟩
        rcases List.mem_map.mp hE with ⟨t, ht, rfl⟩
        have ht' := Finset.mem_filter.mp (Finset.mem_toList.mp ht)
        refine ⟨t, ht'.1, ht'.2, fun T hT htT => ?_⟩
        rw [Concept.mem_eval_bigAnd] at hdE
        exact hdE (sepOf T t) (List.mem_map.mpr
          ⟨T, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hT, htT⟩), rfl⟩)
      let f : Finset (Concept NC NR) → Finset (Concept NC NR) := fun p =>
        if hp : p ∈ Dmc then Classical.choose (hchoose p hp) else ∅
      have hf_eq : ∀ p (hp : p ∈ Dmc), f p = Classical.choose (hchoose p hp) := fun p hp => by
        dsimp only [f]
        simp only [hp, ↓reduceDIte]
      let T : Finset (Finset (Concept NC NR)) := Dmc.image f
      have hTSub : T ⊆ allTypes := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
        rw [hf_eq p hp]
        exact (Classical.choose_spec (hchoose p hp)).1
      have hTComp : IsPartialSetCompletionALCH.{u} O S Dmc T := by
        refine ⟨fun t ht => (Finset.mem_filter.mp (hTSub ht)).2, fun p hp => ?_⟩
        refine ⟨f p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
        rw [hf_eq p hp]
        exact (Classical.choose_spec (hchoose p hp)).2.1
      have hTMem : T ∈ allComps :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTSub, hTComp⟩
      have hSpec := Classical.choose_spec (hAll T hTComp)
      refine hSpec.inconsistent I hI d fun t ht => ?_
      rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
      have hdt := (Classical.choose_spec (hchoose p hp)).2.2 T hTMem (by
        rw [← hf_eq p hp]
        exact Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      rw [hf_eq p hp]
      dsimp only [sepOf] at hdt
      simp only [hTComp, ↓reduceDIte] at hdt
      exact hdt

/-- **Lemma 6 (`lem:partial vs complete`, `main.tex:402--429`)**: A set `Cmc ⊆ sub(O, C₀, D₀)` of
concepts is `ALC(sig)`-separable under `O` iff every completion mosaic `T` of `Cmc` is
`ALC(sig)`-separable under `O`. -/
theorem lemma_partial_vs_complete [DecidableEq NC] [DecidableEq NR]
    {O : ALCHOntology NC NR} {C₀ D₀ : Concept NC NR} {sig : Signature NC NR}
    {Cmc : Finset (Concept NC NR)} (hCmc : Cmc ⊆ alchSub O C₀ D₀) :
    IsALCSeparableALCH.{u} O sig Cmc ↔
      ∀ T : Finset (Finset (Concept NC NR)),
        IsSetCompletionALCH.{u} O (alchSub O C₀ D₀) Cmc T →
        ∃ sepT, IsPartialSeparatorALCH.{u} O sig T sepT := by
  classical
  let Dmc : Finset (Finset (Concept NC NR)) := Cmc.image (fun C => {C})
  have hDmc : ∀ p ∈ Dmc, p ⊆ alchSub O C₀ D₀ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨C, hC, rfl⟩
    exact Finset.singleton_subset_iff.mpr (hCmc hC)
  have hCompIff : ∀ T, IsSetCompletionALCH.{u} O (alchSub O C₀ D₀) Cmc T ↔
      IsPartialSetCompletionALCH.{u} O (alchSub O C₀ D₀) Dmc T := by
    intro T
    constructor
    · rintro ⟨hM, hC⟩
      refine ⟨hM, fun p hp => ?_⟩
      rcases Finset.mem_image.mp hp with ⟨C, hCC, rfl⟩
      obtain ⟨t, htT, hCt⟩ := hC C hCC
      exact ⟨t, htT, Finset.singleton_subset_iff.mpr hCt⟩
    · rintro ⟨hM, hP⟩
      refine ⟨hM, fun C hCC => ?_⟩
      obtain ⟨t, htT, hst⟩ := hP {C} (Finset.mem_image.mpr ⟨C, hCC, rfl⟩)
      exact ⟨t, htT, Finset.singleton_subset_iff.mp hst⟩
  have hSepIff : IsALCSeparableALCH.{u} O sig Cmc ↔
      ∃ sep, IsPartialSeparatorALCH.{u} O sig Dmc sep := by
    rw [isALCSeparableALCH_iff]
    constructor
    · rintro ⟨sep, hsep⟩
      refine ⟨fun p => Concept.bigAnd (p.toList.map sep), ⟨?_, ?_, ?_⟩⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨C, hC, rfl⟩
        refine ⟨Concept.isALC_bigAnd fun E hE => ?_, Concept.inSignature_bigAnd fun E hE => ?_⟩
        · rcases List.mem_map.mp hE with ⟨D, hD, rfl⟩
          have hDC : D = C := Finset.mem_singleton.mp (Finset.mem_toList.mp hD)
          subst hDC
          exact (hsep.isALCSig D hC).isALC
        · rcases List.mem_map.mp hE with ⟨D, hD, rfl⟩
          have hDC : D = C := Finset.mem_singleton.mp (Finset.mem_toList.mp hD)
          subst hDC
          exact (hsep.isALCSig D hC).inSignature
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨C, hC, rfl⟩
        rw [entailsALCH_iff]
        intro I hI d hd
        rw [Concept.mem_eval_bigAnd]
        intro E hE
        rcases List.mem_map.mp hE with ⟨D, hD, rfl⟩
        have hDC : D = C := Finset.mem_singleton.mp (Finset.mem_toList.mp hD)
        subst hDC
        exact (entailsALCH_iff.mp (hsep.entails D hC)) I hI d
          ((mem_eval_typeConj.mp hd) D (Finset.mem_singleton_self D))
      · intro I hI d hall
        refine hsep.inconsistent I hI d fun C hC => ?_
        have hdC := hall {C} (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
        rw [Concept.mem_eval_bigAnd] at hdC
        exact hdC (sep C) (List.mem_map.mpr
          ⟨C, Finset.mem_toList.mpr (Finset.mem_singleton_self C), rfl⟩)
    · rintro ⟨sep, hsep⟩
      refine ⟨fun C => sep {C}, ⟨?_, ?_, ?_⟩⟩
      · intro C hC
        exact hsep.isALCSig {C} (Finset.mem_image.mpr ⟨C, hC, rfl⟩)
      · intro C hC
        rw [entailsALCH_iff]
        intro I hI d hd
        have hdp : d ∈ (typeConj ({C} : Finset (Concept NC NR))).eval I := by
          rw [mem_eval_typeConj]
          intro E hE
          exact (Finset.mem_singleton.mp hE) ▸ hd
        exact (entailsALCH_iff.mp (hsep.entails {C} (Finset.mem_image.mpr ⟨C, hC, rfl⟩))) I hI d hdp
      · intro I hI d hall
        refine hsep.inconsistent I hI d fun p hp => ?_
        rcases Finset.mem_image.mp hp with ⟨C, hC, rfl⟩
        exact hall C hC
  rw [hSepIff, partial_vs_complete_partialTypes hDmc]
  exact ⟨fun h T hT => h T ((hCompIff T).mp hT), fun h T hT => h T ((hCompIff T).mpr hT)⟩

/-! ### Inductive Mosaic Elimination and Separator Construction (`main.tex:431--485`) -/

/-- Set of all realizable types of `O` over `S`. -/
noncomputable def allRealizableTypesALCH
    (O : ALCHOntology NC NR) (S : Finset (Concept NC NR)) : Finset (Finset (Concept NC NR)) := by
  classical
  exact S.powerset.filter (fun t => IsRealizableTypeALCH.{u} O S t)

/-- Set of all mosaics (subsets of realizable types) of `O` over `S`. -/
noncomputable def allMosaicsALCH
    (O : ALCHOntology NC NR) (S : Finset (Concept NC NR)) :
    Finset (Finset (Finset (Concept NC NR))) :=
  (allRealizableTypesALCH.{u} O S).powerset

theorem mem_allMosaicsALCH_iff
    {O : ALCHOntology NC NR} {S : Finset (Concept NC NR)}
    {T : Finset (Finset (Concept NC NR))} :
    T ∈ allMosaicsALCH.{u} O S ↔ IsMosaicALCH.{u} O S T := by
  classical
  simp only [allMosaicsALCH, allRealizableTypesALCH, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_filter]
  exact ⟨fun h t ht => (h ht).2, fun h t ht => ⟨isRealizableTypeALCH_subset (h t ht), h t ht⟩⟩

/-- One round of ALCH mosaic elimination: remove all bad mosaics from `M`. -/
noncomputable def alchElimStep [DecidableEq NC] [DecidableEq NR]
    (O : ALCHOntology NC NR) (S : Finset (Concept NC NR)) (sig : Signature NC NR)
    (M : Finset (Finset (Finset (Concept NC NR)))) :
    Finset (Finset (Finset (Concept NC NR))) := by
  classical
  exact M.filter (fun T => ¬ IsBadMosaicALCH.{u} O S sig M T)

/-- Result of `n` rounds of ALCH mosaic elimination starting from `allMosaicsALCH O S`. -/
noncomputable def alchElim [DecidableEq NC] [DecidableEq NR]
    (O : ALCHOntology NC NR) (S : Finset (Concept NC NR)) (sig : Signature NC NR) :
    ℕ → Finset (Finset (Finset (Concept NC NR)))
  | 0 => allMosaicsALCH.{u} O S
  | n + 1 => alchElimStep.{u} O S sig (alchElim O S sig n)

theorem alchElim_antitone [DecidableEq NC] [DecidableEq NR]
    (O : ALCHOntology NC NR) (S : Finset (Concept NC NR)) (sig : Signature NC NR) (n : ℕ) :
    alchElim.{u} O S sig (n + 1) ⊆ alchElim.{u} O S sig n := by
  classical
  exact Finset.filter_subset _ _

theorem alchElim_subset_all [DecidableEq NC] [DecidableEq NR]
    (O : ALCHOntology NC NR) (S : Finset (Concept NC NR)) (sig : Signature NC NR) (n : ℕ) :
    alchElim.{u} O S sig n ⊆ allMosaicsALCH.{u} O S := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih => exact (alchElim_antitone O S sig n).trans ih

/-- Every bad-free subset `M*` of mosaics survives every round of elimination. -/
theorem badFree_subset_alchElim [DecidableEq NC] [DecidableEq NR]
    {O : ALCHOntology NC NR} {S : Finset (Concept NC NR)} {sig : Signature NC NR}
    {M : Finset (Finset (Finset (Concept NC NR)))}
    (hMos : ∀ T ∈ M, IsMosaicALCH.{u} O S T)
    (hNoBad : ∀ T ∈ M, ¬ IsBadMosaicALCH.{u} O S sig M T) (n : ℕ) :
    M ⊆ alchElim.{u} O S sig n := by
  induction n with
  | zero =>
    intro T hT
    exact mem_allMosaicsALCH_iff.mpr (hMos T hT)
  | succ n ih =>
    classical
    intro T hT
    simp only [alchElim, alchElimStep, Finset.mem_filter]
    refine ⟨ih hT, fun hBad => hNoBad T hT ?_⟩
    rcases hBad with hAtom | hNotSat
    · exact Or.inl hAtom
    · right
      intro hSat
      apply hNotSat
      intro t ht r C hEx
      obtain ⟨T', hT'M, hwit, hSucc⟩ := hSat t ht r C hEx
      exact ⟨T', ih hT'M, hwit, hSucc⟩

/-- After `|allMosaicsALCH O S|` rounds, `alchElim` reaches a fixed point with no bad mosaics. -/
theorem alchElim_fixedPoint [DecidableEq NC] [DecidableEq NR]
    (O : ALCHOntology NC NR) (S : Finset (Concept NC NR)) (sig : Signature NC NR) :
    ∀ T ∈ alchElim.{u} O S sig (allMosaicsALCH.{u} O S).card,
      ¬ IsBadMosaicALCH.{u} O S sig (alchElim.{u} O S sig (allMosaicsALCH.{u} O S).card) T := by
  -- Pigeonhole on descending cardinalities in `Finset`.
  have hstab : ∀ k, (∀ j < k, (alchElim.{u} O S sig (j + 1)).card < (alchElim.{u} O S sig j).card) →
      (alchElim.{u} O S sig k).card + k ≤ (allMosaicsALCH.{u} O S).card := by
    intro k
    induction k with
    | zero => intro _; simp [alchElim]
    | succ k ih =>
      intro hdec
      have hprev := ih fun j hj => hdec j (Nat.lt_succ_of_lt hj)
      have hlt := hdec k (Nat.lt_succ_self k)
      omega
  have hex : ∃ j ≤ (allMosaicsALCH.{u} O S).card,
      alchElim.{u} O S sig (j + 1) = alchElim.{u} O S sig j := by
    by_contra hall
    push Not at hall
    have hdec : ∀ j < (allMosaicsALCH.{u} O S).card + 1,
        (alchElim.{u} O S sig (j + 1)).card < (alchElim.{u} O S sig j).card := by
      intro j hj
      have hssub : alchElim.{u} O S sig (j + 1) ⊂ alchElim.{u} O S sig j :=
        Finset.ssubset_iff_subset_ne.mpr ⟨alchElim_antitone O S sig j, hall j (by omega)⟩
      exact Finset.card_lt_card hssub
    have hle := hstab ((allMosaicsALCH.{u} O S).card + 1) hdec
    omega
  rcases hex with ⟨j, hj, heq⟩
  have hconst : ∀ m, alchElim.{u} O S sig (j + m) = alchElim.{u} O S sig j := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change alchElimStep.{u} O S sig (alchElim.{u} O S sig (j + m)) = alchElim.{u} O S sig j
      rw [ih]
      exact heq
  have hfinal : alchElim.{u} O S sig ((allMosaicsALCH.{u} O S).card + 1) =
      alchElim.{u} O S sig (allMosaicsALCH.{u} O S).card := by
    have h1 := hconst ((allMosaicsALCH.{u} O S).card - j + 1)
    have h2 := hconst ((allMosaicsALCH.{u} O S).card - j)
    have he1 : j + ((allMosaicsALCH.{u} O S).card - j + 1) = (allMosaicsALCH.{u} O S).card + 1 := by
      omega
    have he2 : j + ((allMosaicsALCH.{u} O S).card - j) = (allMosaicsALCH.{u} O S).card := by
      omega
    rw [he1] at h1; rw [he2] at h2
    exact h1.trans h2.symm
  classical
  intro T hT
  have hT' : T ∈ alchElim.{u} O S sig ((allMosaicsALCH.{u} O S).card + 1) := hfinal.symm ▸ hT
  exact (Finset.mem_filter.mp hT').2

/-- Inductive Base + Inductive Step (`main.tex:431--482`): every mosaic eliminated by round `n` of
ALCH mosaic elimination has an `ALC(sig)` separator. -/
theorem alchElim_separable [DecidableEq NC] [DecidableEq NR]
    {O : ALCHOntology NC NR} {C₀ D₀ : Concept NC NR} {sig : Signature NC NR} :
    ∀ (n : ℕ) (T : Finset (Finset (Concept NC NR))),
      IsMosaicALCH.{u} O (alchSub O C₀ D₀) T →
      T ∉ alchElim.{u} O (alchSub O C₀ D₀) sig n →
      ∃ sep, IsPartialSeparatorALCH.{u} O sig T sep
  | 0, T, hMos, hNotMem => False.elim (hNotMem (mem_allMosaicsALCH_iff.mpr hMos))
  | n + 1, T, hMos, hNotMem => by
    classical
    set S := alchSub O C₀ D₀ with hS_def
    by_cases hPrev : T ∉ alchElim.{u} O S sig n
    · exact alchElim_separable n T hMos hPrev
    · push Not at hPrev
      have hBad : IsBadMosaicALCH.{u} O S sig (alchElim.{u} O S sig n) T := by
        by_contra hNotBad
        exact hNotMem (Finset.mem_filter.mpr ⟨hPrev, hNotBad⟩)
      rcases hBad with hNotAtom | hNotSat
      · -- Inductive Base (`main.tex:435--444`): atomic consistency violated.
        unfold SatisfiesAtomicConsistency at hNotAtom
        push Not at hNotAtom
        rcases hNotAtom with ⟨t₁, ht₁, t₂, ht₂, A, hA, hdiff⟩
        let sep : Finset (Concept NC NR) → Concept NC NR :=
          fun t => if Concept.atom A ∈ t then .atom A else .neg (.atom A)
        refine ⟨sep, ⟨?_, ?_, ?_⟩⟩
        · intro t _
          dsimp only [sep]
          split_ifs
          · exact ⟨Concept.isALC_atom A, (Concept.inSignature_atom A).mpr hA⟩
          · exact ⟨Concept.isALC_neg.mpr (Concept.isALC_atom A),
              Concept.inSignature_neg.mpr ((Concept.inSignature_atom A).mpr hA)⟩
        · intro t ht
          rw [entailsALCH_iff]
          intro I hI d hdt
          dsimp only [sep]
          split_ifs with hAt
          · exact (mem_eval_typeConj.mp hdt) (.atom A) hAt
          · -- Since `t` is realizable and `A ∈ S` (as `A ∈ t₁` or `A ∈ t₂`), `¬A ∈ t`.
            have hAS : Concept.atom A ∈ S := by
              by_cases h1 : Concept.atom A ∈ t₁
              · exact isRealizableTypeALCH_subset (hMos t₁ ht₁) h1
              · have h2 : Concept.atom A ∈ t₂ := by tauto
                exact isRealizableTypeALCH_subset (hMos t₂ ht₂) h2
            have hnegA : Concept.neg (.atom A) ∈ t := by
              rcases hMos t ht with ⟨I₀, d₀, _, rfl⟩
              have hdot : Concept.neg (.atom A) ∈ S := by
                have h := Concept.dotNeg_mem_negClosure_of_closed
                  (fun D hD => alchRawSub_sub hD (Concept.mem_rawSubconcepts_neg D)) hAS
                rwa [Concept.dotNeg_atom] at h
              rw [mem_typeOf_iff] at hAt ⊢
              exact ⟨hdot, by
                rw [Concept.eval_neg, Set.mem_compl_iff]
                intro hIn
                exact hAt ⟨hAS, hIn⟩⟩
            exact (mem_eval_typeConj.mp hdt) (.neg (.atom A)) hnegA
        · intro I hI d hall
          have h1 := hall t₁ ht₁
          have h2 := hall t₂ ht₂
          dsimp only [sep] at h1 h2
          rcases hdiff with ⟨hAt1, hAt2⟩ | ⟨hAt1, hAt2⟩
          · simp only [hAt1, hAt2, ↓reduceIte, Concept.eval_neg, Set.mem_compl_iff] at h1 h2
            exact h2 h1
          · simp only [hAt1, hAt2, ↓reduceIte, Concept.eval_neg, Set.mem_compl_iff] at h1 h2
            exact h1 h2
      · -- Inductive Step (`main.tex:446--482`): existential saturation violated.
        unfold SatisfiesExistentialSaturationALCH at hNotSat
        push Not at hNotSat
        rcases hNotSat with ⟨t, htT, r, C, hEx, hNoSucc⟩
        let sigRoles : Finset NR := (superRolesSyn O r).filter (fun s => s ∈ sig.roles)
        let Dmc : Finset (Finset (Concept NC NR)) :=
          insert (insert C (alchSlash O S t r))
            ((T.product sigRoles).image (fun p => alchSlash O S p.1 p.2))
        have hCRaw : C ∈ S := by
          have hExS : Concept.existsRole r C ∈ S :=
            isRealizableTypeALCH_subset (hMos t htT) hEx
          have hExRaw : Concept.existsRole r C ∈ alchRawSub O C₀ D₀ :=
            Concept.mem_of_mem_negClosure_not_neg
              (fun D hD => alchRawSub_sub hD (Concept.mem_rawSubconcepts_neg D))
              (fun D h => by rw [← Concept.atLeast_one_eq_existsRole] at h; cases h) hExS
          exact Concept.subset_negClosure _
            (alchRawSub_sub hExRaw (Concept.mem_rawSubconcepts_existsRole r C))
        have hDmcSub : ∀ p ∈ Dmc, p ⊆ S := by
          intro p hp
          simp only [Dmc, Finset.mem_insert, Finset.mem_image] at hp
          rcases hp with rfl | ⟨⟨t', s⟩, _, rfl⟩
          · exact Finset.insert_subset hCRaw alchSlash_subset
          · exact alchSlash_subset
        have hAllElim : ∀ T', IsPartialSetCompletionALCH.{u} O S Dmc T' →
            ∃ sepT', IsPartialSeparatorALCH.{u} O sig T' sepT' := by
          intro T' ⟨hM', hComp'⟩
          refine alchElim_separable n T' hM' fun hT'Mem => ?_
          obtain ⟨t', ht'T', hsub1⟩ :=
            hComp' (insert C (alchSlash O S t r)) (Finset.mem_insert_self _ _)
          have hCt' : C ∈ t' := hsub1 (Finset.mem_insert_self C _)
          have hViable : alchViableSucc O S t r t' :=
            (Finset.subset_insert C _).trans hsub1
          have hMosSucc : ∀ s, s ∈ sig.roles → EntailsRI.{u} O r s → alchMosaicSucc O S s T T' := by
            intro s hs hEnt t'₁ ht'₁
            have hSyn : EntailsRISyn O r s :=
              (entailsRI_iff_entailsRISyn_of_exists_mem (hMos t htT) hEx s).mp hEnt
            have hsMem : s ∈ sigRoles :=
              Finset.mem_filter.mpr ⟨mem_superRolesSyn_iff.mpr hSyn, hs⟩
            have hpMem : alchSlash O S t'₁ s ∈ Dmc :=
              Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨(t'₁, s), Finset.mem_product.mpr ⟨ht'₁, hsMem⟩, rfl⟩)
            obtain ⟨u', hu'T', hsub⟩ := hComp' _ hpMem
            exact ⟨u', hu'T', hsub⟩
          rcases hNoSucc T' hT'Mem ⟨t', ht'T', hCt', hViable⟩ with ⟨s, hs, hEnt, hNotMos⟩
          exact hNotMos (hMosSucc s hs hEnt)
        obtain ⟨sepD, hsepD⟩ := (partial_vs_complete_partialTypes hDmcSub).mpr hAllElim
        let sepOther : Finset (Concept NC NR) → Concept NC NR := fun t' =>
          Concept.bigAnd (sigRoles.toList.map fun s => .forallRole s (sepD (alchSlash O S t' s)))
        let sep : Finset (Concept NC NR) → Concept NC NR := fun t' =>
          if t' = t then .neg (Concept.bigAnd ((T.erase t).toList.map sepOther))
          else sepOther t'
        have hsepOther_sig : ∀ t' ∈ T, (sepOther t').IsALCSig sig := by
          intro t' ht'
          refine ⟨Concept.isALC_bigAnd fun E hE => ?_, Concept.inSignature_bigAnd fun E hE => ?_⟩
          · rcases List.mem_map.mp hE with ⟨s, hs, rfl⟩
            have hs' := Finset.mem_toList.mp hs
            have hpMem : alchSlash O S t' s ∈ Dmc :=
              Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨(t', s), Finset.mem_product.mpr ⟨ht', hs'⟩, rfl⟩)
            exact Concept.isALC_forallRole.mpr (hsepD.isALCSig _ hpMem).isALC
          · rcases List.mem_map.mp hE with ⟨s, hs, rfl⟩
            have hs' := Finset.mem_toList.mp hs
            have hpMem : alchSlash O S t' s ∈ Dmc :=
              Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨(t', s), Finset.mem_product.mpr ⟨ht', hs'⟩, rfl⟩)
            exact Concept.inSignature_forallRole_iff.mpr
              ⟨(Finset.mem_filter.mp hs').2, (hsepD.isALCSig _ hpMem).inSignature⟩
        refine ⟨sep, ⟨?_, ?_, ?_⟩⟩
        · intro t' ht'
          dsimp only [sep]
          split_ifs
          · refine ⟨Concept.isALC_neg.mpr (Concept.isALC_bigAnd fun E hE => ?_),
              Concept.inSignature_neg.mpr (Concept.inSignature_bigAnd fun E hE => ?_)⟩
            · rcases List.mem_map.mp hE with ⟨u, hu, rfl⟩
              exact (hsepOther_sig u (Finset.mem_of_mem_erase (Finset.mem_toList.mp hu))).isALC
            · rcases List.mem_map.mp hE with ⟨u, hu, rfl⟩
              exact (hsepOther_sig u
                (Finset.mem_of_mem_erase (Finset.mem_toList.mp hu))).inSignature
          · exact hsepOther_sig t' ht'
        · intro t' ht'
          dsimp only [sep]
          split_ifs with hEq
          · subst hEq
            rw [entailsALCH_iff]
            intro I hI d hdt
            rw [Concept.eval_neg, Set.mem_compl_iff]
            intro hAllOther
            -- `d` has an `r`-child `e` satisfying `{C} ∪ t'_{/_r}`.
            have hdEx : d ∈ (Concept.existsRole r C).eval I :=
              (mem_eval_typeConj.mp hdt) _ hEx
            rw [Concept.mem_eval_existsRole] at hdEx
            rcases hdEx with ⟨e, hre, hCe⟩
            have heSlash : e ∈ (typeConj (alchSlash O S t' r)).eval I :=
              (Concept.mem_eval_forallRole.mp
                ((entailsALCH_iff.mp (entailsALCH_type_forall_alchSlash r (hMos t' htT)))
                  I hI d hdt)) e hre
            have heMain : e ∈ (typeConj (insert C (alchSlash O S t' r))).eval I := by
              rw [mem_eval_typeConj]
              intro E hE
              rcases Finset.mem_insert.mp hE with rfl | hE'
              · exact hCe
              · exact (mem_eval_typeConj.mp heSlash) E hE'
            refine hsepD.inconsistent I hI e fun p hp => ?_
            simp only [Dmc, Finset.mem_insert, Finset.mem_image] at hp
            rcases hp with rfl | ⟨⟨u, s⟩, hus, rfl⟩
            · exact (entailsALCH_iff.mp
                (hsepD.entails _ (Finset.mem_insert_self _ _))) I hI e heMain
            · have ⟨huT, hsMem⟩ := Finset.mem_product.mp hus
              have hSyn : EntailsRISyn O r s :=
                mem_superRolesSyn_iff.mp (Finset.mem_filter.mp hsMem).1
              have hse : I.interpR s d e :=
                (entailsRI_iff.mp (entailsRI_of_entailsRISyn hSyn)) I hI d e hre
              by_cases hut : u = t'
              · subst hut
                have heUs : e ∈ (typeConj (alchSlash O S u s)).eval I :=
                  (Concept.mem_eval_forallRole.mp
                    ((entailsALCH_iff.mp (entailsALCH_type_forall_alchSlash s (hMos u htT)))
                      I hI d hdt)) e hse
                exact (entailsALCH_iff.mp (hsepD.entails _ (Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨(u, s), Finset.mem_product.mpr ⟨huT, hsMem⟩, rfl⟩))))
                  I hI e heUs
              · rw [Concept.mem_eval_bigAnd] at hAllOther
                have huOther := hAllOther (sepOther u) (List.mem_map.mpr
                  ⟨u, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hut, huT⟩), rfl⟩)
                rw [Concept.mem_eval_bigAnd] at huOther
                have huForall := huOther (.forallRole s (sepD (alchSlash O S u s)))
                  (List.mem_map.mpr ⟨s, Finset.mem_toList.mpr hsMem, rfl⟩)
                exact (Concept.mem_eval_forallRole.mp huForall) e hse
          · rw [entailsALCH_iff]
            intro I hI d hdt'
            rw [Concept.mem_eval_bigAnd]
            intro E hE
            rcases List.mem_map.mp hE with ⟨s, hs, rfl⟩
            have hsMem := Finset.mem_toList.mp hs
            rw [Concept.mem_eval_forallRole]
            intro e hse
            have heSlash : e ∈ (typeConj (alchSlash O S t' s)).eval I :=
              (Concept.mem_eval_forallRole.mp
                ((entailsALCH_iff.mp (entailsALCH_type_forall_alchSlash s (hMos t' ht')))
                  I hI d hdt')) e hse
            have hpMem : alchSlash O S t' s ∈ Dmc :=
              Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨(t', s), Finset.mem_product.mpr ⟨ht', hsMem⟩, rfl⟩)
            exact (entailsALCH_iff.mp (hsepD.entails _ hpMem)) I hI e heSlash
        · intro I hI d hall
          have hdt := hall t htT
          dsimp only [sep] at hdt
          simp only [↓reduceIte, Concept.eval_neg, Set.mem_compl_iff] at hdt
          apply hdt
          rw [Concept.mem_eval_bigAnd]
          intro E hE
          rcases List.mem_map.mp hE with ⟨u, hu, rfl⟩
          have hu' := Finset.mem_erase.mp (Finset.mem_toList.mp hu)
          have hdu := hall u hu'.2
          dsimp only [sep] at hdu
          simpa [hu'.1] using hdu

/-! ### Lemma 1 (`lem:criterion`) for ALCH -/

/-- **Lemma 1 (`lem:criterion`, `main.tex:255--265`) for ALCH**: For any ALCH ontology `O`,
ALC concepts `C, D`, and signature `sig`, an `ALC(sig)` interpolant for `O ⊨ C ⊑ D` exists iff
`C` and `¬D` are not jointly `~_{ALC, sig}`-consistent under `O`. -/
theorem lemma_criterion_alch
    {O : ALCHOntology NC NR} {C D : Concept NC NR} (hC : C.IsALC) (hD : D.IsALC)
    {sig : Signature NC NR} :
    (∃ E : Concept NC NR, IsALCInterpolantALCH.{u} O C D sig E) ↔
      ¬ JointlyBisimConsistentALCH.{u} O C (.neg D) sig := by
  classical
  constructor
  · rintro ⟨E, hE⟩
    exact not_jointlyBisimConsistentALCH_of_interpolant hE
  · intro hNotCons
    set S := alchSub O C (.neg D) with hS_def
    let Mstar := alchElim.{u} O S sig (allMosaicsALCH.{u} O S).card
    have hMstarMos : ∀ T ∈ Mstar, IsMosaicALCH.{u} O S T :=
      fun T hT => mem_allMosaicsALCH_iff.mp (alchElim_subset_all O S sig _ hT)
    have hMstarNoBad : ∀ T ∈ Mstar, ¬ IsBadMosaicALCH.{u} O S sig Mstar T :=
      alchElim_fixedPoint O S sig
    have hAllCompElim : ∀ T, IsSetCompletionALCH.{u} O S {C, .neg D} T →
        ∃ sepT, IsPartialSeparatorALCH.{u} O sig T sepT := by
      intro T ⟨hTMos, hTComp⟩
      refine alchElim_separable (allMosaicsALCH.{u} O S).card T hTMos fun hTM => ?_
      obtain ⟨t₁, ht₁, hCt₁⟩ := hTComp C (by simp)
      obtain ⟨t₂, ht₂, hnDt₂⟩ := hTComp (.neg D) (by simp)
      exact hNotCons ((lemma_alc_joint_consistency hC (Concept.isALC_neg.mpr hD)).mpr
        ⟨Mstar, hMstarMos, hMstarNoBad, T, hTM, t₁, ht₁, t₂, ht₂, hCt₁, hnDt₂⟩)
    have hSub : ({C, .neg D} : Finset (Concept NC NR)) ⊆ S := by
      intro E hE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with hEq | hEq
      · rw [hEq]; exact mem_alchSub_left O C (.neg D)
      · rw [hEq]; exact mem_alchSub_right O C (.neg D)
    have hSep := (lemma_partial_vs_complete hSub).mpr hAllCompElim
    rcases (isALCSeparableALCH_iff.mp hSep) with ⟨sep, hsep⟩
    exact ⟨sep C, isALCInterpolantALCH_of_separator hsep⟩

end Papers.arxiv_2507_15689
