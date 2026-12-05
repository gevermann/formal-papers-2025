module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Molnár, "Notes on ultrafilter
   extensions of almost bounded structures", arXiv:2502.09451, https://arxiv.org/abs/2502.09451.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.UltrafilterExtension
public import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence
public import Mathlib.Order.Filter.Ultrafilter.Basic


/-!
# Counterexamples on Ultrafilter Extensions and Elementary Equivalence

This module formalizes the three counterexamples from Zalán Molnár's paper *Notes on ultrafilter
extensions of almost bounded structures* (`arXiv:2502.09451`), showing that elementary embeddings
need not lift to either Kripke or Saveliev ultrafilter extensions in general, and that bounded
directed path length (without symmetrization) does not preserve first-order equivalence under
ultrafilter extensions. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2502_09451.natLtRel`, `Papers.arxiv_2502_09451.natLtGraphStructure`,
  `Papers.arxiv_2502_09451.phiStar`,
  `Papers.arxiv_2502_09451.not_ultrafilter_nat_realize_phiStar`,
  `Papers.arxiv_2502_09451.ultrafilter_natUltrapower_realize_phiStar`,
  `Papers.arxiv_2502_09451.not_ultrafilter_nat_elementarilyEquivalent_ultrapower`,
  `Papers.arxiv_2502_09451.not_isElementary_mapGraphEmbedding_natUltrapower`:
  failure of elementary extensions to transfer to Kripke ultrafilter extensions on
  $(\mathbb{N}, <)$.
- `Papers.arxiv_2502_09451.savelievExtension`,
  `Papers.arxiv_2502_09451.savelievGraphStructure`,
  `Papers.arxiv_2502_09451.savelievExtension_natLtRel`,
  `Papers.arxiv_2502_09451.not_saveliev_nat_realize_phiStar`,
  `Papers.arxiv_2502_09451.saveliev_natUltrapower_realize_phiStar`,
  `Papers.arxiv_2502_09451.not_saveliev_nat_elementarilyEquivalent_ultrapower`,
  `Papers.arxiv_2502_09451.not_nonempty_elementaryEmbedding_saveliev_nat_ultrapower`:
  Saveliev's ultrafilter extension and the analogous failure of elementary transfer in the language
  of a single binary relation.
- `Papers.arxiv_2502_09451.Ex31Carrier`, `Papers.arxiv_2502_09451.ex31Rel`,
  `Papers.arxiv_2502_09451.triangleSentence`,
  `Papers.arxiv_2502_09451.ex31Rel_no_directed_path_three`,
  `Papers.arxiv_2502_09451.not_ex31Carrier_realize_triangleSentence`,
  `Papers.arxiv_2502_09451.ultrafilter_ex31Carrier_realize_triangleSentence`,
  `Papers.arxiv_2502_09451.not_ex31Carrier_elementarilyEquivalent_ultrafilter`:
  three-layer graph without directed paths of length three or triangles whose ultrafilter extension
  contains a triangle.

## Source correspondence

- `main.tex`:
  - Section 2.3, Proposition 2.12 (`\label{elementary_ext}`, lines 687–696):
    `natLtRel`, `phiStar`, `not_ultrafilter_nat_realize_phiStar`,
    `ultrafilter_natUltrapower_realize_phiStar`,
    `not_ultrafilter_nat_elementarilyEquivalent_ultrapower`,
    `not_isElementary_mapGraphEmbedding_natUltrapower`.
  - Section 2.3, Remark and Proposition 2.13 (`\label{prop:transfer}`, lines 699–711):
    `savelievExtension`, `savelievGraphStructure`, `savelievExtension_natLtRel`,
    `not_saveliev_nat_realize_phiStar`, `saveliev_natUltrapower_realize_phiStar`,
    `not_saveliev_nat_elementarilyEquivalent_ultrapower`,
    `not_nonempty_elementaryEmbedding_saveliev_nat_ultrapower`.
  - Section 3, Example 3.1 (lines 958–1073):
    `Ex31Carrier`, `ex31Rel`, `triangleSentence`, `ex31Rel_no_directed_path_three`,
    `ex31Rel_no_triangle`, `not_ex31Carrier_realize_triangleSentence`,
    `ex31U`, `ex31V`, `ex31Z`, `ultrafilter_ex31Carrier_realize_triangleSentence`,
    `not_ex31Carrier_elementarilyEquivalent_ultrafilter`.

## Formalization Notes

- In Section 3 (Example 3.1, line 1072 of `main.tex`), the source writes
  $\mathcal{A}^{\mathfrak{ue}} \not\models \varphi$ for the triangle sentence $\varphi$ when
  distinguishing $\mathcal{A}$ from $\mathcal{A}^{\mathfrak{ue}}$; this is a typographical slip
  for $\mathcal{A}^{\mathfrak{ue}} \models \varphi$, proved here as
  `ultrafilter_ex31Carrier_realize_triangleSentence` together with
  `not_ex31Carrier_realize_triangleSentence`.
-/

@[expose] public section

namespace Papers.arxiv_2502_09451

open Filter FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section NaturalOrderCounterexamples

/-- The strict less-than relation on `ℕ`. -/
def natLtRel : SetRel ℕ ℕ := {p | p.1 < p.2}

/-- Definitional expansion of `natLtRel`. -/
lemma natLtRel_def : natLtRel = {p : ℕ × ℕ | p.1 < p.2} := rfl

/-- Membership characterization for `natLtRel`. -/
@[simp, grind =]
theorem mem_natLtRel_iff {m n : ℕ} : (m, n) ∈ natLtRel ↔ m < n := Iff.rfl

/-- The first-order graph structure on `ℕ` interpreting adjacency as `<`. -/
@[instance_reducible]
def natLtGraphStructure : FirstOrder.Language.graph.Structure ℕ :=
  natLtRel.toGraphStructure

/-- Definitional expansion of `natLtGraphStructure`. -/
lemma natLtGraphStructure_def :
    natLtGraphStructure = natLtRel.toGraphStructure := rfl

attribute [local instance] natLtGraphStructure

/-- The graph relation extracted from `natLtGraphStructure` is `natLtRel`. -/
theorem graphRelSet_natLtGraphStructure :
    FirstOrder.Language.graphRelSet ℕ = natLtRel :=
  FirstOrder.Language.graphRelSet_toGraphStructure natLtRel

/-- The first-order sentence $\exists x \exists y (R(x, x) \wedge R(x, y) \wedge \neg R(y, y))$
in the language of graphs. -/
def phiStar : FirstOrder.Language.graph.Sentence :=
  ∃' ∃' (FirstOrder.Language.adj.boundedFormula₂ (&0) (&0) ⊓
    FirstOrder.Language.adj.boundedFormula₂ (&0) (&1) ⊓
    ∼(FirstOrder.Language.adj.boundedFormula₂ (&1) (&1)))

/-- Definitional expansion of `phiStar`. -/
lemma phiStar_def :
    phiStar = ∃' ∃' (FirstOrder.Language.adj.boundedFormula₂ (&0) (&0) ⊓
      FirstOrder.Language.adj.boundedFormula₂ (&0) (&1) ⊓
      ∼(FirstOrder.Language.adj.boundedFormula₂ (&1) (&1))) := rfl

/-- A graph structure satisfies `phiStar` iff there exist $x, y$ with $x \to x$, $x \to y$, and
$\neg (y \to y)$. -/
theorem realize_phiStar_iff (M : Type*) [FirstOrder.Language.graph.Structure M] :
    M ⊨ phiStar ↔
      ∃ x y : M, (x, x) ∈ FirstOrder.Language.graphRelSet M ∧
        (x, y) ∈ FirstOrder.Language.graphRelSet M ∧
        (y, y) ∉ FirstOrder.Language.graphRelSet M := by
  simp only [phiStar, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_rel₂,
    Function.comp_apply, Term.realize_var, Sum.elim_inr,
    FirstOrder.Language.mem_graphRelSet_iff, and_assoc]
  refine exists₂_congr fun x y ↦ ?_
  let f : Fin 2 → M := Fin.snoc (Fin.snoc default x) y
  have h0 : f 0 = x := by simp [f, Fin.snoc]
  have h1 : f 1 = y := by simp [f, Fin.snoc]
  change (RelMap adj ![f 0, f 0] ∧ RelMap adj ![f 0, f 1] ∧ ¬ RelMap adj ![f 1, f 1]) ↔
    (RelMap adj ![x, x] ∧ RelMap adj ![x, y] ∧ ¬ RelMap adj ![y, y])
  rw [h0, h1]

private lemma infinite_nat_exists_gt {X : Set ℕ} (hX : X.Infinite) (n : ℕ) :
    ∃ m ∈ X, n < m := by
  obtain ⟨m, hmX, hmn⟩ := (hX.sdiff (Finset.finite_toSet (Finset.range (n + 1)))).nonempty
  simp only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] at hmn
  have hlt : n < m := by
    by_contra hle
    exact hmn (Nat.le_of_not_lt hle)
  exact ⟨m, hmX, hlt⟩

private lemma nonprincipal_nat_ultrafilter_pred_eq_univ {v : Ultrafilter ℕ}
    (hv : ∀ k : ℕ, v ≠ pure k) {X : Set ℕ} (hX : X ∈ v) :
    natLtRel.pred X = Set.univ := by
  ext n
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have hinf : X.Infinite := fun hfin ↦ by
    obtain ⟨k, -, hvk⟩ := Ultrafilter.eq_pure_of_finite_mem hfin hX
    exact hv k hvk
  obtain ⟨m, hmX, hnm⟩ := infinite_nat_exists_gt hinf n
  exact ⟨m, hmX, hnm⟩

/-- Exact characterization of the Kripke ultrafilter extension of `(ℕ, <)`: `(u, v)` belongs to
`natLtRel.ultrafilterExtension` iff either `u = pure m` and `v = pure k` with `m < k`, or `v` is
nonprincipal. -/
theorem mem_natLtRel_ultrafilterExtension_iff {u v : Ultrafilter ℕ} :
    (u, v) ∈ natLtRel.ultrafilterExtension ↔
      (∃ k m : ℕ, m < k ∧ u = pure m ∧ v = pure k) ∨ (∀ k : ℕ, v ≠ pure k) := by
  refine ⟨fun huv ↦ ?_, fun h ↦ ?_⟩
  · rcases Ultrafilter.le_cofinite_or_eq_pure v with hle | ⟨k, rfl⟩
    · refine Or.inr fun k hvk ↦ ?_
      have hmem : ({k}ᶜ : Set ℕ) ∈ v := hle (Set.finite_singleton k).compl_mem_cofinite
      rw [hvk, Ultrafilter.mem_pure] at hmem
      exact hmem rfl
    · have hpred : natLtRel.pred {k} ∈ u := huv {k} (Set.mem_singleton k)
      have heq : natLtRel.pred {k} = {n : ℕ | n < k} := by
        ext n; simp [SetRel.mem_pred_iff]
      rw [heq] at hpred
      obtain ⟨m, hm, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_lt_nat k) hpred
      exact Or.inl ⟨k, m, hm, rfl, rfl⟩
  · rcases h with ⟨k, m, hmk, rfl, rfl⟩ | hv
    · exact SetRel.pure_mem_ultrafilterExtension_iff.mpr hmk
    · intro X hX
      rw [nonprincipal_nat_ultrafilter_pred_eq_univ hv hX]
      exact Filter.univ_mem

/-- On `Ultrafilter ℕ` equipped with the ultrafilter extension of `<`, `phiStar` is false. -/
theorem not_ultrafilter_nat_realize_phiStar :
    ¬ (Ultrafilter ℕ ⊨ phiStar) := by
  rw [realize_phiStar_iff]
  rintro ⟨x, y, hxx, hxy, hyy⟩
  rw [Ultrafilter.graphRelSet_eq, graphRelSet_natLtGraphStructure] at hxx hxy hyy
  have hy_prin : ∃ k : ℕ, y = pure k := by
    by_contra hnp
    push Not at hnp
    exact hyy (mem_natLtRel_ultrafilterExtension_iff.mpr (Or.inr hnp))
  obtain ⟨k, rfl⟩ := hy_prin
  rcases mem_natLtRel_ultrafilterExtension_iff.mp hxy with ⟨k', m, _, rfl, hkk'⟩ | hnp
  · rcases mem_natLtRel_ultrafilterExtension_iff.mp hxx with ⟨m', m'', hmm, hm, hm'⟩ | hnp'
    · have h1 : m = m'' := Ultrafilter.pure_injective hm
      have h2 : m = m' := Ultrafilter.pure_injective hm'
      omega
    · exact hnp' m rfl
  · exact hnp k rfl

/-- The ultrapower of `(ℕ, <)` along `Filter.hyperfilter ℕ`. -/
abbrev natUltrapower : Type :=
  FirstOrder.Language.Ultrapower (Filter.hyperfilter ℕ) ℕ

/-- The canonical elementary embedding from `(ℕ, <)` into `natUltrapower`. -/
noncomputable def natUltrapowerEmbedding :
    ℕ ↪ₑ[FirstOrder.Language.graph] natUltrapower :=
  FirstOrder.Language.Ultrapower.elementaryEmbedding FirstOrder.Language.graph ℕ
    (Filter.hyperfilter ℕ)

/-- Definitional expansion of `natUltrapowerEmbedding`. -/
lemma natUltrapowerEmbedding_def :
    natUltrapowerEmbedding =
      FirstOrder.Language.Ultrapower.elementaryEmbedding FirstOrder.Language.graph ℕ
        (Filter.hyperfilter ℕ) := rfl

/-- The nonstandard diagonal element `[id] ∈ natUltrapower` represented by `fun n ↦ n`. -/
noncomputable def natUltrapowerDiag : natUltrapower :=
  (fun n : ℕ ↦ n : natUltrapower)

/-- Definitional expansion of `natUltrapowerDiag`. -/
lemma natUltrapowerDiag_def :
    natUltrapowerDiag = (fun n : ℕ ↦ n : natUltrapower) := rfl

/-- The pushforward of `Filter.hyperfilter ℕ` along `Ultrapower.const` in
`Ultrafilter natUltrapower`. -/
noncomputable def natUltrapowerHyper : Ultrafilter natUltrapower :=
  (Filter.hyperfilter ℕ).map (FirstOrder.Language.Ultrapower.const (Filter.hyperfilter ℕ))

/-- Definitional expansion of `natUltrapowerHyper`. -/
lemma natUltrapowerHyper_def :
    natUltrapowerHyper =
      (Filter.hyperfilter ℕ).map (FirstOrder.Language.Ultrapower.const (Filter.hyperfilter ℕ)) :=
  rfl

private lemma const_mem_graphRelSet_natUltrapower_iff {m n : ℕ} :
    (FirstOrder.Language.Ultrapower.const (Filter.hyperfilter ℕ) m,
      FirstOrder.Language.Ultrapower.const (Filter.hyperfilter ℕ) n) ∈
        FirstOrder.Language.graphRelSet natUltrapower ↔ m < n := by
  have hvec :
      ![FirstOrder.Language.Ultrapower.const (Filter.hyperfilter ℕ) m,
        FirstOrder.Language.Ultrapower.const (Filter.hyperfilter ℕ) n] =
        (natUltrapowerEmbedding ∘ ![m, n]) := by
    ext i; match i with | 0 => rfl | 1 => rfl
  rw [FirstOrder.Language.mem_graphRelSet_iff, hvec, natUltrapowerEmbedding.map_rel]
  rfl

private lemma natUltrapower_coe_adj_iff (f g : ℕ → ℕ) :
    ((f : natUltrapower), (g : natUltrapower)) ∈
        FirstOrder.Language.graphRelSet natUltrapower ↔
      ∀ᶠ n in Filter.hyperfilter ℕ, f n < g n := by
  change RelMap FirstOrder.Language.adj ![(f : natUltrapower), (g : natUltrapower)] ↔
    ∀ᶠ n in Filter.hyperfilter ℕ, f n < g n
  have hvec : ![(f : natUltrapower), (g : natUltrapower)] =
      fun i ↦ ((![f, g] i : ℕ → ℕ) : natUltrapower) := by
    ext i; match i with | 0 => rfl | 1 => rfl
  rw [hvec]
  change (RelMap FirstOrder.Language.adj fun i ↦
      (⟦![f, g] i⟧ : Quotient ((Filter.hyperfilter ℕ : Filter ℕ).productSetoid fun _ ↦ ℕ))) ↔
    ∀ᶠ n in Filter.hyperfilter ℕ, f n < g n
  rw [FirstOrder.Language.relMap_quotient_mk'
    ((Filter.hyperfilter ℕ : Filter ℕ).productSetoid fun _ ↦ ℕ)
    FirstOrder.Language.adj ![f, g] ]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ ?_)
  have hvecn : (fun i : Fin 2 ↦ ![f, g] i n) = ![f n, g n] := by
    ext i; match i with | 0 => rfl | 1 => rfl
  rw [hvecn]
  rfl

/-- `natUltrapowerHyper` accesses itself in the Kripke ultrafilter extension of
`natUltrapower`. -/
theorem natUltrapowerHyper_self_mem_ultrafilterExtension :
    (natUltrapowerHyper, natUltrapowerHyper) ∈
      (FirstOrder.Language.graphRelSet natUltrapower).ultrafilterExtension := by
  have hnonprin : ∀ k : ℕ, Filter.hyperfilter ℕ ≠ pure k := fun k hk ↦ by
    have hmem : {k} ∈ (Filter.hyperfilter ℕ : Filter ℕ) := by rw [hk]; exact Set.mem_singleton k
    exact Filter.notMem_hyperfilter_of_finite (Set.finite_singleton k) hmem
  have hnat : (Filter.hyperfilter ℕ, Filter.hyperfilter ℕ) ∈ natLtRel.ultrafilterExtension :=
    mem_natLtRel_ultrafilterExtension_iff.mpr (Or.inr hnonprin)
  exact SetRel.map_mem_ultrafilterExtension_of_hom
    (fun x y hxy ↦ const_mem_graphRelSet_natUltrapower_iff.mpr hxy) hnat

/-- `natUltrapowerHyper` accesses `pure natUltrapowerDiag` in the Kripke ultrafilter extension
of `natUltrapower`. -/
theorem natUltrapowerHyper_pureDiag_mem_ultrafilterExtension :
    (natUltrapowerHyper, pure natUltrapowerDiag) ∈
      (FirstOrder.Language.graphRelSet natUltrapower).ultrafilterExtension := by
  rw [SetRel.mem_ultrafilterExtension_pure_right, natUltrapowerHyper_def, Ultrafilter.mem_map]
  refine Filter.mem_of_superset Filter.univ_mem fun m _ ↦ ?_
  refine ⟨natUltrapowerDiag, Set.mem_singleton natUltrapowerDiag, ?_⟩
  rw [FirstOrder.Language.Ultrapower.const_def, natUltrapowerDiag_def]
  exact (natUltrapower_coe_adj_iff (fun _ ↦ m) (fun n ↦ n)).mpr
    (Filter.mem_of_superset
      (Filter.compl_mem_hyperfilter_of_finite (Set.finite_le_nat m))
      fun n hn ↦ Nat.lt_of_not_ge hn)

/-- `pure natUltrapowerDiag` is irreflexive in the Kripke ultrafilter extension of
`natUltrapower`. -/
theorem pureDiag_self_notMem_ultrafilterExtension :
    (pure natUltrapowerDiag, pure natUltrapowerDiag) ∉
      (FirstOrder.Language.graphRelSet natUltrapower).ultrafilterExtension := by
  rw [SetRel.pure_mem_ultrafilterExtension_iff, natUltrapowerDiag_def]
  intro h
  obtain ⟨n, hn⟩ := ((natUltrapower_coe_adj_iff (fun n ↦ n) (fun n ↦ n)).mp h).exists
  exact Nat.lt_irrefl n hn

/-- The Kripke ultrafilter extension of `natUltrapower` satisfies `phiStar`. -/
theorem ultrafilter_natUltrapower_realize_phiStar :
    Ultrafilter natUltrapower ⊨ phiStar := by
  rw [realize_phiStar_iff]
  refine ⟨natUltrapowerHyper, pure natUltrapowerDiag, ?_, ?_, ?_⟩
  · simpa [Ultrafilter.graphRelSet_eq] using natUltrapowerHyper_self_mem_ultrafilterExtension
  · simpa [Ultrafilter.graphRelSet_eq] using natUltrapowerHyper_pureDiag_mem_ultrafilterExtension
  · simpa [Ultrafilter.graphRelSet_eq] using pureDiag_self_notMem_ultrafilterExtension

/-- `Ultrafilter ℕ` and `Ultrafilter natUltrapower` are not elementarily equivalent, even though
`ℕ ↪ₑ[FirstOrder.Language.graph] natUltrapower`. -/
theorem not_ultrafilter_nat_elementarilyEquivalent_ultrapower :
    ¬ (Ultrafilter ℕ ≅[FirstOrder.Language.graph] Ultrafilter natUltrapower) := by
  intro heq
  exact not_ultrafilter_nat_realize_phiStar
    ((FirstOrder.Language.elementarilyEquivalent_iff.mp heq phiStar).mpr
      ultrafilter_natUltrapower_realize_phiStar)

/-- No elementary embedding exists from `Ultrafilter ℕ` into `Ultrafilter natUltrapower`. -/
theorem not_nonempty_elementaryEmbedding_ultrafilter_nat_ultrapower :
    ¬ Nonempty (Ultrafilter ℕ ↪ₑ[FirstOrder.Language.graph] Ultrafilter natUltrapower) :=
  fun ⟨ee⟩ ↦ not_ultrafilter_nat_elementarilyEquivalent_ultrapower ee.elementarilyEquivalent

/-- In particular, the lifted graph embedding `Ultrafilter.mapGraphEmbedding` of
`natUltrapowerEmbedding` is not an elementary embedding. -/
theorem not_isElementary_mapGraphEmbedding_natUltrapower :
    ¬ ∃ ee : Ultrafilter ℕ ↪ₑ[FirstOrder.Language.graph] Ultrafilter natUltrapower,
      (ee : Ultrafilter ℕ → Ultrafilter natUltrapower) =
        Ultrafilter.map natUltrapowerEmbedding :=
  fun ⟨ee, _⟩ ↦
    not_nonempty_elementaryEmbedding_ultrafilter_nat_ultrapower ⟨ee⟩

/-- Saveliev's ultrafilter extension $\widetilde{R}$ on `Ultrafilter W`:
$(u, v) \in \widetilde{R}$ iff $\{x \in W \mid \{y \in W \mid (x, y) \in R\} \in v\} \in u$. -/
def savelievExtension {W : Type*} (R : SetRel W W) :
    SetRel (Ultrafilter W) (Ultrafilter W) :=
  {p | {x : W | {y : W | (x, y) ∈ R} ∈ p.2} ∈ p.1}

/-- Definitional expansion of `savelievExtension`. -/
lemma savelievExtension_def {W : Type*} (R : SetRel W W) :
    savelievExtension R =
      {p : Ultrafilter W × Ultrafilter W | {x : W | {y : W | (x, y) ∈ R} ∈ p.2} ∈ p.1} :=
  rfl

/-- Membership characterization for `savelievExtension`. -/
@[simp, grind =]
theorem mem_savelievExtension_iff {W : Type*} {R : SetRel W W} {u v : Ultrafilter W} :
    (u, v) ∈ savelievExtension R ↔ {x : W | {y : W | (x, y) ∈ R} ∈ v} ∈ u := Iff.rfl

/-- First-order graph structure on `Ultrafilter W` induced by `savelievExtension R`. -/
@[instance_reducible]
def savelievGraphStructure {W : Type*} (R : SetRel W W) :
    FirstOrder.Language.graph.Structure (Ultrafilter W) :=
  (savelievExtension R).toGraphStructure

/-- Definitional expansion of `savelievGraphStructure`. -/
lemma savelievGraphStructure_def {W : Type*} (R : SetRel W W) :
    savelievGraphStructure R = (savelievExtension R).toGraphStructure := rfl

/-- The graph relation extracted from `savelievGraphStructure R` equals `savelievExtension R`. -/
theorem graphRelSet_savelievGraphStructure {W : Type*} (R : SetRel W W) :
    @FirstOrder.Language.graphRelSet (Ultrafilter W) (savelievGraphStructure R) =
      savelievExtension R :=
  FirstOrder.Language.graphRelSet_toGraphStructure (savelievExtension R)

/-- An ultrafilter $u$ accesses `pure v` in `savelievExtension R` iff `R.pred {v} ∈ u`. -/
theorem mem_savelievExtension_pure_right {W : Type*} {R : SetRel W W}
    {u : Ultrafilter W} {v : W} :
    (u, pure v) ∈ savelievExtension R ↔ R.pred {v} ∈ u := by
  rw [mem_savelievExtension_iff]
  have heq : {x : W | {y : W | (x, y) ∈ R} ∈ (pure v : Ultrafilter W)} = R.pred {v} := by
    ext x
    simp [Ultrafilter.mem_pure, SetRel.mem_pred_iff]
  rw [heq]

/-- `(pure w, pure v) ∈ savelievExtension R ↔ (w, v) ∈ R`. -/
theorem pure_mem_savelievExtension_iff {W : Type*} {R : SetRel W W} {w v : W} :
    (pure w, pure v) ∈ savelievExtension R ↔ (w, v) ∈ R := by
  rw [mem_savelievExtension_pure_right, Ultrafilter.mem_pure, SetRel.mem_pred_iff]
  simp

/-- On `(ℕ, <)`, Saveliev's ultrafilter extension coincides literally with the Kripke ultrafilter
extension `natLtRel.ultrafilterExtension`. -/
theorem savelievExtension_natLtRel :
    savelievExtension natLtRel = natLtRel.ultrafilterExtension := by
  ext ⟨u, v⟩
  rw [mem_savelievExtension_iff, mem_natLtRel_ultrafilterExtension_iff]
  refine ⟨fun huv ↦ ?_, fun h ↦ ?_⟩
  · rcases Ultrafilter.le_cofinite_or_eq_pure v with hle | ⟨k, rfl⟩
    · refine Or.inr fun k hvk ↦ ?_
      have hmem : ({k}ᶜ : Set ℕ) ∈ v := hle (Set.finite_singleton k).compl_mem_cofinite
      rw [hvk, Ultrafilter.mem_pure] at hmem
      exact hmem rfl
    · have heq : {x : ℕ | {y : ℕ | (x, y) ∈ natLtRel} ∈ (pure k : Ultrafilter ℕ)} =
          {x : ℕ | x < k} := by
        ext x; simp [Ultrafilter.mem_pure]
      rw [heq] at huv
      obtain ⟨m, hm, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_lt_nat k) huv
      exact Or.inl ⟨k, m, hm, rfl, rfl⟩
  · rcases h with ⟨k, m, hmk, rfl, rfl⟩ | hv
    · exact pure_mem_savelievExtension_iff.mpr (mem_natLtRel_iff.mpr hmk)
    · rcases Ultrafilter.le_cofinite_or_eq_pure v with hle | ⟨k, rfl⟩
      · have hall : ∀ x : ℕ, {y : ℕ | (x, y) ∈ natLtRel} ∈ v := fun x ↦ by
          have hcof : ({y : ℕ | (x, y) ∈ natLtRel}ᶜ : Set ℕ).Finite := by
            have heq : {y : ℕ | (x, y) ∈ natLtRel}ᶜ = {i : ℕ | i ≤ x} := by
              ext y; simp [mem_natLtRel_iff]
            rw [heq]
            exact Set.finite_le_nat x
          exact hle (by simpa using hcof.compl_mem_cofinite)
        have huniv : {x : ℕ | {y : ℕ | (x, y) ∈ natLtRel} ∈ v} = Set.univ :=
          Set.eq_univ_iff_forall.mpr hall
        rw [huniv]
        exact Filter.univ_mem
      · exact False.elim (hv k rfl)

/-- On `Ultrafilter ℕ`, `savelievGraphStructure natLtRel` equals the canonical Kripke
ultrafilter extension structure. -/
theorem savelievGraphStructure_natLtRel :
    savelievGraphStructure natLtRel =
      (@Ultrafilter.instGraphStructure ℕ natLtGraphStructure) := by
  rw [savelievGraphStructure_def, savelievExtension_natLtRel]
  rfl

/-- Saveliev's ultrafilter extension of `(ℕ, <)` does not satisfy `phiStar`. -/
theorem not_saveliev_nat_realize_phiStar :
    ¬ @FirstOrder.Language.Sentence.Realize FirstOrder.Language.graph (Ultrafilter ℕ)
      (savelievGraphStructure natLtRel) phiStar := by
  rw [savelievGraphStructure_natLtRel]
  exact not_ultrafilter_nat_realize_phiStar

/-- `natUltrapowerHyper` accesses itself in Saveliev's ultrafilter extension of `natUltrapower`. -/
theorem natUltrapowerHyper_self_mem_savelievExtension :
    (natUltrapowerHyper, natUltrapowerHyper) ∈
      savelievExtension (FirstOrder.Language.graphRelSet natUltrapower) := by
  rw [mem_savelievExtension_iff, natUltrapowerHyper_def, Ultrafilter.mem_map]
  refine Filter.mem_of_superset Filter.univ_mem fun m _ ↦ ?_
  change {y : natUltrapower | (FirstOrder.Language.Ultrapower.const (Filter.hyperfilter ℕ) m, y) ∈
      FirstOrder.Language.graphRelSet natUltrapower} ∈ natUltrapowerHyper
  rw [natUltrapowerHyper_def, Ultrafilter.mem_map]
  have heq :
      (FirstOrder.Language.Ultrapower.const (Filter.hyperfilter ℕ)) ⁻¹'
        {y : natUltrapower |
          (FirstOrder.Language.Ultrapower.const (Filter.hyperfilter ℕ) m, y) ∈
            FirstOrder.Language.graphRelSet natUltrapower} =
        ({n : ℕ | n ≤ m}ᶜ) := by
    ext n
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le,
      const_mem_graphRelSet_natUltrapower_iff]
  rw [heq]
  exact Filter.compl_mem_hyperfilter_of_finite (Set.finite_le_nat m)

/-- `natUltrapowerHyper` accesses `pure natUltrapowerDiag` in Saveliev's ultrafilter extension of
`natUltrapower`. -/
theorem natUltrapowerHyper_pureDiag_mem_savelievExtension :
    (natUltrapowerHyper, pure natUltrapowerDiag) ∈
      savelievExtension (FirstOrder.Language.graphRelSet natUltrapower) := by
  rw [mem_savelievExtension_pure_right]
  exact natUltrapowerHyper_pureDiag_mem_ultrafilterExtension {natUltrapowerDiag}
    (Set.mem_singleton natUltrapowerDiag)

/-- `pure natUltrapowerDiag` is irreflexive in Saveliev's ultrafilter extension of
`natUltrapower`. -/
theorem pureDiag_self_notMem_savelievExtension :
    (pure natUltrapowerDiag, pure natUltrapowerDiag) ∉
      savelievExtension (FirstOrder.Language.graphRelSet natUltrapower) := by
  rw [pure_mem_savelievExtension_iff]
  intro h
  exact pureDiag_self_notMem_ultrafilterExtension
    (SetRel.pure_mem_ultrafilterExtension_iff.mpr h)

/-- Saveliev's ultrafilter extension of `natUltrapower` satisfies `phiStar`. -/
theorem saveliev_natUltrapower_realize_phiStar :
    @FirstOrder.Language.Sentence.Realize FirstOrder.Language.graph (Ultrafilter natUltrapower)
      (savelievGraphStructure (FirstOrder.Language.graphRelSet natUltrapower)) phiStar := by
  rw [@realize_phiStar_iff (Ultrafilter natUltrapower)
    (savelievGraphStructure (FirstOrder.Language.graphRelSet natUltrapower))]
  refine ⟨natUltrapowerHyper, pure natUltrapowerDiag, ?_, ?_, ?_⟩
  · simpa [graphRelSet_savelievGraphStructure] using natUltrapowerHyper_self_mem_savelievExtension
  · simpa [graphRelSet_savelievGraphStructure] using
      natUltrapowerHyper_pureDiag_mem_savelievExtension
  · simpa [graphRelSet_savelievGraphStructure] using pureDiag_self_notMem_savelievExtension

/-- Saveliev's ultrafilter extensions of `(ℕ, <)` and `natUltrapower` are not elementarily
equivalent, even though `ℕ ↪ₑ[FirstOrder.Language.graph] natUltrapower`. -/
theorem not_saveliev_nat_elementarilyEquivalent_ultrapower :
    ¬ @FirstOrder.Language.ElementarilyEquivalent FirstOrder.Language.graph
      (Ultrafilter ℕ) (Ultrafilter natUltrapower)
      (savelievGraphStructure natLtRel)
      (savelievGraphStructure (FirstOrder.Language.graphRelSet natUltrapower)) := by
  intro heq
  exact not_saveliev_nat_realize_phiStar
    ((@FirstOrder.Language.elementarilyEquivalent_iff FirstOrder.Language.graph
      (Ultrafilter ℕ) (Ultrafilter natUltrapower)
      (savelievGraphStructure natLtRel)
      (savelievGraphStructure (FirstOrder.Language.graphRelSet natUltrapower))).mp heq phiStar
      |>.mpr saveliev_natUltrapower_realize_phiStar)

/-- No elementary embedding exists between the Saveliev ultrafilter extensions of `(ℕ, <)` and
`natUltrapower`. -/
theorem not_nonempty_elementaryEmbedding_saveliev_nat_ultrapower :
    ¬ Nonempty (@FirstOrder.Language.ElementaryEmbedding FirstOrder.Language.graph
      (Ultrafilter ℕ) (Ultrafilter natUltrapower)
      (savelievGraphStructure natLtRel)
      (savelievGraphStructure (FirstOrder.Language.graphRelSet natUltrapower))) :=
  fun ⟨ee⟩ ↦ not_saveliev_nat_elementarilyEquivalent_ultrapower
    (@FirstOrder.Language.ElementaryEmbedding.elementarilyEquivalent FirstOrder.Language.graph
      (Ultrafilter ℕ) (Ultrafilter natUltrapower)
      (savelievGraphStructure natLtRel)
      (savelievGraphStructure (FirstOrder.Language.graphRelSet natUltrapower)) ee)

end NaturalOrderCounterexamples

section Example31

/-- Three-layer vertex carrier $\mathbb{N} \sqcup (\mathbb{N} \times \mathbb{N}) \sqcup
(\mathbb{N} \times \mathbb{N} \times \mathbb{N})$ for the triangle-free counterexample. -/
abbrev Ex31Carrier : Type := ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)

/-- Edge relation on `Ex31Carrier`: edges from $n$ to $(n, m)$, from $(n, m)$ to $(n, m, i)$, and
cross-layer shortcuts from $n$ to $(j, m, i)$ whenever $n < j$. -/
def ex31Rel : SetRel Ex31Carrier Ex31Carrier :=
  {p | match p with
    | (.inl n, .inr (.inl (n', _))) => n = n'
    | (.inr (.inl (n, m)), .inr (.inr (n', m', _))) => n = n' ∧ m = m'
    | (.inl n, .inr (.inr (j, _, _))) => n < j
    | _ => False}

/-- Definitional expansion of `ex31Rel`. -/
lemma ex31Rel_def :
    ex31Rel = {p : Ex31Carrier × Ex31Carrier | match p with
      | (.inl n, .inr (.inl (n', _))) => n = n'
      | (.inr (.inl (n, m)), .inr (.inr (n', m', _))) => n = n' ∧ m = m'
      | (.inl n, .inr (.inr (j, _, _))) => n < j
      | _ => False} := rfl

/-- Explicit union characterization of `ex31Rel`. -/
theorem mem_ex31Rel_iff {x y : Ex31Carrier} :
    (x, y) ∈ ex31Rel ↔
      (∃ n m : ℕ, x = .inl n ∧ y = .inr (.inl (n, m))) ∨
      (∃ n m i : ℕ, x = .inr (.inl (n, m)) ∧ y = .inr (.inr (n, m, i))) ∨
      (∃ n j m i : ℕ, n < j ∧ x = .inl n ∧ y = .inr (.inr (j, m, i))) := by
  rcases x with n | ⟨n, m⟩ | ⟨n, m, i⟩ <;> rcases y with k | ⟨k, l⟩ | ⟨k, l, r⟩ <;>
    simp [ex31Rel, eq_comm]

/-- Layer-0 to layer-1 edges in `ex31Rel`. -/
theorem ex31Rel_inl_inr_inl (n m : ℕ) :
    (Sum.inl n, Sum.inr (Sum.inl (n, m))) ∈ ex31Rel := rfl

/-- Layer-1 to layer-2 edges in `ex31Rel`. -/
theorem ex31Rel_inr_inl_inr_inr (n m i : ℕ) :
    (Sum.inr (Sum.inl (n, m)), Sum.inr (Sum.inr (n, m, i))) ∈ ex31Rel := ⟨rfl, rfl⟩

/-- Strict-increase layer-0 to layer-2 shortcut edges in `ex31Rel`. -/
theorem ex31Rel_inl_inr_inr {n j : ℕ} (m i : ℕ) (h : n < j) :
    (Sum.inl n, Sum.inr (Sum.inr (j, m, i))) ∈ ex31Rel := h

/-- The first-order graph structure on `Ex31Carrier` induced by `ex31Rel`. -/
@[instance_reducible]
def ex31GraphStructure : FirstOrder.Language.graph.Structure Ex31Carrier :=
  ex31Rel.toGraphStructure

/-- Definitional expansion of `ex31GraphStructure`. -/
lemma ex31GraphStructure_def :
    ex31GraphStructure = ex31Rel.toGraphStructure := rfl

attribute [local instance] ex31GraphStructure

/-- The graph relation extracted from `ex31GraphStructure` is `ex31Rel`. -/
theorem graphRelSet_ex31GraphStructure :
    FirstOrder.Language.graphRelSet Ex31Carrier = ex31Rel :=
  FirstOrder.Language.graphRelSet_toGraphStructure ex31Rel

/-- `ex31Rel` contains no directed path of length three. -/
theorem ex31Rel_no_directed_path_three (x y z w : Ex31Carrier)
    (hxy : (x, y) ∈ ex31Rel) (hyz : (y, z) ∈ ex31Rel) (hzw : (z, w) ∈ ex31Rel) : False := by
  rcases x with n | ⟨n, m⟩ | ⟨n, m, i⟩ <;>
    rcases y with k | ⟨k, l⟩ | ⟨k, l, r⟩ <;>
    rcases z with a | ⟨a, b⟩ | ⟨a, b, c⟩ <;>
    rcases w with d | ⟨d, e⟩ | ⟨d, e, f⟩ <;>
    simp [ex31Rel] at hxy hyz hzw

/-- `ex31Rel` contains no directed triangle `(x, y), (y, z), (x, z)`. -/
theorem ex31Rel_no_triangle (x y z : Ex31Carrier)
    (hxy : (x, y) ∈ ex31Rel) (hyz : (y, z) ∈ ex31Rel) :
    (x, z) ∉ ex31Rel := by
  intro hxz
  rcases x with n | ⟨n, m⟩ | ⟨n, m, i⟩ <;>
    rcases y with k | ⟨k, l⟩ | ⟨k, l, r⟩ <;>
    rcases z with a | ⟨a, b⟩ | ⟨a, b, c⟩ <;>
    simp only [ex31Rel, Set.mem_ofPred_eq] at hxy hyz hxz
  subst hxy; rcases hyz with ⟨rfl, rfl⟩; exact Nat.lt_irrefl n hxz

/-- The directed-triangle sentence $\exists x \exists y \exists z (R(x, y) \wedge R(y, z) \wedge
R(x, z))$ in the language of graphs. -/
def triangleSentence : FirstOrder.Language.graph.Sentence :=
  ∃' ∃' ∃' (FirstOrder.Language.adj.boundedFormula₂ (&0) (&1) ⊓
    FirstOrder.Language.adj.boundedFormula₂ (&1) (&2) ⊓
    FirstOrder.Language.adj.boundedFormula₂ (&0) (&2))

/-- Definitional expansion of `triangleSentence`. -/
lemma triangleSentence_def :
    triangleSentence = ∃' ∃' ∃' (FirstOrder.Language.adj.boundedFormula₂ (&0) (&1) ⊓
      FirstOrder.Language.adj.boundedFormula₂ (&1) (&2) ⊓
      FirstOrder.Language.adj.boundedFormula₂ (&0) (&2)) := rfl

/-- A graph structure satisfies `triangleSentence` iff it contains a directed triangle. -/
theorem realize_triangleSentence_iff (M : Type*) [FirstOrder.Language.graph.Structure M] :
    M ⊨ triangleSentence ↔
      ∃ x y z : M, (x, y) ∈ FirstOrder.Language.graphRelSet M ∧
        (y, z) ∈ FirstOrder.Language.graphRelSet M ∧
        (x, z) ∈ FirstOrder.Language.graphRelSet M := by
  simp only [triangleSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_rel₂, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, FirstOrder.Language.mem_graphRelSet_iff, and_assoc]
  refine exists₃_congr fun x y z ↦ ?_
  let f : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc default x) y) z
  have h0 : f 0 = x := by simp [f, Fin.snoc]
  have h1 : f 1 = y := by simp [f, Fin.snoc]
  have h2 : f 2 = z := by simp [f, Fin.snoc]
  change (RelMap adj ![f 0, f 1] ∧ RelMap adj ![f 1, f 2] ∧ RelMap adj ![f 0, f 2]) ↔
    (RelMap adj ![x, y] ∧ RelMap adj ![y, z] ∧ RelMap adj ![x, z])
  rw [h0, h1, h2]

/-- `Ex31Carrier` does not satisfy `triangleSentence`. -/
theorem not_ex31Carrier_realize_triangleSentence :
    ¬ (Ex31Carrier ⊨ triangleSentence) := by
  rw [realize_triangleSentence_iff, graphRelSet_ex31GraphStructure]
  rintro ⟨x, y, z, hxy, hyz, hxz⟩
  exact ex31Rel_no_triangle x y z hxy hyz hxz

/-- Layer-0 nonprincipal ultrafilter on `Ex31Carrier` pushed forward along `Sum.inl`. -/
noncomputable def ex31U : Ultrafilter Ex31Carrier :=
  (Filter.hyperfilter ℕ).map Sum.inl

/-- Definitional expansion of `ex31U`. -/
lemma ex31U_def : ex31U = (Filter.hyperfilter ℕ).map Sum.inl := rfl

/-- Layer-1 nonprincipal ultrafilter on `Ex31Carrier` pushed forward along `n ↦ (n, 0)`. -/
noncomputable def ex31V : Ultrafilter Ex31Carrier :=
  (Filter.hyperfilter ℕ).map fun n ↦ Sum.inr (Sum.inl (n, 0))

/-- Definitional expansion of `ex31V`. -/
lemma ex31V_def :
    ex31V = (Filter.hyperfilter ℕ).map fun n ↦ Sum.inr (Sum.inl (n, 0)) := rfl

/-- Layer-2 nonprincipal ultrafilter on `Ex31Carrier` pushed forward along `n ↦ (n, 0, 0)`. -/
noncomputable def ex31Z : Ultrafilter Ex31Carrier :=
  (Filter.hyperfilter ℕ).map fun n ↦ Sum.inr (Sum.inr (n, 0, 0))

/-- Definitional expansion of `ex31Z`. -/
lemma ex31Z_def :
    ex31Z = (Filter.hyperfilter ℕ).map fun n ↦ Sum.inr (Sum.inr (n, 0, 0)) := rfl

/-- `(ex31U, ex31V) ∈ ex31Rel.ultrafilterExtension`. -/
theorem ex31U_ex31V_mem_ultrafilterExtension :
    (ex31U, ex31V) ∈ ex31Rel.ultrafilterExtension := by
  intro X hX
  rw [ex31V_def, Ultrafilter.mem_map] at hX
  rw [ex31U_def, Ultrafilter.mem_map]
  exact Filter.mem_of_superset hX fun n hn ↦ ⟨Sum.inr (Sum.inl (n, 0)), hn, ex31Rel_inl_inr_inl n 0⟩

/-- `(ex31V, ex31Z) ∈ ex31Rel.ultrafilterExtension`. -/
theorem ex31V_ex31Z_mem_ultrafilterExtension :
    (ex31V, ex31Z) ∈ ex31Rel.ultrafilterExtension := by
  intro X hX
  rw [ex31Z_def, Ultrafilter.mem_map] at hX
  rw [ex31V_def, Ultrafilter.mem_map]
  exact Filter.mem_of_superset hX fun n hn ↦
    ⟨Sum.inr (Sum.inr (n, 0, 0)), hn, ex31Rel_inr_inl_inr_inr n 0 0⟩

/-- `(ex31U, ex31Z) ∈ ex31Rel.ultrafilterExtension`. -/
theorem ex31U_ex31Z_mem_ultrafilterExtension :
    (ex31U, ex31Z) ∈ ex31Rel.ultrafilterExtension := by
  intro X hX
  rw [ex31Z_def, Ultrafilter.mem_map] at hX
  rw [ex31U_def, Ultrafilter.mem_map]
  refine Filter.mem_of_superset Filter.univ_mem fun n _ ↦ ?_
  have hgt : {j : ℕ | n < j} ∈ Filter.hyperfilter ℕ := by
    have heq : {j : ℕ | n < j} = ({j : ℕ | j ≤ n} : Set ℕ)ᶜ := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [heq]
    exact Filter.compl_mem_hyperfilter_of_finite (Set.finite_le_nat n)
  obtain ⟨j, hjX, hnj⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hX hgt)
  exact ⟨Sum.inr (Sum.inr (j, 0, 0)), hjX, ex31Rel_inl_inr_inr 0 0 hnj⟩

/-- The Kripke ultrafilter extension of `Ex31Carrier` satisfies `triangleSentence`. -/
theorem ultrafilter_ex31Carrier_realize_triangleSentence :
    Ultrafilter Ex31Carrier ⊨ triangleSentence := by
  rw [realize_triangleSentence_iff]
  refine ⟨ex31U, ex31V, ex31Z, ?_, ?_, ?_⟩
  · simpa [Ultrafilter.graphRelSet_eq] using ex31U_ex31V_mem_ultrafilterExtension
  · simpa [Ultrafilter.graphRelSet_eq] using ex31V_ex31Z_mem_ultrafilterExtension
  · simpa [Ultrafilter.graphRelSet_eq] using ex31U_ex31Z_mem_ultrafilterExtension

/-- `Ex31Carrier` and its Kripke ultrafilter extension are not elementarily equivalent. -/
theorem not_ex31Carrier_elementarilyEquivalent_ultrafilter :
    ¬ (Ex31Carrier ≅[FirstOrder.Language.graph] Ultrafilter Ex31Carrier) := by
  intro heq
  exact not_ex31Carrier_realize_triangleSentence
    ((FirstOrder.Language.elementarilyEquivalent_iff.mp heq triangleSentence).mpr
      ultrafilter_ex31Carrier_realize_triangleSentence)

end Example31

end Papers.arxiv_2502_09451
