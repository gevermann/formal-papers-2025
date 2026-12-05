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

public import Papers.arxiv_2502_09451.LocalLos
public import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Coherent Decomposition and Neighborhood Types of Almost Bounded Structures

Formalization of Sections 2.1 and 2.2 (type definitions and realization equivalence) of
Zalán Molnár, *"Notes on ultrafilter extensions of almost bounded structures"* (`arXiv:2502.09451`):
1. The decomposed first-order language `decomposedLang` ($L_{\{S, P, d_w\}_{w \in R_\infty}}$)
   and constant-expanded graph language `graphConstLang` ($L_{\{R, d_w\}_{w \in R_\infty}}$),
   together with $\mathcal{A}^\circ$ (`structCirc`), $\mathcal{A}^\flat$ (`structFlat`), and
   $\mathcal{A}^\sharp$ (`structSharp`).
2. Proposition 2.1 (`prop_iso_ue`, `prop_iso_ultrapower`): coherent decomposition of
   $R^{\mathrm{ue}}$ and $R^*$ across principal/diagonal and nonprincipal/non-diagonal elements.
3. The syntactic translation $(\cdot)^\sharp$ (`sharpBoundedFormula`, `sharpFormula`) and
   Propositions 2.2 and 2.3 (`lem_transfer_ultrapower`, `lem_transfer_ue`, `prop_transfer`).
4. The $S$-road formulas $\psi_n$ (`roadFormula`), ball-isomorphism formulas $\chi_n$
   (`ballTypeFormula`), and complete neighborhood types $\mathrm{tp}(u)$ (`ballType`), proving that
   realizing $\chi_n$ characterizes `PointedPBallIso` at radius $n$ and realizing $\mathrm{tp}(u)$
   characterizes `PointedPOmegaIso`.
-/


@[expose] public section

namespace Papers.arxiv_2502_09451

universe u

open Filter FirstOrder FirstOrder.Language

/-! ### Decomposed First-Order Languages and Structures -/

section DecomposedLanguages

/-- Binary relation symbols of the decomposed language $L_{\{S, P, d_w\}_{w \in R_\infty}}$. -/
inductive DecomposedRel : Type
  | S_rel
  | P_rel
  deriving DecidableEq

/-- The decomposed first-order language $L_{\{S, P, d_w\}_{w \in I_\infty}}$ with binary
relations `S_rel`, `P_rel` and constant symbols indexed by `IInf`. -/
def decomposedLang (IInf : Type u) : Language.{u, 0} where
  Functions := fun
    | 0 => IInf
    | _ + 1 => PEmpty.{u + 1}
  Relations := fun
    | 2 => DecomposedRel
    | _ => PEmpty

/-- Constant symbol $d_w$ in `decomposedLang IInf`. -/
def decomposedConst {IInf : Type u} (w : IInf) : (decomposedLang IInf).Constants := w

/-- Binary relation symbol $S$ in `decomposedLang IInf`. -/
def decomposedSRel (IInf : Type u) : (decomposedLang IInf).Relations 2 := DecomposedRel.S_rel

/-- Binary relation symbol $P$ in `decomposedLang IInf`. -/
def decomposedPRel (IInf : Type u) : (decomposedLang IInf).Relations 2 := DecomposedRel.P_rel

/-- Construct a `decomposedLang IInf` structure from two binary relations `S P : SetRel M M` and
an interpretation `d : IInf → M` of the constant symbols. -/
@[instance_reducible]
def mkDecomposedStructure {IInf : Type u} {M : Type*} (S P : SetRel M M) (d : IInf → M) :
    (decomposedLang IInf).Structure M where
  funMap {n} f _ := match n, f with
    | 0, w => d w
    | _ + 1, f => PEmpty.elim f
  RelMap {n} r x := match n, r with
    | 2, DecomposedRel.S_rel => (x 0, x 1) ∈ S
    | 2, DecomposedRel.P_rel => (x 0, x 1) ∈ P
    | 0, r => PEmpty.elim r
    | 1, r => PEmpty.elim r
    | _ + 3, r => PEmpty.elim r

@[simp]
lemma mkDecomposedStructure_const {IInf : Type u} {M : Type*} (S P : SetRel M M) (d : IInf → M)
    (w : IInf) (x : Fin 0 → M) :
    @Structure.funMap (decomposedLang IInf) M (mkDecomposedStructure S P d) 0 w x = d w := rfl

@[simp]
lemma mkDecomposedStructure_S {IInf : Type u} {M : Type*} (S P : SetRel M M) (d : IInf → M)
    (x : Fin 2 → M) :
    @Structure.RelMap (decomposedLang IInf) M (mkDecomposedStructure S P d) 2
      (decomposedSRel IInf) x ↔ (x 0, x 1) ∈ S := Iff.rfl

@[simp]
lemma mkDecomposedStructure_P {IInf : Type u} {M : Type*} (S P : SetRel M M) (d : IInf → M)
    (x : Fin 2 → M) :
    @Structure.RelMap (decomposedLang IInf) M (mkDecomposedStructure S P d) 2
      (decomposedPRel IInf) x ↔ (x 0, x 1) ∈ P := Iff.rfl

/-- Constant-expanded graph language $L_{\{R, d_w\}_{w \in I_\infty}}$ with one binary relation
`R` and constants indexed by `IInf`. -/
def graphConstLang (IInf : Type u) : Language.{u, 0} where
  Functions := fun
    | 0 => IInf
    | _ + 1 => PEmpty.{u + 1}
  Relations := fun
    | 2 => Unit
    | _ => PEmpty

/-- Constant symbol $d_w$ in `graphConstLang IInf`. -/
def graphConstConst {IInf : Type u} (w : IInf) : (graphConstLang IInf).Constants := w

/-- Binary relation symbol $R$ in `graphConstLang IInf`. -/
def graphConstRRel (IInf : Type u) : (graphConstLang IInf).Relations 2 := ()

/-- Construct a `graphConstLang IInf` structure from a binary relation `R : SetRel M M` and
constant interpretation `d : IInf → M`. -/
@[instance_reducible]
def mkGraphConstStructure {IInf : Type u} {M : Type*} (R : SetRel M M) (d : IInf → M) :
    (graphConstLang IInf).Structure M where
  funMap {n} f _ := match n, f with
    | 0, w => d w
    | _ + 1, f => PEmpty.elim f
  RelMap {n} r x := match n, r with
    | 2, () => (x 0, x 1) ∈ R
    | 0, r => PEmpty.elim r
    | 1, r => PEmpty.elim r
    | _ + 3, r => PEmpty.elim r

@[simp]
lemma mkGraphConstStructure_const {IInf : Type u} {M : Type*} (R : SetRel M M) (d : IInf → M)
    (w : IInf) (x : Fin 0 → M) :
    @Structure.funMap (graphConstLang IInf) M (mkGraphConstStructure R d) 0 w x = d w := rfl

@[simp]
lemma mkGraphConstStructure_R {IInf : Type u} {M : Type*} (R : SetRel M M) (d : IInf → M)
    (x : Fin 2 → M) :
    @Structure.RelMap (graphConstLang IInf) M (mkGraphConstStructure R d) 2
      (graphConstRRel IInf) x ↔ (x 0, x 1) ∈ R := Iff.rfl

/-- Language homomorphism forgetting the constants `d_w` from `graphConstLang IInf` to
`Language.graph`. -/
def graphToGraphConstLHom (IInf : Type u) : Language.graph →ᴸ graphConstLang IInf where
  onFunction {n} f := match n, f with
    | _, f => Empty.elim f
  onRelation {n} r := match n, r with
    | 2, .adj => ()

/-- The decomposed base structure
$\mathcal{A}^\circ = \langle A, S, P, d_w \rangle_{w \in R_\infty}$. -/
@[instance_reducible]
def structCirc {A : Type*} (R : SetRel A A) :
    (decomposedLang (infDegreeNodes R)).Structure A :=
  mkDecomposedStructure (boundedPart R) (infEdges R) (fun w ↦ w.1)

/-- The decomposed ultrafilter extension
$\mathcal{A}^\flat =
\langle \mathrm{Uf}(A), S^{\mathrm{ue}}, P^{\mathrm{ue}}, \pi_w \rangle_{w \in R_\infty}$. -/
@[instance_reducible]
def structFlat {A : Type*} (R : SetRel A A) :
    (decomposedLang (infDegreeNodes R)).Structure (Ultrafilter A) :=
  mkDecomposedStructure (boundedPart R).ultrafilterExtension (infEdges R).ultrafilterExtension
    (fun w ↦ pure w.1)

/-- The constant-expanded ultrafilter extension
$\langle \mathrm{Uf}(A), R^{\mathrm{ue}}, \pi_w \rangle_{w \in R_\infty}$. -/
@[instance_reducible]
def graphConstFlat {A : Type*} (R : SetRel A A) :
    (graphConstLang (infDegreeNodes R)).Structure (Ultrafilter A) :=
  mkGraphConstStructure R.ultrafilterExtension (fun w ↦ pure w.1)

/-- The ultrapower relation $R^*$ on `Language.Ultrapower D A` induced by `R.toGraphStructure`. -/
def ultrapowerRel {A I : Type*} (R : SetRel A A) (D : Ultrafilter I) :
    SetRel (Language.Ultrapower D A) (Language.Ultrapower D A) :=
  let _ : Language.graph.Structure A := R.toGraphStructure
  @Language.graphRelSet (Language.Ultrapower D A) Ultraproduct.structure

lemma mem_ultrapowerRel_iff {A I : Type*} (R : SetRel A A) (D : Ultrafilter I)
    (a b : I → A) :
    ((a : Language.Ultrapower D A), (b : Language.Ultrapower D A)) ∈ ultrapowerRel R D ↔
      {i : I | (a i, b i) ∈ R} ∈ D := by
  let _ : Language.graph.Structure A := R.toGraphStructure
  change @Structure.RelMap Language.graph ((D : Filter I).Product (fun _ ↦ A))
    Ultraproduct.structure 2
    Language.adj ![(a : (D : Filter I).Product (fun _ ↦ A)),
      (b : (D : Filter I).Product (fun _ ↦ A))] ↔ _
  have htuple : (![(a : (D : Filter I).Product (fun _ ↦ A)),
      (b : (D : Filter I).Product (fun _ ↦ A))] :
      Fin 2 → (D : Filter I).Product (fun _ ↦ A)) =
      fun k ↦ ((fun i : I ↦ ![a i, b i] k : I → A) :
        (D : Filter I).Product (fun _ ↦ A)) := by
    ext k; fin_cases k <;> rfl
  rw [htuple]
  exact relMap_quotient_mk' _ Language.adj (fun k i ↦ ![a i, b i] k)

lemma const_mem_ultrapowerRel_iff {A I : Type*} (R : SetRel A A) (D : Ultrafilter I)
    (s t : A) :
    (Language.Ultrapower.const D s, Language.Ultrapower.const D t) ∈ ultrapowerRel R D ↔
      (s, t) ∈ R := by
  change (((fun _ : I ↦ s : I → A) : Language.Ultrapower D A),
    ((fun _ : I ↦ t : I → A) : Language.Ultrapower D A)) ∈ ultrapowerRel R D ↔ (s, t) ∈ R
  rw [mem_ultrapowerRel_iff]
  by_cases hst : (s, t) ∈ R
  · simp only [hst, Set.ofPred_true, iff_true]; exact Filter.univ_mem
  · simp only [hst, Set.ofPred_false, iff_false]; exact D.empty_notMem

lemma const_left_mem_ultrapowerRel_iff {A I : Type*} (R : SetRel A A) (D : Ultrafilter I)
    (s : A) (b : I → A) :
    (Language.Ultrapower.const D s, (b : Language.Ultrapower D A)) ∈ ultrapowerRel R D ↔
      {i : I | b i ∈ R.succ s} ∈ D := by
  change (((fun _ : I ↦ s : I → A) : Language.Ultrapower D A),
    (b : Language.Ultrapower D A)) ∈ ultrapowerRel R D ↔ _
  rw [mem_ultrapowerRel_iff]
  rfl

lemma const_right_mem_ultrapowerRel_iff {A I : Type*} (R : SetRel A A) (D : Ultrafilter I)
    (a : I → A) (t : A) :
    ((a : Language.Ultrapower D A), Language.Ultrapower.const D t) ∈ ultrapowerRel R D ↔
      {i : I | a i ∈ R.pred {t}} ∈ D := by
  change ((a : Language.Ultrapower D A),
    ((fun _ : I ↦ t : I → A) : Language.Ultrapower D A)) ∈ ultrapowerRel R D ↔ _
  rw [mem_ultrapowerRel_iff]
  simp only [SetRel.mem_pred_iff, Set.mem_singleton_iff, exists_eq_left]

/-- The decomposed ultrapower structure
$\mathcal{A}^\sharp =
\langle A^{\mathcal{D}}, S^*, P^*, [c_w]_{\mathcal{D}} \rangle_{w \in R_\infty}$. -/
@[instance_reducible]
def structSharp {A I : Type*} (R : SetRel A A) (D : Ultrafilter I) :
    (decomposedLang (infDegreeNodes R)).Structure (Language.Ultrapower D A) :=
  mkDecomposedStructure (ultrapowerRel (boundedPart R) D) (ultrapowerRel (infEdges R) D)
    (fun w ↦ Language.Ultrapower.const D w.1)

/-- The constant-expanded ultrapower structure
$\langle A^{\mathcal{D}}, R^*, [c_w]_{\mathcal{D}} \rangle_{w \in R_\infty}$. -/
@[instance_reducible]
def graphConstSharp {A I : Type*} (R : SetRel A A) (D : Ultrafilter I) :
    (graphConstLang (infDegreeNodes R)).Structure (Language.Ultrapower D A) :=
  mkGraphConstStructure (ultrapowerRel R D) (fun w ↦ Language.Ultrapower.const D w.1)

/-- `structSharp R D` coincides identically with the ultrapower of `structCirc R` modulo `D`. -/
theorem structSharp_eq_ultrapower_structCirc {A I : Type*} (R : SetRel A A) (D : Ultrafilter I) :
    structSharp R D =
      let _ : (decomposedLang (infDegreeNodes R)).Structure A := structCirc R
      (inferInstance :
        (decomposedLang (infDegreeNodes R)).Structure
          ((D : Filter I).Product (fun _ ↦ A))) := by
  let _ : (decomposedLang (infDegreeNodes R)).Structure A := structCirc R
  refine Structure.ext ?_ ?_
  · funext n f x
    cases n with
    | zero =>
      have hx : x = fun _ : Fin 0 ↦ ((fun _ : I ↦ f.1 : I → A) :
          (D : Filter I).Product (fun _ ↦ A)) := by ext i; exact Fin.elim0 i
      cases hx
      change Language.Ultrapower.const D f.1 = _
      rw [Language.Ultrapower.const_def]
      exact (Ultraproduct.funMap_cast f (fun _ _ ↦ f.1)).symm
    | succ m => exact PEmpty.elim f
  · funext n r x
    cases n with
    | zero => exact PEmpty.elim r
    | succ m =>
      cases m with
      | zero => exact PEmpty.elim r
      | succ k =>
        cases k with
        | zero =>
          obtain ⟨a₀, ha₀⟩ := Quotient.exists_rep (x 0)
          obtain ⟨a₁, ha₁⟩ := Quotient.exists_rep (x 1)
          have hx : x = fun k : Fin 2 ↦
              ((fun i : I ↦ ![a₀ i, a₁ i] k : I → A) :
                (D : Filter I).Product (fun _ ↦ A)) := by
            ext k; fin_cases k
            · exact ha₀.symm
            · exact ha₁.symm
          cases r with
          | S_rel =>
            rw [hx]
            refine propext ?_
            have h1 : ((a₀ : Language.Ultrapower D A), (a₁ : Language.Ultrapower D A)) ∈
                ultrapowerRel (boundedPart R) D ↔
                Structure.RelMap (decomposedSRel (infDegreeNodes R))
                  (fun k : Fin 2 ↦ ((fun i : I ↦ ![a₀ i, a₁ i] k : I → A) :
                    (D : Filter I).Product (fun _ ↦ A))) := by
              rw [mem_ultrapowerRel_iff]
              exact (relMap_quotient_mk' ((D : Filter I).productSetoid fun _ ↦ A)
                (decomposedSRel (infDegreeNodes R)) (fun k i ↦ ![a₀ i, a₁ i] k)).symm
            exact h1
          | P_rel =>
            rw [hx]
            refine propext ?_
            have h1 : ((a₀ : Language.Ultrapower D A), (a₁ : Language.Ultrapower D A)) ∈
                ultrapowerRel (infEdges R) D ↔
                Structure.RelMap (decomposedPRel (infDegreeNodes R))
                  (fun k : Fin 2 ↦ ((fun i : I ↦ ![a₀ i, a₁ i] k : I → A) :
                    (D : Filter I).Product (fun _ ↦ A))) := by
              rw [mem_ultrapowerRel_iff]
              exact (relMap_quotient_mk' ((D : Filter I).productSetoid fun _ ↦ A)
                (decomposedPRel (infDegreeNodes R)) (fun k i ↦ ![a₀ i, a₁ i] k)).symm
            exact h1
        | succ _ => exact PEmpty.elim r

end DecomposedLanguages

/-! ### Proposition 2.1: Coherent Decomposition in Ultrafilter Extensions and Ultrapowers -/

section PropositionIso

variable {A I : Type*}

private lemma finite_biUnion_mem_iff_of_finite {D : Ultrafilter I} {S : Set A} (hS : S.Finite)
    (f : A → Set I) :
    (⋃ w ∈ S, f w) ∈ D ↔ ∃ w ∈ S, f w ∈ D := by
  refine Set.Finite.induction_on (motive := fun s _ ↦ (⋃ w ∈ s, f w) ∈ D ↔ ∃ w ∈ s, f w ∈ D)
    S hS ?_ ?_
  · simp
  · intro a S' _ _ ih
    rw [Set.biUnion_insert, Ultrafilter.union_mem_iff, ih]
    simp

private lemma eq_pure_of_finite_mem_of_finite {u : Ultrafilter A} {S : Set A} (hS : S.Finite)
    (hSu : S ∈ u) : ∃ a ∈ S, u = pure a := by
  have huniv : (⋃ a ∈ S, ({a} : Set A)) ∈ u := by
    refine Filter.mem_of_superset hSu fun a ha ↦ Set.mem_biUnion ha rfl
  obtain ⟨a, haS, hasing⟩ := (finite_biUnion_mem_iff_of_finite hS _).mp huniv
  exact ⟨a, haS,
    Ultrafilter.coe_inj.mp (Ultrafilter.unique (pure a) (Filter.le_pure_iff.mpr hasing))⟩

/-- Proposition 2.1 (`prop:iso`) for ultrafilter extensions: for an almost bounded relation `R`,
`s t : A`, and nonprincipal ultrafilters `u v : Ultrafilter A`, `R.ultrafilterExtension`
decomposes cleanly into `S.ultrafilterExtension` and `P.ultrafilterExtension`. -/
theorem prop_iso_ue {R : SetRel A A} (hR : IsAlmostBounded R) :
    (∀ s t : A,
      (pure s, pure t) ∈ R.ultrafilterExtension ↔
        (pure s, pure t) ∈ (boundedPart R).ultrafilterExtension ∨
          (pure s, pure t) ∈ (infEdges R).ultrafilterExtension) ∧
    (∀ (s : A) {u : Ultrafilter A}, (∀ a : A, u ≠ pure a) →
      ((pure s, u) ∈ R.ultrafilterExtension ↔
        (pure s, u) ∈ (infEdges R).ultrafilterExtension) ∧
      ((u, pure s) ∈ R.ultrafilterExtension ↔
        (u, pure s) ∈ (infEdges R).ultrafilterExtension)) ∧
    (∀ {u v : Ultrafilter A}, (∀ a : A, u ≠ pure a) → (∀ a : A, v ≠ pure a) →
      ((u, v) ∈ R.ultrafilterExtension ↔
        (u, v) ∈ (boundedPart R).ultrafilterExtension)) := by
  obtain ⟨_, hn⟩ := isAlmostBounded_iff_exists_isAlmostBoundedWith.mp hR
  have hS : IsBoundedWith (boundedPart R) _ := isBoundedWith_boundedPart hn
  refine ⟨?_, ?_, ?_⟩
  · intro s t
    rw [SetRel.pure_mem_ultrafilterExtension_iff, SetRel.pure_mem_ultrafilterExtension_iff,
      SetRel.pure_mem_ultrafilterExtension_iff]
    conv_lhs => rw [← boundedPart_union_infEdges R]
    rfl
  · intro s u hu
    refine ⟨?_, ?_⟩
    · refine ⟨fun hRsu ↦ ?_, fun hPsu ↦ SetRel.ultrafilterExtension_mono (infEdges_subset R) hPsu⟩
      rw [← boundedPart_union_infEdges R, SetRel.ultrafilterExtension_union] at hRsu
      rcases hRsu with hSsu | hPsu
      · exfalso
        have hsucc_mem : (boundedPart R).succ s ∈ u :=
          SetRel.mem_ultrafilterExtension_pure_left.mp hSsu
        obtain ⟨a, _, rfl⟩ := eq_pure_of_finite_mem_of_finite (hS s).2.2.1 hsucc_mem
        exact hu a rfl
      · exact hPsu
    · refine ⟨fun hRus ↦ ?_, fun hPus ↦ SetRel.ultrafilterExtension_mono (infEdges_subset R) hPus⟩
      rw [← boundedPart_union_infEdges R, SetRel.ultrafilterExtension_union] at hRus
      rcases hRus with hSus | hPus
      · exfalso
        have hpred_mem : (boundedPart R).pred {s} ∈ u :=
          SetRel.mem_ultrafilterExtension_pure_right.mp hSus
        obtain ⟨a, _, rfl⟩ := eq_pure_of_finite_mem_of_finite (hS s).1 hpred_mem
        exact hu a rfl
      · exact hPus
  · intro u v hu hv
    exact mem_ultrafilterExtension_boundedPart_iff_of_nonprincipal hR hu hv

private lemma eq_const_of_finite_mem_ultrapower {D : Ultrafilter I} {S : Set A} (hS : S.Finite)
    {a : I → A} (ha : {i : I | a i ∈ S} ∈ D) :
    ∃ w ∈ S, (a : Language.Ultrapower D A) = Language.Ultrapower.const D w := by
  have huniv : (⋃ w ∈ S, {i : I | a i = w}) ∈ D := by
    refine Filter.mem_of_superset ha fun i hi ↦ ?_
    exact Set.mem_biUnion hi rfl
  obtain ⟨w, hwS, hweq⟩ := (finite_biUnion_mem_iff_of_finite hS _).mp huniv
  refine ⟨w, hwS, ?_⟩
  rw [Language.Ultrapower.const_def]
  exact Quotient.sound' hweq

/-- Proposition 2.1 (`prop:iso`) for ultrapowers: for an almost bounded relation `R`, `s t : A`,
and non-diagonal elements `x y : Language.Ultrapower D A`, `ultrapowerRel R D` decomposes
cleanly into `ultrapowerRel (boundedPart R) D` and `ultrapowerRel (infEdges R) D`. -/
theorem prop_iso_ultrapower {R : SetRel A A} (hR : IsAlmostBounded R) (D : Ultrafilter I) :
    (∀ s t : A,
      (Language.Ultrapower.const D s, Language.Ultrapower.const D t) ∈ ultrapowerRel R D ↔
        (Language.Ultrapower.const D s, Language.Ultrapower.const D t) ∈
          ultrapowerRel (boundedPart R) D ∨
        (Language.Ultrapower.const D s, Language.Ultrapower.const D t) ∈
          ultrapowerRel (infEdges R) D) ∧
    (∀ (s : A) {x : Language.Ultrapower D A}, (∀ a : A, x ≠ Language.Ultrapower.const D a) →
      ((Language.Ultrapower.const D s, x) ∈ ultrapowerRel R D ↔
        (Language.Ultrapower.const D s, x) ∈ ultrapowerRel (infEdges R) D) ∧
      ((x, Language.Ultrapower.const D s) ∈ ultrapowerRel R D ↔
        (x, Language.Ultrapower.const D s) ∈ ultrapowerRel (infEdges R) D)) ∧
    (∀ {x y : Language.Ultrapower D A},
      (∀ a : A, x ≠ Language.Ultrapower.const D a) →
      (∀ a : A, y ≠ Language.Ultrapower.const D a) →
      ((x, y) ∈ ultrapowerRel R D ↔ (x, y) ∈ ultrapowerRel (boundedPart R) D)) := by
  obtain ⟨_, hn⟩ := isAlmostBounded_iff_exists_isAlmostBoundedWith.mp hR
  refine ⟨?_, ?_, ?_⟩
  · intro s t
    rw [const_mem_ultrapowerRel_iff, const_mem_ultrapowerRel_iff, const_mem_ultrapowerRel_iff]
    conv_lhs => rw [← boundedPart_union_infEdges R]
    rfl
  · intro s x hx
    refine ⟨?_, ?_⟩
    · refine Quotient.inductionOn' x (fun a hx ↦ ?_) hx
      change ((Language.Ultrapower.const D s, (a : Language.Ultrapower D A)) ∈ ultrapowerRel R D ↔
        (Language.Ultrapower.const D s, (a : Language.Ultrapower D A)) ∈
          ultrapowerRel (infEdges R) D)
      refine ⟨fun hRa ↦ ?_, fun hPa ↦ ?_⟩
      · rw [const_left_mem_ultrapowerRel_iff] at hRa ⊢
        by_cases hs : s ∈ infDegreeNodes R
        · exact Filter.mem_of_superset hRa fun i hi ↦ ⟨hi, Or.inl hs⟩
        · exfalso
          obtain ⟨w, _, heq⟩ := eq_const_of_finite_mem_ultrapower (hn.2 s hs).2.2.1 hRa
          exact hx w heq
      · rw [const_left_mem_ultrapowerRel_iff] at hPa ⊢
        exact Filter.mem_of_superset hPa fun i hi ↦ infEdges_subset R hi
    · refine Quotient.inductionOn' x (fun a hx ↦ ?_) hx
      change (((a : Language.Ultrapower D A), Language.Ultrapower.const D s) ∈ ultrapowerRel R D ↔
        ((a : Language.Ultrapower D A), Language.Ultrapower.const D s) ∈
          ultrapowerRel (infEdges R) D)
      refine ⟨fun hRa ↦ ?_, fun hPa ↦ ?_⟩
      · rw [const_right_mem_ultrapowerRel_iff] at hRa ⊢
        by_cases hs : s ∈ infDegreeNodes R
        · refine Filter.mem_of_superset hRa fun i hi ↦ ?_
          obtain ⟨w, hwS, hwi⟩ := hi
          rw [Set.mem_singleton_iff] at hwS
          subst hwS
          exact ⟨w, Set.mem_singleton w, hwi, Or.inr hs⟩
        · exfalso
          obtain ⟨w, _, heq⟩ := eq_const_of_finite_mem_ultrapower (hn.2 s hs).1 hRa
          exact hx w heq
      · rw [const_right_mem_ultrapowerRel_iff] at hPa ⊢
        refine Filter.mem_of_superset hPa fun i hi ↦ ?_
        obtain ⟨w, hwS, hwi⟩ := hi
        exact ⟨w, hwS, infEdges_subset R hwi⟩
  · intro x y hx hy
    refine Quotient.inductionOn' x (fun a hx ↦ ?_) hx
    refine Quotient.inductionOn' y (fun b hy ↦ ?_) hy
    change (((a : Language.Ultrapower D A), (b : Language.Ultrapower D A)) ∈ ultrapowerRel R D ↔
      ((a : Language.Ultrapower D A), (b : Language.Ultrapower D A)) ∈
        ultrapowerRel (boundedPart R) D)
    have ha_compl : {i : I | a i ∉ infDegreeNodes R} ∈ D := by
      by_contra hnot
      have hmem : {i : I | a i ∈ infDegreeNodes R} ∈ D := by
        have hc : {i : I | a i ∉ infDegreeNodes R}ᶜ ∈ D :=
          Ultrafilter.compl_mem_iff_notMem.mpr hnot
        simpa only [Set.compl_ofPred, Classical.not_not] using hc
      obtain ⟨w, _, heq⟩ := eq_const_of_finite_mem_ultrapower hR.1 hmem
      exact hx w heq
    have hb_compl : {i : I | b i ∉ infDegreeNodes R} ∈ D := by
      by_contra hnot
      have hmem : {i : I | b i ∈ infDegreeNodes R} ∈ D := by
        have hc : {i : I | b i ∉ infDegreeNodes R}ᶜ ∈ D :=
          Ultrafilter.compl_mem_iff_notMem.mpr hnot
        simpa only [Set.compl_ofPred, Classical.not_not] using hc
      obtain ⟨w, _, heq⟩ := eq_const_of_finite_mem_ultrapower hR.1 hmem
      exact hy w heq
    rw [mem_ultrapowerRel_iff, mem_ultrapowerRel_iff]
    refine ⟨fun hR_ab ↦ ?_, fun hS_ab ↦ ?_⟩
    · refine Filter.mem_of_superset (Filter.inter_mem hR_ab (Filter.inter_mem ha_compl hb_compl)) ?_
      rintro i ⟨hiR, hia, hib⟩
      refine ⟨hiR, fun hinf ↦ ?_⟩
      rcases hinf.2 with ha_inf | hb_inf
      · exact hia ha_inf
      · exact hib hb_inf
    · exact Filter.mem_of_superset hS_ab fun i hi ↦ boundedPart_subset R hi

/-- $R^{\mathrm{ue}} = S^{\mathrm{ue}} \cup P^{\mathrm{ue}}$. -/
theorem ultrafilterExtension_eq_union (R : SetRel A A) :
    R.ultrafilterExtension =
      (boundedPart R).ultrafilterExtension ∪ (infEdges R).ultrafilterExtension := by
  rw [← SetRel.ultrafilterExtension_union, boundedPart_union_infEdges]

/-- $R^* = S^* \cup P^*$ in every ultrapower. -/
theorem ultrapowerRel_eq_union (R : SetRel A A) (D : Ultrafilter I) :
    ultrapowerRel R D =
      ultrapowerRel (boundedPart R) D ∪ ultrapowerRel (infEdges R) D := by
  ext ⟨x, y⟩
  refine Quotient.inductionOn' x fun a ↦ ?_
  refine Quotient.inductionOn' y fun b ↦ ?_
  change ((a : Language.Ultrapower D A), (b : Language.Ultrapower D A)) ∈ ultrapowerRel R D ↔
    ((a : Language.Ultrapower D A), (b : Language.Ultrapower D A)) ∈
      ultrapowerRel (boundedPart R) D ∪ ultrapowerRel (infEdges R) D
  change ((a : Language.Ultrapower D A), (b : Language.Ultrapower D A)) ∈ ultrapowerRel R D ↔
    ((a : Language.Ultrapower D A), (b : Language.Ultrapower D A)) ∈
      ultrapowerRel (boundedPart R) D ∨
    ((a : Language.Ultrapower D A), (b : Language.Ultrapower D A)) ∈
      ultrapowerRel (infEdges R) D
  rw [mem_ultrapowerRel_iff, mem_ultrapowerRel_iff, mem_ultrapowerRel_iff,
    ← Ultrafilter.union_mem_iff]
  have heq : {i : I | (a i, b i) ∈ R} =
      {i : I | (a i, b i) ∈ boundedPart R} ∪ {i : I | (a i, b i) ∈ infEdges R} := by
    ext i
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    conv_lhs => rw [← boundedPart_union_infEdges R]
    rfl
  rw [heq]

end PropositionIso

/-! ### Formula Translation $(\cdot)^\sharp$ and Propositions 2.2–2.3 -/

section FormulaTranslation

/-- Translate a term from `graphConstLang IInf` to `decomposedLang IInf` (identical constants). -/
def sharpTerm {IInf : Type u} {α : Type*} :
    (graphConstLang IInf).Term α → (decomposedLang IInf).Term α
  | .var a => .var a
  | @Term.func _ _ 0 f ts =>
      Term.func (l := 0) (f : (decomposedLang IInf).Functions 0) fun i ↦ sharpTerm (ts i)
  | @Term.func _ _ (_ + 1) f _ => PEmpty.elim f

lemma sharpTerm_realize {IInf : Type u} {M α : Type*} (R S P : SetRel M M) (d : IInf → M)
    (v : α → M) (t : (graphConstLang IInf).Term α) :
    @Term.realize (decomposedLang IInf) M (mkDecomposedStructure S P d) α v (sharpTerm t) =
      @Term.realize (graphConstLang IInf) M (mkGraphConstStructure R d) α v t := by
  induction t with
  | var a => rfl
  | @func n f _ =>
    cases n with
    | zero => rfl
    | succ m => exact PEmpty.elim f

/-- Translate a bounded formula from `graphConstLang IInf` to `decomposedLang IInf` by replacing
every atomic formula $R(\tau_1, \tau_2)$ with $S(\tau_1, \tau_2) \sqcup P(\tau_1, \tau_2)$. -/
def sharpBoundedFormula {IInf : Type u} {α : Type*} :
    {n : ℕ} → (graphConstLang IInf).BoundedFormula α n → (decomposedLang IInf).BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (sharpTerm t₁) (sharpTerm t₂)
  | _, @BoundedFormula.rel _ _ _ 2 _ ts =>
      (BoundedFormula.rel (decomposedSRel IInf) (fun i ↦ sharpTerm (ts i))) ⊔
        (BoundedFormula.rel (decomposedPRel IInf) (fun i ↦ sharpTerm (ts i)))
  | _, @BoundedFormula.rel _ _ _ 0 r _ => PEmpty.elim r
  | _, @BoundedFormula.rel _ _ _ 1 r _ => PEmpty.elim r
  | _, @BoundedFormula.rel _ _ _ (_ + 3) r _ => PEmpty.elim r
  | _, .imp φ ψ => .imp (sharpBoundedFormula φ) (sharpBoundedFormula ψ)
  | _, .all φ => .all (sharpBoundedFormula φ)

/-- Translate a formula from `graphConstLang IInf` to `decomposedLang IInf`. -/
def sharpFormula {IInf : Type u} {α : Type*} (φ : (graphConstLang IInf).Formula α) :
    (decomposedLang IInf).Formula α :=
  sharpBoundedFormula φ

theorem realize_sharpBoundedFormula_iff_of_union {IInf : Type u} {M α : Type*}
    {R S P : SetRel M M} (hRSP : R = S ∪ P) (d : IInf → M) {n : ℕ}
    (φ : (graphConstLang IInf).BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    @BoundedFormula.Realize (decomposedLang IInf) M (mkDecomposedStructure S P d) α n
        (sharpBoundedFormula φ) v xs ↔
      @BoundedFormula.Realize (graphConstLang IInf) M (mkGraphConstStructure R d) α n φ v xs := by
  subst hRSP
  let _ : (decomposedLang IInf).Structure M := mkDecomposedStructure S P d
  let _ : (graphConstLang IInf).Structure M := mkGraphConstStructure (S ∪ P) d
  induction φ generalizing v with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [sharpBoundedFormula, BoundedFormula.Realize]
    rw [sharpTerm_realize (S ∪ P) S P d, sharpTerm_realize (S ∪ P) S P d]
  | @rel k l r ts =>
    cases l with
    | zero => exact PEmpty.elim r
    | succ m =>
      cases m with
      | zero => exact PEmpty.elim r
      | succ l' =>
        cases l' with
        | zero =>
          cases r
          simp only [sharpBoundedFormula, BoundedFormula.realize_sup]
          change ((sharpTerm (ts 0)).realize (Sum.elim v xs),
              (sharpTerm (ts 1)).realize (Sum.elim v xs)) ∈ S ∨
            ((sharpTerm (ts 0)).realize (Sum.elim v xs),
              (sharpTerm (ts 1)).realize (Sum.elim v xs)) ∈ P ↔
            ((ts 0).realize (Sum.elim v xs), (ts 1).realize (Sum.elim v xs)) ∈ S ∪ P
          rw [sharpTerm_realize (S ∪ P) S P d, sharpTerm_realize (S ∪ P) S P d, Set.mem_union]
        | succ _ => exact PEmpty.elim r
  | imp φ ψ ih₁ ih₂ =>
    simp only [sharpBoundedFormula, BoundedFormula.Realize, ih₁, ih₂]
  | all φ ih =>
    simp only [sharpBoundedFormula, BoundedFormula.Realize, ih]

/-- Proposition 2.2(i) (`lem_transfer`): formula truth in `graphConstSharp R D` is equivalent to
truth of the `sharpFormula` translation in `structSharp R D`. -/
theorem lem_transfer_ultrapower {A I α : Type*} (R : SetRel A A) (D : Ultrafilter I)
    (φ : (graphConstLang (infDegreeNodes R)).Formula α)
    (v : α → Language.Ultrapower D A) :
    @Formula.Realize (decomposedLang (infDegreeNodes R)) (Language.Ultrapower D A)
        (structSharp R D) α (sharpFormula φ) v ↔
      @Formula.Realize (graphConstLang (infDegreeNodes R)) (Language.Ultrapower D A)
        (graphConstSharp R D) α φ v := by
  dsimp only [Formula.Realize, sharpFormula]
  exact realize_sharpBoundedFormula_iff_of_union (ultrapowerRel_eq_union R D)
    (fun w ↦ Language.Ultrapower.const D w.1) φ v default

/-- Proposition 2.2(ii) (`lem_transfer`): formula truth in `graphConstFlat R` is equivalent to
truth of the `sharpFormula` translation in `structFlat R`. -/
theorem lem_transfer_ue {A α : Type*} (R : SetRel A A)
    (φ : (graphConstLang (infDegreeNodes R)).Formula α) (v : α → Ultrafilter A) :
    @Formula.Realize (decomposedLang (infDegreeNodes R)) (Ultrafilter A)
        (structFlat R) α (sharpFormula φ) v ↔
      @Formula.Realize (graphConstLang (infDegreeNodes R)) (Ultrafilter A)
        (graphConstFlat R) α φ v := by
  dsimp only [Formula.Realize, sharpFormula]
  exact realize_sharpBoundedFormula_iff_of_union (ultrafilterExtension_eq_union R)
    (fun w ↦ pure w.1) φ v default

/-- Proposition 2.3 (`prop_transfer`): any elementary embedding from `structFlat R` into
`structSharp R D` induces an elementary embedding from `R.ultrafilterExtension.toGraphStructure`
into `(ultrapowerRel R D).toGraphStructure` with the same underlying map. -/
def prop_transfer {A I : Type*} (R : SetRel A A) (D : Ultrafilter I)
    (f : @Language.ElementaryEmbedding (decomposedLang (infDegreeNodes R))
      (Ultrafilter A) (Language.Ultrapower D A) (structFlat R) (structSharp R D)) :
    @Language.ElementaryEmbedding Language.graph (Ultrafilter A) (Language.Ultrapower D A)
      R.ultrafilterExtension.toGraphStructure (ultrapowerRel R D).toGraphStructure := by
  let _ : Language.graph.Structure (Ultrafilter A) := R.ultrafilterExtension.toGraphStructure
  let _ : Language.graph.Structure (Language.Ultrapower D A) :=
    (ultrapowerRel R D).toGraphStructure
  let _ : (decomposedLang (infDegreeNodes R)).Structure (Ultrafilter A) := structFlat R
  let _ : (decomposedLang (infDegreeNodes R)).Structure (Language.Ultrapower D A) := structSharp R D
  let _ : (graphConstLang (infDegreeNodes R)).Structure (Ultrafilter A) := graphConstFlat R
  let _ : (graphConstLang (infDegreeNodes R)).Structure (Language.Ultrapower D A) :=
    graphConstSharp R D
  have _ : (graphToGraphConstLHom (infDegreeNodes R)).IsExpansionOn (Ultrafilter A) :=
    ⟨fun f _ ↦ Empty.elim f, fun r _ ↦ by cases r; rfl⟩
  have _ : (graphToGraphConstLHom (infDegreeNodes R)).IsExpansionOn (Language.Ultrapower D A) :=
    ⟨fun f _ ↦ Empty.elim f, fun r _ ↦ by cases r; rfl⟩
  exact
  { toFun := f
    map_formula' := fun {n} φ x ↦ by
      let ψ : (graphConstLang (infDegreeNodes R)).Formula (Fin n) :=
        (graphToGraphConstLHom (infDegreeNodes R)).onFormula φ
      have h1 : Formula.Realize φ (f ∘ x) ↔ Formula.Realize ψ (f ∘ x) :=
        (LHom.realize_onFormula (graphToGraphConstLHom (infDegreeNodes R)) φ).symm
      have h2 : Formula.Realize φ x ↔ Formula.Realize ψ x :=
        (LHom.realize_onFormula (graphToGraphConstLHom (infDegreeNodes R)) φ).symm
      rw [h1, h2, ← lem_transfer_ultrapower, ← lem_transfer_ue]
      exact f.map_formula (sharpFormula ψ) x }

end FormulaTranslation

end Papers.arxiv_2502_09451
