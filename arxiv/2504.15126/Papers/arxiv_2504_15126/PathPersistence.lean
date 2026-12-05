module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Topological persistence of
   configuration spaces and independence complexes for digraphs", arXiv:2504.15126,
   https://arxiv.org/abs/2504.15126. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.PathHomologyExt
public import Papers.arxiv_2504_15126.PathConfiguration

/-!
# Infimum/Supremum Chain Complexes and Persistent Path Homology for Digraphs

Formalization of Sections 4.2–4.3 (`\label{ss2.1}`, `\label{ssa-4.3}`, Lemmas 4.11 and 4.13–4.14,
Propositions 4.15 and 4.18, Corollaries 4.12, 4.16–4.17, and 4.19) and Theorems 1.4–1.5
(`\label{th-main-intro-3}`, `\label{th-main-intro-4}`) of Shiquan Ren (`arXiv:2504.15126`) under
standard Lean axioms: ambient independence, `G`/`ℤ₂`-equivariance, path submodules onto
`digraphPathConfSpace` / `graphPathConfSpace →₀ R`, `mainIntro3`, automorphism actions, and strong
totally geodesic functoriality (`mainIntro4`).

Errata: unsigned reversal fails when `2 ≠ 0` (`regularPathRevAction`); `digraphPathSubmodule`
lies outside `allowedRegularPathSubmodule`; `\label{th-main-intro-3}` uses graph `≤` digraph
edist; `lineToCyclicMorphism 6` fails mono.
-/

public section

namespace Papers.arxiv_2504_15126

open CategoryTheory Function
open ChainComplex (infSubmodule supSubmodule infComplex supComplex infToSup embeddedHomology
  infMap supMap embeddedHomologyMap infAction supAction embeddedHomologyAction
  ambientIndependenceHomologyEquiv)
open Digraph (ElemPath RegularElemPath regularPathChainComplex regularPathChainMap
  regularPathRevAction regularPathSubmoduleOfSet regularPathSubmoduleLinearEquiv)

universe u v w

/-! ### 1. Infimum and Supremum Chain Complexes and Group Equivariance (Section 4.2) -/

section EmbeddedHomologyBridge
variable {R : Type v} [Ring R] {C C' : ChainComplex (ModuleCat.{u} R) ℤ}
variable {S : ∀ q : ℤ, Submodule R (C.X q)} {S' : ∀ q : ℤ, Submodule R (C'.X q)}

/-- Ambient independence for Section 4.2 (`\label{ss2.1}`). -/
theorem embeddedHomology_ambient_independence_spec {j : C ⟶ C'} (hinj : ∀ q, Injective (j.f q))
    (hmap : ∀ q : ℤ, (S q).map (j.f q).hom = S' q) :
    let hj : ∀ q : ℤ, (S q).map (j.f q).hom ≤ S' q := fun q ↦ (hmap q).le
    QuasiIso (infToSup C S) ∧ QuasiIso (infToSup C' S') ∧ IsIso (infMap j hj) ∧
      IsIso (supMap j hj) ∧ infMap j hj ≫ infToSup C' S' = infToSup C S ≫ supMap j hj ∧
      ∀ q x, ambientIndependenceHomologyEquiv hinj hmap q x =
        (embeddedHomologyMap j hj q).hom x :=
  ⟨inferInstance, inferInstance, ChainComplex.isIso_infMap_of_injective_of_map_eq hinj hmap,
    ChainComplex.isIso_supMap_of_injective_of_map_eq hinj hmap,
    ChainComplex.infMap_comp_infToSup j _, fun _ _ ↦ rfl⟩

/-- Lemma 4.11 (`\label{le-pre-1}`) and Corollary 4.12 (`\label{co-pre.a1}`): `G`-equivariance. -/
theorem embeddedHomology_equivariance_spec {G : Type w} [Monoid G] (ρ : G →* End C)
    (ρ' : G →* End C') (hρ : ∀ g q, (S q).map ((ρ g).asHom.f q).hom ≤ S q)
    (hρ' : ∀ g q, (S' q).map ((ρ' g).asHom.f q).hom ≤ S' q) (φ : C ⟶ C')
    (hφ : ∀ q, (S q).map (φ.f q).hom ≤ S' q) (heq : ∀ g, (ρ g).asHom ≫ φ = φ ≫ (ρ' g).asHom) :
    (∀ g q, (infSubmodule C S q).map ((ρ g).asHom.f q).hom ≤ infSubmodule C S q ∧
        (supSubmodule C S q).map ((ρ g).asHom.f q).hom ≤ supSubmodule C S q) ∧
      (∀ g, (infAction ρ hρ g).asHom ≫ infToSup C S = infToSup C S ≫ (supAction ρ hρ g).asHom) ∧
      (∀ g, (infAction ρ hρ g).asHom ≫ infMap φ hφ = infMap φ hφ ≫ (infAction ρ' hρ' g).asHom) ∧
      (∀ g, (supAction ρ hρ g).asHom ≫ supMap φ hφ = supMap φ hφ ≫ (supAction ρ' hρ' g).asHom) ∧
      (∀ q g, (embeddedHomologyAction ρ hρ q g).asHom ≫ embeddedHomologyMap φ hφ q =
        embeddedHomologyMap φ hφ q ≫ (embeddedHomologyAction ρ' hρ' q g).asHom) :=
  ⟨fun g q ↦ ⟨ChainComplex.map_infSubmodule_le (hρ g) q,
      ChainComplex.map_supSubmodule_le (hρ g) q⟩, ChainComplex.infAction_comp_infToSup ρ hρ,
    ChainComplex.infAction_equivariant ρ ρ' hρ hρ' φ hφ heq,
    ChainComplex.supAction_equivariant ρ ρ' hρ hρ' φ hφ heq,
    ChainComplex.embeddedHomologyAction_equivariant ρ ρ' hρ hρ' φ hφ heq⟩

/-- Specialization of Lemma 4.11 and Corollary 4.12 to `ℤ₂ = Multiplicative (ZMod 2)`. -/
theorem embeddedHomology_zmod2_equivariance_spec (ρ : Multiplicative (ZMod 2) →* End C)
    (ρ' : Multiplicative (ZMod 2) →* End C') (hρ : ∀ g q, (S q).map ((ρ g).asHom.f q).hom ≤ S q)
    (hρ' : ∀ g q, (S' q).map ((ρ' g).asHom.f q).hom ≤ S' q) (φ : C ⟶ C')
    (hφ : ∀ q, (S q).map (φ.f q).hom ≤ S' q) (heq : ∀ g, (ρ g).asHom ≫ φ = φ ≫ (ρ' g).asHom)
    (q : ℤ) (g : Multiplicative (ZMod 2)) :
    ((infAction ρ hρ g).asHom ≫ infToSup C S = infToSup C S ≫ (supAction ρ hρ g).asHom) ∧
      ((infAction ρ hρ g).asHom ≫ infMap φ hφ = infMap φ hφ ≫ (infAction ρ' hρ' g).asHom) ∧
      ((supAction ρ hρ g).asHom ≫ supMap φ hφ = supMap φ hφ ≫ (supAction ρ' hρ' g).asHom) ∧
      ((embeddedHomologyAction ρ hρ q g).asHom ≫ embeddedHomologyMap φ hφ q =
        embeddedHomologyMap φ hφ q ≫ (embeddedHomologyAction ρ' hρ' q g).asHom) :=
  have h := embeddedHomology_equivariance_spec ρ ρ' hρ hρ' φ hφ heq
  ⟨h.2.1 g, h.2.2.1 g, h.2.2.2.1 g, h.2.2.2.2 q g⟩

end EmbeddedHomologyBridge

/-! ### 2. Path-Independence Submodules, Chain Complexes, and `ℤ₂`-Persistence (Section 4.3) -/

section PathSubmodulesAndComplexes
variable {V : Type u}

/-- Definitional bridge between `IsRegularElemPath` and `Digraph.IsRegularElemPath`. -/
theorem isRegularElemPath_bridge {q : ℕ} (γ : ElemPath V q) :
    IsRegularElemPath γ ↔ Digraph.IsRegularElemPath γ := Iff.rfl

/-- Degree-`q` set of independent elementary `q`-paths on `D : Digraph V`. -/
def digraphPathIndepSetFamily (D : Digraph V) (n : ℕ) (m : ℕ∞) (q : ℕ) : Set (ElemPath V q) :=
  {γ | IsIndepElemPath D n m γ}
lemma digraphPathIndepSetFamily_def (D : Digraph V) (n : ℕ) (m : ℕ∞) (q : ℕ) :
    digraphPathIndepSetFamily D n m q = {γ | IsIndepElemPath D n m γ} := by rfl
@[simp, grind =] theorem mem_digraphPathIndepSetFamily_iff {D : Digraph V} {n : ℕ} {m : ℕ∞}
    {q : ℕ} {γ : ElemPath V q} :
    γ ∈ digraphPathIndepSetFamily D n m q ↔ IsIndepElemPath D n m γ := Iff.rfl
/-- Degree-`q` set of independent elementary `q`-paths on `G : SimpleGraph V`. -/
def graphPathIndepSetFamily (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) (q : ℕ) : Set (ElemPath V q) :=
  {γ | IsGraphIndepElemPath G n m γ}
lemma graphPathIndepSetFamily_def (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) (q : ℕ) :
    graphPathIndepSetFamily G n m q = {γ | IsGraphIndepElemPath G n m γ} := by rfl
@[simp, grind =] theorem mem_graphPathIndepSetFamily_iff {G : SimpleGraph V} {n : ℕ} {m : ℕ∞}
    {q : ℕ} {γ : ElemPath V q} :
    γ ∈ graphPathIndepSetFamily G n m q ↔ IsGraphIndepElemPath G n m γ := Iff.rfl
@[simp] theorem digraphPathIndepSetFamily_toDigraph (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    digraphPathIndepSetFamily G.toDigraph n m = graphPathIndepSetFamily G n m := by ext q γ; simp

/-- Graded free `R`-submodule `𝒟_•(D, n / 2, m / 2)` in `regularPathChainComplex V R`. -/
noncomputable def digraphPathSubmodule (D : Digraph V) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞) :
    ∀ q : ℤ, Submodule R ((regularPathChainComplex V R).X q) :=
  regularPathSubmoduleOfSet R (digraphPathIndepSetFamily D n m)
lemma digraphPathSubmodule_def (D : Digraph V) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞) :
    digraphPathSubmodule D R n m =
      regularPathSubmoduleOfSet R (digraphPathIndepSetFamily D n m) := by rfl
@[simp, grind =] theorem mem_digraphPathSubmodule_nat_iff {D : Digraph V} {R : Type v} [Ring R]
    {n : ℕ} {m : ℕ∞} {q : ℕ} {c : RegularElemPath V q →₀ R} : c ∈ digraphPathSubmodule D R n m q ↔
      ∀ x : RegularElemPath V q, ¬ IsIndepElemPath D n m x.1 → c x = 0 :=
  Digraph.mem_regularPathSubmoduleOfSet_iff
/-- Graded free `R`-submodule `𝒟_•(G, n / 2, m / 2)` in `regularPathChainComplex V R`. -/
noncomputable def graphPathSubmodule (G : SimpleGraph V) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞) :
    ∀ q : ℤ, Submodule R ((regularPathChainComplex V R).X q) :=
  regularPathSubmoduleOfSet R (graphPathIndepSetFamily G n m)
lemma graphPathSubmodule_def (G : SimpleGraph V) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞) :
    graphPathSubmodule G R n m =
      regularPathSubmoduleOfSet R (graphPathIndepSetFamily G n m) := by rfl
@[simp, grind =] theorem mem_graphPathSubmodule_nat_iff {G : SimpleGraph V} {R : Type v} [Ring R]
    {n : ℕ} {m : ℕ∞} {q : ℕ} {c : RegularElemPath V q →₀ R} : c ∈ graphPathSubmodule G R n m q ↔
      ∀ x : RegularElemPath V q, ¬ IsGraphIndepElemPath G n m x.1 → c x = 0 :=
  Digraph.mem_regularPathSubmoduleOfSet_iff
@[simp] theorem digraphPathSubmodule_toDigraph (G : SimpleGraph V) (R : Type v) [Ring R]
    (n : ℕ) (m : ℕ∞) : digraphPathSubmodule G.toDigraph R n m = graphPathSubmodule G R n m := by
  rw [digraphPathSubmodule_def, graphPathSubmodule_def, digraphPathIndepSetFamily_toDigraph]

/-- Linear equivalence onto `digraphPathConfSpace D (q + 1) n m →₀ R`. -/
noncomputable def digraphPathSubmoduleLinearEquiv (D : Digraph V) (R : Type v) [Ring R]
    (n : ℕ) (m : ℕ∞) (q : ℕ) :
    digraphPathSubmodule D R n m (q : ℤ) ≃ₗ[R] (digraphPathConfSpace D (q + 1) n m →₀ R) :=
  (regularPathSubmoduleLinearEquiv R (digraphPathIndepSetFamily D n m)
      (fun _ _ h ↦ (isRegularElemPath_bridge _).mp h.isRegularElemPath) q).trans
    (Finsupp.domLCongr ⟨fun x ↦ ⟨x.1, mem_digraphPathConfSpace_succ_iff.mpr x.2⟩,
      fun y ↦ ⟨y.1, mem_digraphPathConfSpace_succ_iff.mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)
@[simp] theorem digraphPathSubmoduleLinearEquiv_apply (D : Digraph V) (R : Type v) [Ring R]
    (n : ℕ) (m : ℕ∞) (q : ℕ) (c : digraphPathSubmodule D R n m (q : ℤ))
    (y : digraphPathConfSpace D (q + 1) n m) : digraphPathSubmoduleLinearEquiv D R n m q c y =
    DFunLike.coe (F := RegularElemPath V q →₀ R) c.1 ⟨y.1, (isRegularElemPath_bridge _).mp
      (mem_digraphPathConfSpace_succ_iff.mp y.2).isRegularElemPath⟩ := by rfl
/-- Linear equivalence onto `graphPathConfSpace G (q + 1) n m →₀ R`. -/
noncomputable def graphPathSubmoduleLinearEquiv (G : SimpleGraph V) (R : Type v) [Ring R]
    (n : ℕ) (m : ℕ∞) (q : ℕ) :
    graphPathSubmodule G R n m (q : ℤ) ≃ₗ[R] (graphPathConfSpace G (q + 1) n m →₀ R) :=
  (regularPathSubmoduleLinearEquiv R (graphPathIndepSetFamily G n m)
      (fun _ _ h ↦ (isRegularElemPath_bridge _).mp h.isRegularElemPath) q).trans
    (Finsupp.domLCongr ⟨fun x ↦ ⟨x.1, mem_graphPathConfSpace_succ_iff.mpr x.2⟩,
      fun y ↦ ⟨y.1, mem_graphPathConfSpace_succ_iff.mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)
@[simp] theorem graphPathSubmoduleLinearEquiv_apply (G : SimpleGraph V) (R : Type v) [Ring R]
    (n : ℕ) (m : ℕ∞) (q : ℕ) (c : graphPathSubmodule G R n m (q : ℤ))
    (y : graphPathConfSpace G (q + 1) n m) : graphPathSubmoduleLinearEquiv G R n m q c y =
    DFunLike.coe (F := RegularElemPath V q →₀ R) c.1 ⟨y.1, (isRegularElemPath_bridge _).mp
      (mem_graphPathConfSpace_succ_iff.mp y.2).isRegularElemPath⟩ := by rfl

/-- `digraphPathSubmodule D R n m` is invariant under `Digraph.regularPathRevAction V R`. -/
theorem digraphPathSubmodule_rev_invariant (D : Digraph V) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞)
    (g : Multiplicative (ZMod 2)) (q : ℤ) :
    (digraphPathSubmodule D R n m q).map ((regularPathRevAction V R g).asHom.f q).hom ≤
      digraphPathSubmodule D R n m q :=
  Digraph.map_regularPathRevAction_le (fun _ _ h ↦ isIndepElemPath_comp_rev_iff.mpr h) g q
/-- `graphPathSubmodule G R n m` is invariant under `Digraph.regularPathRevAction V R`. -/
theorem graphPathSubmodule_rev_invariant (G : SimpleGraph V) (R : Type v) [Ring R] (n : ℕ)
    (m : ℕ∞) (g : Multiplicative (ZMod 2)) (q : ℤ) :
    (graphPathSubmodule G R n m q).map ((regularPathRevAction V R g).asHom.f q).hom ≤
      graphPathSubmodule G R n m q :=
  Digraph.map_regularPathRevAction_le (fun _ _ h ↦ isGraphIndepElemPath_comp_rev_iff.mpr h) g q

/-- Witness on `lineDigraph` separating `digraphPathSubmodule` from `allowedRegularPathSubmodule`.
-/
theorem digraphPathSubmodule_lineDigraph_not_le_allowedRegularPathSubmodule :
    ¬ (digraphPathSubmodule lineDigraph ℤ 1 ⊤ ((1 : ℕ) : ℤ) ≤
        Digraph.allowedRegularPathSubmodule lineDigraph ℤ ((1 : ℕ) : ℤ)) := fun hle ↦ by
  have hi : IsIndepElemPath lineDigraph 1 ⊤ (![0, 2] : ElemPath ℤ 1) := by
    rw [isIndepElemPath_lineDigraph_iff]; intro j; fin_cases j; simp
  let e : RegularElemPath ℤ 1 := ⟨![0, 2], (isRegularElemPath_bridge _).mp hi.isRegularElemPath⟩
  have he : Finsupp.single e (1 : ℤ) ∈ digraphPathSubmodule lineDigraph ℤ 1 ⊤ ((1 : ℕ) : ℤ) :=
    Digraph.single_mem_regularPathSubmoduleOfSet_iff.mpr (.inr hi)
  exact absurd (Digraph.mem_allowedRegularPathSubmodule_iff.mp (hle he) e fun h ↦ by
      have ha := (lineDigraph_adj _ _).mp (h.2 0); dsimp [e] at ha; omega) (by simp)

/-- Infimum chain complex `Inf_•(𝒟(D, n / 2, m / 2))` of a digraph `D` over `R`. -/
@[implicit_reducible] noncomputable def digraphPathInfComplex (D : Digraph V) (R : Type v)
    [Ring R] (n : ℕ) (m : ℕ∞) : ChainComplex (ModuleCat.{max u v} R) ℤ :=
  infComplex (regularPathChainComplex V R) (digraphPathSubmodule D R n m)
/-- Supremum chain complex `Sup_•(𝒟(D, n / 2, m / 2))` of a digraph `D` over `R`. -/
@[implicit_reducible] noncomputable def digraphPathSupComplex (D : Digraph V) (R : Type v)
    [Ring R] (n : ℕ) (m : ℕ∞) : ChainComplex (ModuleCat.{max u v} R) ℤ :=
  supComplex (regularPathChainComplex V R) (digraphPathSubmodule D R n m)
/-- Canonical monomorphic quasi-isomorphism `digraphPathInfComplex ⟶ digraphPathSupComplex`. -/
@[implicit_reducible] noncomputable def digraphPathInfToSup (D : Digraph V) (R : Type v) [Ring R]
    (n : ℕ) (m : ℕ∞) : digraphPathInfComplex D R n m ⟶ digraphPathSupComplex D R n m :=
  infToSup (regularPathChainComplex V R) (digraphPathSubmodule D R n m)
instance instMonoDigraphPathInfToSup (D : Digraph V) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞) :
    Mono (digraphPathInfToSup D R n m) := ChainComplex.instMonoInfToSup _ _
instance instQuasiIsoDigraphPathInfToSup (D : Digraph V) (R : Type v) [Ring R] (n : ℕ)
    (m : ℕ∞) : QuasiIso (digraphPathInfToSup D R n m) := ChainComplex.instQuasiIsoInfToSup _ _
/-- Embedded path-independence homology `H_q(𝒟(D, n / 2, m / 2); R)` of a digraph `D`. -/
@[implicit_reducible] noncomputable def digraphPathHomology (D : Digraph V) (R : Type v) [Ring R]
    (n : ℕ) (m : ℕ∞) (q : ℤ) : ModuleCat.{max u v} R :=
  embeddedHomology (regularPathChainComplex V R) (digraphPathSubmodule D R n m) q
/-- Infimum chain complex `Inf_•(𝒟(G, n / 2, m / 2))` of a simple graph `G` over `R`. -/
@[implicit_reducible] noncomputable def graphPathInfComplex (G : SimpleGraph V) (R : Type v)
    [Ring R] (n : ℕ) (m : ℕ∞) : ChainComplex (ModuleCat.{max u v} R) ℤ :=
  infComplex (regularPathChainComplex V R) (graphPathSubmodule G R n m)
/-- Supremum chain complex `Sup_•(𝒟(G, n / 2, m / 2))` of a simple graph `G` over `R`. -/
@[implicit_reducible] noncomputable def graphPathSupComplex (G : SimpleGraph V) (R : Type v)
    [Ring R] (n : ℕ) (m : ℕ∞) : ChainComplex (ModuleCat.{max u v} R) ℤ :=
  supComplex (regularPathChainComplex V R) (graphPathSubmodule G R n m)
/-- Canonical monomorphic quasi-isomorphism `graphPathInfComplex ⟶ graphPathSupComplex`. -/
@[implicit_reducible] noncomputable def graphPathInfToSup (G : SimpleGraph V) (R : Type v)
    [Ring R] (n : ℕ) (m : ℕ∞) : graphPathInfComplex G R n m ⟶ graphPathSupComplex G R n m :=
  infToSup (regularPathChainComplex V R) (graphPathSubmodule G R n m)
instance instMonoGraphPathInfToSup (G : SimpleGraph V) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞) :
    Mono (graphPathInfToSup G R n m) := ChainComplex.instMonoInfToSup _ _
instance instQuasiIsoGraphPathInfToSup (G : SimpleGraph V) (R : Type v) [Ring R] (n : ℕ)
    (m : ℕ∞) : QuasiIso (graphPathInfToSup G R n m) := ChainComplex.instQuasiIsoInfToSup _ _
/-- Embedded path-independence homology `H_q(𝒟(G, n / 2, m / 2); R)` of a simple graph `G`. -/
@[implicit_reducible] noncomputable def graphPathHomology (G : SimpleGraph V) (R : Type v)
    [Ring R] (n : ℕ) (m : ℕ∞) (q : ℤ) : ModuleCat.{max u v} R :=
  embeddedHomology (regularPathChainComplex V R) (graphPathSubmodule G R n m) q
/-- Orientation-signed `ℤ₂` path-reversal action on `digraphPathInfComplex D R n m`. -/
noncomputable def digraphPathInfRevAction (D : Digraph V) (R : Type v) [Ring R] (n : ℕ)
    (m : ℕ∞) : Multiplicative (ZMod 2) →* End (digraphPathInfComplex D R n m) :=
  infAction (regularPathRevAction V R) (digraphPathSubmodule_rev_invariant D R n m)
/-- Orientation-signed `ℤ₂` path-reversal action on `digraphPathSupComplex D R n m`. -/
noncomputable def digraphPathSupRevAction (D : Digraph V) (R : Type v) [Ring R] (n : ℕ)
    (m : ℕ∞) : Multiplicative (ZMod 2) →* End (digraphPathSupComplex D R n m) :=
  supAction (regularPathRevAction V R) (digraphPathSubmodule_rev_invariant D R n m)
/-- Orientation-signed `ℤ₂` path-reversal action on `digraphPathHomology D R n m q`. -/
noncomputable def digraphPathHomologyRevAction (D : Digraph V) (R : Type v) [Ring R] (n : ℕ)
    (m : ℕ∞) (q : ℤ) : Multiplicative (ZMod 2) →* End (digraphPathHomology D R n m q) :=
  embeddedHomologyAction (regularPathRevAction V R) (digraphPathSubmodule_rev_invariant D R n m) q
/-- Orientation-signed `ℤ₂` path-reversal action on `graphPathInfComplex G R n m`. -/
noncomputable def graphPathInfRevAction (G : SimpleGraph V) (R : Type v) [Ring R] (n : ℕ)
    (m : ℕ∞) : Multiplicative (ZMod 2) →* End (graphPathInfComplex G R n m) :=
  infAction (regularPathRevAction V R) (graphPathSubmodule_rev_invariant G R n m)
/-- Orientation-signed `ℤ₂` path-reversal action on `graphPathSupComplex G R n m`. -/
noncomputable def graphPathSupRevAction (G : SimpleGraph V) (R : Type v) [Ring R] (n : ℕ)
    (m : ℕ∞) : Multiplicative (ZMod 2) →* End (graphPathSupComplex G R n m) :=
  supAction (regularPathRevAction V R) (graphPathSubmodule_rev_invariant G R n m)
/-- Orientation-signed `ℤ₂` path-reversal action on `graphPathHomology G R n m q`. -/
noncomputable def graphPathHomologyRevAction (G : SimpleGraph V) (R : Type v) [Ring R] (n : ℕ)
    (m : ℕ∞) (q : ℤ) : Multiplicative (ZMod 2) →* End (graphPathHomology G R n m q) :=
  embeddedHomologyAction (regularPathRevAction V R) (graphPathSubmodule_rev_invariant G R n m) q

theorem digraphPathSubmodule_anti_left {D : Digraph V} (R : Type v) [Ring R] {n₁ n₂ : ℕ} {m : ℕ∞}
    (hn : n₁ ≤ n₂) (q : ℤ) : digraphPathSubmodule D R n₂ m q ≤ digraphPathSubmodule D R n₁ m q :=
  Digraph.regularPathSubmoduleOfSet_mono (fun _ _ h ↦ mem_digraphPathConfSpace_succ_iff.mp
    (digraphPathConfSpace_anti_left hn (mem_digraphPathConfSpace_succ_iff.mpr h))) q
theorem digraphPathSubmodule_mono_right {D : Digraph V} (R : Type v) [Ring R] {n : ℕ} {m₁ m₂ : ℕ∞}
    (hm : m₁ ≤ m₂) (q : ℤ) : digraphPathSubmodule D R n m₁ q ≤ digraphPathSubmodule D R n m₂ q :=
  Digraph.regularPathSubmoduleOfSet_mono (fun _ _ h ↦ mem_digraphPathConfSpace_succ_iff.mp
    (digraphPathConfSpace_mono_right hm (mem_digraphPathConfSpace_succ_iff.mpr h))) q
theorem graphPathSubmodule_anti_left {G : SimpleGraph V} (R : Type v) [Ring R] {n₁ n₂ : ℕ} {m : ℕ∞}
    (hn : n₁ ≤ n₂) (q : ℤ) : graphPathSubmodule G R n₂ m q ≤ graphPathSubmodule G R n₁ m q :=
  Digraph.regularPathSubmoduleOfSet_mono (fun _ _ h ↦ mem_graphPathConfSpace_succ_iff.mp
    (graphPathConfSpace_anti_left hn (mem_graphPathConfSpace_succ_iff.mpr h))) q
theorem graphPathSubmodule_mono_right {G : SimpleGraph V} (R : Type v) [Ring R] {n : ℕ} {m₁ m₂ : ℕ∞}
    (hm : m₁ ≤ m₂) (q : ℤ) : graphPathSubmodule G R n m₁ q ≤ graphPathSubmodule G R n m₂ q :=
  Digraph.regularPathSubmoduleOfSet_mono (fun _ _ h ↦ mem_graphPathConfSpace_succ_iff.mp
    (graphPathConfSpace_mono_right hm (mem_graphPathConfSpace_succ_iff.mpr h))) q

private lemma id_le_of_le {R : Type v} [Ring R] {C : ChainComplex (ModuleCat.{max u v} R) ℤ}
    {S₁ S₂ : ∀ q : ℤ, Submodule R (C.X q)} (hle : ∀ q : ℤ, S₁ q ≤ S₂ q) (q : ℤ) :
    (S₁ q).map ((𝟙 C : C ⟶ C).f q).hom ≤ S₂ q := by simpa using hle q
private lemma id_hom_comp {R : Type v} [Ring R] {C : ChainComplex (ModuleCat.{max u v} R) ℤ}
    {S₁ S₂ S₃ : ∀ q : ℤ, Submodule R (C.X q)} (h12 : ∀ q, S₁ q ≤ S₂ q)
    (h23 : ∀ q, S₂ q ≤ S₃ q) (q : ℤ) (h13 : ∀ q, S₁ q ≤ S₃ q := fun q _ hx ↦ h23 q (h12 q hx)) :
    embeddedHomologyMap (𝟙 C) (id_le_of_le h12) q ≫
        embeddedHomologyMap (𝟙 C) (id_le_of_le h23) q =
      embeddedHomologyMap (𝟙 C) (id_le_of_le h13) q :=
  (ChainComplex.embeddedHomologyMap_comp (𝟙 C) (𝟙 C) (id_le_of_le h12) (id_le_of_le h23)
    (id_le_of_le h13) q).symm.trans (ChainComplex.embeddedHomologyMap_congr
      (Category.id_comp _) _ _ q)
private lemma id_hom_id {R : Type v} [Ring R] {C : ChainComplex (ModuleCat.{max u v} R) ℤ}
    {S₁ S₂ : ∀ q : ℤ, Submodule R (C.X q)} (h12 : ∀ q, S₁ q ≤ S₂ q) (h21 : ∀ q, S₂ q ≤ S₁ q)
    (q : ℤ) : embeddedHomologyMap (𝟙 C) (id_le_of_le h12) q ≫
      embeddedHomologyMap (𝟙 C) (id_le_of_le h21) q = 𝟙 (embeddedHomology C S₁ q) :=
  (id_hom_comp h12 h21 q (fun _ ↦ le_rfl)).trans (ChainComplex.embeddedHomologyMap_id _ q)

/-- Contravariant lower-threshold chain inclusion on `digraphPathInfComplex`. -/
noncomputable def digraphPathInfInclLeft {D : Digraph V} (R : Type v) [Ring R] {n₁ n₂ : ℕ}
    {m : ℕ∞} (hn : n₁ ≤ n₂) : digraphPathInfComplex D R n₂ m ⟶ digraphPathInfComplex D R n₁ m :=
  infMap (𝟙 _) (id_le_of_le (digraphPathSubmodule_anti_left R hn))
/-- Covariant upper-threshold chain inclusion on `digraphPathInfComplex`. -/
noncomputable def digraphPathInfInclRight {D : Digraph V} (R : Type v) [Ring R] {n : ℕ}
    {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) :
    digraphPathInfComplex D R n m₁ ⟶ digraphPathInfComplex D R n m₂ :=
  infMap (𝟙 _) (id_le_of_le (digraphPathSubmodule_mono_right R hm))
/-- Contravariant lower-threshold chain inclusion on `digraphPathSupComplex`. -/
noncomputable def digraphPathSupInclLeft {D : Digraph V} (R : Type v) [Ring R] {n₁ n₂ : ℕ}
    {m : ℕ∞} (hn : n₁ ≤ n₂) : digraphPathSupComplex D R n₂ m ⟶ digraphPathSupComplex D R n₁ m :=
  supMap (𝟙 _) (id_le_of_le (digraphPathSubmodule_anti_left R hn))
/-- Covariant upper-threshold chain inclusion on `digraphPathSupComplex`. -/
noncomputable def digraphPathSupInclRight {D : Digraph V} (R : Type v) [Ring R] {n : ℕ}
    {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) :
    digraphPathSupComplex D R n m₁ ⟶ digraphPathSupComplex D R n m₂ :=
  supMap (𝟙 _) (id_le_of_le (digraphPathSubmodule_mono_right R hm))
/-- Contravariant lower-threshold persistence map on `digraphPathHomology`. -/
noncomputable def digraphPathHomologyInclLeft {D : Digraph V} (R : Type v) [Ring R] {n₁ n₂ : ℕ}
    {m : ℕ∞} (hn : n₁ ≤ n₂) (q : ℤ) :
    digraphPathHomology D R n₂ m q ⟶ digraphPathHomology D R n₁ m q :=
  embeddedHomologyMap (𝟙 _) (id_le_of_le (digraphPathSubmodule_anti_left R hn)) q
/-- Covariant upper-threshold persistence map on `digraphPathHomology`. -/
noncomputable def digraphPathHomologyInclRight {D : Digraph V} (R : Type v) [Ring R] {n : ℕ}
    {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) (q : ℤ) :
    digraphPathHomology D R n m₁ q ⟶ digraphPathHomology D R n m₂ q :=
  embeddedHomologyMap (𝟙 _) (id_le_of_le (digraphPathSubmodule_mono_right R hm)) q
/-- Contravariant lower-threshold chain inclusion on `graphPathInfComplex`. -/
noncomputable def graphPathInfInclLeft {G : SimpleGraph V} (R : Type v) [Ring R] {n₁ n₂ : ℕ}
    {m : ℕ∞} (hn : n₁ ≤ n₂) : graphPathInfComplex G R n₂ m ⟶ graphPathInfComplex G R n₁ m :=
  infMap (𝟙 _) (id_le_of_le (graphPathSubmodule_anti_left R hn))
/-- Covariant upper-threshold chain inclusion on `graphPathInfComplex`. -/
noncomputable def graphPathInfInclRight {G : SimpleGraph V} (R : Type v) [Ring R] {n : ℕ}
    {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) : graphPathInfComplex G R n m₁ ⟶ graphPathInfComplex G R n m₂ :=
  infMap (𝟙 _) (id_le_of_le (graphPathSubmodule_mono_right R hm))
/-- Contravariant lower-threshold chain inclusion on `graphPathSupComplex`. -/
noncomputable def graphPathSupInclLeft {G : SimpleGraph V} (R : Type v) [Ring R] {n₁ n₂ : ℕ}
    {m : ℕ∞} (hn : n₁ ≤ n₂) : graphPathSupComplex G R n₂ m ⟶ graphPathSupComplex G R n₁ m :=
  supMap (𝟙 _) (id_le_of_le (graphPathSubmodule_anti_left R hn))
/-- Covariant upper-threshold chain inclusion on `graphPathSupComplex`. -/
noncomputable def graphPathSupInclRight {G : SimpleGraph V} (R : Type v) [Ring R] {n : ℕ}
    {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) : graphPathSupComplex G R n m₁ ⟶ graphPathSupComplex G R n m₂ :=
  supMap (𝟙 _) (id_le_of_le (graphPathSubmodule_mono_right R hm))
/-- Contravariant lower-threshold persistence map on `graphPathHomology`. -/
noncomputable def graphPathHomologyInclLeft {G : SimpleGraph V} (R : Type v) [Ring R] {n₁ n₂ : ℕ}
    {m : ℕ∞} (hn : n₁ ≤ n₂) (q : ℤ) :
    graphPathHomology G R n₂ m q ⟶ graphPathHomology G R n₁ m q :=
  embeddedHomologyMap (𝟙 _) (id_le_of_le (graphPathSubmodule_anti_left R hn)) q
/-- Covariant upper-threshold persistence map on `graphPathHomology`. -/
noncomputable def graphPathHomologyInclRight {G : SimpleGraph V} (R : Type v) [Ring R] {n : ℕ}
    {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) (q : ℤ) :
    graphPathHomology G R n m₁ q ⟶ graphPathHomology G R n m₂ q :=
  embeddedHomologyMap (𝟙 _) (id_le_of_le (graphPathSubmodule_mono_right R hm)) q

/-- Double-persistence on `digraphPathInfComplex`, `SupComplex`, and `digraphPathHomology`. -/
theorem digraphPath_doubleFiltration_spec (D : Digraph V) (R : Type v) [Ring R]
    {n₁ n₂ n₃ : ℕ} {m₁ m₂ m₃ : ℕ∞} (hn₁₂ : n₁ ≤ n₂) (hn₂₃ : n₂ ≤ n₃) (hm₁₂ : m₁ ≤ m₂)
    (hm₂₃ : m₂ ≤ m₃) (q : ℤ) (g : Multiplicative (ZMod 2)) :
    let iL := digraphPathInfInclLeft (D := D) R (m := m₁) hn₁₂
    let iR := digraphPathInfInclRight (D := D) R (n := n₁) hm₁₂
    let sL := digraphPathSupInclLeft (D := D) R (m := m₁) hn₁₂
    let sR := digraphPathSupInclRight (D := D) R (n := n₁) hm₁₂
    let hl {a b} (h : a ≤ b) := digraphPathHomologyInclLeft (D := D) R (m := m₁) h q
    let hr {a b} (h : a ≤ b) := digraphPathHomologyInclRight (D := D) R (n := n₁) h q
    let rev n m := (digraphPathHomologyRevAction D R n m q g).asHom
    Mono iL ∧ Mono iR ∧ Mono sL ∧ Mono sR ∧
      (iL ≫ digraphPathInfToSup D R n₁ m₁ = digraphPathInfToSup D R n₂ m₁ ≫ sL) ∧
      (iR ≫ digraphPathInfToSup D R n₁ m₂ = digraphPathInfToSup D R n₁ m₁ ≫ sR) ∧
      rev n₂ m₁ ≫ hl hn₁₂ = hl hn₁₂ ≫ rev n₁ m₁ ∧ rev n₁ m₁ ≫ hr hm₁₂ = hr hm₁₂ ≫ rev n₁ m₂ ∧
      hl (le_refl n₁) = 𝟙 _ ∧ hr (le_refl m₁) = 𝟙 _ ∧
      hl (hn₁₂.trans hn₂₃) = hl hn₂₃ ≫ hl hn₁₂ ∧
      hr (hm₁₂.trans hm₂₃) = hr hm₁₂ ≫ hr hm₂₃ :=
  ⟨ChainComplex.mono_infMap _ fun _ ↦ injective_id,
    ChainComplex.mono_infMap _ fun _ ↦ injective_id,
    ChainComplex.mono_supMap _ fun _ ↦ injective_id,
    ChainComplex.mono_supMap _ fun _ ↦ injective_id,
    ChainComplex.infMap_comp_infToSup _ _, ChainComplex.infMap_comp_infToSup _ _,
    ChainComplex.embeddedHomologyAction_equivariant _ _ _ _ _ _ (fun _ ↦ by simp) q g,
    ChainComplex.embeddedHomologyAction_equivariant _ _ _ _ _ _ (fun _ ↦ by simp) q g,
    ChainComplex.embeddedHomologyMap_id _ q, ChainComplex.embeddedHomologyMap_id _ q,
    (id_hom_comp (digraphPathSubmodule_anti_left R hn₂₃)
      (digraphPathSubmodule_anti_left R hn₁₂) q).symm,
    (id_hom_comp (digraphPathSubmodule_mono_right R hm₁₂)
      (digraphPathSubmodule_mono_right R hm₂₃) q).symm⟩

end PathSubmodulesAndComplexes

/-! ### 3. Underlying-Graph Persistence and Theorem 1.4 (`\label{le-10.1}`, `\label{pr-chain-1}`,
`\label{co-25-apr-b1}`, `\label{th-main-intro-3}`) -/

section UnderlyingGraphPersistence
variable {V : Type u}

theorem graphPathSubmodule_toSimpleGraphInclusive_top_le (D : Digraph V) (R : Type v) [Ring R]
    (n : ℕ) (q : ℤ) : graphPathSubmodule D.toSimpleGraphInclusive R n ⊤ q ≤
      digraphPathSubmodule D R n ⊤ q := Digraph.regularPathSubmoduleOfSet_mono (fun k _ hγ ↦
  mem_digraphPathConfSpace_succ_iff.mp <| graphPathConfSpace_toSimpleGraphInclusive_top_subset D
    (k + 1) n (mem_graphPathConfSpace_succ_iff.mpr hγ)) q
theorem digraphPathSubmodule_one_le_toSimpleGraphInclusive (D : Digraph V) (R : Type v) [Ring R]
    (m : ℕ∞) (q : ℤ) : digraphPathSubmodule D R 1 m q ≤
      graphPathSubmodule D.toSimpleGraphInclusive R 1 m q :=
  Digraph.regularPathSubmoduleOfSet_mono (fun k _ hγ ↦ mem_graphPathConfSpace_succ_iff.mp <|
    digraphPathConfSpace_one_subset_toSimpleGraphInclusive D (k + 1) m
      (mem_digraphPathConfSpace_succ_iff.mpr hγ)) q
@[simp] theorem graphPathSubmodule_toSimpleGraphInclusive_one_top (D : Digraph V) (R : Type v)
    [Ring R] : graphPathSubmodule D.toSimpleGraphInclusive R 1 ⊤ = digraphPathSubmodule D R 1 ⊤ :=
  funext fun q ↦ le_antisymm (graphPathSubmodule_toSimpleGraphInclusive_top_le D R 1 q)
    (digraphPathSubmodule_one_le_toSimpleGraphInclusive D R ⊤ q)

/-- Lemma 4.13 (`\label{le-10.1}`): `I_{\vec G}(n / 2, ∞)_\#`. -/
noncomputable def graphToDigraphPathModuleMap (D : Digraph V) (R : Type v) [Ring R] (n : ℕ)
    (q : ℤ) :
    graphPathSubmodule D.toSimpleGraphInclusive R n ⊤ q →ₗ[R] digraphPathSubmodule D R n ⊤ q :=
  Submodule.inclusion (graphPathSubmodule_toSimpleGraphInclusive_top_le D R n q)
/-- Lemma 4.13 (`\label{le-10.1}`): `J_{\vec G}(1 / 2, m / 2)_\#`. -/
noncomputable def digraphToGraphPathModuleMap (D : Digraph V) (R : Type v) [Ring R] (m : ℕ∞)
    (q : ℤ) :
    digraphPathSubmodule D R 1 m q →ₗ[R] graphPathSubmodule D.toSimpleGraphInclusive R 1 m q :=
  Submodule.inclusion (digraphPathSubmodule_one_le_toSimpleGraphInclusive D R m q)
@[simp] theorem coe_graphToDigraphPathModuleMap (D : Digraph V) (R : Type v) [Ring R] (n : ℕ)
    (q : ℤ) (x : graphPathSubmodule D.toSimpleGraphInclusive R n ⊤ q) :
    (graphToDigraphPathModuleMap D R n q x : (regularPathChainComplex V R).X q) = x.1 := by rfl
@[simp] theorem coe_digraphToGraphPathModuleMap (D : Digraph V) (R : Type v) [Ring R] (m : ℕ∞)
    (q : ℤ) (x : digraphPathSubmodule D R 1 m q) :
    (digraphToGraphPathModuleMap D R m q x : (regularPathChainComplex V R).X q) = x.1 := by rfl

/-- Lemma 4.13 (`\label{le-10.1}`): injectivity, `ℤ₂`-equivariance, persistence, `(1, ⊤)` inv. -/
theorem underlyingGraphPathModule_persistence_spec (D : Digraph V) (R : Type v) [Ring R] (q : ℤ) :
    let Gs := D.toSimpleGraphInclusive
    let gM := graphToDigraphPathModuleMap D R; let dM := digraphToGraphPathModuleMap D R
    let rv g := ((regularPathRevAction V R g).asHom.f q).hom
    (∀ n, Injective (gM n q)) ∧ (∀ m, Injective (dM m q)) ∧
      (∀ n (g : Multiplicative (ZMod 2)) (x : graphPathSubmodule Gs R n ⊤ q),
        rv g (gM n q x).1 = (gM n q ⟨rv g x.1, graphPathSubmodule_rev_invariant Gs R n ⊤ g q
          (Submodule.mem_map_of_mem x.2)⟩).1) ∧
      (∀ m (g : Multiplicative (ZMod 2)) (x : digraphPathSubmodule D R 1 m q),
        rv g (dM m q x).1 = (dM m q ⟨rv g x.1, digraphPathSubmodule_rev_invariant D R 1 m g q
          (Submodule.mem_map_of_mem x.2)⟩).1) ∧
      (∀ {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (x : graphPathSubmodule Gs R n₂ ⊤ q),
        (gM n₂ q x).1 = (gM n₁ q ⟨x.1, graphPathSubmodule_anti_left R hn q x.2⟩).1) ∧
      (∀ {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂) (x : digraphPathSubmodule D R 1 m₁ q),
        (dM m₁ q x).1 = (dM m₂ q ⟨x.1, digraphPathSubmodule_mono_right R hm q x.2⟩).1) ∧
      (∀ x : digraphPathSubmodule D R 1 ⊤ q, (gM 1 q (dM ⊤ q x)).1 = x.1) ∧
      (∀ y : graphPathSubmodule Gs R 1 ⊤ q, (dM ⊤ q (gM 1 q y)).1 = y.1) :=
  ⟨fun _ _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h),
    fun _ _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h),
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Infimum chain map `Inf(I_{\vec G}(n / 2, ∞)_\#)`. -/
noncomputable def graphToDigraphPathInfMap (D : Digraph V) (R : Type v) [Ring R] (n : ℕ) :
    graphPathInfComplex D.toSimpleGraphInclusive R n ⊤ ⟶ digraphPathInfComplex D R n ⊤ :=
  infMap (𝟙 _) (id_le_of_le (graphPathSubmodule_toSimpleGraphInclusive_top_le D R n))
/-- Supremum chain map `Sup(I_{\vec G}(n / 2, ∞)_\#)`. -/
noncomputable def graphToDigraphPathSupMap (D : Digraph V) (R : Type v) [Ring R] (n : ℕ) :
    graphPathSupComplex D.toSimpleGraphInclusive R n ⊤ ⟶ digraphPathSupComplex D R n ⊤ :=
  supMap (𝟙 _) (id_le_of_le (graphPathSubmodule_toSimpleGraphInclusive_top_le D R n))
/-- Infimum chain map `Inf(J_{\vec G}(1 / 2, m / 2)_\#)`. -/
noncomputable def digraphToGraphPathInfMap (D : Digraph V) (R : Type v) [Ring R] (m : ℕ∞) :
    digraphPathInfComplex D R 1 m ⟶ graphPathInfComplex D.toSimpleGraphInclusive R 1 m :=
  infMap (𝟙 _) (id_le_of_le (digraphPathSubmodule_one_le_toSimpleGraphInclusive D R m))
/-- Supremum chain map `Sup(J_{\vec G}(1 / 2, m / 2)_\#)`. -/
noncomputable def digraphToGraphPathSupMap (D : Digraph V) (R : Type v) [Ring R] (m : ℕ∞) :
    digraphPathSupComplex D R 1 m ⟶ graphPathSupComplex D.toSimpleGraphInclusive R 1 m :=
  supMap (𝟙 _) (id_le_of_le (digraphPathSubmodule_one_le_toSimpleGraphInclusive D R m))

/-- Proposition 4.15 (`\label{pr-chain-1}`): monomorphic `ℤ₂`-equivariant persistent maps. -/
theorem underlyingGraphPathChain_persistence_spec (D : Digraph V) (R : Type v) [Ring R] :
    let Gs := D.toSimpleGraphInclusive
    let gI := graphToDigraphPathInfMap D R; let gS := graphToDigraphPathSupMap D R
    let dI := digraphToGraphPathInfMap D R; let dS := digraphToGraphPathSupMap D R
    (∀ n, Mono (gI n) ∧ Mono (gS n) ∧
        gI n ≫ digraphPathInfToSup D R n ⊤ = graphPathInfToSup Gs R n ⊤ ≫ gS n) ∧
      (∀ m, Mono (dI m) ∧ Mono (dS m) ∧
        dI m ≫ graphPathInfToSup Gs R 1 m = digraphPathInfToSup D R 1 m ≫ dS m) ∧
      (∀ n g, (graphPathInfRevAction Gs R n ⊤ g).asHom ≫ gI n =
        gI n ≫ (digraphPathInfRevAction D R n ⊤ g).asHom) ∧
      (∀ n g, (graphPathSupRevAction Gs R n ⊤ g).asHom ≫ gS n =
        gS n ≫ (digraphPathSupRevAction D R n ⊤ g).asHom) ∧
      (∀ m g, (digraphPathInfRevAction D R 1 m g).asHom ≫ dI m =
        dI m ≫ (graphPathInfRevAction Gs R 1 m g).asHom) ∧
      (∀ m g, (digraphPathSupRevAction D R 1 m g).asHom ≫ dS m =
        dS m ≫ (graphPathSupRevAction Gs R 1 m g).asHom) ∧
      (∀ {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂),
        graphPathInfInclLeft R hn ≫ gI n₁ = gI n₂ ≫ digraphPathInfInclLeft R hn) ∧
      (∀ {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂),
        digraphPathInfInclRight R hm ≫ dI m₂ = dI m₁ ≫ graphPathInfInclRight R hm) ∧
      dI ⊤ ≫ gI 1 = 𝟙 _ ∧ gI 1 ≫ dI ⊤ = 𝟙 _ :=
  ⟨fun _ ↦ ⟨ChainComplex.mono_infMap _ fun _ ↦ injective_id,
      ChainComplex.mono_supMap _ fun _ ↦ injective_id, ChainComplex.infMap_comp_infToSup _ _⟩,
    fun _ ↦ ⟨ChainComplex.mono_infMap _ fun _ ↦ injective_id,
      ChainComplex.mono_supMap _ fun _ ↦ injective_id, ChainComplex.infMap_comp_infToSup _ _⟩,
    fun _ ↦ ChainComplex.infAction_equivariant _ _ _ _ _ _ (fun _ ↦ by simp),
    fun _ ↦ ChainComplex.supAction_equivariant _ _ _ _ _ _ (fun _ ↦ by simp),
    fun _ ↦ ChainComplex.infAction_equivariant _ _ _ _ _ _ (fun _ ↦ by simp),
    fun _ ↦ ChainComplex.supAction_equivariant _ _ _ _ _ _ (fun _ ↦ by simp),
    fun _ ↦ by ext q x; rfl, fun _ ↦ by ext q x; rfl, by ext q x; rfl, by ext q x; rfl⟩

/-- Induced morphism `I_{\vec G}(n / 2, ∞)_*` on embedded path homology. -/
noncomputable def graphToDigraphPathHomologyMap (D : Digraph V) (R : Type v) [Ring R] (n : ℕ)
    (q : ℤ) :
    graphPathHomology D.toSimpleGraphInclusive R n ⊤ q ⟶ digraphPathHomology D R n ⊤ q :=
  embeddedHomologyMap (𝟙 _)
    (id_le_of_le (graphPathSubmodule_toSimpleGraphInclusive_top_le D R n)) q
/-- Induced morphism `J_{\vec G}(1 / 2, m / 2)_*` on embedded path homology. -/
noncomputable def digraphToGraphPathHomologyMap (D : Digraph V) (R : Type v) [Ring R] (m : ℕ∞)
    (q : ℤ) :
    digraphPathHomology D R 1 m q ⟶ graphPathHomology D.toSimpleGraphInclusive R 1 m q :=
  embeddedHomologyMap (𝟙 _)
    (id_le_of_le (digraphPathSubmodule_one_le_toSimpleGraphInclusive D R m)) q

/-- Corollary 4.16 (`\label{co-25-apr-b1}`): persistent `ℤ₂`-equivariant homology maps. -/
theorem underlyingGraphPathHomology_persistence_spec (D : Digraph V) (R : Type v) [Ring R]
    (q : ℤ) :
    let Gs := D.toSimpleGraphInclusive
    let gH := graphToDigraphPathHomologyMap D R; let dH := digraphToGraphPathHomologyMap D R
    (∀ n g, (graphPathHomologyRevAction Gs R n ⊤ q g).asHom ≫ gH n q =
        gH n q ≫ (digraphPathHomologyRevAction D R n ⊤ q g).asHom) ∧
      (∀ m g, (digraphPathHomologyRevAction D R 1 m q g).asHom ≫ dH m q =
        dH m q ≫ (graphPathHomologyRevAction Gs R 1 m q g).asHom) ∧
      (∀ {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂), graphPathHomologyInclLeft R hn q ≫ gH n₁ q =
        gH n₂ q ≫ digraphPathHomologyInclLeft R hn q) ∧
      (∀ {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂), digraphPathHomologyInclRight R hm q ≫ dH m₂ q =
        dH m₁ q ≫ graphPathHomologyInclRight R hm q) ∧
      dH ⊤ q ≫ gH 1 q = 𝟙 _ ∧ gH 1 q ≫ dH ⊤ q = 𝟙 _ :=
  have g2d := graphPathSubmodule_toSimpleGraphInclusive_top_le D R
  have d2g := digraphPathSubmodule_one_le_toSimpleGraphInclusive D R
  ⟨fun _ g ↦ ChainComplex.embeddedHomologyAction_equivariant _ _ _ _ _ _ (fun _ ↦ by simp) q g,
    fun _ g ↦ ChainComplex.embeddedHomologyAction_equivariant _ _ _ _ _ _ (fun _ ↦ by simp) q g,
    fun hn ↦ (id_hom_comp (graphPathSubmodule_anti_left R hn) (g2d _) q).trans
      (id_hom_comp (g2d _) (digraphPathSubmodule_anti_left R hn) q).symm,
    fun hm ↦ (id_hom_comp (digraphPathSubmodule_mono_right R hm) (d2g _) q).trans
      (id_hom_comp (d2g _) (graphPathSubmodule_mono_right R hm) q).symm,
    id_hom_id (d2g ⊤) (g2d 1) q, id_hom_id (g2d 1) (d2g ⊤) q⟩

/-- Theorem 1.4 (`\label{th-main-intro-3}`): underlying-graph persistence for `D`. -/
theorem mainIntro3 (D : Digraph V) (R : Type v) [Ring R] (k : ℕ) (q : ℤ) :
    let Gs := D.toSimpleGraphInclusive
    let gC := graphToDigraphPathConfIncl D k; let dC := digraphToGraphPathConfIncl D k
    let gH := graphToDigraphPathHomologyMap D R; let dH := digraphToGraphPathHomologyMap D R
    (∀ n, Injective (gC n)) ∧ (∀ m, Injective (dC m)) ∧
      (∀ n (g : Multiplicative (ZMod 2)) (x : graphPathConfSpace Gs k n ⊤),
        gC n (g • x) = g • gC n x) ∧
      (∀ m (g : Multiplicative (ZMod 2)) (x : digraphPathConfSpace D k 1 m),
        dC m (g • x) = g • dC m x) ∧
      (∀ n (x y : graphPathConfSpace Gs k n ⊤),
        graphTupleEdist Gs x.1 y.1 ≤ digraphTupleEdist D (gC n x).1 (gC n y).1) ∧
      ((∀ u v, symmEdist D u v = Gs.edist u v) → ∀ n (x y : graphPathConfSpace Gs k n ⊤),
        digraphTupleEdist D (gC n x).1 (gC n y).1 = graphTupleEdist Gs x.1 y.1) ∧
      (∀ n g, (graphPathHomologyRevAction Gs R n ⊤ q g).asHom ≫ gH n q =
        gH n q ≫ (digraphPathHomologyRevAction D R n ⊤ q g).asHom) ∧
      (∀ m g, (digraphPathHomologyRevAction D R 1 m q g).asHom ≫ dH m q =
        dH m q ≫ (graphPathHomologyRevAction Gs R 1 m q g).asHom) ∧
      (∀ {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂), graphPathHomologyInclLeft R hn q ≫ gH n₁ q =
        gH n₂ q ≫ digraphPathHomologyInclLeft R hn q) ∧
      (∀ {m₁ m₂ : ℕ∞} (hm : m₁ ≤ m₂), digraphPathHomologyInclRight R hm q ≫ dH m₂ q =
        dH m₁ q ≫ graphPathHomologyInclRight R hm q) ∧
      dH ⊤ q ≫ gH 1 q = 𝟙 _ ∧ gH 1 q ≫ dH ⊤ q = 𝟙 _ :=
  have hc := underlyingGraphPathConf_persistence_spec D k
  have hh := underlyingGraphPathHomology_persistence_spec D R q
  ⟨fun n ↦ (hc.1 n).1, fun m ↦ (hc.2.1 m).1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.1, hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2⟩

end UnderlyingGraphPersistence

/-! ### 4. Automorphism Actions on Path Homology (Corollary 4.17, `\label{co-25-05-23-9}`) -/

section AutomorphismActions
variable {V : Type u}

private lemma map_digraphSubmod {V' : Type u} {D : Digraph V} {D' : Digraph V'} (R : Type v)
    [Ring R] (f : V → V') {n : ℕ} {m : ℕ∞} (hf : ∀ k {γ : ElemPath V k},
      IsIndepElemPath D n m γ → IsIndepElemPath D' n m (f ∘ γ)) (q : ℤ) :
    (digraphPathSubmodule D R n m q).map ((regularPathChainMap R f).f q).hom ≤
      digraphPathSubmodule D' R n m q := Digraph.map_regularPathSubmoduleOfSet_le
  (fun k _ _ h ↦ ⟨(isRegularElemPath_bridge _).mp (hf k h).isRegularElemPath, hf k h⟩) q
private lemma map_graphSubmod {V' : Type u} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (R : Type v) [Ring R] (f : V → V') {n : ℕ} {m : ℕ∞} (hf : ∀ k {γ : ElemPath V k},
      IsGraphIndepElemPath G n m γ → IsGraphIndepElemPath G' n m (f ∘ γ)) (q : ℤ) :
    (graphPathSubmodule G R n m q).map ((regularPathChainMap R f).f q).hom ≤
      graphPathSubmodule G' R n m q := Digraph.map_regularPathSubmoduleOfSet_le
  (fun k _ _ h ↦ ⟨(isRegularElemPath_bridge _).mp (hf k h).isRegularElemPath, hf k h⟩) q
private lemma perm_digraphSubmod (D : Digraph V) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞)
    (e : digraphPathIndepAut D n m) (q : ℤ) : (digraphPathSubmodule D R n m q).map
      ((regularPathChainMap R (e.1 : V → V)).f q).hom ≤ digraphPathSubmodule D R n m q :=
  map_digraphSubmod R e.1 (fun k γ hγ ↦ (mem_digraphPathIndepAut_iff.mp e.2 k γ).mpr hγ) q
private lemma perm_graphSubmod (G : SimpleGraph V) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞)
    (e : graphPathIndepAut G n m) (q : ℤ) : (graphPathSubmodule G R n m q).map
      ((regularPathChainMap R (e.1 : V → V)).f q).hom ≤ graphPathSubmodule G R n m q :=
  map_graphSubmod R e.1 (fun k γ hγ ↦ (mem_graphPathIndepAut_iff.mp e.2 k γ).mpr hγ) q
private noncomputable def regularPathPermAction (V : Type u) (R : Type v) [Ring R] :
    Equiv.Perm V →* End (regularPathChainComplex V R) where
  toFun e := End.of (regularPathChainMap R (e : V → V))
  map_one' := End.ext (Digraph.regularPathChainMap_id V R)
  map_mul' e₁ e₂ := End.ext <| by
    rw [End.mul_asHom]; exact Digraph.regularPathChainMap_comp R (e₂ : V → V) (e₁ : V → V)
private noncomputable def homologyActionOfInf {R : Type v} [Ring R] {G : Type u} [Group G]
    (S : ∀ q : ℤ, Submodule R ((regularPathChainComplex V R).X q))
    (ρ : G →* End (infComplex (regularPathChainComplex V R) S)) (q : ℤ) :
    G →* End (embeddedHomology (regularPathChainComplex V R) S q) where
  toFun e := End.of (HomologicalComplex.homologyMap (ρ e).asHom q)
  map_one' := End.ext <| by
    rw [End.one_asHom, map_one, End.one_asHom]; exact HomologicalComplex.homologyMap_id _ q
  map_mul' e₁ e₂ := End.ext <| by
    rw [End.mul_asHom, map_mul, End.mul_asHom]; exact HomologicalComplex.homologyMap_comp _ _ q

/-- Action of `digraphPathIndepAut D n m` by endomorphisms of `digraphPathInfComplex`. -/
noncomputable def digraphPathIndepAutInfAction (D : Digraph V) (R : Type v) [Ring R] (n : ℕ)
    (m : ℕ∞) : digraphPathIndepAut D n m →* End (digraphPathInfComplex D R n m) :=
  infAction ((regularPathPermAction V R).comp (digraphPathIndepAut D n m).subtype)
    (fun e q ↦ perm_digraphSubmod D R n m e q)
/-- Action of `graphPathIndepAut G n m` by endomorphisms of `graphPathInfComplex`. -/
noncomputable def graphPathIndepAutInfAction (G : SimpleGraph V) (R : Type v) [Ring R] (n : ℕ)
    (m : ℕ∞) : graphPathIndepAut G n m →* End (graphPathInfComplex G R n m) :=
  infAction ((regularPathPermAction V R).comp (graphPathIndepAut G n m).subtype)
    (fun e q ↦ perm_graphSubmod G R n m e q)
/-- Action of `digraphPathIndepAut D n m` on `digraphPathHomology D R n m q`. -/
noncomputable def digraphPathIndepAutHomologyAction (D : Digraph V) (R : Type v) [Ring R] (n : ℕ)
    (m : ℕ∞) (q : ℤ) : digraphPathIndepAut D n m →* End (digraphPathHomology D R n m q) :=
  homologyActionOfInf (digraphPathSubmodule D R n m) (digraphPathIndepAutInfAction D R n m) q
/-- Action of `graphPathIndepAut G n m` on `graphPathHomology G R n m q`. -/
noncomputable def graphPathIndepAutHomologyAction (G : SimpleGraph V) (R : Type v) [Ring R]
    (n : ℕ) (m : ℕ∞) (q : ℤ) : graphPathIndepAut G n m →* End (graphPathHomology G R n m q) :=
  homologyActionOfInf (graphPathSubmodule G R n m) (graphPathIndepAutInfAction G R n m) q
/-- Induced action of `DigraphAut D` on `digraphPathHomology D R n m q`. -/
noncomputable def digraphAutPathHomologyAction (D : Digraph V) (R : Type v) [Ring R] (n : ℕ)
    (m : ℕ∞) (q : ℤ) : DigraphAut D →* End (digraphPathHomology D R n m q) :=
  (digraphPathIndepAutHomologyAction D R n m q).comp (digraphAutToPathIndepAut D n m)
/-- Induced action of `G.Aut` on `graphPathHomology G R n m q`. -/
noncomputable def graphAutPathHomologyAction (G : SimpleGraph V) (R : Type v) [Ring R] (n : ℕ)
    (m : ℕ∞) (q : ℤ) : G.Aut →* End (graphPathHomology G R n m q) :=
  (graphPathIndepAutHomologyAction G R n m q).comp (graphAutToPathIndepAut G n m)

private lemma perm_rev_comm (R : Type v) [Ring R]
    {S : ∀ q : ℤ, Submodule R ((regularPathChainComplex V R).X q)}
    {hS : ∀ g q, (S q).map ((regularPathRevAction V R g).asHom.f q).hom ≤ S q} (e : Equiv.Perm V)
    (he : ∀ q, (S q).map ((regularPathChainMap R (e : V → V)).f q).hom ≤ S q) (q : ℤ)
    (g : Multiplicative (ZMod 2)) :
    (embeddedHomologyAction (regularPathRevAction V R) hS q g).asHom ≫
        embeddedHomologyMap (regularPathChainMap R (e : V → V)) he q =
      embeddedHomologyMap (regularPathChainMap R (e : V → V)) he q ≫
        (embeddedHomologyAction (regularPathRevAction V R) hS q g).asHom :=
  ChainComplex.embeddedHomologyAction_equivariant _ _ _ _ _ _
    (Digraph.regularPathRevAction_equivariant R (e : V → V)) q g

/-- Corollary 4.17 (`\label{co-25-05-23-9}`): automorphism actions commute with `ℤ₂`. -/
theorem pathHomology_automorphism_actions_spec (D : Digraph V) (G : SimpleGraph V) (R : Type v)
    [Ring R] (n : ℕ) (m : ℕ∞) (q : ℤ) (g : Multiplicative (ZMod 2)) :
    let rD := (digraphPathHomologyRevAction D R n m q g).asHom
    let rG := (graphPathHomologyRevAction G R n m q g).asHom
    let aD := digraphPathIndepAutHomologyAction D R n m q
    let aG := graphPathIndepAutHomologyAction G R n m q
    (∀ e, rD ≫ (aD e).asHom = (aD e).asHom ≫ rD) ∧
      (∀ e, rG ≫ (aG e).asHom = (aG e).asHom ≫ rG) ∧
      (∀ φ : DigraphAut D, rD ≫ (digraphAutPathHomologyAction D R n m q φ).asHom =
        (digraphAutPathHomologyAction D R n m q φ).asHom ≫ rD) ∧
      (∀ ψ : G.Aut, rG ≫ (graphAutPathHomologyAction G R n m q ψ).asHom =
        (graphAutPathHomologyAction G R n m q ψ).asHom ≫ rG) :=
  ⟨fun e ↦ perm_rev_comm R e.1 (perm_digraphSubmod D R n m e) q g,
    fun e ↦ perm_rev_comm R e.1 (perm_graphSubmod G R n m e) q g,
    fun φ ↦ perm_rev_comm R (digraphAutToPathIndepAut D n m φ).1 (perm_digraphSubmod D R n m _) q g,
    fun ψ ↦ perm_rev_comm R (graphAutToPathIndepAut G n m ψ).1 (perm_graphSubmod G R n m _) q g⟩

end AutomorphismActions

/-! ### 5. Strong Totally Geodesic Functoriality and Theorem 1.5 (`\label{le-12-q}`,
`\label{pr-chain-2}`, `\label{co-apr-chain-2}`, `\label{th-main-intro-4}`) -/

section GeodesicChainFunctoriality
variable {V V' : Type u}

private noncomputable def regModMap (R : Type v) [Ring R] (f : V → V')
    {S : ∀ q : ℤ, Submodule R ((regularPathChainComplex V R).X q)}
    {S' : ∀ q : ℤ, Submodule R ((regularPathChainComplex V' R).X q)}
    (hf : ∀ q, (S q).map ((regularPathChainMap R f).f q).hom ≤ S' q) (q : ℤ) : S q →ₗ[R] S' q :=
  (((regularPathChainMap R f).f q).hom.domRestrict _).codRestrict _ fun x ↦ hf q ⟨_, x.2, rfl⟩
private lemma homMap_incl_comm {R : Type v} [Ring R]
    {C C' : ChainComplex (ModuleCat.{max u v} R) ℤ} {φ : C ⟶ C'}
    {S₁ S₂ : ∀ q : ℤ, Submodule R (C.X q)} {S₁' S₂' : ∀ q : ℤ, Submodule R (C'.X q)}
    (h1 : ∀ q, (S₁ q).map (φ.f q).hom ≤ S₁' q) (h2 : ∀ q, (S₂ q).map (φ.f q).hom ≤ S₂' q)
    (hl : ∀ q, S₁ q ≤ S₂ q) (hr : ∀ q, S₁' q ≤ S₂' q) (q : ℤ) :
    embeddedHomologyMap (𝟙 C) (id_le_of_le hl) q ≫ embeddedHomologyMap φ h2 q =
      embeddedHomologyMap φ h1 q ≫ embeddedHomologyMap (𝟙 C') (id_le_of_le hr) q := by
  rw [← ChainComplex.embeddedHomologyMap_comp (𝟙 C) φ _ h2
        (fun r _ ⟨_, hx, hy⟩ ↦ hy ▸ h2 r ⟨_, hl r hx, rfl⟩) q,
      ← ChainComplex.embeddedHomologyMap_comp φ (𝟙 C') h1 _
        (fun r _ ⟨_, hx, hy⟩ ↦ hy ▸ hr r (h1 r ⟨_, hx, rfl⟩)) q]
  exact ChainComplex.embeddedHomologyMap_congr
    ((Category.id_comp φ).trans (Category.comp_id φ).symm) _ _ q
private lemma not_mono_of_degOne_ker {C C' : ChainComplex (ModuleCat.{0} ℤ) ℤ} {c : C.X 1}
    (hc : c ≠ 0) (hd : (C.d 1 0).hom c = 0) (ψ : C ⟶ C') (hmap : (ψ.f 1).hom c = 0) :
    ¬ Mono ψ := fun _ ↦ by
  let m0 : ModuleCat.of ℤ ℤ ⟶ C.X 1 := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ c)
  have hcomm j (hj : (ComplexShape.down ℤ).Rel 1 j) : m0 ≫ C.d 1 j = 0 := by
    obtain rfl : j = 0 := by simp only [ComplexShape.down_Rel] at hj; omega
    exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change (C.d 1 0).hom (m0.hom x) = 0; simp [m0, hd]
  let s := HomologicalComplex.mkHomFromSingle m0 hcomm
  let e1 := HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 1 (ModuleCat.of ℤ ℤ)
  have hs0 : s ≫ ψ = 0 := HomologicalComplex.Hom.ext <| funext fun r ↦ by
    rcases eq_or_ne r 1 with rfl | hr
    · have hm : m0 ≫ ψ.f 1 = 0 := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        change (ψ.f 1).hom (m0.hom x) = 0; simp [m0, hmap]
      rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
        HomologicalComplex.mkHomFromSingle_f m0 hcomm, Category.assoc, hm, Limits.comp_zero]
    · exact (HomologicalComplex.isZero_single_obj_X _ 1 (ModuleCat.of ℤ ℤ) r
        hr).eq_of_src _ _
  have hm0 : m0 = 0 := (cancel_epi e1.hom).mp <| by
    rw [← HomologicalComplex.mkHomFromSingle_f m0 hcomm,
      show HomologicalComplex.mkHomFromSingle m0 hcomm = s from rfl,
      (cancel_mono ψ).mp (hs0.trans Limits.zero_comp.symm), HomologicalComplex.zero_f,
      Limits.comp_zero]
  exact hc <| by simpa [m0] using congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ C.X 1 ↦ f.hom 1) hm0
private lemma dSubImm {D : Digraph V} {D' : Digraph V'} {R : Type v} [Ring R]
    {φ : DigraphMorphism D D'} {m₀ : ℕ} (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) {n : ℕ}
    {m : ℕ∞} (hm : m ≤ m₀) (q : ℤ) : (digraphPathSubmodule D R n m q).map
      ((regularPathChainMap R φ).f q).hom ≤ digraphPathSubmodule D' R n m q :=
  map_digraphSubmod R φ (fun k _ h ↦ mem_digraphPathConfSpace_succ_iff.mp <|
    φ.val_pathConfMapImmersion hφ (k + 1) n hm ⟨_, mem_digraphPathConfSpace_succ_iff.mpr h⟩ ▸
      (φ.pathConfMapImmersion hφ (k + 1) n hm ⟨_, mem_digraphPathConfSpace_succ_iff.mpr h⟩).2) q
private lemma gSubImm {G : SimpleGraph V} {G' : SimpleGraph V'} {R : Type v} [Ring R]
    {ψ : GraphMorphism G G'} {m₀ : ℕ} (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) {n : ℕ}
    {m : ℕ∞} (hm : m ≤ m₀) (q : ℤ) : (graphPathSubmodule G R n m q).map
      ((regularPathChainMap R ψ).f q).hom ≤ graphPathSubmodule G' R n m q :=
  map_graphSubmod R ψ (fun k _ h ↦ mem_graphPathConfSpace_succ_iff.mp <|
    ψ.val_pathConfMapImmersion hψ (k + 1) n hm ⟨_, mem_graphPathConfSpace_succ_iff.mpr h⟩ ▸
      (ψ.pathConfMapImmersion hψ (k + 1) n hm ⟨_, mem_graphPathConfSpace_succ_iff.mpr h⟩).2) q
private lemma dSubEmb {D : Digraph V} {D' : Digraph V'} {R : Type v} [Ring R]
    {φ : DigraphMorphism D D'} (hφ : φ.IsStrongTotallyGeodesicEmbedding) {n : ℕ} {m : ℕ∞}
    (q : ℤ) : (digraphPathSubmodule D R n m q).map ((regularPathChainMap R φ).f q).hom ≤
      digraphPathSubmodule D' R n m q :=
  map_digraphSubmod R φ (fun k _ h ↦ mem_digraphPathConfSpace_succ_iff.mp <|
    φ.val_pathConfMapEmbedding hφ (k + 1) n m ⟨_, mem_digraphPathConfSpace_succ_iff.mpr h⟩ ▸
      (φ.pathConfMapEmbedding hφ (k + 1) n m ⟨_, mem_digraphPathConfSpace_succ_iff.mpr h⟩).2) q
private lemma gSubEmb {G : SimpleGraph V} {G' : SimpleGraph V'} {R : Type v} [Ring R]
    {ψ : GraphMorphism G G'} (hψ : ψ.IsStrongTotallyGeodesicEmbedding) {n : ℕ} {m : ℕ∞} (q : ℤ) :
    (graphPathSubmodule G R n m q).map ((regularPathChainMap R ψ).f q).hom ≤
      graphPathSubmodule G' R n m q :=
  map_graphSubmod R ψ (fun k _ h ↦ mem_graphPathConfSpace_succ_iff.mp <|
    ψ.val_pathConfMapEmbedding hψ (k + 1) n m ⟨_, mem_graphPathConfSpace_succ_iff.mpr h⟩ ▸
      (ψ.pathConfMapEmbedding hψ (k + 1) n m ⟨_, mem_graphPathConfSpace_succ_iff.mpr h⟩).2) q
private lemma pathChain_spec_aux (R : Type v) [Ring R] (f : V → V')
    {S₀ S_L S_a S_b : ∀ q : ℤ, Submodule R ((regularPathChainComplex V R).X q)}
    {S₀' S_L' S_a' S_b' : ∀ q : ℤ, Submodule R ((regularPathChainComplex V' R).X q)}
    (hS0 : ∀ g q, (S₀ q).map ((regularPathRevAction V R g).asHom.f q).hom ≤ S₀ q)
    (hS0' : ∀ g q, (S₀' q).map ((regularPathRevAction V' R g).asHom.f q).hom ≤ S₀' q)
    (h0 : ∀ q, (S₀ q).map ((regularPathChainMap R f).f q).hom ≤ S₀' q)
    (hL : ∀ q, (S_L q).map ((regularPathChainMap R f).f q).hom ≤ S_L' q)
    (ha : ∀ q, (S_a q).map ((regularPathChainMap R f).f q).hom ≤ S_a' q)
    (hb : ∀ q, (S_b q).map ((regularPathChainMap R f).f q).hom ≤ S_b' q) (hl : ∀ q, S_L q ≤ S₀ q)
    (hl' : ∀ q, S_L' q ≤ S₀' q) (hm : ∀ q, S_a q ≤ S_b q) (hm' : ∀ q, S_a' q ≤ S_b' q) (q : ℤ)
    (g : Multiplicative (ZMod 2)) : let mf := regularPathChainMap R f
    (infMap mf h0 ≫ infToSup _ _ = infToSup _ _ ≫ supMap mf h0) ∧
      ((infAction (regularPathRevAction V R) hS0 g).asHom ≫ infMap mf h0 =
        infMap mf h0 ≫ (infAction (regularPathRevAction V' R) hS0' g).asHom) ∧
      ((supAction (regularPathRevAction V R) hS0 g).asHom ≫ supMap mf h0 =
        supMap mf h0 ≫ (supAction (regularPathRevAction V' R) hS0' g).asHom) ∧
      ((embeddedHomologyAction (regularPathRevAction V R) hS0 q g).asHom ≫
        embeddedHomologyMap mf h0 q = embeddedHomologyMap mf h0 q ≫
        (embeddedHomologyAction (regularPathRevAction V' R) hS0' q g).asHom) ∧
      (embeddedHomologyMap (𝟙 _) (id_le_of_le hl) q ≫ embeddedHomologyMap mf h0 q =
        embeddedHomologyMap mf hL q ≫ embeddedHomologyMap (𝟙 _) (id_le_of_le hl') q) ∧
      (embeddedHomologyMap (𝟙 _) (id_le_of_le hm) q ≫ embeddedHomologyMap mf hb q =
        embeddedHomologyMap mf ha q ≫ embeddedHomologyMap (𝟙 _) (id_le_of_le hm') q) :=
  have heq := Digraph.regularPathRevAction_equivariant R f
  ⟨ChainComplex.infMap_comp_infToSup _ _, ChainComplex.infAction_equivariant _ _ _ _ _ _ heq g,
    ChainComplex.supAction_equivariant _ _ _ _ _ _ heq g,
    ChainComplex.embeddedHomologyAction_equivariant _ _ _ _ _ _ heq q g,
    homMap_incl_comm hL h0 hl hl' q, homMap_incl_comm ha hb hm hm' q⟩
private lemma inj_sub_inf_sup (R : Type v) [Ring R] {f : V → V'} (hf : Injective f)
    {S : ∀ q : ℤ, Submodule R ((regularPathChainComplex V R).X q)}
    {S' : ∀ q : ℤ, Submodule R ((regularPathChainComplex V' R).X q)}
    (hS : ∀ q, (S q).map ((regularPathChainMap R f).f q).hom ≤ S' q) (q : ℤ) :
    Injective (regModMap R f hS q) ∧ Mono (infMap (regularPathChainMap R f) hS) ∧
      Mono (supMap (regularPathChainMap R f) hS) :=
  have hc := Digraph.injective_regularPathChainMap_f R hf
  ⟨fun _ _ hxy ↦ Subtype.ext (hc q (congrArg Subtype.val hxy)),
    ChainComplex.mono_infMap _ hc, ChainComplex.mono_supMap _ hc⟩

namespace DigraphMorphism
variable {D : Digraph V} {D' : Digraph V'}

/-- Degree-`q` linear map on `digraphPathSubmodule` for a strong totally geodesic immersion. -/
noncomputable def pathModuleMapImmersion {φ : DigraphMorphism D D'} {m₀ : ℕ}
    (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (R : Type v) [Ring R] (n : ℕ) {m : ℕ∞}
    (hm : m ≤ m₀) (q : ℤ) :
    digraphPathSubmodule D R n m q →ₗ[R] digraphPathSubmodule D' R n m q :=
  regModMap R φ (dSubImm hφ hm) q
/-- Degree-`q` linear map on `digraphPathSubmodule` for a strong totally geodesic embedding. -/
noncomputable def pathModuleMapEmbedding {φ : DigraphMorphism D D'}
    (hφ : φ.IsStrongTotallyGeodesicEmbedding) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞) (q : ℤ) :
    digraphPathSubmodule D R n m q →ₗ[R] digraphPathSubmodule D' R n m q :=
  regModMap R φ (dSubEmb hφ) q
/-- Infimum chain map for a strong totally geodesic digraph immersion (`m ≤ m₀`). -/
noncomputable def pathInfMapImmersion {φ : DigraphMorphism D D'} {m₀ : ℕ}
    (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (R : Type v) [Ring R] (n : ℕ) {m : ℕ∞}
    (hm : m ≤ m₀) : digraphPathInfComplex D R n m ⟶ digraphPathInfComplex D' R n m :=
  infMap (regularPathChainMap R φ) (dSubImm hφ hm)
/-- Supremum chain map for a strong totally geodesic digraph immersion (`m ≤ m₀`). -/
noncomputable def pathSupMapImmersion {φ : DigraphMorphism D D'} {m₀ : ℕ}
    (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (R : Type v) [Ring R] (n : ℕ) {m : ℕ∞}
    (hm : m ≤ m₀) : digraphPathSupComplex D R n m ⟶ digraphPathSupComplex D' R n m :=
  supMap (regularPathChainMap R φ) (dSubImm hφ hm)
/-- Path homology morphism for a strong totally geodesic digraph immersion (`m ≤ m₀`). -/
noncomputable def pathHomologyMapImmersion {φ : DigraphMorphism D D'} {m₀ : ℕ}
    (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (R : Type v) [Ring R] (n : ℕ) {m : ℕ∞}
    (hm : m ≤ m₀) (q : ℤ) : digraphPathHomology D R n m q ⟶ digraphPathHomology D' R n m q :=
  embeddedHomologyMap (regularPathChainMap R φ) (dSubImm hφ hm) q
/-- Infimum chain map for a strong totally geodesic digraph embedding. -/
noncomputable def pathInfMapEmbedding {φ : DigraphMorphism D D'}
    (hφ : φ.IsStrongTotallyGeodesicEmbedding) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞) :
    digraphPathInfComplex D R n m ⟶ digraphPathInfComplex D' R n m :=
  infMap (regularPathChainMap R φ) (dSubEmb hφ)
/-- Supremum chain map for a strong totally geodesic digraph embedding. -/
noncomputable def pathSupMapEmbedding {φ : DigraphMorphism D D'}
    (hφ : φ.IsStrongTotallyGeodesicEmbedding) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞) :
    digraphPathSupComplex D R n m ⟶ digraphPathSupComplex D' R n m :=
  supMap (regularPathChainMap R φ) (dSubEmb hφ)
/-- Path homology morphism for a strong totally geodesic digraph embedding. -/
noncomputable def pathHomologyMapEmbedding {φ : DigraphMorphism D D'}
    (hφ : φ.IsStrongTotallyGeodesicEmbedding) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞) (q : ℤ) :
    digraphPathHomology D R n m q ⟶ digraphPathHomology D' R n m q :=
  embeddedHomologyMap (regularPathChainMap R φ) (dSubEmb hφ) q

/-- Injectivity on `digraphPathIndepSetFamily` implies monomorphicity of `pathInfMapImmersion`. -/
theorem pathInfMapImmersion_mono_of_injOn {φ : DigraphMorphism D D'} {m₀ : ℕ}
    (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (R : Type v) [Ring R] (n : ℕ) {m : ℕ∞}
    (hm : m ≤ m₀) (hinj : ∀ k, Set.InjOn (fun γ : ElemPath V k ↦ φ ∘ γ)
      (digraphPathIndepSetFamily D n m k)) :
    (∀ q : ℤ, Injective (pathModuleMapImmersion hφ R n hm q)) ∧
      Mono (pathInfMapImmersion hφ R n hm) :=
  have hsub (q : ℤ) : Set.InjOn ((regularPathChainMap R φ).f q)
      (digraphPathSubmodule D R n m q) := Digraph.injOn_regularPathChainMap_of_injOn hinj
    (fun k _ _ hγ ↦ (isRegularElemPath_bridge _).mp (mem_digraphPathConfSpace_succ_iff.mp <|
      φ.val_pathConfMapImmersion hφ (k + 1) n hm ⟨_, mem_digraphPathConfSpace_succ_iff.mpr hγ⟩ ▸
        (φ.pathConfMapImmersion hφ (k + 1) n hm
          ⟨_, mem_digraphPathConfSpace_succ_iff.mpr hγ⟩).2).isRegularElemPath) q
  ⟨fun q x y hxy ↦ Subtype.ext (hsub q x.2 y.2 (congrArg Subtype.val hxy)),
    HomologicalComplex.mono_of_mono_f _ fun q ↦
      (ModuleCat.mono_iff_injective _).mpr (ChainComplex.injective_infMap_f_of_injOn _ (hsub q))⟩

/-- Strong totally geodesic digraph immersion functoriality (Lem 4.14, Prop 4.18, Cor 4.19). -/
theorem pathChainImmersion_spec {φ : DigraphMorphism D D'} {m₀ n₁ n₂ : ℕ} {m₁ m₂ : ℕ∞}
    (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (R : Type v) [Ring R] (hn : n₁ ≤ n₂)
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) (q : ℤ) (g : Multiplicative (ZMod 2)) :
    let I := pathInfMapImmersion hφ R n₁ hm₂; let S := pathSupMapImmersion hφ R n₁ hm₂
    let H n {m : ℕ∞} (hm : m ≤ m₀) := pathHomologyMapImmersion hφ R n hm q
    (I ≫ digraphPathInfToSup D' R n₁ m₂ = digraphPathInfToSup D R n₁ m₂ ≫ S) ∧
      ((digraphPathInfRevAction D R n₁ m₂ g).asHom ≫ I =
        I ≫ (digraphPathInfRevAction D' R n₁ m₂ g).asHom) ∧
      ((digraphPathSupRevAction D R n₁ m₂ g).asHom ≫ S =
        S ≫ (digraphPathSupRevAction D' R n₁ m₂ g).asHom) ∧
      ((digraphPathHomologyRevAction D R n₁ m₂ q g).asHom ≫ H n₁ hm₂ =
        H n₁ hm₂ ≫ (digraphPathHomologyRevAction D' R n₁ m₂ q g).asHom) ∧
      (digraphPathHomologyInclLeft R hn q ≫ H n₁ hm₂ =
        H n₂ hm₂ ≫ digraphPathHomologyInclLeft R hn q) ∧
      (digraphPathHomologyInclRight R hm₁₂ q ≫ H n₁ hm₂ =
        H n₁ (hm₁₂.trans hm₂) ≫ digraphPathHomologyInclRight R hm₁₂ q) ∧
      (Injective φ → Injective (pathModuleMapImmersion hφ R n₁ hm₂ q) ∧ Mono I ∧ Mono S) :=
  have hs := pathChain_spec_aux R φ (digraphPathSubmodule_rev_invariant _ _ _ _)
    (digraphPathSubmodule_rev_invariant _ _ _ _) (dSubImm hφ hm₂) (dSubImm hφ hm₂)
    (dSubImm hφ (hm₁₂.trans hm₂)) (dSubImm hφ hm₂) (digraphPathSubmodule_anti_left R hn)
    (digraphPathSubmodule_anti_left R hn) (digraphPathSubmodule_mono_right R hm₁₂)
    (digraphPathSubmodule_mono_right R hm₁₂) q g
  ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2,
    fun hinj ↦ inj_sub_inf_sup R hinj _ q⟩

/-- Global monomorphicity and persistence for strong totally geodesic digraph embeddings. -/
theorem pathChainEmbedding_spec {φ : DigraphMorphism D D'}
    (hφ : φ.IsStrongTotallyGeodesicEmbedding) (R : Type v) [Ring R] {n₁ n₂ : ℕ} {m₁ m₂ : ℕ∞}
    (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) (q : ℤ) (g : Multiplicative (ZMod 2)) :
    let I := pathInfMapEmbedding hφ R n₁ m₁; let S := pathSupMapEmbedding hφ R n₁ m₁
    let H n m := pathHomologyMapEmbedding hφ R n m q
    Injective (pathModuleMapEmbedding hφ R n₁ m₁ q) ∧ Mono I ∧ Mono S ∧
      (I ≫ digraphPathInfToSup D' R n₁ m₁ = digraphPathInfToSup D R n₁ m₁ ≫ S) ∧
      ((digraphPathInfRevAction D R n₁ m₁ g).asHom ≫ I =
        I ≫ (digraphPathInfRevAction D' R n₁ m₁ g).asHom) ∧
      ((digraphPathSupRevAction D R n₁ m₁ g).asHom ≫ S =
        S ≫ (digraphPathSupRevAction D' R n₁ m₁ g).asHom) ∧
      ((digraphPathHomologyRevAction D R n₁ m₁ q g).asHom ≫ H n₁ m₁ =
        H n₁ m₁ ≫ (digraphPathHomologyRevAction D' R n₁ m₁ q g).asHom) ∧
      (digraphPathHomologyInclLeft R hn q ≫ H n₁ m₁ =
        H n₂ m₁ ≫ digraphPathHomologyInclLeft R hn q) ∧
      (digraphPathHomologyInclRight R hm q ≫ H n₁ m₂ =
        H n₁ m₁ ≫ digraphPathHomologyInclRight R hm q) :=
  have hm' := inj_sub_inf_sup R hφ.injective (dSubEmb hφ) q
  have hs := pathChain_spec_aux R φ (digraphPathSubmodule_rev_invariant _ _ _ _)
    (digraphPathSubmodule_rev_invariant _ _ _ _) (dSubEmb hφ) (dSubEmb hφ) (dSubEmb hφ)
    (dSubEmb hφ) (digraphPathSubmodule_anti_left R hn) (digraphPathSubmodule_anti_left R hn)
    (digraphPathSubmodule_mono_right R hm) (digraphPathSubmodule_mono_right R hm) q g
  ⟨hm'.1, hm'.2.1, hm'.2.2, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩

end DigraphMorphism

namespace GraphMorphism
variable {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- Degree-`q` linear map on `graphPathSubmodule` for a strong totally geodesic immersion. -/
noncomputable def pathModuleMapImmersion {ψ : GraphMorphism G G'} {m₀ : ℕ}
    (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (R : Type v) [Ring R] (n : ℕ) {m : ℕ∞}
    (hm : m ≤ m₀) (q : ℤ) : graphPathSubmodule G R n m q →ₗ[R] graphPathSubmodule G' R n m q :=
  regModMap R ψ (gSubImm hψ hm) q
/-- Degree-`q` linear map on `graphPathSubmodule` for a strong totally geodesic embedding. -/
noncomputable def pathModuleMapEmbedding {ψ : GraphMorphism G G'}
    (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞) (q : ℤ) :
    graphPathSubmodule G R n m q →ₗ[R] graphPathSubmodule G' R n m q :=
  regModMap R ψ (gSubEmb hψ) q
/-- Infimum chain map for a strong totally geodesic graph immersion (`m ≤ m₀`). -/
noncomputable def pathInfMapImmersion {ψ : GraphMorphism G G'} {m₀ : ℕ}
    (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (R : Type v) [Ring R] (n : ℕ) {m : ℕ∞}
    (hm : m ≤ m₀) : graphPathInfComplex G R n m ⟶ graphPathInfComplex G' R n m :=
  infMap (regularPathChainMap R ψ) (gSubImm hψ hm)
/-- Supremum chain map for a strong totally geodesic graph immersion (`m ≤ m₀`). -/
noncomputable def pathSupMapImmersion {ψ : GraphMorphism G G'} {m₀ : ℕ}
    (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (R : Type v) [Ring R] (n : ℕ) {m : ℕ∞}
    (hm : m ≤ m₀) : graphPathSupComplex G R n m ⟶ graphPathSupComplex G' R n m :=
  supMap (regularPathChainMap R ψ) (gSubImm hψ hm)
/-- Path homology morphism for a strong totally geodesic graph immersion (`m ≤ m₀`). -/
noncomputable def pathHomologyMapImmersion {ψ : GraphMorphism G G'} {m₀ : ℕ}
    (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (R : Type v) [Ring R] (n : ℕ) {m : ℕ∞}
    (hm : m ≤ m₀) (q : ℤ) : graphPathHomology G R n m q ⟶ graphPathHomology G' R n m q :=
  embeddedHomologyMap (regularPathChainMap R ψ) (gSubImm hψ hm) q
/-- Infimum chain map for a strong totally geodesic graph embedding. -/
noncomputable def pathInfMapEmbedding {ψ : GraphMorphism G G'}
    (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞) :
    graphPathInfComplex G R n m ⟶ graphPathInfComplex G' R n m :=
  infMap (regularPathChainMap R ψ) (gSubEmb hψ)
/-- Supremum chain map for a strong totally geodesic graph embedding. -/
noncomputable def pathSupMapEmbedding {ψ : GraphMorphism G G'}
    (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞) :
    graphPathSupComplex G R n m ⟶ graphPathSupComplex G' R n m :=
  supMap (regularPathChainMap R ψ) (gSubEmb hψ)
/-- Path homology morphism for a strong totally geodesic graph embedding. -/
noncomputable def pathHomologyMapEmbedding {ψ : GraphMorphism G G'}
    (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (R : Type v) [Ring R] (n : ℕ) (m : ℕ∞) (q : ℤ) :
    graphPathHomology G R n m q ⟶ graphPathHomology G' R n m q :=
  embeddedHomologyMap (regularPathChainMap R ψ) (gSubEmb hψ) q

/-- Functoriality for strong totally geodesic graph immersions (Lem 4.14(2), Prop 4.18(2)). -/
theorem pathChainImmersion_spec {ψ : GraphMorphism G G'} {m₀ n₁ n₂ : ℕ} {m₁ m₂ : ℕ∞}
    (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (R : Type v) [Ring R] (hn : n₁ ≤ n₂)
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) (q : ℤ) (g : Multiplicative (ZMod 2)) :
    let I := pathInfMapImmersion hψ R n₁ hm₂; let S := pathSupMapImmersion hψ R n₁ hm₂
    let H n {m : ℕ∞} (hm : m ≤ m₀) := pathHomologyMapImmersion hψ R n hm q
    (I ≫ graphPathInfToSup G' R n₁ m₂ = graphPathInfToSup G R n₁ m₂ ≫ S) ∧
      ((graphPathInfRevAction G R n₁ m₂ g).asHom ≫ I =
        I ≫ (graphPathInfRevAction G' R n₁ m₂ g).asHom) ∧
      ((graphPathSupRevAction G R n₁ m₂ g).asHom ≫ S =
        S ≫ (graphPathSupRevAction G' R n₁ m₂ g).asHom) ∧
      ((graphPathHomologyRevAction G R n₁ m₂ q g).asHom ≫ H n₁ hm₂ =
        H n₁ hm₂ ≫ (graphPathHomologyRevAction G' R n₁ m₂ q g).asHom) ∧
      graphPathHomologyInclLeft R hn q ≫ H n₁ hm₂ = H n₂ hm₂ ≫ graphPathHomologyInclLeft R hn q ∧
      (graphPathHomologyInclRight R hm₁₂ q ≫ H n₁ hm₂ =
        H n₁ (hm₁₂.trans hm₂) ≫ graphPathHomologyInclRight R hm₁₂ q) ∧
      (Injective ψ → Injective (pathModuleMapImmersion hψ R n₁ hm₂ q) ∧ Mono I ∧ Mono S) :=
  have hs := pathChain_spec_aux R ψ (graphPathSubmodule_rev_invariant _ _ _ _)
    (graphPathSubmodule_rev_invariant _ _ _ _) (gSubImm hψ hm₂) (gSubImm hψ hm₂)
    (gSubImm hψ (hm₁₂.trans hm₂)) (gSubImm hψ hm₂) (graphPathSubmodule_anti_left R hn)
    (graphPathSubmodule_anti_left R hn) (graphPathSubmodule_mono_right R hm₁₂)
    (graphPathSubmodule_mono_right R hm₁₂) q g
  ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2,
    fun hinj ↦ inj_sub_inf_sup R hinj _ q⟩

/-- Global monomorphicity and double-persistence for strong totally geodesic graph embeddings. -/
theorem pathChainEmbedding_spec {ψ : GraphMorphism G G'}
    (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (R : Type v) [Ring R] {n₁ n₂ : ℕ} {m₁ m₂ : ℕ∞}
    (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) (q : ℤ) (g : Multiplicative (ZMod 2)) :
    let I := pathInfMapEmbedding hψ R n₁ m₁; let S := pathSupMapEmbedding hψ R n₁ m₁
    let H n m := pathHomologyMapEmbedding hψ R n m q
    Injective (pathModuleMapEmbedding hψ R n₁ m₁ q) ∧ Mono I ∧ Mono S ∧
      (I ≫ graphPathInfToSup G' R n₁ m₁ = graphPathInfToSup G R n₁ m₁ ≫ S) ∧
      ((graphPathInfRevAction G R n₁ m₁ g).asHom ≫ I =
        I ≫ (graphPathInfRevAction G' R n₁ m₁ g).asHom) ∧
      ((graphPathSupRevAction G R n₁ m₁ g).asHom ≫ S =
        S ≫ (graphPathSupRevAction G' R n₁ m₁ g).asHom) ∧
      ((graphPathHomologyRevAction G R n₁ m₁ q g).asHom ≫ H n₁ m₁ =
        H n₁ m₁ ≫ (graphPathHomologyRevAction G' R n₁ m₁ q g).asHom) ∧
      (graphPathHomologyInclLeft R hn q ≫ H n₁ m₁ = H n₂ m₁ ≫ graphPathHomologyInclLeft R hn q) ∧
      (graphPathHomologyInclRight R hm q ≫ H n₁ m₂ =
        H n₁ m₁ ≫ graphPathHomologyInclRight R hm q) :=
  have hm' := inj_sub_inf_sup R hψ.injective (gSubEmb hψ) q
  have hs := pathChain_spec_aux R ψ (graphPathSubmodule_rev_invariant _ _ _ _)
    (graphPathSubmodule_rev_invariant _ _ _ _) (gSubEmb hψ) (gSubEmb hψ) (gSubEmb hψ)
    (gSubEmb hψ) (graphPathSubmodule_anti_left R hn) (graphPathSubmodule_anti_left R hn)
    (graphPathSubmodule_mono_right R hm) (graphPathSubmodule_mono_right R hm) q g
  ⟨hm'.1, hm'.2.1, hm'.2.2, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩

end GraphMorphism

private lemma indep_pair_lineDigraph {u v : ℤ} (huv : (u - v).natAbs = 2) :
    IsIndepElemPath lineDigraph 1 2 (![u, v] : ElemPath ℤ 1) := by
  rw [isIndepElemPath_lineDigraph_iff]; intro j; rw [Fin.eq_zero j]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    show (v - u).natAbs = (u - v).natAbs by omega, huv]
  exact ⟨Nat.cast_lt.mpr (by decide), Nat.cast_le.mpr (by decide)⟩
private def regPairZ (u v : ℤ) (h : (u - v).natAbs = 2) : RegularElemPath ℤ 1 :=
  ⟨![u, v], (isRegularElemPath_bridge _).mp (indep_pair_lineDigraph h).isRegularElemPath⟩
private noncomputable def ltcChain : RegularElemPath ℤ 1 →₀ ℤ :=
  (Finsupp.single (regPairZ 0 2 rfl) 1 + Finsupp.single (regPairZ 2 0 rfl) 1) -
    (Finsupp.single (regPairZ 6 8 rfl) 1 + Finsupp.single (regPairZ 8 6 rfl) 1)
private lemma ltcChain_map_zero :
    ((regularPathChainMap ℤ (lineToCyclicMorphism 6)).f ((1 : ℕ) : ℤ)).hom ltcChain = 0 := by
  classical
  have mp (a b : RegularElemPath ℤ 1)
      (h : lineToCyclicMorphism 6 ∘ a.1 = lineToCyclicMorphism 6 ∘ b.1)
      (ha : Digraph.IsRegularElemPath (lineToCyclicMorphism 6 ∘ a.1)) :
      ((regularPathChainMap ℤ (lineToCyclicMorphism 6)).f ((1 : ℕ) : ℤ)).hom
        (Finsupp.single a 1 - Finsupp.single b 1) = 0 := by
    have hb : Digraph.IsRegularElemPath (lineToCyclicMorphism 6 ∘ b.1) := h ▸ ha
    rw [map_sub, Digraph.regularPathChainMap_f_nat_single,
      Digraph.regularPathChainMap_f_nat_single]
    simp [ha, hb, show (⟨_, ha⟩ : RegularElemPath (ZMod 6) 1) = ⟨_, hb⟩ from Subtype.ext h]
  rw [show ltcChain = (Finsupp.single (regPairZ 0 2 rfl) 1 - Finsupp.single (regPairZ 6 8 rfl) 1) +
      (Finsupp.single (regPairZ 2 0 rfl) 1 - Finsupp.single (regPairZ 8 6 rfl) 1) from
      add_sub_add_comm _ _ _ _, map_add,
    mp _ _ (by ext i; fin_cases i <;> decide) (by intro i; fin_cases i; decide),
    mp _ _ (by ext i; fin_cases i <;> decide) (by intro i; fin_cases i; decide), add_zero]
private lemma ltcChain_d_zero : ((regularPathChainComplex ℤ ℤ).d 1 0).hom
    (ltcChain : (regularPathChainComplex ℤ ℤ).X ((1 : ℕ) : ℤ)) = 0 := by
  classical
  have bd {u v : ℤ} (h : (u - v).natAbs = 2) (h' : (v - u).natAbs = 2) :
      Digraph.regularPathBoundary ℤ ℤ 0
        (Finsupp.single (regPairZ u v h) 1 + Finsupp.single (regPairZ v u h') 1) = 0 := by
    have f0 a b h : Digraph.elemPathFace 0 (regPairZ a b h).1 = ![b] :=
      funext fun i ↦ by rw [Fin.eq_zero i]; rfl
    have f1 a b h : Digraph.elemPathFace 1 (regPairZ a b h).1 = ![a] :=
      funext fun i ↦ by rw [Fin.eq_zero i]; rfl
    rw [map_add, Digraph.regularPathBoundary_single, Digraph.regularPathBoundary_single,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul, f0, f1,
      Digraph.isRegularElemPath_zero, ↓reduceDIte]; abel
  have hd : ((regularPathChainComplex ℤ ℤ).d (((0 : ℕ) : ℤ) + 1) ((0 : ℕ) : ℤ)).hom ltcChain =
      Digraph.regularPathBoundary ℤ ℤ 0 ltcChain := by
    rw [Digraph.regularPathChainComplex_d_nat, ModuleCat.hom_ofHom]
  change ((regularPathChainComplex ℤ ℤ).d (((0 : ℕ) : ℤ) + 1) ((0 : ℕ) : ℤ)).hom ltcChain = 0
  rw [hd]; dsimp only [ltcChain]; rw [map_sub, bd rfl rfl, bd rfl rfl, sub_self]

/-- Explicit non-monomorphicity witness on `lineToCyclicMorphism 6` (`m₀ = 3, n = 1, m = 2`). -/
theorem lineToCyclicMorphism_six_pathChainMap_not_mono :
    ∃ himm : (lineToCyclicMorphism 6).IsStrongTotallyGeodesicImmersion 3,
      let hm : (2 : ℕ∞) ≤ (3 : ℕ) := Nat.cast_le.mpr (by decide)
      ¬ Injective ((lineToCyclicMorphism 6).pathModuleMapImmersion himm ℤ 1 hm (1 : ℤ)) ∧
        ¬ Mono ((lineToCyclicMorphism 6).pathInfMapImmersion himm ℤ 1 hm) ∧
        ¬ Mono ((lineToCyclicMorphism 6).pathSupMapImmersion himm ℤ 1 hm) := by
  have himm : (lineToCyclicMorphism 6).IsStrongTotallyGeodesicImmersion 3 :=
    (isStrongTotallyGeodesicImmersion_lineToCyclicMorphism_iff (by decide)).mpr (by decide)
  refine ⟨himm, ?_⟩; intro hm
  let p := lineToCyclicMorphism 6; let S := digraphPathSubmodule lineDigraph ℤ 1 2
  have hne : ltcChain ≠ 0 := fun h ↦ by
    simpa [ltcChain, Finsupp.single_apply, regPairZ, Subtype.ext_iff, funext_iff,
      Fin.forall_fin_two] using DFunLike.congr_fun h (regPairZ 0 2 rfl)
  have hs u v (h : (u - v).natAbs = 2) : Finsupp.single (regPairZ u v h) (1 : ℤ) ∈
      digraphPathSubmodule lineDigraph ℤ 1 2 ((1 : ℕ) : ℤ) :=
    digraphPathSubmodule_def lineDigraph ℤ 1 2 ▸
      Digraph.single_mem_regularPathSubmoduleOfSet_iff.mpr (.inr (indep_pair_lineDigraph h))
  have hmem : (ltcChain : (regularPathChainComplex ℤ ℤ).X ((1 : ℕ) : ℤ)) ∈ S ((1 : ℕ) : ℤ) :=
    Submodule.sub_mem _ (Submodule.add_mem _ (hs _ _ rfl) (hs _ _ rfl))
      (Submodule.add_mem _ (hs _ _ rfl) (hs _ _ rfl))
  have hc_inf : (ltcChain : (regularPathChainComplex ℤ ℤ).X 1) ∈
      infSubmodule (regularPathChainComplex ℤ ℤ) S 1 := ChainComplex.mem_infSubmodule_iff.mpr
    ⟨hmem, by rw [show (1 : ℤ) - 1 = 0 by rfl, ltcChain_d_zero]; exact zero_mem _⟩
  have hc_sup : (ltcChain : (regularPathChainComplex ℤ ℤ).X 1) ∈
      supSubmodule (regularPathChainComplex ℤ ℤ) S 1 := ChainComplex.le_supSubmodule _ _ 1 hmem
  have hne' {M : Submodule ℤ ((regularPathChainComplex ℤ ℤ).X 1)} {h : ltcChain ∈ M} :
      (⟨ltcChain, h⟩ : M) ≠ 0 := fun e ↦ hne (congrArg Subtype.val e)
  have hm' : (p.pathModuleMapImmersion himm ℤ 1 hm (1 : ℤ)) ⟨ltcChain, hmem⟩ =
      (p.pathModuleMapImmersion himm ℤ 1 hm (1 : ℤ)) 0 :=
    (Subtype.ext ltcChain_map_zero).trans (map_zero _).symm
  exact ⟨fun hinj ↦ hne (congrArg Subtype.val (hinj hm')),
    not_mono_of_degOne_ker (hne' (h := hc_inf))
      (Subtype.ext <| by
        dsimp only [digraphPathInfComplex]
        rw [ChainComplex.infComplex_d_coe]; exact ltcChain_d_zero)
      _ (Subtype.ext <| by
        dsimp only [DigraphMorphism.pathInfMapImmersion]
        rw [ChainComplex.infMap_f_coe]; exact ltcChain_map_zero),
    not_mono_of_degOne_ker (hne' (h := hc_sup))
      (Subtype.ext <| by
        dsimp only [digraphPathSupComplex]
        rw [ChainComplex.supComplex_d_coe]; exact ltcChain_d_zero)
      _ (Subtype.ext <| by
        dsimp only [DigraphMorphism.pathSupMapImmersion]
        rw [ChainComplex.supMap_f_coe]; exact ltcChain_map_zero)⟩

/-- Theorem 1.5 (`\label{th-main-intro-4}`): strong totally geodesic digraph functoriality. -/
theorem mainIntro4 {D : Digraph V} {D' : Digraph V'} (φ : DigraphMorphism D D') (R : Type v)
    [Ring R] (k : ℕ) (q : ℤ) (g : Multiplicative (ZMod 2)) :
    (∀ {m₀ n₁ n₂ : ℕ} {m₁ m₂ : ℕ∞} (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (hn : n₁ ≤ n₂)
      (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀), let cI := φ.pathConfMapImmersion hφ k n₁ hm₂
      let hI n {m : ℕ∞} (hm : m ≤ m₀) := φ.pathHomologyMapImmersion hφ R n hm q
      (∀ x y : digraphPathConfSpace D k n₁ m₂, digraphTupleEdist D x.1 y.1 ≤ m₀ →
        digraphTupleEdist D' (cI x).1 (cI y).1 = digraphTupleEdist D x.1 y.1) ∧
      ((digraphPathHomologyRevAction D R n₁ m₂ q g).asHom ≫ hI n₁ hm₂ =
        hI n₁ hm₂ ≫ (digraphPathHomologyRevAction D' R n₁ m₂ q g).asHom) ∧
      (digraphPathHomologyInclLeft R hn q ≫ hI n₁ hm₂ =
        hI n₂ hm₂ ≫ digraphPathHomologyInclLeft R hn q) ∧
      (digraphPathHomologyInclRight R hm₁₂ q ≫ hI n₁ hm₂ =
        hI n₁ (hm₁₂.trans hm₂) ≫ digraphPathHomologyInclRight R hm₁₂ q) ∧
      (Injective φ → Mono (φ.pathInfMapImmersion hφ R n₁ hm₂) ∧
        Mono (φ.pathSupMapImmersion hφ R n₁ hm₂))) ∧
    (∀ {n₁ n₂ : ℕ} {m₁ m₂ : ℕ∞} (hφ : φ.IsStrongTotallyGeodesicEmbedding) (hn : n₁ ≤ n₂)
      (hm : m₁ ≤ m₂), let cE := φ.pathConfMapEmbedding hφ k n₁ m₁
      let hE n m := φ.pathHomologyMapEmbedding hφ R n m q
      Injective cE ∧ (∀ x y : digraphPathConfSpace D k n₁ m₁,
        digraphTupleEdist D' (cE x).1 (cE y).1 = digraphTupleEdist D x.1 y.1) ∧
      Mono (φ.pathInfMapEmbedding hφ R n₁ m₁) ∧ Mono (φ.pathSupMapEmbedding hφ R n₁ m₁) ∧
      ((digraphPathHomologyRevAction D R n₁ m₁ q g).asHom ≫ hE n₁ m₁ =
        hE n₁ m₁ ≫ (digraphPathHomologyRevAction D' R n₁ m₁ q g).asHom) ∧
      (digraphPathHomologyInclLeft R hn q ≫ hE n₁ m₁ =
        hE n₂ m₁ ≫ digraphPathHomologyInclLeft R hn q) ∧
      (digraphPathHomologyInclRight R hm q ≫ hE n₁ m₂ =
        hE n₁ m₁ ≫ digraphPathHomologyInclRight R hm q)) :=
  ⟨fun hφ hn hm₁₂ hm₂ ↦ have hc := φ.pathConfMapImmersion_spec hφ hn hm₁₂ hm₂ (k := k)
    have hp := φ.pathChainImmersion_spec hφ R hn hm₁₂ hm₂ q g
    ⟨hc.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, fun hi ↦ (hp.2.2.2.2.2.2 hi).2⟩,
   fun {n₁ _ m₁ _} hφ hn hm ↦ have hc := φ.pathConfMapEmbedding_spec hφ k n₁ m₁
    have hp := φ.pathChainEmbedding_spec hφ R hn hm q g
    ⟨hc.1, hc.2.2.2, hp.2.1, hp.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩⟩

/-- Graph counterpart of Theorem 1.5 (Remark 1.6). -/
theorem mainIntro4_graph {G : SimpleGraph V} {G' : SimpleGraph V'} (ψ : GraphMorphism G G')
    (R : Type v) [Ring R] (k : ℕ) (q : ℤ) (g : Multiplicative (ZMod 2)) :
    (∀ {m₀ n₁ n₂ : ℕ} {m₁ m₂ : ℕ∞} (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (hn : n₁ ≤ n₂)
      (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀), let cI := ψ.pathConfMapImmersion hψ k n₁ hm₂
      let hI n {m : ℕ∞} (hm : m ≤ m₀) := ψ.pathHomologyMapImmersion hψ R n hm q
      (∀ x y : graphPathConfSpace G k n₁ m₂, graphTupleEdist G x.1 y.1 ≤ m₀ →
        graphTupleEdist G' (cI x).1 (cI y).1 = graphTupleEdist G x.1 y.1) ∧
      ((graphPathHomologyRevAction G R n₁ m₂ q g).asHom ≫ hI n₁ hm₂ =
        hI n₁ hm₂ ≫ (graphPathHomologyRevAction G' R n₁ m₂ q g).asHom) ∧
      (graphPathHomologyInclLeft R hn q ≫ hI n₁ hm₂ =
        hI n₂ hm₂ ≫ graphPathHomologyInclLeft R hn q) ∧
      (graphPathHomologyInclRight R hm₁₂ q ≫ hI n₁ hm₂ =
        hI n₁ (hm₁₂.trans hm₂) ≫ graphPathHomologyInclRight R hm₁₂ q) ∧
      (Injective ψ → Mono (ψ.pathInfMapImmersion hψ R n₁ hm₂) ∧
        Mono (ψ.pathSupMapImmersion hψ R n₁ hm₂))) ∧
    (∀ {n₁ n₂ : ℕ} {m₁ m₂ : ℕ∞} (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (hn : n₁ ≤ n₂)
      (hm : m₁ ≤ m₂), let cE := ψ.pathConfMapEmbedding hψ k n₁ m₁
      let hE n m := ψ.pathHomologyMapEmbedding hψ R n m q
      Injective cE ∧ (∀ x y : graphPathConfSpace G k n₁ m₁,
        graphTupleEdist G' (cE x).1 (cE y).1 = graphTupleEdist G x.1 y.1) ∧
      Mono (ψ.pathInfMapEmbedding hψ R n₁ m₁) ∧ Mono (ψ.pathSupMapEmbedding hψ R n₁ m₁) ∧
      ((graphPathHomologyRevAction G R n₁ m₁ q g).asHom ≫ hE n₁ m₁ =
        hE n₁ m₁ ≫ (graphPathHomologyRevAction G' R n₁ m₁ q g).asHom) ∧
      (graphPathHomologyInclLeft R hn q ≫ hE n₁ m₁ =
        hE n₂ m₁ ≫ graphPathHomologyInclLeft R hn q) ∧
      (graphPathHomologyInclRight R hm q ≫ hE n₁ m₂ =
        hE n₁ m₁ ≫ graphPathHomologyInclRight R hm q)) :=
  ⟨fun hψ hn hm₁₂ hm₂ ↦ have hc := ψ.pathConfMapImmersion_spec hψ hn hm₁₂ hm₂ (k := k)
    have hp := ψ.pathChainImmersion_spec hψ R hn hm₁₂ hm₂ q g
    ⟨hc.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, fun hi ↦ (hp.2.2.2.2.2.2 hi).2⟩,
   fun {n₁ _ m₁ _} hψ hn hm ↦ have hc := ψ.pathConfMapEmbedding_spec hψ k n₁ m₁
    have hp := ψ.pathChainEmbedding_spec hψ R hn hm q g
    ⟨hc.1, hc.2.2.2, hp.2.1, hp.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩⟩

end GeodesicChainFunctoriality

end Papers.arxiv_2504_15126
