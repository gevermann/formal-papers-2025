module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonte Deakin and Ian Shillito,
   "Bi-intuitionistic logics through the abstract algebraic logic lens", arXiv:2503.17159v1
   (DeakinShillito.tex), https://arxiv.org/abs/2503.17159.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Logic.AlgebraicLogic.BridgeInterpolation
public import PaperLib.Logic.AlgebraicLogic.BridgeCoherence
public import PaperLib.Logic.AlgebraicLogic.BridgeEDPC
public import Papers.arxiv_2503_17159.Kripke
public import Papers.arxiv_2503_17159.StrongAlg
public import Papers.arxiv_2503_17159.WeakEquiv
public import Papers.arxiv_2503_17159.BiHeytingAP

/-!
# Bridge Theorem Applications for Strong Bi-Intuitionistic Logic `sBIL` and `biHeytingClass`

This module formalizes Section 5 of Deakin and Shillito (arXiv:2503.17159),
harvesting the bridge theorems connecting `sBIL` and the variety `biHeytingClass` of bi-Heyting
algebras, all proved under standard Lean axioms:

1. **Craig interpolation, amalgamation, RCEP, and Maehara interpolation (Subsec. 5.1)**:
   - `hasCraigInterpolation_sBIL`, `hasFinitaryCraigInterpolation_sBIL`: `sBIL` has Craig
     interpolation (Corollary 5.4) via `amalgamation_biHeytingClass` and the bridge theorem
     `IsEquivAlgSemantics.hasCraigInterpolation_of_amalgamation`.
   - `sBIL_finitaryCraig_of_theoremCraig`: reduction from theorem-level Craig interpolation to
     deductive Craig interpolation via finitariness and the generalized deduction theorem.
   - `erratum_thm53_converse_counterexample`: counterexample via commutative rings
     (`commRingLogic` / `commRingClass`) to the converse of Theorem 5.3 (`Craig → AP`).
   - `hasRelativeCEP_biHeytingClass`, `hasMaeharaInterpolation_sBIL`,
     `hasFinitaryMaeharaInterpolation_sBIL`: direct filter-extension proof of the relative
     congruence extension property (`RCEP`) for `biHeytingClass`, yielding Maehara interpolation
     for `sBIL`.
2. **Failure of right uniform interpolation and coherence (Subsec. 5.2)**:
   - `hasConjunction_sBIL`, `ruiWitnessPhi`, `sBIHPrv_ruiWitnessPhi_dnIter`, `ruiCounterModel`:
     direct Kripke-semantic and `n`-bisimulation refutation showing `sBIL` fails both
     single-formula and right deductive uniform interpolation (`¬ HasSingleRightUniformInterpolation
     sBIL`, `¬ HasRightDeductiveUniformInterpolation sBIL`), from which non-coherence of
     `biHeytingClass` (`¬ IsCoherentVariety biHeytingClass`) follows via the Kowalski–Metcalfe
     bridge (`BridgeCoherence`).
3. **Failure of the deduction–detachment theorem and EDPC (Subsec. 5.3)**:
   - `biDn`, `biIntCongPrincipal_iff`: characterization of principal congruences on any
     bi-Heyting algebra via iterated dual double negation `biDn^[k] ((a ⇨ b) ⊓ (b ⇨ a))`.
   - `biHeytingVariety_hasEDPC_iff`: Taylor's criterion (Lemma 5.12) characterizing varieties of
     bi-Heyting algebras with `HasEDPC` by uniform stabilization `biDn^[n + 1] a = biDn^[n] a`.
   - `not_sBIHPrv_dnIter_succ`, `SLindenbaum.biDn_iter_ne`, `not_hasEDPC_biHeytingClass`,
     `not_hasDDT_sBIL`, `not_hasFiniteDDT_sBIL`: Theorem 5.13 showing that `biHeytingClass`
     fails EDPC and `sBIL` fails the deduction–detachment theorem.

## Source correspondence

- `DeakinShillito.tex` (`arXiv:2503.17159v1`):
  - `\label{thm:bridgecraig}` and Corollary 5.4:
    `Papers.arxiv_2503_17159.sBIL_hasCraigInterpolation_of_amalgamation_biHeytingClass`,
    `Papers.arxiv_2503_17159.hasCraigInterpolation_sBIL`,
    `Papers.arxiv_2503_17159.hasFinitaryCraigInterpolation_sBIL`,
    `Papers.arxiv_2503_17159.sBIL_finitaryCraig_of_theoremCraig`,
    `Papers.arxiv_2503_17159.erratum_thm53_converse_counterexample`.
  - `\label{thm:bridgecoherence}` and Corollary 5.8:
    `Papers.arxiv_2503_17159.hasConjunction_sBIL`,
    `Papers.arxiv_2503_17159.ruiWitnessPhi`,
    `Papers.arxiv_2503_17159.sBIHPrv_ruiWitnessPhi_dnIter`,
    `Papers.arxiv_2503_17159.ruiCounterModel`,
    `Papers.arxiv_2503_17159.not_hasSingleRightUniformInterpolation_sBIL`,
    `Papers.arxiv_2503_17159.not_hasRightDeductiveUniformInterpolation_sBIL`,
    `Papers.arxiv_2503_17159.not_isCoherentVariety_biHeytingClass`.
  - `\label{thm:bridgeedpc}`, and Theorem 5.13:
    `Papers.arxiv_2503_17159.biDn`,
    `Papers.arxiv_2503_17159.biIntCongPrincipal_iff`,
    `Papers.arxiv_2503_17159.biHeytingVariety_hasEDPC_iff`,
    `Papers.arxiv_2503_17159.not_sBIHPrv_dnIter_succ`,
    `Papers.arxiv_2503_17159.SLindenbaum.biDn_iter_ne`,
    `Papers.arxiv_2503_17159.not_hasEDPC_biHeytingClass`,
    `Papers.arxiv_2503_17159.not_hasDDT_sBIL`,
    `Papers.arxiv_2503_17159.not_hasFiniteDDT_sBIL`.

## Formalization Notes

- In `DeakinShillito.tex` (`arXiv:2503.17159v1`, Theorem 5.3,
  line 2234, and the second proof of Corollary 5.4, lines 2272–2273), the converse implication
  claiming that Craig interpolation without side premises implies
  amalgamation (`FirstOrder.Language.Amalgamation`) for arbitrary algebraizable logics is false;
  `erratum_thm53_converse_counterexample` exhibits a finitary algebraizable counterexample via
  commutative rings (`commRingLogic` and `commRingClass`).
- In Theorem 5.7 (lines 2299–2306), the informal statement of Kowalski–Metcalfe omits the
  standard side conditions that the logic is finitary and finitely algebraizable over a variety.
-/

public section

universe w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

namespace Papers.arxiv_2503_17159

/-! ### 1. Craig Interpolation, Amalgamation, RCEP, and Maehara Interpolation (Subsec. 5.1) -/

section InterpolationAndRCEP

/-- Bridge theorem specialization (`\label{thm:bridgecraig}` forward direction): amalgamation of
`biHeytingClass.{w}` implies Craig interpolation for `sBIL`. -/
theorem sBIL_hasCraigInterpolation_of_amalgamation_biHeytingClass
    (hAP : Amalgamation biHeytingClass.{w}) : HasCraigInterpolation sBIL :=
  isEquivAlgSemantics_sBIL_biHeytingClass.{w}.hasCraigInterpolation_of_amalgamation hAP

/-- Corollary 5.4 (Craig interpolation): strong bi-intuitionistic logic `sBIL` has Craig
interpolation (`HasCraigInterpolation sBIL`). -/
theorem hasCraigInterpolation_sBIL : HasCraigInterpolation sBIL :=
  sBIL_hasCraigInterpolation_of_amalgamation_biHeytingClass
    amalgamation_biHeytingClass.{0}

/-- Finitary Craig interpolation for `sBIL`. -/
theorem hasFinitaryCraigInterpolation_sBIL : HasFinitaryCraigInterpolation sBIL :=
  isFinitary_sBIL.hasFinitaryCraigInterpolation_of_hasCraigInterpolation
    hasCraigInterpolation_sBIL

private lemma sBIHPrv_dnIter_conjList_imp_of_finset {Δ : Finset BiIntFormula}
    {φ : BiIntFormula} (h : sBIHPrv (Δ : Set BiIntFormula) φ) :
    ∃ n : ℕ, sBIHPrv ∅
      ((BiIntFormula.dnIter n (BiIntFormula.conjList Δ.toList)).imp φ) := by
  have h1 : sBIHPrv (insert (BiIntFormula.conjList Δ.toList) ∅) φ := by
    rw [← sBIHPrv.conjList_union_iff, Set.empty_union]
    refine h.mono fun γ hγ ↦ ?_
    exact Finset.mem_toList.mpr hγ
  exact (sBIHPrv_insert_iff ∅ (BiIntFormula.conjList Δ.toList) φ).mp h1

private lemma varFinset_conjList_subset {X : Set ℕ} {l : List BiIntFormula}
    (hl : ∀ γ ∈ l, (γ.varFinset : Set ℕ) ⊆ X) :
    ((BiIntFormula.conjList l).varFinset : Set ℕ) ⊆ X := by
  classical
  rw [← BiIntFormula.varSet_eq_coe_varFinset, BiIntFormula.varSet_conjList]
  intro n hn
  rcases Set.mem_iUnion₂.mp hn with ⟨γ, hγ, hnγ⟩
  exact hl γ hγ (BiIntFormula.varSet_eq_coe_varFinset γ ▸ hnγ)

private lemma varFinset_dnIter_eq (n : ℕ) (φ : BiIntFormula) :
    (BiIntFormula.dnIter n φ).varFinset = φ.varFinset := by
  classical
  apply Finset.coe_injective
  rw [← BiIntFormula.varSet_eq_coe_varFinset, ← BiIntFormula.varSet_eq_coe_varFinset,
    BiIntFormula.varSet_dnIter]

/-- Direct reduction from theorem-level Craig interpolation (`⊢ α → β`) to finitary deductive
Craig interpolation for `sBIL` (the valid part of the alternative proof of Corollary 5.4). -/
theorem sBIL_finitaryCraig_of_theoremCraig
    (hthm : ∀ (X₁ X₂ : Set ℕ) (α β : BiIntFormula),
      (α.varFinset : Set ℕ) ⊆ X₁ → (β.varFinset : Set ℕ) ⊆ X₂ →
      sBIHPrv ∅ (α.imp β) →
      ∃ χ : BiIntFormula, (χ.varFinset : Set ℕ) ⊆ X₁ ∩ X₂ ∧
        sBIHPrv ∅ (α.imp χ) ∧ sBIHPrv ∅ (χ.imp β)) :
    HasFinitaryCraigInterpolation sBIL := by
  intro X₁ X₂ Γ φ hΓ hφ hent
  rcases isFinitary_sBIL hent with ⟨Δ, hΔsub, hΔφ⟩
  obtain ⟨n, hn⟩ := sBIHPrv_dnIter_conjList_imp_of_finset hΔφ
  have hαvar :
      ((BiIntFormula.dnIter n (BiIntFormula.conjList Δ.toList)).varFinset : Set ℕ) ⊆ X₁ := by
    rw [varFinset_dnIter_eq]
    exact varFinset_conjList_subset fun γ hγ ↦ hΓ γ (hΔsub (Finset.mem_toList.mp hγ))
  obtain ⟨χ, hχvar, hαχ, hχφ⟩ := hthm X₁ X₂ _ φ hαvar hφ hn
  refine ⟨{χ}, Set.finite_singleton χ, ?_, ?_, ?_⟩
  · intro π hπ
    rw [Set.mem_singleton_iff.mp hπ]
    exact hχvar
  · intro π hπ
    rw [Set.mem_singleton_iff.mp hπ, sBIL_entails_iff]
    have hconj : sBIHPrv Γ (BiIntFormula.conjList Δ.toList) :=
      sBIHPrv.conjList_iff.mpr fun γ hγ ↦ sBIHPrv.el (hΔsub (Finset.mem_toList.mp hγ))
    exact sBIHPrv.mp (sBIHPrv.dnIter n hconj) (hαχ.mono (Set.empty_subset Γ))
  · rw [sBIL_entails_iff]
    exact sBIHPrv.mp (sBIHPrv.el (Set.mem_singleton χ)) (hχφ.mono (Set.empty_subset {χ}))

/-- **Erratum 1 counterexample (`\label{thm:bridgecraig}` converse)**: there exists a finitary
sentential logic `S` with equivalent algebraic semantics `K` such that `S` has Craig
interpolation (indeed finitary Craig interpolation) while `K` fails the amalgamation property. -/
theorem erratum_thm53_converse_counterexample :
    ∃ (L : Language.{0, 0}) (S : SententialLogic L) (K : Set (Bundled.{w} L.Structure)),
      S.IsFinitary ∧ IsEquivAlgSemantics S K ∧ HasCraigInterpolation S ∧
        HasFinitaryCraigInterpolation S ∧ ¬ Amalgamation K := by
  rcases exists_isEquivAlgSemantics_craig_not_amalgamation.{w} with
    ⟨L, S, K, hfin, hK, hfc, hnAP⟩
  exact ⟨L, S, K, hfin, hK, hfc.hasCraigInterpolation, hfc, hnAP⟩

private lemma biDn_mono_aux {A : Type*} [BiheytingAlgebra A] {x y : A} (hxy : x ≤ y) :
    (￢x)ᶜ ≤ (￢y)ᶜ := by
  have h1 : ￢y ≤ ￢x := by
    rw [← top_sdiff', ← top_sdiff', sdiff_le_iff]
    exact le_sup_sdiff.trans (sup_le (hxy.trans le_sup_left) le_sup_right)
  exact compl_le_compl h1

private lemma biheyting_mem_filter_top {A : Type w} [BiheytingAlgebra A]
    (F : let _ := biIntStructureOfBiheyting A; DeductiveFilter sBIL A) :
    (⊤ : A) ∈ F := by
  let _ := biIntStructureOfBiheyting A
  have hthm : sBIL.IsTheorem BiIntFormula.top := sBIHPrv.top ∅
  exact F.realize_mem_of_isTheorem hthm (fun _ ↦ ⊤)

private lemma biheyting_mem_filter_inf {A : Type w} [BiheytingAlgebra A]
    (F : let _ := biIntStructureOfBiheyting A; DeductiveFilter sBIL A)
    {a b : A} (ha : a ∈ F) (hb : b ∈ F) : a ⊓ b ∈ F := by
  let _ := biIntStructureOfBiheyting A
  have hprv : sBIHPrv {BiIntFormula.var 0, BiIntFormula.var 1}
      ((BiIntFormula.var 0).and (BiIntFormula.var 1)) :=
    sBIHPrv.and_intro (sBIHPrv.el (Set.mem_insert _ _))
      (sBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let v : ℕ → A := fun n ↦ if n = 0 then a else b
  have hv : ∀ γ ∈ ({BiIntFormula.var 0, BiIntFormula.var 1} : Set BiIntFormula),
      γ.realize v ∈ F := by
    intro γ hγ
    rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
    · simpa [v] using ha
    · rw [Set.mem_singleton_iff.mp hγ']
      simpa [v] using hb
  exact F.closed hprv v hv

private lemma biheyting_mem_filter_dn {A : Type w} [BiheytingAlgebra A]
    (F : let _ := biIntStructureOfBiheyting A; DeductiveFilter sBIL A)
    {a : A} (ha : a ∈ F) : (￢a)ᶜ ∈ F := by
  let _ := biIntStructureOfBiheyting A
  have hprv : sBIHPrv {BiIntFormula.var 0} (BiIntFormula.var 0).dn :=
    sBIHPrv.sDN (sBIHPrv.el (Set.mem_singleton _))
  have hmem := F.closed hprv (fun _ ↦ a) fun γ hγ ↦ by
    rw [Set.mem_singleton_iff.mp hγ]
    exact ha
  simpa only [BiIntFormula.realize_dn, BiIntFormula.realize_var] using hmem

private lemma biheyting_mem_filter_of_le {A : Type w} [BiheytingAlgebra A]
    (F : let _ := biIntStructureOfBiheyting A; DeductiveFilter sBIL A)
    {a b : A} (ha : a ∈ F) (hab : a ≤ b) : b ∈ F := by
  let _ := biIntStructureOfBiheyting A
  have hprv : sBIHPrv {BiIntFormula.var 0, (BiIntFormula.var 0).imp (BiIntFormula.var 1)}
      (BiIntFormula.var 1) :=
    sBIHPrv.mp (sBIHPrv.el (Set.mem_insert _ _))
      (sBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let v : ℕ → A := fun n ↦ if n = 0 then a else b
  have htop : (a ⇨ b) = ⊤ := himp_eq_top_iff.mpr hab
  have hv : ∀ γ ∈ ({BiIntFormula.var 0,
      (BiIntFormula.var 0).imp (BiIntFormula.var 1)} : Set BiIntFormula),
      γ.realize v ∈ F := by
    intro γ hγ
    rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
    · simpa [v] using ha
    · rw [Set.mem_singleton_iff.mp hγ']
      simp only [BiIntFormula.realize_imp, BiIntFormula.realize_var, v, ite_true,
        one_ne_zero, ite_false, htop]
      exact biheyting_mem_filter_top F
  have hres := F.closed hprv v hv
  simpa [v] using hres

private lemma hasRelativeCEP_biheyting_aux (A B : Type w)
    [BiheytingAlgebra A] [BiheytingAlgebra B] :
    let _ := biIntStructureOfBiheyting A
    let _ := biIntStructureOfBiheyting B
    ∀ (f : A ↪[biIntLang] B) (θ : relCongruences biHeytingClass.{w} A),
      ∃ η : relCongruences biHeytingClass.{w} B, Congruence.comap f.toHom η.1 = θ.1 := by
  intro _ _ f θ
  let isoA := hasAlgebraizingPair_sBIL.{w}.filterOrderIsoOfVariety
    isEquationalVariety_biHeytingClass A
  let isoB := hasAlgebraizingPair_sBIL.{w}.filterOrderIsoOfVariety
    isEquationalVariety_biHeytingClass B
  let F : DeductiveFilter sBIL A := isoA.symm θ
  have hf_inf : ∀ x y : A, f (x ⊓ y) = f x ⊓ f y := fun x y ↦ f.map_fun andOp ![x, y]
  have hf_himp : ∀ x y : A, f (x ⇨ y) = f x ⇨ f y := fun x y ↦ f.map_fun impOp ![x, y]
  have hf_sdiff : ∀ x y : A, f (x \ y) = f x \ f y := fun x y ↦ f.map_fun exclOp ![x, y]
  have hf_top : f ⊤ = ⊤ := by
    have h := f.map_fun topOp default
    rwa [(funext finZeroElim : (f ∘ (default : Fin 0 → A)) = default)] at h
  have hf_bot : f ⊥ = ⊥ := by
    have h := f.map_fun botOp default
    rwa [(funext finZeroElim : (f ∘ (default : Fin 0 → A)) = default)] at h
  have hf_dn : ∀ a : A, f ((￢a)ᶜ) = (￢(f a))ᶜ := fun a ↦ by
    rw [← top_sdiff', ← himp_bot, ← top_sdiff', ← himp_bot, hf_himp, hf_bot, hf_sdiff, hf_top]
  let S_B : Set B := {b : B | ∃ a ∈ F, f a ≤ b}
  have hS_closed : ∀ {Γ : Set BiIntFormula} {φ : BiIntFormula}, sBIHPrv Γ φ →
      ∀ v : ℕ → B, (∀ γ ∈ Γ, γ.realize v ∈ S_B) → φ.realize v ∈ S_B := by
    intro Γ φ hprv v hv
    induction hprv with
    | ax hax =>
      rw [BiIntFormula.realize_biIntAxiom_eq_top hax v]
      exact ⟨⊤, biheyting_mem_filter_top F, by rw [hf_top]⟩
    | el hel => exact hv _ hel
    | mp _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₁, ha₁F, ha₁le⟩
      rcases ih₂ with ⟨a₂, ha₂F, ha₂le⟩
      refine ⟨a₂ ⊓ a₁, biheyting_mem_filter_inf F ha₂F ha₁F, ?_⟩
      rw [hf_inf]
      exact (inf_le_inf ha₂le ha₁le).trans himp_inf_le
    | sDN _ ih =>
      rcases ih with ⟨a, haF, hale⟩
      refine ⟨(￢a)ᶜ, biheyting_mem_filter_dn F haF, ?_⟩
      rw [hf_dn a, BiIntFormula.realize_dn]
      exact biDn_mono_aux hale
  let F_B : DeductiveFilter sBIL B := ⟨S_B, fun h v hv ↦ hS_closed h v hv⟩
  have hcomap_F : DeductiveFilter.comap f.toHom F_B = F := by
    ext x
    rw [DeductiveFilter.mem_comap]
    refine ⟨fun ⟨a, haF, hale⟩ ↦ ?_, fun hxF ↦ ⟨x, hxF, le_rfl⟩⟩
    have hle : a ≤ x := by
      rw [← inf_eq_left]
      apply f.injective
      rw [hf_inf]
      exact inf_eq_left.mpr hale
    exact biheyting_mem_filter_of_le F haF hle
  let η : relCongruences biHeytingClass.{w} B := isoB F_B
  refine ⟨η, ?_⟩
  have hnat := hasAlgebraizingPair_sBIL.{w}.filterOrderIsoOfSubset_comap
    isEquationalVariety_biHeytingClass.equivAlgSemantics_subset f.toHom F_B
  change isoA (DeductiveFilter.comap f.toHom F_B) =
    relCongruences.comap isEquationalVariety_biHeytingClass.equivAlgSemantics_subset f.toHom η
    at hnat
  rw [hcomap_F] at hnat
  have hη_eq : isoA F = θ := isoA.apply_symm_apply θ
  rw [hη_eq] at hnat
  exact (congrArg Subtype.val hnat).symm

/-- Relative Congruence Extension Property (`HasRelativeCEP`) for `biHeytingClass`. -/
theorem hasRelativeCEP_biHeytingClass : HasRelativeCEP biHeytingClass.{w} := by
  intro A B hA hB
  rcases A with ⟨α, strA⟩
  rcases B with ⟨β, strB⟩
  obtain ⟨instA, hstrA⟩ := mem_biHeytingClass_iff.mp hA
  obtain ⟨instB, hstrB⟩ := mem_biHeytingClass_iff.mp hB
  dsimp only at instA hstrA instB hstrB
  clear hA hB
  cases hstrA
  cases hstrB
  exact @hasRelativeCEP_biheyting_aux α β instA instB

/-- `sBIL` satisfies Maehara (deductive) interpolation (`HasMaeharaInterpolation sBIL`). -/
theorem hasMaeharaInterpolation_sBIL : HasMaeharaInterpolation sBIL :=
  IsEquivAlgSemantics.hasMaeharaInterpolation_of_amalgamation_of_hasRelativeCEP
    isEquivAlgSemantics_sBIL_biHeytingClass.{0}
    amalgamation_biHeytingClass.{0} hasRelativeCEP_biHeytingClass.{0}

/-- `sBIL` satisfies finitary Maehara interpolation (`HasFinitaryMaeharaInterpolation sBIL`). -/
theorem hasFinitaryMaeharaInterpolation_sBIL : HasFinitaryMaeharaInterpolation sBIL :=
  isFinitary_sBIL.hasFinitaryMaeharaInterpolation_of_hasMaeharaInterpolation
    hasMaeharaInterpolation_sBIL

end InterpolationAndRCEP

/-! ### 2. Right Deductive Uniform Interpolation and Coherence (Subsec. 5.2) -/

section UniformInterpolationAndCoherence

/-- `sBIL` has a conjunction connective (`andOp`) and verum constant (`topOp`). -/
theorem hasConjunction_sBIL : HasConjunction sBIL := by
  refine ⟨Functions.apply₂ andOp (.var 0) (.var 1), Term.func topOp default, ?_, fun φ ψ ↦ ?_⟩
  · have htop : (Term.func topOp default : biIntLang.Term Empty).relabel Empty.elim =
        BiIntFormula.top := by
      rw [BiIntFormula.top_def, Term.relabel]
      exact congrArg (Term.func topOp) (funext finZeroElim)
    rw [htop, sBIL_entails_iff]
    exact sBIHPrv.top ∅
  · have hconj : (Functions.apply₂ andOp (.var 0) (.var 1) :
        biIntLang.Term (Fin 2)).subst ![φ, ψ] = BiIntFormula.and φ ψ := by
      rw [BiIntFormula.and_def, Functions.apply₂, Term.subst]
      refine congrArg (Term.func andOp) (funext fun i ↦ ?_)
      fin_cases i <;> rfl
    rw [hconj, sBIL_entails_iff, sBIL_entails_iff, sBIL_entails_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact sBIHPrv.and_intro (sBIHPrv.el (Set.mem_insert _ _))
        (sBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · exact sBIHPrv.and_elim_left (sBIHPrv.el (Set.mem_singleton _))
    · exact sBIHPrv.and_elim_right (sBIHPrv.el (Set.mem_singleton _))

/-- Witness formula `(q → p) ∧ ((p → ¬~p) ∧ (p → r))` (with `p = var 0`, `q = var 1`, `r = var 2`)
used to refute right uniform interpolation for `sBIL`. -/
@[expose] def ruiWitnessPhi : BiIntFormula :=
  ((BiIntFormula.var 1).imp (BiIntFormula.var 0)).and
    (((BiIntFormula.var 0).imp (BiIntFormula.var 0).dn).and
      ((BiIntFormula.var 0).imp (BiIntFormula.var 2)))

/-- Definitional equality for `ruiWitnessPhi`. -/
theorem ruiWitnessPhi_def :
    ruiWitnessPhi =
      ((BiIntFormula.var 1).imp (BiIntFormula.var 0)).and
        (((BiIntFormula.var 0).imp (BiIntFormula.var 0).dn).and
          ((BiIntFormula.var 0).imp (BiIntFormula.var 2))) := rfl

private lemma glob_forces_var0_of_zigzagIter {M : KripkeModel.{0}}
    (hM : ∀ w : M.World, M.forces w ruiWitnessPhi) :
    ∀ (k : ℕ) (u v : M.World),
      M.forces u (BiIntFormula.var 0) → M.zigzagIter k u v →
        M.forces v (BiIntFormula.var 0) := by
  intro k
  induction k with
  | zero =>
    intro u v hu huv
    rw [KripkeModel.zigzagIter_zero] at huv
    subst huv
    exact hu
  | succ k ih =>
    intro u v hu huv
    rcases (KripkeModel.zigzagIter_succ M k u v).mp huv with ⟨x, ⟨z, huz, hxz⟩, hxv⟩
    have hdn : M.forces u ((BiIntFormula.var 0).dn) := by
      have hphi := hM u
      rw [ruiWitnessPhi_def, KripkeModel.forces_and, KripkeModel.forces_and,
        KripkeModel.forces_imp] at hphi
      exact hphi.2.1 u le_rfl hu
    rw [KripkeModel.forces_dn] at hdn
    exact ih x v (hdn z x huz hxz) hxv

/-- For every `n : ℕ`, `{ruiWitnessPhi} ⊢_{sBIL} (var 1) → (¬~)^n (var 2)`. -/
theorem sBIHPrv_ruiWitnessPhi_dnIter (n : ℕ) :
    sBIHPrv {ruiWitnessPhi}
      ((BiIntFormula.var 1).imp (BiIntFormula.dnIter n (BiIntFormula.var 2))) := by
  rw [sBIHPrv_iff_globConseq.{0}]
  intro M hM w
  have hMg : ∀ u : M.World, M.forces u ruiWitnessPhi := fun u ↦ hM u ruiWitnessPhi rfl
  rw [KripkeModel.forces_imp]
  intro v _ hv1
  have hv0 : M.forces v (BiIntFormula.var 0) := by
    have hphi := hMg v
    rw [ruiWitnessPhi_def, KripkeModel.forces_and, KripkeModel.forces_imp] at hphi
    exact hphi.1 v le_rfl hv1
  rw [KripkeModel.forces_dnIter_iff]
  intro u hvu
  have hu0 : M.forces u (BiIntFormula.var 0) := glob_forces_var0_of_zigzagIter hMg n v u hv0 hvu
  have hphi := hMg u
  rw [ruiWitnessPhi_def, KripkeModel.forces_and, KripkeModel.forces_and,
    KripkeModel.forces_imp] at hphi
  exact hphi.2.2 u le_rfl hu0

/-- Persistence of the valuation of `ruiCounterModel m` under the `LadderWorld m` preorder. -/
theorem ruiVal_mono (m p : ℕ) {u v : LadderWorld m} (hle : u ≤ v)
    (hu : u ∈ if p = 1 then {w : LadderWorld m | w.toFin.val ≤ 1}
      else if p = 2 then {w : LadderWorld m | w.toFin.val < 2 * m + 2} else ∅) :
    v ∈ if p = 1 then {w : LadderWorld m | w.toFin.val ≤ 1}
      else if p = 2 then {w : LadderWorld m | w.toFin.val < 2 * m + 2} else ∅ := by
  by_cases hp1 : p = 1
  · subst hp1
    simp only [↓reduceIte, Set.mem_ofPred_eq] at hu ⊢
    rcases LadderWorld.le_iff.mp hle with rfl | ⟨_, huv⟩
    · exact hu
    · omega
  · by_cases hp2 : p = 2
    · subst hp2
      simp only [hp1, ↓reduceIte, Set.mem_ofPred_eq] at hu ⊢
      exact (ladderVal_mono m 1 hle (Or.inr hu)).resolve_left (by decide)
    · simp only [hp1, hp2, ↓reduceIte] at hu
      exact False.elim hu

/-- Countermodel `ruiCounterModel m` on `LadderWorld m` (`Fin (2 * m + 3)`) refuting
`(var 1) → (¬~)^(m + 1) (var 2)` while remaining `m`-bisimilar on `0`-free formulas to submodels
globally forcing `ruiWitnessPhi`. -/
@[expose] def ruiCounterModel (m : ℕ) : KripkeModel.{0} where
  World := LadderWorld m
  val p := ⟨if p = 1 then {w : LadderWorld m | w.toFin.val ≤ 1}
    else if p = 2 then {w : LadderWorld m | w.toFin.val < 2 * m + 2} else ∅,
    fun _ _ hle hu ↦ ruiVal_mono m p hle hu⟩

/-- Definitional equality for `ruiCounterModel`. -/
theorem ruiCounterModel_def (m : ℕ) :
    ruiCounterModel m =
      KripkeModel.mkOfMono (World := LadderWorld m)
        (fun p ↦ if p = 1 then {w : LadderWorld m | w.toFin.val ≤ 1}
          else if p = 2 then {w : LadderWorld m | w.toFin.val < 2 * m + 2} else ∅)
        (ruiVal_mono m) := rfl

@[simp, grind =] theorem mem_ruiCounterModel_val (m p : ℕ) (w : (ruiCounterModel m).World) :
    w ∈ (ruiCounterModel m).val p ↔
      (p = 1 ∧ w.toFin.val ≤ 1) ∨ (p = 2 ∧ w.toFin.val < 2 * m + 2) := by
  let u : LadderWorld m := w
  change u ∈ (if p = 1 then {w : LadderWorld m | w.toFin.val ≤ 1}
    else if p = 2 then {w : LadderWorld m | w.toFin.val < 2 * m + 2} else ∅) ↔
      (p = 1 ∧ u.toFin.val ≤ 1) ∨ (p = 2 ∧ u.toFin.val < 2 * m + 2)
  rcases eq_or_ne p 1 with rfl | hp1
  · simp only [↓reduceIte, Set.mem_ofPred_eq, true_and]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨h12, _⟩ ↦ False.elim (by cases h12)⟩
  · rcases eq_or_ne p 2 with rfl | hp2
    · simp only [hp1, ↓reduceIte, Set.mem_ofPred_eq, false_and, false_or, true_and]
    · simp only [hp1, hp2, ↓reduceIte, Set.mem_empty_iff_false, false_and, or_self]

private def ruiCounterWithTop0 (m : ℕ) : KripkeModel.{0} where
  World := LadderWorld m
  val p := ⟨if p = 0 then Set.univ
    else {w : LadderWorld m | w ∈ (ruiCounterModel m).val p},
    fun _ _ hle hu ↦ by
      by_cases hp0 : p = 0
      · subst hp0; simp
      · simp only [hp0, ↓reduceIte] at hu ⊢
        exact ((ruiCounterModel m).val p).upper hle hu⟩

private lemma mem_ruiCounterWithTop0_val (m p : ℕ) (w : (ruiCounterWithTop0 m).World) :
    w ∈ (ruiCounterWithTop0 m).val p ↔
      p = 0 ∨ (p = 1 ∧ w.toFin.val ≤ 1) ∨ (p = 2 ∧ w.toFin.val < 2 * m + 2) := by
  let v : LadderWorld m := w
  let u : (ruiCounterModel m).World := w
  change v ∈ (if p = 0 then Set.univ
    else {w : LadderWorld m | w ∈ (ruiCounterModel m).val p}) ↔ _
  by_cases hp0 : p = 0
  · subst hp0; exact iff_of_true (Set.mem_univ v) (Or.inl rfl)
  · simp only [hp0, ↓reduceIte, Set.mem_ofPred_eq, false_or]
    exact mem_ruiCounterModel_val m p u

private def ruiLeftSubmodel (m : ℕ) : KripkeModel.{0} where
  World := {w : LadderWorld m // w.toFin.val < 2 * m + 2}
  val p := ⟨if p = 0 then Set.univ
    else if p = 1 then {w | w.1.toFin.val ≤ 1}
    else if p = 2 then Set.univ else ∅,
    fun _ _ hle hu ↦ by
      by_cases hp0 : p = 0
      · subst hp0; simp
      · by_cases hp1 : p = 1
        · subst hp1
          simp only [hp0, ↓reduceIte, Set.mem_ofPred_eq] at hu ⊢
          have hle' : _ ≤ _ := hle
          rcases LadderWorld.le_iff.mp hle' with h_eq | ⟨_, huv⟩
          · rw [← h_eq]; exact hu
          · omega
        · by_cases hp2 : p = 2
          · subst hp2; simp
          · simp [hp0, hp1, hp2] at hu⟩

private lemma mem_ruiLeftSubmodel_val (m p : ℕ) (w : (ruiLeftSubmodel m).World) :
    w ∈ (ruiLeftSubmodel m).val p ↔ p = 0 ∨ (p = 1 ∧ w.1.toFin.val ≤ 1) ∨ p = 2 := by
  change w ∈ (if p = 0 then Set.univ
    else if p = 1 then {w | w.1.toFin.val ≤ 1}
    else if p = 2 then Set.univ else ∅) ↔ _
  by_cases hp0 : p = 0 <;> by_cases hp1 : p = 1 <;> by_cases hp2 : p = 2 <;>
    simp [hp0, hp1, hp2]

private def ruiRightSubmodel (m : ℕ) : KripkeModel.{0} where
  World := {w : LadderWorld m // 2 ≤ w.toFin.val}
  val p := ⟨if p = 2 then {w | w.1.toFin.val < 2 * m + 2} else ∅,
    fun _ _ hle hu ↦ by
      by_cases hp2 : p = 2
      · subst hp2
        simp only [↓reduceIte, Set.mem_ofPred_eq] at hu ⊢
        exact (ladderVal_mono m 1 hle (Or.inr hu)).resolve_left (by decide)
      · simp [hp2] at hu⟩

private lemma mem_ruiRightSubmodel_val (m p : ℕ) (w : (ruiRightSubmodel m).World) :
    w ∈ (ruiRightSubmodel m).val p ↔ p = 2 ∧ w.1.toFin.val < 2 * m + 2 := by
  change w ∈ (if p = 2 then {w | w.1.toFin.val < 2 * m + 2} else ∅) ↔ _
  by_cases hp2 : p = 2 <;> simp [hp2]

private lemma ruiLeftSubmodel_forces_phi (m : ℕ) (w : (ruiLeftSubmodel m).World) :
    (ruiLeftSubmodel m).forces w ruiWitnessPhi := by
  rw [ruiWitnessPhi_def, KripkeModel.forces_and, KripkeModel.forces_and,
    KripkeModel.forces_imp, KripkeModel.forces_imp, KripkeModel.forces_imp]
  refine ⟨fun v _ _ ↦ ?_, fun v _ _ ↦ ?_, fun v _ _ ↦ ?_⟩
  · rw [KripkeModel.forces_var, mem_ruiLeftSubmodel_val]; exact Or.inl rfl
  · rw [KripkeModel.forces_dn]
    intro u _ _ _
    rw [KripkeModel.forces_var, mem_ruiLeftSubmodel_val]; exact Or.inl rfl
  · rw [KripkeModel.forces_var, mem_ruiLeftSubmodel_val]; exact Or.inr (Or.inr rfl)

private lemma ruiRightSubmodel_forces_phi (m : ℕ) (w : (ruiRightSubmodel m).World) :
    (ruiRightSubmodel m).forces w ruiWitnessPhi := by
  rw [ruiWitnessPhi_def, KripkeModel.forces_and, KripkeModel.forces_and,
    KripkeModel.forces_imp, KripkeModel.forces_imp, KripkeModel.forces_imp]
  refine ⟨fun v _ hv1 ↦ ?_, fun v _ hv0 ↦ ?_, fun v _ hv0 ↦ ?_⟩
  · rw [KripkeModel.forces_var, mem_ruiRightSubmodel_val] at hv1; omega
  · rw [KripkeModel.forces_var, mem_ruiRightSubmodel_val] at hv0; omega
  · rw [KripkeModel.forces_var, mem_ruiRightSubmodel_val] at hv0; omega

private lemma ruiStep_val_diff {m : ℕ} {u v : LadderWorld m}
    (h : u ≤ v ∨ v ≤ u) : v.toFin.val ≤ u.toFin.val + 1 ∧ u.toFin.val ≤ v.toFin.val + 1 := by
  rcases h with huv | hvu
  · rcases LadderWorld.le_iff.mp huv with rfl | ⟨_, h'⟩ <;> omega
  · rcases LadderWorld.le_iff.mp hvu with rfl | ⟨_, h'⟩ <;> omega

private def ruiLeftCast {m : ℕ} (w : (ruiLeftSubmodel m).World) :
    (ruiCounterWithTop0 m).World := w.1

private def ruiRightCast {m : ℕ} (w : (ruiRightSubmodel m).World) :
    (ruiCounterModel m).World := w.1

private lemma ruiLeftSubmodel_nbisim (m k : ℕ) :
    ∀ (w : (ruiLeftSubmodel m).World),
      w.1.toFin.val + k < 2 * m + 2 →
      (ruiLeftSubmodel m).NBisim (ruiCounterWithTop0 m) k w (ruiLeftCast w) := by
  induction k with
  | zero =>
    intro w _ p
    rw [mem_ruiLeftSubmodel_val, mem_ruiCounterWithTop0_val]
    have hw : w.1.toFin.val < 2 * m + 2 := w.2
    rcases eq_or_ne p 2 with rfl | hp2
    · simp [ruiLeftCast, hw]
    · simp [ruiLeftCast, hp2]
  | succ k ih =>
    intro w hwk
    refine ⟨fun p ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_ruiLeftSubmodel_val, mem_ruiCounterWithTop0_val]
      have hw : w.1.toFin.val < 2 * m + 2 := w.2
      rcases eq_or_ne p 2 with rfl | hp2
      · simp [ruiLeftCast, hw]
      · simp [ruiLeftCast, hp2]
    · intro v₁ hv₁
      have hstep := (ruiStep_val_diff (Or.inr hv₁)).1
      exact ⟨ruiLeftCast v₁, hv₁, ih v₁ (by omega)⟩
    · intro v₁ hv₁
      have hstep := (ruiStep_val_diff (Or.inl hv₁)).1
      exact ⟨ruiLeftCast v₁, hv₁, ih v₁ (by omega)⟩
    · intro v₂ hv₂
      have hstep := (ruiStep_val_diff (Or.inr hv₂)).1
      dsimp [ruiLeftCast] at hstep
      have hv₂_lt : v₂.toFin.val < 2 * m + 2 := by omega
      have hk_lt : v₂.toFin.val + k < 2 * m + 2 := by omega
      exact ⟨⟨v₂, hv₂_lt⟩, hv₂, ih ⟨v₂, hv₂_lt⟩ hk_lt⟩
    · intro v₂ hv₂
      have hstep := (ruiStep_val_diff (Or.inl hv₂)).1
      dsimp [ruiLeftCast] at hstep
      have hv₂_lt : v₂.toFin.val < 2 * m + 2 := by omega
      have hk_lt : v₂.toFin.val + k < 2 * m + 2 := by omega
      exact ⟨⟨v₂, hv₂_lt⟩, hv₂, ih ⟨v₂, hv₂_lt⟩ hk_lt⟩

private lemma ruiRightSubmodel_nbisim (m k : ℕ) :
    ∀ (w : (ruiRightSubmodel m).World),
      2 + k ≤ w.1.toFin.val →
      (ruiRightSubmodel m).NBisim (ruiCounterModel m) k w (ruiRightCast w) := by
  induction k with
  | zero =>
    intro w _ p
    rw [mem_ruiRightSubmodel_val, mem_ruiCounterModel_val]
    have hw : 2 ≤ w.1.toFin.val := w.2
    rcases eq_or_ne p 1 with rfl | hp1
    · simp [ruiRightCast]; omega
    · simp [ruiRightCast, hp1]
  | succ k ih =>
    intro w hwk
    refine ⟨fun p ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_ruiRightSubmodel_val, mem_ruiCounterModel_val]
      have hw : 2 ≤ w.1.toFin.val := w.2
      rcases eq_or_ne p 1 with rfl | hp1
      · simp [ruiRightCast]; omega
      · simp [ruiRightCast, hp1]
    · intro v₁ hv₁
      have hstep := (ruiStep_val_diff (Or.inr hv₁)).2
      exact ⟨ruiRightCast v₁, hv₁, ih v₁ (by omega)⟩
    · intro v₁ hv₁
      have hstep := (ruiStep_val_diff (Or.inl hv₁)).2
      exact ⟨ruiRightCast v₁, hv₁, ih v₁ (by omega)⟩
    · intro v₂ hv₂
      have hstep := (ruiStep_val_diff (Or.inr hv₂)).2
      dsimp [ruiRightCast] at hstep
      have hv₂_ge : 2 ≤ v₂.toFin.val := by omega
      have hk_ge : 2 + k ≤ v₂.toFin.val := by omega
      exact ⟨⟨v₂, hv₂_ge⟩, hv₂, ih ⟨v₂, hv₂_ge⟩ hk_ge⟩
    · intro v₂ hv₂
      have hstep := (ruiStep_val_diff (Or.inl hv₂)).2
      dsimp [ruiRightCast] at hstep
      have hv₂_ge : 2 ≤ v₂.toFin.val := by omega
      have hk_ge : 2 + k ≤ v₂.toFin.val := by omega
      exact ⟨⟨v₂, hv₂_ge⟩, hv₂, ih ⟨v₂, hv₂_ge⟩ hk_ge⟩

private lemma ruiCounterModel_forces_of_zero_notMem {χ : BiIntFormula}
    (hχ0 : 0 ∉ χ.varFinset) (hphi_χ : sBIHPrv {ruiWitnessPhi} χ)
    (w : (ruiCounterModel χ.biDepth).World) :
    (ruiCounterModel χ.biDepth).forces w χ := by
  let m := χ.biDepth
  change (ruiCounterModel m).forces w χ
  by_cases hleft : w.toFin.val + m < 2 * m + 2
  · have hw_lt : w.toFin.val < 2 * m + 2 := by omega
    let wL : (ruiLeftSubmodel m).World := ⟨w, hw_lt⟩
    have hL : (ruiLeftSubmodel m).forces wL χ :=
      hphi_χ.globConseq.{0} (ruiLeftSubmodel m)
        (fun u _ hmem ↦ (Set.mem_singleton_iff.mp hmem) ▸ ruiLeftSubmodel_forces_phi m u) wL
    have hbisim := ruiLeftSubmodel_nbisim m m wL hleft
    have htop0 : (ruiCounterWithTop0 m).forces w χ :=
      (hbisim.forces_iff le_rfl).mp hL
    let V₁ : ℕ → UpperSet (LadderWorld m) := (ruiCounterWithTop0 m).val
    let V₂ : ℕ → UpperSet (LadderWorld m) := (ruiCounterModel m).val
    have hcongr : ∀ p ∈ χ.varSet, V₁ p = V₂ p := by
      intro p hp
      have hp0 : p ≠ 0 := by
        rintro rfl
        rw [BiIntFormula.varSet_eq_coe_varFinset] at hp
        exact hχ0 (Finset.mem_coe.mp hp)
      apply SetLike.ext
      intro u
      let u1 : (ruiCounterWithTop0 m).World := u
      let u2 : (ruiCounterModel m).World := u
      change u1 ∈ (ruiCounterWithTop0 m).val p ↔ u2 ∈ (ruiCounterModel m).val p
      rw [mem_ruiCounterWithTop0_val, mem_ruiCounterModel_val]
      simp [hp0, u1, u2]
    exact (KripkeModel.forces_congr (W := LadderWorld m) (V₁ := V₁) (V₂ := V₂) hcongr).mp htop0
  · have hright : 2 + m ≤ w.toFin.val := by omega
    have hw_ge : 2 ≤ w.toFin.val := by omega
    let wR : (ruiRightSubmodel m).World := ⟨w, hw_ge⟩
    have hR : (ruiRightSubmodel m).forces wR χ :=
      hphi_χ.globConseq.{0} (ruiRightSubmodel m)
        (fun u _ hmem ↦ (Set.mem_singleton_iff.mp hmem) ▸ ruiRightSubmodel_forces_phi m u) wR
    have hbisim := ruiRightSubmodel_nbisim m m wR hright
    exact (hbisim.forces_iff le_rfl).mp hR

private lemma ruiCounterModel_zigzag_two_mul {m j : ℕ} (hj : j < m + 1) :
    (ruiCounterModel m).zigzag (⟨⟨2 * j, by omega⟩⟩ : (ruiCounterModel m).World)
      (⟨⟨2 * (j + 1), by omega⟩⟩ : (ruiCounterModel m).World) := by
  let u : (ruiCounterModel m).World := ⟨⟨2 * j, by omega⟩⟩
  let v : (ruiCounterModel m).World := ⟨⟨2 * j + 1, by omega⟩⟩
  let w : (ruiCounterModel m).World := ⟨⟨2 * (j + 1), by omega⟩⟩
  refine ⟨v, ?_, ?_⟩
  · exact Or.inr ⟨by simp, Or.inl (by simp [v])⟩
  · exact Or.inr ⟨by simp, Or.inr (by simp [v]; omega)⟩

private lemma ruiCounterModel_zigzagIter_two_mul (m k : ℕ) (hk : k ≤ m + 1) :
    (ruiCounterModel m).zigzagIter k (⟨⟨0, by omega⟩⟩ : (ruiCounterModel m).World)
      (⟨⟨2 * k, by omega⟩⟩ : (ruiCounterModel m).World) := by
  induction k with
  | zero => exact KripkeModel.zigzagIter.refl _ _ _
  | succ k ih =>
    exact (ih (Nat.le_of_succ_le hk)).snoc (ruiCounterModel_zigzag_two_mul hk)

private lemma ruiCounterModel_not_forces_dnIter (m : ℕ) :
    ¬ (ruiCounterModel m).forces (⟨⟨0, by omega⟩⟩ : (ruiCounterModel m).World)
      ((BiIntFormula.var 1).imp (BiIntFormula.dnIter (m + 1) (BiIntFormula.var 2))) := by
  let w₀ : (ruiCounterModel m).World := ⟨⟨0, by omega⟩⟩
  let wEnd : (ruiCounterModel m).World := ⟨⟨2 * (m + 1), by omega⟩⟩
  change ¬ (ruiCounterModel m).forces w₀ _
  intro h
  rw [KripkeModel.forces_imp] at h
  have h1 : (ruiCounterModel m).forces w₀ (BiIntFormula.var 1) := by
    rw [KripkeModel.forces_var, mem_ruiCounterModel_val]
    exact Or.inl ⟨rfl, by simp [w₀]⟩
  have hdn := h w₀ le_rfl h1
  rw [KripkeModel.forces_dnIter_iff] at hdn
  have hlast := hdn wEnd (ruiCounterModel_zigzagIter_two_mul m (m + 1) le_rfl)
  rw [KripkeModel.forces_var, mem_ruiCounterModel_val] at hlast
  dsimp [wEnd] at hlast
  omega

/-- `sBIL` fails single-formula right uniform interpolation
(`¬ HasSingleRightUniformInterpolation sBIL`). -/
theorem not_hasSingleRightUniformInterpolation_sBIL :
    ¬ HasSingleRightUniformInterpolation sBIL := by
  intro hSRUI
  rcases hSRUI ruiWitnessPhi 0 with ⟨χ, hχ0, hphi_χ, hχent⟩
  let m := BiIntFormula.biDepth χ
  let ψ : BiIntFormula :=
    (BiIntFormula.var 1).imp (BiIntFormula.dnIter (m + 1) (BiIntFormula.var 2))
  have hψ0 : 0 ∉ ψ.varFinset := by
    classical
    rw [← SetLike.mem_coe, ← BiIntFormula.varSet_eq_coe_varFinset]
    simp [ψ]
  have hχψ : sBIHPrv {χ} ψ :=
    (sBIL_entails_iff _ _).mp (hχent ψ hψ0 (sBIHPrv_ruiWitnessPhi_dnIter (m + 1)))
  have hMχ : ∀ w : (ruiCounterModel m).World, (ruiCounterModel m).forces w χ :=
    ruiCounterModel_forces_of_zero_notMem hχ0 ((sBIL_entails_iff _ _).mp hphi_χ)
  let w₀ : (ruiCounterModel m).World := ⟨⟨0, by omega⟩⟩
  have hMψ : (ruiCounterModel m).forces w₀ ψ :=
    hχψ.globConseq.{0} (ruiCounterModel m)
      (fun w _ hmem ↦ (Set.mem_singleton_iff.mp hmem) ▸ hMχ w) w₀
  exact ruiCounterModel_not_forces_dnIter m hMψ

/-- Corollary 5.8 (logic side): `sBIL` fails right deductive uniform interpolation
(`¬ HasRightDeductiveUniformInterpolation sBIL`). -/
theorem not_hasRightDeductiveUniformInterpolation_sBIL :
    ¬ HasRightDeductiveUniformInterpolation sBIL :=
  fun hRUI ↦
    not_hasSingleRightUniformInterpolation_sBIL
      (hRUI.hasSingleRightUniformInterpolation hasConjunction_sBIL)

/-- Corollary 5.8 (algebraic side): the variety `biHeytingClass.{w}` of bi-Heyting algebras is
not coherent (`¬ IsCoherentVariety biHeytingClass.{w}`). -/
theorem not_isCoherentVariety_biHeytingClass :
    ¬ IsCoherentVariety biHeytingClass.{w} := by
  intro hcoh
  have hRUI : HasRightDeductiveUniformInterpolation sBIL :=
    (isEquationalVariety_biHeytingClass.hasRightDeductiveUniformInterpolation_iff_zero
      isFinitary_sBIL isFinitelyAlgebraizableWrt_sBIL_biHeytingClass.{w}).mpr
      ⟨hcoh, hasMaeharaInterpolation_sBIL⟩
  exact not_hasRightDeductiveUniformInterpolation_sBIL hRUI

end UniformInterpolationAndCoherence

/-! ### 3. Deduction–Detachment Theorem and EDPC (Subsec. 5.3) -/

section DDTAndEDPC

/-- The dual double-negation operation `biDn x := (￢x)ᶜ` on a bi-Heyting algebra. -/
@[expose] def biDn {A : Type*} [BiheytingAlgebra A] (x : A) : A := (￢x)ᶜ

/-- Definitional equality for `biDn`. -/
theorem biDn_def {A : Type*} [BiheytingAlgebra A] (x : A) : biDn x = (￢x)ᶜ := rfl

/-- Monotonicity of `biDn`: `x ≤ y → biDn x ≤ biDn y`. -/
theorem biDn_mono {A : Type*} [BiheytingAlgebra A] {x y : A} (hxy : x ≤ y) :
    biDn x ≤ biDn y :=
  biDn_mono_aux hxy

/-- Contracting property of `biDn`: `biDn x ≤ x` in any bi-Heyting algebra. -/
theorem biDn_le {A : Type*} [BiheytingAlgebra A] (x : A) : biDn x ≤ x := by
  have htop : (⊤ : A) ≤ x ⊔ ￢x := by rw [← top_sdiff']; exact le_sup_sdiff
  have h1 : (￢x)ᶜ ⊓ ⊤ ≤ (￢x)ᶜ ⊓ (x ⊔ ￢x) := inf_le_inf_left (￢x)ᶜ htop
  rw [inf_top_eq, inf_sup_left, inf_comm (￢x)ᶜ (￢x), inf_compl_eq_bot, sup_bot_eq] at h1
  exact h1.trans inf_le_right

/-- `biDn ⊤ = ⊤` in any bi-Heyting algebra. -/
@[simp] theorem biDn_top {A : Type*} [BiheytingAlgebra A] : biDn (⊤ : A) = ⊤ := by
  rw [biDn_def, hnot_top, compl_bot]

/-- Co-negation distributes over binary infima as a join: `￢(a ⊓ b) = ￢a ⊔ ￢b`. -/
theorem hnot_inf {A : Type*} [BiheytingAlgebra A] (a b : A) :
    ￢(a ⊓ b) = ￢a ⊔ ￢b := by
  have ha_top : (⊤ : A) ≤ a ⊔ ￢a := by rw [← top_sdiff']; exact le_sup_sdiff
  have hb_top : (⊤ : A) ≤ b ⊔ ￢b := by rw [← top_sdiff']; exact le_sup_sdiff
  have hab_top : (⊤ : A) ≤ (a ⊓ b) ⊔ (⊤ \ (a ⊓ b)) := le_sup_sdiff
  refine le_antisymm ?_ ?_
  · rw [← top_sdiff', sdiff_le_iff]
    have ha : (⊤ : A) ≤ a ⊔ (￢a ⊔ ￢b) := ha_top.trans (sup_le_sup_left le_sup_left a)
    have hb : (⊤ : A) ≤ b ⊔ (￢a ⊔ ￢b) := hb_top.trans (sup_le_sup_left le_sup_right b)
    have hab : (⊤ : A) ≤ (a ⊔ (￢a ⊔ ￢b)) ⊓ (b ⊔ (￢a ⊔ ￢b)) := le_inf ha hb
    rwa [← sup_inf_right] at hab
  · refine sup_le ?_ ?_
    · rw [← top_sdiff', ← top_sdiff', sdiff_le_iff]
      exact hab_top.trans (sup_le_sup_right inf_le_left _)
    · rw [← top_sdiff', ← top_sdiff', sdiff_le_iff]
      exact hab_top.trans (sup_le_sup_right inf_le_right _)

/-- `biDn` distributes over binary infima: `biDn (a ⊓ b) = biDn a ⊓ biDn b`. -/
@[simp] theorem biDn_inf {A : Type*} [BiheytingAlgebra A] (a b : A) :
    biDn (a ⊓ b) = biDn a ⊓ biDn b := by
  rw [biDn_def, hnot_inf, compl_sup, biDn_def, biDn_def]

/-- Monotonicity of iterated `biDn^[k]`. -/
theorem biDn_iter_mono {A : Type*} [BiheytingAlgebra A] (k : ℕ) {x y : A} (hxy : x ≤ y) :
    biDn^[k] x ≤ biDn^[k] y := by
  induction k with
  | zero => exact hxy
  | succ _ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact biDn_mono ih

/-- Iterated `biDn^[k] ⊤ = ⊤`. -/
@[simp] theorem biDn_iter_top {A : Type*} [BiheytingAlgebra A] (k : ℕ) :
    biDn^[k] (⊤ : A) = ⊤ := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [Function.iterate_succ_apply', ih]

/-- Antitonicity of `biDn^[k] x` in the iteration count `k`. -/
theorem biDn_iter_antitone {A : Type*} [BiheytingAlgebra A] {k m : ℕ} (hkm : k ≤ m) (x : A) :
    biDn^[m] x ≤ biDn^[k] x := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkm
    exact le_rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact le_rfl
    · rw [Function.iterate_succ_apply']
      exact (biDn_le (biDn^[m] x)).trans (ih (Nat.lt_succ_iff.mp hlt))

private lemma himp_trans_le {A : Type*} [BiheytingAlgebra A] (x y z : A) :
    (x ⇨ y) ⊓ (y ⇨ z) ≤ x ⇨ z := by
  rw [le_himp_iff]
  have h1 : (x ⇨ y) ⊓ (y ⇨ z) ⊓ x ≤ y ⊓ (y ⇨ z) := by
    refine le_inf ?_ (inf_le_left.trans inf_le_right)
    exact (inf_le_inf_right x inf_le_left).trans himp_inf_le
  exact h1.trans (inf_comm y _ ▸ himp_inf_le)

private lemma himp_and_mono_le {A : Type*} [BiheytingAlgebra A] (x₀ y₀ x₁ y₁ : A) :
    (x₀ ⇨ y₀) ⊓ (x₁ ⇨ y₁) ≤ (x₀ ⊓ x₁) ⇨ (y₀ ⊓ y₁) := by
  rw [le_himp_iff]
  refine le_inf ?_ ?_
  · have h1 : (x₀ ⇨ y₀) ⊓ (x₁ ⇨ y₁) ⊓ (x₀ ⊓ x₁) ≤ (x₀ ⇨ y₀) ⊓ x₀ :=
      le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
    exact h1.trans himp_inf_le
  · have h2 : (x₀ ⇨ y₀) ⊓ (x₁ ⇨ y₁) ⊓ (x₀ ⊓ x₁) ≤ (x₁ ⇨ y₁) ⊓ x₁ :=
      le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
    exact h2.trans himp_inf_le

private lemma himp_or_mono_le {A : Type*} [BiheytingAlgebra A] (x₀ y₀ x₁ y₁ : A) :
    (x₀ ⇨ y₀) ⊓ (x₁ ⇨ y₁) ≤ (x₀ ⊔ x₁) ⇨ (y₀ ⊔ y₁) := by
  rw [le_himp_iff, inf_sup_left]
  refine sup_le ?_ ?_
  · have h1 : (x₀ ⇨ y₀) ⊓ (x₁ ⇨ y₁) ⊓ x₀ ≤ (x₀ ⇨ y₀) ⊓ x₀ :=
      inf_le_inf_right x₀ inf_le_left
    exact (h1.trans himp_inf_le).trans le_sup_left
  · have h2 : (x₀ ⇨ y₀) ⊓ (x₁ ⇨ y₁) ⊓ x₁ ≤ (x₁ ⇨ y₁) ⊓ x₁ :=
      inf_le_inf_right x₁ inf_le_right
    exact (h2.trans himp_inf_le).trans le_sup_right

private lemma himp_himp_mono_le {A : Type*} [BiheytingAlgebra A] (x₀ y₀ x₁ y₁ : A) :
    ((x₀ ⇨ y₀) ⊓ (y₀ ⇨ x₀)) ⊓ ((x₁ ⇨ y₁) ⊓ (y₁ ⇨ x₁)) ≤ (x₀ ⇨ x₁) ⇨ (y₀ ⇨ y₁) := by
  rw [le_himp_iff, le_himp_iff]
  have hxy : (((x₀ ⇨ y₀) ⊓ (y₀ ⇨ x₀)) ⊓ ((x₁ ⇨ y₁) ⊓ (y₁ ⇨ x₁)) ⊓ (x₀ ⇨ x₁)) ⊓ y₀ ≤ x₁ := by
    have hyx : (((x₀ ⇨ y₀) ⊓ (y₀ ⇨ x₀)) ⊓ ((x₁ ⇨ y₁) ⊓ (y₁ ⇨ x₁)) ⊓ (x₀ ⇨ x₁)) ⊓ y₀ ≤ x₀ := by
      have h1 : (((x₀ ⇨ y₀) ⊓ (y₀ ⇨ x₀)) ⊓ ((x₁ ⇨ y₁) ⊓ (y₁ ⇨ x₁)) ⊓ (x₀ ⇨ x₁)) ⊓ y₀ ≤
          (y₀ ⇨ x₀) ⊓ y₀ :=
        inf_le_inf_right y₀ (inf_le_left.trans (inf_le_left.trans inf_le_right))
      exact h1.trans himp_inf_le
    exact (le_inf (inf_le_left.trans inf_le_right) hyx).trans himp_inf_le
  have h1 : (((x₀ ⇨ y₀) ⊓ (y₀ ⇨ x₀)) ⊓ ((x₁ ⇨ y₁) ⊓ (y₁ ⇨ x₁)) ⊓ (x₀ ⇨ x₁)) ⊓ y₀ ≤
      (x₁ ⇨ y₁) ⊓ x₁ :=
    le_inf ((inf_le_left.trans (inf_le_left.trans (inf_le_right.trans inf_le_left)))) hxy
  exact h1.trans himp_inf_le

private lemma biDn_sdiff_mono_le {A : Type*} [BiheytingAlgebra A] {z x₀ y₀ x₁ y₁ : A}
    (h0 : z ≤ x₀ ⇨ y₀) (h1 : z ≤ y₁ ⇨ x₁) :
    biDn z ≤ (x₀ \ x₁) ⇨ (y₀ \ y₁) := by
  rw [le_himp_iff]
  have hz_top : (⊤ : A) ≤ z ⊔ ￢z := by rw [← top_sdiff']; exact le_sup_sdiff
  have hx0_top : x₀ ≤ x₀ ⊓ (z ⊔ ￢z) := le_inf le_rfl (le_top.trans hz_top)
  have hy1_top : y₁ ≤ y₁ ⊓ (z ⊔ ￢z) := le_inf le_rfl (le_top.trans hz_top)
  have hx0_le : x₀ ≤ y₀ ⊔ ￢z := by
    calc x₀ ≤ x₀ ⊓ (z ⊔ ￢z) := hx0_top
      _ = (x₀ ⊓ z) ⊔ (x₀ ⊓ ￢z) := inf_sup_left _ _ _
      _ ≤ y₀ ⊔ ￢z := sup_le ((inf_comm x₀ z ▸ le_himp_iff.mp h0).trans le_sup_left)
          (inf_le_right.trans le_sup_right)
  have hy1_le : y₁ ≤ x₁ ⊔ ￢z := by
    calc y₁ ≤ y₁ ⊓ (z ⊔ ￢z) := hy1_top
      _ = (y₁ ⊓ z) ⊔ (y₁ ⊓ ￢z) := inf_sup_left _ _ _
      _ ≤ x₁ ⊔ ￢z := sup_le ((inf_comm y₁ z ▸ le_himp_iff.mp h1).trans le_sup_left)
          (inf_le_right.trans le_sup_right)
  have hsdiff : x₀ \ x₁ ≤ (y₀ \ y₁) ⊔ ￢z := by
    rw [sdiff_le_iff]
    calc x₀ ≤ y₀ ⊔ ￢z := hx0_le
      _ ≤ (y₁ ⊔ (y₀ \ y₁)) ⊔ ￢z := sup_le_sup_right le_sup_sdiff _
      _ ≤ ((x₁ ⊔ ￢z) ⊔ (y₀ \ y₁)) ⊔ ￢z := sup_le_sup_right (sup_le_sup_right hy1_le _) _
      _ = x₁ ⊔ ((y₀ \ y₁) ⊔ ￢z) := by
        simp only [sup_assoc, sup_comm (￢z), sup_idem]
  have hinf := inf_le_inf_left (biDn z) hsdiff
  rw [biDn_def, inf_sup_left, inf_comm (￢z)ᶜ (￢z), inf_compl_eq_bot, sup_bot_eq] at hinf
  exact hinf.trans inf_le_right

/-- Principal congruence characterization on any bi-Heyting algebra:
`(c, d) ∈ Congruence.principal a b ↔ ∃ k, biDn^[k] ((a ⇨ b) ⊓ (b ⇨ a)) ≤ (c ⇨ d) ⊓ (d ⇨ c)`. -/
theorem biIntCongPrincipal_iff {A : Type w} [BiheytingAlgebra A] (a b c d : A) :
    let _ := biIntStructureOfBiheyting A
    Congruence.principal (L := biIntLang) a b c d ↔
      ∃ k : ℕ, biDn^[k] ((a ⇨ b) ⊓ (b ⇨ a)) ≤ (c ⇨ d) ⊓ (d ⇨ c) := by
  let _ := biIntStructureOfBiheyting A
  let e : A := (a ⇨ b) ⊓ (b ⇨ a)
  constructor
  · intro hcd
    let θe : biIntLang.Congruence A :=
      { toSetoid :=
          { r := fun x y ↦ ∃ k : ℕ, biDn^[k] e ≤ (x ⇨ y) ⊓ (y ⇨ x)
            iseqv :=
              ⟨fun x ↦ ⟨0, by simp⟩,
               fun ⟨k, hk⟩ ↦ ⟨k, by rwa [inf_comm]⟩,
               fun {x y z} ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ by
                 refine ⟨max k₁ k₂, le_inf ?_ ?_⟩
                 · have hx := (biDn_iter_antitone (le_max_left k₁ k₂) e).trans h₁
                   have hz := (biDn_iter_antitone (le_max_right k₁ k₂) e).trans h₂
                   exact (le_inf (hx.trans inf_le_left) (hz.trans inf_le_left)).trans
                     (himp_trans_le x y z)
                 · have hx := (biDn_iter_antitone (le_max_left k₁ k₂) e).trans h₁
                   have hz := (biDn_iter_antitone (le_max_right k₁ k₂) e).trans h₂
                   exact (le_inf (hz.trans inf_le_right) (hx.trans inf_le_right)).trans
                     (himp_trans_le z y x)⟩ }
        fun_equiv' := fun {n} f {x y} h ↦ by
          cases f with
          | top => exact ⟨0, by change biDn^[0] e ≤ (⊤ ⇨ ⊤) ⊓ (⊤ ⇨ ⊤); simp⟩
          | bot => exact ⟨0, by change biDn^[0] e ≤ (⊥ ⇨ ⊥) ⊓ (⊥ ⇨ ⊥); simp⟩
          | and =>
            rcases h 0 with ⟨k₀, hk₀⟩
            rcases h 1 with ⟨k₁, hk₁⟩
            refine ⟨max k₀ k₁, le_inf ?_ ?_⟩
            · have h0 := (biDn_iter_antitone (le_max_left k₀ k₁) e).trans hk₀
              have h1 := (biDn_iter_antitone (le_max_right k₀ k₁) e).trans hk₁
              exact (le_inf (h0.trans inf_le_left) (h1.trans inf_le_left)).trans
                (himp_and_mono_le _ _ _ _)
            · have h0 := (biDn_iter_antitone (le_max_left k₀ k₁) e).trans hk₀
              have h1 := (biDn_iter_antitone (le_max_right k₀ k₁) e).trans hk₁
              exact (le_inf (h0.trans inf_le_right) (h1.trans inf_le_right)).trans
                (himp_and_mono_le _ _ _ _)
          | or =>
            rcases h 0 with ⟨k₀, hk₀⟩
            rcases h 1 with ⟨k₁, hk₁⟩
            refine ⟨max k₀ k₁, le_inf ?_ ?_⟩
            · have h0 := (biDn_iter_antitone (le_max_left k₀ k₁) e).trans hk₀
              have h1 := (biDn_iter_antitone (le_max_right k₀ k₁) e).trans hk₁
              exact (le_inf (h0.trans inf_le_left) (h1.trans inf_le_left)).trans
                (himp_or_mono_le _ _ _ _)
            · have h0 := (biDn_iter_antitone (le_max_left k₀ k₁) e).trans hk₀
              have h1 := (biDn_iter_antitone (le_max_right k₀ k₁) e).trans hk₁
              exact (le_inf (h0.trans inf_le_right) (h1.trans inf_le_right)).trans
                (himp_or_mono_le _ _ _ _)
          | imp =>
            rcases h 0 with ⟨k₀, hk₀⟩
            rcases h 1 with ⟨k₁, hk₁⟩
            refine ⟨max k₀ k₁, le_inf ?_ ?_⟩
            · have h0 := (biDn_iter_antitone (le_max_left k₀ k₁) e).trans hk₀
              have h1 := (biDn_iter_antitone (le_max_right k₀ k₁) e).trans hk₁
              exact (le_inf h0 h1).trans (himp_himp_mono_le _ _ _ _)
            · have h0 := (biDn_iter_antitone (le_max_left k₀ k₁) e).trans hk₀
              have h1 := (biDn_iter_antitone (le_max_right k₀ k₁) e).trans hk₁
              rw [inf_comm (x 0 ⇨ y 0) (y 0 ⇨ x 0)] at h0
              rw [inf_comm (x 1 ⇨ y 1) (y 1 ⇨ x 1)] at h1
              exact (le_inf h0 h1).trans (himp_himp_mono_le _ _ _ _)
          | excl =>
            rcases h 0 with ⟨k₀, hk₀⟩
            rcases h 1 with ⟨k₁, hk₁⟩
            refine ⟨max k₀ k₁ + 1, ?_⟩
            have h0 := (biDn_iter_antitone (le_max_left k₀ k₁) e).trans hk₀
            have h1 := (biDn_iter_antitone (le_max_right k₀ k₁) e).trans hk₁
            rw [Function.iterate_succ_apply']
            exact le_inf
              (biDn_sdiff_mono_le (h0.trans inf_le_left) (h1.trans inf_le_right))
              (biDn_sdiff_mono_le (h0.trans inf_le_right) (h1.trans inf_le_left)) }
    have hle : Congruence.principal (L := biIntLang) a b ≤ θe :=
      Congruence.principal_le_iff.mpr ⟨0, le_rfl⟩
    exact hle hcd
  · rintro ⟨k, hk⟩
    let θ := Congruence.principal (L := biIntLang) a b
    have hab : θ a b := Congruence.self_principal a b
    have he : θ e ⊤ := by
      have h1 : θ (a ⇨ b) (a ⇨ a) :=
        θ.fun_equiv impOp (x := ![a, b]) (y := ![a, a]) fun i ↦ by
          fin_cases i <;> dsimp
          · exact θ.refl a
          · exact θ.symm hab
      have h2 : θ (b ⇨ a) (a ⇨ a) :=
        θ.fun_equiv impOp (x := ![b, a]) (y := ![a, a]) fun i ↦ by
          fin_cases i <;> dsimp
          · exact θ.symm hab
          · exact θ.refl a
      have htop : (a ⇨ a) ⊓ (a ⇨ a) = ⊤ := by simp [himp_self]
      have h12 : θ ((a ⇨ b) ⊓ (b ⇨ a)) ((a ⇨ a) ⊓ (a ⇨ a)) :=
        θ.fun_equiv andOp (x := ![a ⇨ b, b ⇨ a]) (y := ![a ⇨ a, a ⇨ a]) fun i ↦ by
          fin_cases i <;> dsimp
          · exact h1
          · exact h2
      rwa [htop] at h12
    have hbiDn : ∀ {x y : A}, θ x y → θ (biDn x) (biDn y) := fun {x y} hxy ↦ by
      have h1 : θ (⊤ \ x) (⊤ \ y) :=
        θ.fun_equiv exclOp (x := ![⊤, x]) (y := ![⊤, y]) fun i ↦ by
          fin_cases i <;> dsimp
          · exact θ.refl ⊤
          · exact hxy
      have h2 : θ ((⊤ \ x) ⇨ ⊥) ((⊤ \ y) ⇨ ⊥) :=
        θ.fun_equiv impOp (x := ![⊤ \ x, ⊥]) (y := ![⊤ \ y, ⊥]) fun i ↦ by
          fin_cases i <;> dsimp
          · exact h1
          · exact θ.refl ⊥
      simpa only [biDn_def, ← top_sdiff', ← himp_bot] using h2
    have hke_all : ∀ m : ℕ, θ (biDn^[m] e) ⊤ := by
      intro m
      induction m with
      | zero => exact he
      | succ m ih =>
        rw [Function.iterate_succ_apply', ← biDn_top]
        exact hbiDn ih
    have hke : θ (biDn^[k] e) ⊤ := hke_all k
    have hcd1 : biDn^[k] e ⊓ c ≤ d :=
      le_himp_iff.mp (hk.trans inf_le_left)
    have hdc1 : biDn^[k] e ⊓ d ≤ c :=
      le_himp_iff.mp (hk.trans inf_le_right)
    have hsup1 : θ d (c ⊔ d) := by
      have h1 : θ ((biDn^[k] e ⊓ c) ⊔ d) ((⊤ ⊓ c) ⊔ d) :=
        θ.fun_equiv orOp (x := ![biDn^[k] e ⊓ c, d]) (y := ![⊤ ⊓ c, d]) fun i ↦ by
          fin_cases i <;> dsimp
          · exact θ.fun_equiv andOp (x := ![biDn^[k] e, c]) (y := ![⊤, c]) fun j ↦ by
              fin_cases j <;> dsimp
              · exact hke
              · exact θ.refl c
          · exact θ.refl d
      simpa only [sup_eq_right.mpr hcd1, top_inf_eq] using h1
    have hsup2 : θ c (c ⊔ d) := by
      have h2 : θ ((biDn^[k] e ⊓ d) ⊔ c) ((⊤ ⊓ d) ⊔ c) :=
        θ.fun_equiv orOp (x := ![biDn^[k] e ⊓ d, c]) (y := ![⊤ ⊓ d, c]) fun i ↦ by
          fin_cases i <;> dsimp
          · exact θ.fun_equiv andOp (x := ![biDn^[k] e, d]) (y := ![⊤, d]) fun j ↦ by
              fin_cases j <;> dsimp
              · exact hke
              · exact θ.refl d
          · exact θ.refl c
      simpa only [sup_eq_right.mpr hdc1, top_inf_eq, sup_comm] using h2
    exact hsup2.trans (θ.symm hsup1)

private def termBiDn (t : biIntLang.Term (Fin 4)) : biIntLang.Term (Fin 4) :=
  Functions.apply₂ impOp
    (Functions.apply₂ exclOp (Term.func topOp default) t)
    (Term.func botOp default)

private def termBiDnIter : ℕ → biIntLang.Term (Fin 4) → biIntLang.Term (Fin 4)
  | 0, t => t
  | n + 1, t => termBiDn (termBiDnIter n t)

private lemma realize_termBiDnIter {A : Type w} [BiheytingAlgebra A]
    (v : Fin 4 → A) (n : ℕ) (t : biIntLang.Term (Fin 4)) :
    let _ := biIntStructureOfBiheyting A
    (termBiDnIter n t).realize v = biDn^[n] (t.realize v) := by
  let _ := biIntStructureOfBiheyting A
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [termBiDnIter, termBiDn, Term.realize_functions_apply₂, Term.realize_func,
      Function.iterate_succ_apply', ← ih]
    change (⊤ \ (termBiDnIter n t).realize v) ⇨ ⊥ = _
    rw [top_sdiff', himp_bot, biDn_def]

private lemma pi_biheyting_compat {A : ULift.{w} ℕ → Bundled.{w} biIntLang.Structure}
    (instA : ∀ k : ULift.{w} ℕ, BiheytingAlgebra (A k))
    (hstrA : ∀ k : ULift.{w} ℕ, @biIntStructureOfBiheyting (A k) (instA k) = (A k).str)
    (instP : BiheytingAlgebra (∀ k : ULift.{w} ℕ, A k))
    (hstrP : @biIntStructureOfBiheyting (∀ k, A k) instP =
      (@piStructure biIntLang (ULift.{w} ℕ) (fun k ↦ A k) _)) :
    (∀ k : ULift.{w} ℕ, (@Top.top _ instP.toTop : ∀ j, A j) k = @Top.top (A k) (instA k).toTop) ∧
    (∀ (u v : ∀ k, A k), instP.le u v ↔ ∀ k, (instA k).le (u k) (v k)) ∧
    (∀ (m : ℕ) (u : ∀ k, A k) (k : ULift.{w} ℕ),
      (@biDn _ instP)^[m] u k = (@biDn _ (instA k))^[m] (u k)) := by
  have htop : ∀ k : ULift.{w} ℕ,
      (@Top.top _ instP.toTop : ∀ j, A j) k = @Top.top (A k) (instA k).toTop := fun k ↦ by
    have hP := congrArg (fun s ↦ (@Structure.funMap biIntLang _ s 0 topOp default) k) hstrP
    have hk := congrArg (fun s ↦ @Structure.funMap biIntLang _ s 0 topOp default) (hstrA k)
    change (@Top.top _ instP.toTop : ∀ j, A j) k =
      (@Structure.funMap biIntLang _
        (@piStructure biIntLang (ULift.{w} ℕ) (fun j ↦ A j) _) 0 topOp default) k at hP
    rw [pi_funMap_apply] at hP
    have hdef : (fun j : Fin 0 ↦ (default : Fin 0 → ∀ i, A i) j k) = default :=
      funext finZeroElim
    rw [hdef] at hP
    exact hP.trans hk.symm
  have hbot : ∀ k : ULift.{w} ℕ,
      (@Bot.bot _ instP.toBot : ∀ j, A j) k = @Bot.bot (A k) (instA k).toBot := fun k ↦ by
    have hP := congrArg (fun s ↦ (@Structure.funMap biIntLang _ s 0 botOp default) k) hstrP
    have hk := congrArg (fun s ↦ @Structure.funMap biIntLang _ s 0 botOp default) (hstrA k)
    change (@Bot.bot _ instP.toBot : ∀ j, A j) k =
      (@Structure.funMap biIntLang _
        (@piStructure biIntLang (ULift.{w} ℕ) (fun j ↦ A j) _) 0 botOp default) k at hP
    rw [pi_funMap_apply] at hP
    have hdef : (fun j : Fin 0 ↦ (default : Fin 0 → ∀ i, A i) j k) = default :=
      funext finZeroElim
    rw [hdef] at hP
    exact hP.trans hk.symm
  have hinf : ∀ (u v : ∀ k, A k) (k : ULift.{w} ℕ),
      (@Min.min _ instP.toMin u v) k = @Min.min (A k) (instA k).toMin (u k) (v k) :=
    fun u v k ↦ by
      have hP := congrArg (fun s ↦ (@Structure.funMap biIntLang _ s 2 andOp ![u, v]) k) hstrP
      have hk := congrArg
        (fun s ↦ @Structure.funMap biIntLang _ s 2 andOp ![u k, v k]) (hstrA k)
      change (@Min.min _ instP.toMin u v) k =
        (@Structure.funMap biIntLang _
          (@piStructure biIntLang (ULift.{w} ℕ) (fun j ↦ A j) _) 2 andOp ![u, v]) k at hP
      rw [pi_funMap_apply] at hP
      have hvec : (fun j : Fin 2 ↦ ![u, v] j k) = ![u k, v k] := by
        funext j; fin_cases j <;> rfl
      rw [hvec] at hP
      exact hP.trans hk.symm
  have hhimp : ∀ (u v : ∀ k, A k) (k : ULift.{w} ℕ),
      (@HImp.himp _ instP.toHImp u v) k = @HImp.himp (A k) (instA k).toHImp (u k) (v k) :=
    fun u v k ↦ by
      have hP := congrArg (fun s ↦ (@Structure.funMap biIntLang _ s 2 impOp ![u, v]) k) hstrP
      have hk := congrArg
        (fun s ↦ @Structure.funMap biIntLang _ s 2 impOp ![u k, v k]) (hstrA k)
      change (@HImp.himp _ instP.toHImp u v) k =
        (@Structure.funMap biIntLang _
          (@piStructure biIntLang (ULift.{w} ℕ) (fun j ↦ A j) _) 2 impOp ![u, v]) k at hP
      rw [pi_funMap_apply] at hP
      have hvec : (fun j : Fin 2 ↦ ![u, v] j k) = ![u k, v k] := by
        funext j; fin_cases j <;> rfl
      rw [hvec] at hP
      exact hP.trans hk.symm
  have hsdiff : ∀ (u v : ∀ k, A k) (k : ULift.{w} ℕ),
      (@SDiff.sdiff _ instP.toSDiff u v) k = @SDiff.sdiff (A k) (instA k).toSDiff (u k) (v k) :=
    fun u v k ↦ by
      have hP := congrArg (fun s ↦ (@Structure.funMap biIntLang _ s 2 exclOp ![u, v]) k) hstrP
      have hk := congrArg
        (fun s ↦ @Structure.funMap biIntLang _ s 2 exclOp ![u k, v k]) (hstrA k)
      change (@SDiff.sdiff _ instP.toSDiff u v) k =
        (@Structure.funMap biIntLang _
          (@piStructure biIntLang (ULift.{w} ℕ) (fun j ↦ A j) _) 2 exclOp ![u, v]) k at hP
      rw [pi_funMap_apply] at hP
      have hvec : (fun j : Fin 2 ↦ ![u, v] j k) = ![u k, v k] := by
        funext j; fin_cases j <;> rfl
      rw [hvec] at hP
      exact hP.trans hk.symm
  have hbiDn1 : ∀ (u : ∀ k, A k) (k : ULift.{w} ℕ),
      (@biDn _ instP u) k = @biDn _ (instA k) (u k) := fun u k ↦ by
    have h1 : @biDn _ instP u =
        @HImp.himp _ instP.toHImp
          (@SDiff.sdiff _ instP.toSDiff (@Top.top _ instP.toTop) u)
          (@Bot.bot _ instP.toBot) := by
      rw [@biDn_def _ instP, @top_sdiff' _ instP.toCoheytingAlgebra,
        @himp_bot _ instP.toHeytingAlgebra]
    have h2 : @biDn (A k) (instA k) (u k) =
        @HImp.himp (A k) (instA k).toHImp
          (@SDiff.sdiff (A k) (instA k).toSDiff (@Top.top (A k) (instA k).toTop) (u k))
          (@Bot.bot (A k) (instA k).toBot) := by
      rw [@biDn_def _ (instA k), @top_sdiff' _ (instA k).toCoheytingAlgebra,
        @himp_bot _ (instA k).toHeytingAlgebra]
    rw [h1, h2, hhimp, hsdiff, htop, hbot]
  refine ⟨htop, fun u v ↦ ?_, fun m u k ↦ ?_⟩
  · have hle_inf : instP.le u v ↔ @Min.min _ instP.toMin u v = u :=
      (@inf_eq_left _ instP.toSemilatticeInf u v).symm
    calc instP.le u v ↔ @Min.min _ instP.toMin u v = u := hle_inf
      _ ↔ ∀ k, (@Min.min _ instP.toMin u v) k = u k := funext_iff
      _ ↔ ∀ k, @Min.min (A k) (instA k).toMin (u k) (v k) = u k := by
        refine forall_congr' fun k ↦ ?_
        rw [hinf u v k]
      _ ↔ ∀ k, (instA k).le (u k) (v k) := by
        refine forall_congr' fun k ↦ ?_
        exact @inf_eq_left _ (instA k).toSemilatticeInf (u k) (v k)
  · induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hbiDn1, ih]

/-- **Lemma 5.12 (`\label{lem:semisimpleedpc}`, Taylor 2016 Corollary 3.7)**: a variety `V` of
bi-Heyting algebras has `HasEDPC` if and only if there is a uniform `n : ℕ` such that every
`A ∈ V` satisfies `(¬~)^{n + 1} a = (¬~)^n a` for all `a ∈ A`. -/
theorem biHeytingVariety_hasEDPC_iff (V : Set (Bundled.{w} biIntLang.Structure))
    (hV : biIntLang.IsEquationalVariety V) (hV_sub : V ⊆ biHeytingClass.{w}) :
    HasEDPC V ↔
      ∃ n : ℕ, ∀ A ∈ V, ∀ inst : BiheytingAlgebra A,
        @biIntStructureOfBiheyting A inst = A.str →
          ∀ a : A, (@biDn A inst)^[n + 1] a = (@biDn A inst)^[n] a := by
  constructor
  · intro hEDPC
    by_contra hnot
    push Not at hnot
    choose A hA inst hstr x hx using hnot
    let fam : ULift.{w} ℕ → Bundled.{w} biIntLang.Structure := fun k ↦ A k.down
    let P_type : Type w := ∀ k : ULift.{w} ℕ, fam k
    let P : Bundled.{w} biIntLang.Structure := Bundled.of (c := biIntLang.Structure) P_type
    have hP : P ∈ V :=
      (isEquationalVariety_iff_closed.mp hV).2.2 (pi_mem_classP fun k ↦ hA k.down)
    obtain ⟨instP, hstrP⟩ := mem_biHeytingClass_iff.mp (hV_sub hP)
    obtain ⟨htopP, hleP, hdnP⟩ := pi_biheyting_compat (fun k ↦ inst k.down) (fun k ↦ hstr k.down)
      instP hstrP
    obtain ⟨m, _, p, q, hpq⟩ := hEDPC
    let aP : P := fun k ↦ x k.down
    let bP : P := @Top.top P instP.toTop
    let cP : P := @Top.top P instP.toTop
    let dP : P := fun k ↦ (@biDn (A k.down) (inst k.down))^[k.down] (x k.down)
    have hreal_eq : ∀ i : Fin m, (p i).realize ![aP, bP, cP, dP] =
        (q i).realize ![aP, bP, cP, dP] := by
      intro i
      funext k
      have hpr : @Congruence.principal biIntLang (A k.down)
          (@biIntStructureOfBiheyting (A k.down) (inst k.down))
          (x k.down) (@Top.top (A k.down) (inst k.down).toTop)
          (@Top.top (A k.down) (inst k.down).toTop)
          ((@biDn (A k.down) (inst k.down))^[k.down] (x k.down)) := by
        refine (@biIntCongPrincipal_iff (A k.down) (inst k.down)
          (x k.down) (@Top.top (A k.down) (inst k.down).toTop)
          (@Top.top (A k.down) (inst k.down).toTop)
          ((@biDn (A k.down) (inst k.down))^[k.down] (x k.down))).mpr ⟨k.down, ?_⟩
        let _ := inst k.down
        have he1 : (x k.down ⇨ ⊤) ⊓ (⊤ ⇨ x k.down) = x k.down := by simp
        have he2 : (⊤ ⇨ (biDn^[k.down] (x k.down))) ⊓
            ((biDn^[k.down] (x k.down)) ⇨ ⊤) = biDn^[k.down] (x k.down) := by simp
        rw [he1, he2]
      have hk_rel : Congruence.principal (L := biIntLang) (M := A k.down)
          (x k.down) (@Top.top (A k.down) (inst k.down).toTop)
          (@Top.top (A k.down) (inst k.down).toTop)
          ((@biDn (A k.down) (inst k.down))^[k.down] (x k.down)) :=
        (congrArg (fun s ↦ @Congruence.principal biIntLang (A k.down) s _ _ _ _)
          (hstr k.down)).mp hpr
      have hed := ((hpq (A k.down) (hA k.down)) (x k.down) (@Top.top (A k.down) (inst k.down).toTop)
        (@Top.top (A k.down) (inst k.down).toTop)
        ((@biDn (A k.down) (inst k.down))^[k.down] (x k.down))).mp hk_rel i
      rw [Term.realize_pi_apply, Term.realize_pi_apply]
      have hvec : (fun j : Fin 4 ↦ ![aP, bP, cP, dP] j k) =
          ![x k.down, @Top.top (A k.down) (inst k.down).toTop,
            @Top.top (A k.down) (inst k.down).toTop,
            (@biDn (A k.down) (inst k.down))^[k.down] (x k.down)] := by
        funext j
        fin_cases j
        · rfl
        · exact htopP k
        · exact htopP k
        · rfl
      rw [hvec]
      exact hed
    have hP_rel : Congruence.principal (L := biIntLang) (M := P) aP bP cP dP :=
      ((hpq P hP) aP bP cP dP).mpr hreal_eq
    have hP_rel' : @Congruence.principal biIntLang P (@biIntStructureOfBiheyting P instP)
        aP bP cP dP := by
      rwa [hstrP]
    obtain ⟨N, hN⟩ := (biIntCongPrincipal_iff (A := P) aP bP cP dP).mp hP_rel'
    have hN' : (@biDn P instP)^[N] aP ≤ dP := by
      let _ := instP
      have he1 : (aP ⇨ bP) ⊓ (bP ⇨ aP) = aP := by simp [bP]
      have he2 : (cP ⇨ dP) ⊓ (dP ⇨ cP) = dP := by simp [cP]
      rwa [he1, he2] at hN
    have hcoord := (hleP ((@biDn P instP)^[N] aP) dP).mp hN' (ULift.up (N + 1))
    rw [hdnP N aP (ULift.up (N + 1))] at hcoord
    let _ := inst (N + 1)
    have hstep_le : (@biDn (A (N + 1)) (inst (N + 1)))^[N + 1] (x (N + 1)) ≤
        (@biDn (A (N + 1)) (inst (N + 1)))^[N + 2] (x (N + 1)) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact biDn_mono hcoord
    have hanti := biDn_iter_antitone (A := A (N + 1)) (Nat.le_succ (N + 1)) (x (N + 1))
    exact hx (N + 1) (le_antisymm hanti hstep_le)
  · rintro ⟨n, hn⟩
    let eTerm : biIntLang.Term (Fin 4) :=
      Functions.apply₂ andOp (Functions.apply₂ impOp (.var 0) (.var 1))
        (Functions.apply₂ impOp (.var 1) (.var 0))
    let dTerm : biIntLang.Term (Fin 4) :=
      Functions.apply₂ andOp (Functions.apply₂ impOp (.var 2) (.var 3))
        (Functions.apply₂ impOp (.var 3) (.var 2))
    let p : Fin 1 → biIntLang.Term (Fin 4) := fun _ ↦
      Functions.apply₂ andOp (termBiDnIter n eTerm) dTerm
    let q : Fin 1 → biIntLang.Term (Fin 4) := fun _ ↦ termBiDnIter n eTerm
    refine ⟨1, Nat.one_pos, p, q, fun A hA ↦ definesPrincipalCongruencesOn_iff.mpr ?_⟩
    rcases A with ⟨R, str⟩
    obtain ⟨inst, hstr⟩ := mem_biHeytingClass_iff.mp (hV_sub hA)
    dsimp only at inst hstr
    have hstab : ∀ a : R, (@biDn R inst)^[n + 1] a = (@biDn R inst)^[n] a :=
      fun a ↦ hn { α := R, str := str } hA inst hstr a
    clear hA
    cases hstr
    have hstab_ge : ∀ (m : ℕ) (a : R), n ≤ m → (@biDn R inst)^[m] a = (@biDn R inst)^[n] a := by
      intro m a hm
      induction m with
      | zero =>
        obtain rfl : n = 0 := Nat.le_zero.mp hm
        rfl
      | succ m ih =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hlt
        · rfl
        · rw [Function.iterate_succ_apply', ih (Nat.lt_succ_iff.mp hlt)]
          exact (Function.iterate_succ_apply' (@biDn R inst) n a).symm.trans (hstab a)
    have hle_all : ∀ (k : ℕ) (a : R), (@biDn R inst)^[n] a ≤ (@biDn R inst)^[k] a := by
      intro k a
      let _ := inst
      rcases le_total k n with hkn | hnk
      · exact biDn_iter_antitone hkn a
      · rw [hstab_ge k a hnk]
    intro a b c d
    let _ := inst
    let _ : biIntLang.Structure R := biIntStructureOfBiheyting R
    let a' : R := a
    let b' : R := b
    let c' : R := c
    let d' : R := d
    have hpq_eval : (p 0).realize ![a', b', c', d'] = (q 0).realize ![a', b', c', d'] ↔
        biDn^[n] ((a' ⇨ b') ⊓ (b' ⇨ a')) ≤ (c' ⇨ d') ⊓ (d' ⇨ c') := by
      simp only [p, q, Term.realize_functions_apply₂, realize_termBiDnIter]
      have he : eTerm.realize ![a', b', c', d'] = (a' ⇨ b') ⊓ (b' ⇨ a') := rfl
      have hd : dTerm.realize ![a', b', c', d'] = (c' ⇨ d') ⊓ (d' ⇨ c') := rfl
      rw [he, hd]
      exact inf_eq_left
    refine ⟨fun hcd _ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨k, hk⟩ := (@biIntCongPrincipal_iff R inst a' b' c' d').mp hcd
      exact hpq_eval.mpr ((hle_all k ((a' ⇨ b') ⊓ (b' ⇨ a'))).trans hk)
    · exact (@biIntCongPrincipal_iff R inst a' b' c' d').mpr ⟨n, hpq_eval.mp (h 0)⟩

/-- For every `n : ℕ`, `(¬~)^n p → (¬~)^{n + 1} p` is not a theorem of `sBIL`. -/
theorem not_sBIHPrv_dnIter_succ (n : ℕ) :
    ¬ sBIHPrv ∅
      ((BiIntFormula.dnIter n (BiIntFormula.var 0)).imp
        (BiIntFormula.dnIter (n + 1) (BiIntFormula.var 0))) := by
  intro hprv
  have hsub : sBIHPrv ∅
      ((BiIntFormula.dnIter n (BiIntFormula.var 1)).imp
        (BiIntFormula.dnIter (n + 1) (BiIntFormula.var 1))) := by
    simpa only [Set.image_empty, BiIntFormula.subst_imp, BiIntFormula.subst_dnIter,
      BiIntFormula.subst_var] using sBIHPrv.subst hprv (fun _ ↦ BiIntFormula.var 1)
  let w₀ : (ladderModel n).World := ⟨⟨0, by omega⟩⟩
  let w₂ : (ladderModel n).World := ⟨⟨2 * n, by omega⟩⟩
  let w₂' : (ladderModel n).World := ⟨⟨2 * n + 1, by omega⟩⟩
  let w₂'' : (ladderModel n).World := ⟨⟨2 * n + 2, by omega⟩⟩
  have hM := hsub.globConseq.{0} (ladderModel n) (fun _ _ hmem ↦ False.elim hmem) w₀
  rw [KripkeModel.forces_imp] at hM
  have hpre : (ladderModel n).forces w₀ (BiIntFormula.dnIter n (BiIntFormula.var 1)) := by
    rw [KripkeModel.forces_dnIter_iff]
    intro v hv
    have hv_le := ladderModel_zigzagIter_le n n v hv
    rw [KripkeModel.forces_var, mem_ladderModel_val]
    exact Or.inr (by omega)
  have hconcl := hM w₀ le_rfl hpre
  rw [KripkeModel.forces_dnIter_iff] at hconcl
  have hstep : (ladderModel n).zigzag w₂ w₂'' := by
    refine ⟨w₂', ?_, ?_⟩
    · exact Or.inr ⟨by simp [w₂], Or.inl (by simp [w₂, w₂'])⟩
    · exact Or.inr ⟨by simp [w₂''], Or.inr (by simp [w₂', w₂''])⟩
  have hreach : (ladderModel n).zigzagIter (n + 1) w₀ w₂'' :=
    (ladderModel_zigzagIter_two_mul n n le_rfl).snoc hstep
  have hlast := hconcl w₂'' hreach
  rw [KripkeModel.forces_var, mem_ladderModel_val] at hlast
  dsimp [w₂''] at hlast
  omega

/-- In the lifted Lindenbaum–Tarski bi-Heyting algebra `ULift.{w} (SLindenbaum ∅)`, the element
`a = [p]` satisfies `(¬~)^{n + 1} a ≠ (¬~)^n a` for every `n : ℕ`. -/
theorem SLindenbaum.biDn_iter_ne (n : ℕ) :
    ∀ inst : BiheytingAlgebra (ULift.{w} (SLindenbaum ∅)),
      @biIntStructureOfBiheyting (ULift.{w} (SLindenbaum ∅)) inst =
        (Bundled.of (c := biIntLang.Structure) (ULift.{w} (SLindenbaum ∅))).str →
      (@biDn _ inst)^[n + 1]
          (ULift.up ((sLindenbaumCongruence ∅).toQuotient (BiIntFormula.var 0))) ≠
        (@biDn _ inst)^[n]
          (ULift.up ((sLindenbaumCongruence ∅).toQuotient (BiIntFormula.var 0))) := by
  intro inst hstr heq
  let a₀ : SLindenbaum ∅ := (sLindenbaumCongruence ∅).toQuotient (BiIntFormula.var 0)
  let LU := Bundled.of (c := biIntLang.Structure) (ULift.{w} (SLindenbaum ∅))
  let iso : LU ≃[biIntLang] SLindenbaum ∅ :=
    FirstOrder.Language.Equiv.ulift biIntLang (SLindenbaum ∅)
  have hiso_dn1 : ∀ y : ULift.{w} (SLindenbaum ∅),
      iso ((@biDn (ULift.{w} (SLindenbaum ∅)) inst) y) =
        @biDn (SLindenbaum ∅) (SLindenbaum.instBiheytingAlgebra ∅) (iso y) := by
    intro y
    let t : biIntLang.Term (Fin 1) :=
      Functions.apply₂ impOp
        (Functions.apply₂ exclOp (Term.func topOp default) (Term.var 0))
        (Term.func botOp default)
    have htLU : @Term.realize biIntLang LU LU.str (Fin 1) (fun _ ↦ y) t =
        @biDn (ULift.{w} (SLindenbaum ∅)) inst y := by
      rw [← hstr]
      simp only [t, Term.realize_functions_apply₂, Term.realize_func, Term.realize_var]
      change @HImp.himp _ inst.toHImp
          (@SDiff.sdiff _ inst.toSDiff (@Top.top _ inst.toTop) y)
          (@Bot.bot _ inst.toBot) =
        @biDn (ULift.{w} (SLindenbaum ∅)) inst y
      rw [@biDn_def _ inst, @top_sdiff' _ inst.toCoheytingAlgebra,
        @himp_bot _ inst.toHeytingAlgebra]
    have htS : ∀ z : SLindenbaum ∅, @Term.realize biIntLang (SLindenbaum ∅)
        (sLindenbaumCongruence ∅).instStructureQuotient (Fin 1) (fun _ ↦ z) t =
        @biDn (SLindenbaum ∅) (SLindenbaum.instBiheytingAlgebra ∅) z := by
      intro z
      rw [← SLindenbaum.biIntStructure_eq ∅]
      simp only [t, Term.realize_functions_apply₂, Term.realize_func, Term.realize_var]
      let _ := SLindenbaum.instBiheytingAlgebra ∅
      change (⊤ \ z) ⇨ ⊥ = biDn z
      rw [top_sdiff', himp_bot, biDn_def]
    rw [← htLU, ← htS (iso y), ← HomClass.realize_term iso]
    rfl
  have hiso_dn : ∀ (k : ℕ) (x : ULift.{w} (SLindenbaum ∅)),
      iso ((@biDn (ULift.{w} (SLindenbaum ∅)) inst)^[k] x) =
        (@biDn (SLindenbaum ∅) (SLindenbaum.instBiheytingAlgebra ∅))^[k] (iso x) := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hiso_dn1, ih]
  have heq0 := congrArg iso heq
  rw [hiso_dn (n + 1), hiso_dn n] at heq0
  have heval : ∀ m : ℕ,
      (@biDn (SLindenbaum ∅) (SLindenbaum.instBiheytingAlgebra ∅))^[m] a₀ =
        (sLindenbaumCongruence ∅).toQuotient (BiIntFormula.dnIter m (BiIntFormula.var 0)) :=
    fun m ↦ by
      rw [← SLindenbaum.eval_eq_quotMk ∅ (BiIntFormula.dnIter m (BiIntFormula.var 0)),
        BiIntFormula.realize_dnIter]
      rfl
  change (@biDn (SLindenbaum ∅) (SLindenbaum.instBiheytingAlgebra ∅))^[n + 1] a₀ =
    (@biDn (SLindenbaum ∅) (SLindenbaum.instBiheytingAlgebra ∅))^[n] a₀ at heq0
  rw [heval (n + 1), heval n] at heq0
  have hle : (sLindenbaumCongruence ∅).toQuotient
        (BiIntFormula.dnIter n (BiIntFormula.var 0)) ≤
      (sLindenbaumCongruence ∅).toQuotient
        (BiIntFormula.dnIter (n + 1) (BiIntFormula.var 0)) :=
    heq0 ▸ le_rfl
  exact not_sBIHPrv_dnIter_succ n (SLindenbaum.le_quotMk_iff.mp hle)

/-- `biHeytingClass.{w}` does not have equationally definable principal congruences
(`¬ HasEDPC biHeytingClass.{w}`). -/
theorem not_hasEDPC_biHeytingClass : ¬ HasEDPC biHeytingClass.{w} := by
  intro hEDPC
  obtain ⟨n, hn⟩ :=
    (biHeytingVariety_hasEDPC_iff biHeytingClass.{w} isEquationalVariety_biHeytingClass
      Set.Subset.rfl).mp hEDPC
  obtain ⟨inst, hstr⟩ := mem_biHeytingClass_iff.mp (SLindenbaum.ulift_mem_biHeytingClass.{w} ∅)
  exact SLindenbaum.biDn_iter_ne.{w} n inst hstr
    (hn _ (SLindenbaum.ulift_mem_biHeytingClass.{w} ∅) inst hstr _)

/-- **Theorem 5.13**: strong bi-intuitionistic logic `sBIL` does not satisfy the
deduction–detachment theorem (`¬ HasDDT sBIL`). -/
theorem not_hasDDT_sBIL : ¬ HasDDT sBIL := by
  intro hDDT
  have hEDPC : HasEDPC biHeytingClass.{0} :=
    (isFinitelyAlgebraizableWrt_sBIL_biHeytingClass.{0}.hasDDT_iff_hasEDPC_zero
      isFinitary_sBIL isEquationalVariety_biHeytingClass).mp hDDT
  exact not_hasEDPC_biHeytingClass.{0} hEDPC

/-- `sBIL` does not satisfy the finite deduction–detachment theorem (`¬ HasFiniteDDT sBIL`). -/
theorem not_hasFiniteDDT_sBIL : ¬ HasFiniteDDT sBIL :=
  fun h ↦ not_hasDDT_sBIL h.hasDDT

end DDTAndEDPC

end Papers.arxiv_2503_17159
