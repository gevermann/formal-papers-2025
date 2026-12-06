# Formalization of `arXiv:2504.03797v1`

This is a **partial formalization** of *A 2-Categorical Bridge Between Henkin Constructions and Lawvere's Fixed-Point Theorem: Unifying Completeness and Compactness* (`arXiv:2504.03797v1`): several central claims in the source preprint are **false under all standing and local hypotheses** and are shown not to hold as stated by public disproof theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), while strictly dependent unconditional downstream statements are omitted. All sound definitions, conditional formulations, examples, and standing-hypothesis non-vacuity witnesses are formalized in full.

## Formalization Notes

The notes below record discrepancies between compiled claims in Joaquim Reizi Barreto, *A 2-Categorical Bridge Between Henkin Constructions and Lawvere's Fixed-Point Theorem: Unifying Completeness and Compactness* (`arXiv:2504.03797v1`), and their formal verification in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Each refuted item below is backed by a public disproof theorem in `Papers.arxiv_2504_03797` satisfying all standing and local hypotheses of the paper, paired with standing-hypothesis non-vacuity witnesses (`Papers.arxiv_2504_03797.consistentTheory_and_sameTheoryModel_nonempty`, `Papers.arxiv_2504_03797.henkin_extension_nonvacuity`, and `Papers.arxiv_2504_03797.canonicalRep_nonvacuity`).

---

### 1. Cross-Theory Functoriality into `Mod` (Definition 2.6, `main.tex:391-412`, `1258`)

* **Source claim**: Section 2.2 (`main.tex:391-412`) defines morphisms in $\mathbf{Mod}$ only between models of the **same** theory $T$, while subsequent sections (`main.tex:145, 179, 487, 492, 509, 563, 732, 790`) treat $F, G : \mathbf{Th} \to \mathbf{Mod}$ as functors assigning a model of $T$ to each theory $T$ in $\mathbf{Th}$.
* **Note**: Because $\mathbf{Mod}$ (`Papers.arxiv_2504_03797.SameTheoryModel`) has no morphisms between models of distinct theories, no functor $\Phi : \mathbf{Th} \to \mathbf{Mod}$ can satisfy $(\Phi(T)).\mathrm{theory} = T$. Even when $\mathbf{Mod}$ is amended to the fibered category `Papers.arxiv_2504_03797.FiberedModel` (whose morphisms bundle a theory translation $\phi : T_1 \to T_2$ and preserve translated constants), no model-selecting functor $\mathbf{Th} \to \mathrm{FiberedModel}$ can exist: over the consistent theory $T = \{a = b \lor b = c\}$ with two consistent extensions $T_1 = T \cup \{a \neq b\}$ and $T_2 = T \cup \{b \neq c\}$, any model $M \models T$ must satisfy either $a^M = b^M$ (blocking a constant-preserving homomorphism $M \to M_1 \models T_1$) or $b^M = c^M$ (blocking $M \to M_2 \models T_2$).
* **Formalization**:
  * Refuted by `Papers.arxiv_2504_03797.def2_6_no_crossTheory_functor`, `Papers.arxiv_2504_03797.no_modelAssignment_with_hom`, and `Papers.arxiv_2504_03797.no_functor_to_fiberedModel`.
  * Repaired fibered category formalized as `Papers.arxiv_2504_03797.FiberedModel` / `Papers.arxiv_2504_03797.FiberedModelHom`; non-vacuity witnessed by `Papers.arxiv_2504_03797.consistentTheory_and_sameTheoryModel_nonempty`.

### 2. Omitted Point-Surjectivity in Lawvere's Fixed-Point Theorem (Section 1.1 `main.tex:111-115`, Section 2.3 `main.tex:436-456`)

* **Source claim**: The informal and formal statements of Lawvere's Fixed-Point Theorem (`main.tex:111-115, 438-448`) assert that in any Cartesian closed category $\mathcal{C}$, whenever an exponential $Y^X$ and evaluation $\mathrm{ev} : Y^X \times X \to Y$ exist, every endomorphism $f : Y \to Y$ has a fixed point $\mathrm{ev}(d(1), x) = f(\mathrm{ev}(d(1), x))$ for some $d : 1 \to Y^X$.
* **Note**: Without a point-surjective map $X \to Y^X$ (or a representing global point for the diagonalized map), the conclusion fails in `Type 0`: taking $X = Y = \mathrm{Bool}$, the endomorphism `Bool.not` has no fixed point.
* **Formalization**:
  * Sound theorem with `IsPointSurjective`: `Papers.arxiv_2504_03797.lawvere_fixedPoint_of_isPointSurjective` (backed by `CategoryTheory.CartesianClosed.exists_diagonal_fixedPoint_of_isPointSurjective` in `PaperLib/CategoryTheory/Monoidal/LawvereFixedPoint.lean`).
  * Refuted unguarded claim: `Papers.arxiv_2504_03797.lawvere_without_pointSurjective_false`.

### 3. One-Step Henkin Completeness and Morphism Functoriality (Sections 1.1–1.2 `main.tex:88-99, 151-174`, Section 3.1 `main.tex:516-555`, Section 4.4 `main.tex:805-808`, Definition 0.5 `main.tex:1417-1429`)

* **Source claim**:
  1. Adding witness constants $c_\varphi$ once for formulas $\varphi(x)$ in the base language $\mathcal{L}$ (rather than iterating across $\omega$ language layers) and extending to a maximal consistent theory $T^*$ yields a quotient term model $F(T) = \mathrm{Term}(T^*)/\sim_T$ modeling $T$.
  2. Any theory translation $\phi : T \to T'$ extends to maximal consistent extensions $T^*, T'^*$ so that $F(\phi)([t]) = [\phi(t)]$ is well-defined (`T^* \vdash t = s \implies T'^* \vdash \phi(t) = \phi(s)`).
* **Note**:
  1. On the consistent 2-cycle theory `cycleTheory` ($\{\forall x\,\exists y\, R(x, y),\; \forall x\, \neg R(x, x)\}$), a single-layer Henkin witness extension $T^*$ over `Bool` can assign every witness constant $c_\varphi := \mathrm{false}$ and collapse `TermQuotModel T*` to a subsingleton in which $\forall x\,\exists y\, R(x, y)$ and $\forall x\,\neg R(x, x)$ cannot both hold.
  2. Even allowing arbitrary witness sets and maximal consistent extensions (`henkin_functor_morphisms_false`) or one-step Henkin extensions (`henkin_oneStep_functor_morphisms_false`), branching consistent extensions of $T = \{a = b \lor b = c\}$ (`threeConstDisjSet`) to $T_1 = T \cup \{a \neq b\}$ and $T_2 = T \cup \{b \neq c\}$ cannot simultaneously preserve provable equality from $T^*$.
* **Formalization**:
  * Refuted by `Papers.arxiv_2504_03797.one_step_henkin_not_model_false`, `Papers.arxiv_2504_03797.henkin_functor_morphisms_false`, and `Papers.arxiv_2504_03797.henkin_oneStep_functor_morphisms_false`.
  * Sound $\omega$-stage Henkin completeness is imported from `PaperLib.ModelTheory.Decidability.ProofSystem`; quotient equivalence, congruence, and sound evaluation homomorphism (Lemma 0.7, Remark 0.16) are proved in `lem_equiv_relation`, `termRel_funcCong`, `termRel_relCong`, `termEvalHom`, and `henkin_extension_nonvacuity`.

### 4. Non-Uniqueness of $G(T)$ and Ill-Definedness of $G(\phi)$ (Section 1.2 `main.tex:185-197`, Section 3.2 `main.tex:577-610`, Section 4.4 `main.tex:809`, Lemma 0.3 `main.tex:1397-1403`, Definition 0.6 `main.tex:1431-1438`)

* **Source claim**:
  1. The compactness / ultrapower / saturation model $G(T)$ is unique up to isomorphism (claimed even for countable languages under ZFC).
  2. $G(\phi)(\llbracket t \rrbracket_{G(T)}) := \llbracket \phi(t) \rrbracket_{G(T')}$ defines a model homomorphism $G(\phi) : G(T) \to G(T')$.
* **Note**:
  1. Countability + completeness + ZFC do not make models or saturated ultrapowers unique up to isomorphism unless the theory is categorical. Even for the empty theory over `Language.empty` (via `PUnit` vs `Fin 2`) and for the complete countable-language theory `FirstOrder.Arithmetic.trueArithmetic`, saturated ultrapowers exist of strictly different cardinalities (hence non-isomorphic), and `(hyperfilter ℕ).Product (fun _ ↦ ℕ)` is uncountable while `ℕ` is countable.
  2. Closed terms in $L$ need not cover $G(T)$ (`empty_lang_no_closed_terms`: `Language.empty` has no closed terms, yet `G(∅)` is nonempty), and equality $\llbracket t \rrbracket_{G(T)} = \llbracket s \rrbracket_{G(T)}$ in a fixed model $G(T)$ need not be preserved by theory translations (`G_morphism_semantic_eq_not_preserved`).
* **Formalization**:
  * Sound compactness and saturated ultrapowers: `compactness_ultraproduct_model`, `ultrapower_models_theory`, `saturated_ultrapower_model_exists`.
  * Refuted by `Papers.arxiv_2504_03797.compactness_model_not_unique_incomplete`, `Papers.arxiv_2504_03797.compactness_saturated_ultrapowers_not_unique_complete`, `Papers.arxiv_2504_03797.trueArithmetic_nat_not_equiv_hyperfilter_ultrapower`, `Papers.arxiv_2504_03797.empty_lang_no_closed_terms`, and `Papers.arxiv_2504_03797.G_morphism_semantic_eq_not_preserved`.

### 5. Well-Definedness of $\eta_T$ onto $G(T) \models T$ (Proposition 4.2 `main.tex:649-666`, Lemma 0.9 `main.tex:1464-1475`)

* **Source claim**: Whenever $T$ is a consistent first-order theory, $T^*$ is its Henkin extension, and $G(T)$ is a model of $T$ built via compactness/saturation, $T^* \vdash t = s$ implies $\llbracket t \rrbracket_{G(T)} = \llbracket s \rrbracket_{G(T)}$ (`main.tex:650-666`).
* **Note**: A model $G(T) \models T$ need not satisfy the maximal consistent extension $T^*$ (nor expand to the witness constants $c_\varphi$ compatibly with $T^*$). Even when $T$ is complete (`Language.empty.completeTheory (Fin 2)`), distinct maximal Henkin extensions $T^* \vdash c_\varphi = c_\psi$ or $L$-expansions can force $t \sim_T s$ while $\llbracket t \rrbracket_{G(T)} \neq \llbracket s \rrbracket_{G(T)}$.
* **Formalization**:
  * Sound conditional repair (when $M \models T^*$): `Papers.arxiv_2504_03797.eta_well_defined_of_models_extension`.
  * Refuted when $G(T)$ only models $T$: `Papers.arxiv_2504_03797.eta_well_defined_false_complete` and `Papers.arxiv_2504_03797.eta_well_defined_L_terms_false`.

### 6. Evaluation Compatibility and Section 6.2 Fixed-Point Argument (Lemma 4.3 `main.tex:671-723`, Section 6.2 `main.tex:1202-1246`, Proposition 0.10 `main.tex:1477-1486`)

* **Source claim**:
  1. For every function $f \in F(T)^{F(T)}$, there exists a closed term $t_f \in \mathrm{Term}(T^*)$ such that $f = [t_f]$ (`main.tex:688-698`), making $\eta_T$ commute with endofunction application $\mathrm{ev}_{F(T)} : F(T)^{F(T)} \times F(T) \to F(T)$.
  2. Section 6.2 (`main.tex:1202-1246`) draws a diagram where the right vertical arrow is written $\mathrm{ev}_{G(T)} : G(T) \to G(T) \times G(T)$ (`main.tex:1236-1239`), conflicting with $\mathrm{ev}_{G(T)} : G(T) \times G(T) \to G(T)$ in `main.tex:1216`, and concludes that syntactic diagonalization produces fixed points for arbitrary endomorphisms in $G(T)$.
* **Note**:
  1. By Cantor's theorem (`CategoryTheory.Types.cantor_not_surjective`), whenever $F(T)$ has at least two elements, there is no surjection $F(T) \to (F(T) \to F(T))$ and hence no surjective assignment $t_f \mapsto f$ from $\mathrm{Term}(T^*)$ (whose quotient is $F(T)$) onto $F(T)^{F(T)}$.
  2. On any model with at least two distinct elements, an involution swapping two elements is an endomorphism without a fixed point (`sec6_2_evaluation_fixedPoint_false`).
  3. Moreover, the `tikzcd` diagram at `main.tex:1236-1239` reverses the signature direction of $\mathrm{ev}_{G(T)}$ relative to `main.tex:1216`.
* **Formalization**:
  * Sound signature-operation homomorphism: `Papers.arxiv_2504_03797.eta_preserves_operations`.
  * Refuted claims: `Papers.arxiv_2504_03797.henkin_no_surjection_to_endofunctions`, `Papers.arxiv_2504_03797.cantor_no_injection_endofunctions`, and `Papers.arxiv_2504_03797.sec6_2_evaluation_fixedPoint_false`.

### 7. Canonical Representation Property and `F(T) ≃ G(T)` (Theorem 4.5(ii) `main.tex:787-885`, Lemma 0.1 `main.tex:1365-1384`, Proposition 0.8 `main.tex:1451-1460`, Section 6.1 PA and ZF `main.tex:1151-1199, 1512-1556`)

* **Source claim**: Every compactness/saturation model $G(T)$ satisfies the Canonical Representation Property (every element of $G(T)$ is $\llbracket t \rrbracket_{G(T)}$ for some $t \in \mathrm{Term}(T^*)$, and $\llbracket t \rrbracket_{G(T)} = \llbracket s \rrbracket_{G(T)} \implies t \sim_T s$), yielding an isomorphism $\eta_T : F(T) \xrightarrow{\cong} G(T)$ including for $\mathrm{PA}$ (Section 6.1 and Appendix) and $\mathrm{ZF}$ (Section 6.1).
* **Note**: Whenever $T$ admits an infinite model (e.g., `Language.empty`, `peanoTheory`, `trueArithmetic`, syntactic first-order `zfTheory` / `FirstOrder.SetTheory.ZFC.zfcTheory`, or `Language.setTheory.completeTheory ZFSet.{0}`), the compactness/Löwenheim–Skolem/ultrapower theorem produces models and saturated ultrapowers $M_{\mathrm{sat}} \models T$ of strictly larger cardinality than $\mathrm{Term}(T^*)/\sim_T$, falsifying surjectivity of $t \mapsto \llbracket t \rrbracket_{M_{\mathrm{sat}}}$, `CanonicalRep T* M_sat`, and $F(T) \simeq M_{\mathrm{sat}}$. For countable languages, the one-step Henkin term model is countable whereas `(hyperfilter ℕ).Product ℕ` is uncountable (`hyperfilter_nat_uncountable`).
* **Formalization**:
  * Sound conditional equivalence and non-vacuity: `Papers.arxiv_2504_03797.CanonicalRep`, `Papers.arxiv_2504_03797.prop_eta_isomorphism_of_canonicalRep`, `Papers.arxiv_2504_03797.eta_naturality_conditional`, and `Papers.arxiv_2504_03797.canonicalRep_nonvacuity`.
  * General infinite-model refutation: `Papers.arxiv_2504_03797.canonical_representation_infinite_theory_false` and `Papers.arxiv_2504_03797.canonical_representation_hyperfilter_nat_false`.
  * PA and ZF sound + refuted claims: `pa_consistent_and_sound`, `pa_compactness_models_not_unique`, `pa_canonical_representation_false`, `zfTheory`, `zfTheory_subset_zfcTheory`, `zfset_models_zfcTheory`, `zfTheory_subset_completeTheory_zfset`, `zf_theory_consistent_and_zfc_vonNeumann`, `zf_compactness_models_not_unique`, and `zf_canonical_representation_false` (proving syntactic consistency, inclusion into `FirstOrder.SetTheory.ZFC.zfcTheory` and `Language.setTheory.completeTheory ZFSet.{0}`, and non-uniqueness / `CanonicalRep` failure for syntactic `zfTheory`).

### 8. 1-Categorical and 2-Categorical Rigidity (Theorem 5.1 (Rigidity) `main.tex:963-1022`, Theorem 5.2 `main.tex:1033-1135`, Proposition 0.2 `main.tex:1386-1393`, Lemma 0.4 (2-Cat Homotopy Equivalence) `main.tex:1407-1413`, Proposition 0.12 `main.tex:1496-1499`, Theorem 4.5 Step 5 `main.tex:886-898`)

* **Source claim**: Any natural transformation $\theta : F \Rightarrow G$ satisfies $\theta = \eta$ (1-categorical rigidity) and admits a unique invertible modification $\Theta : \theta \Rrightarrow \eta$ in $\mathbf{Fun}(\mathbf{Th}, \mathbf{Mod})$ (2-categorical rigidity, contractible 2-cell spaces).
* **Note**: Even after restricting $\mathbf{Th}$ to the 1-object full subcategory `CompleteFin2Cat` spanned by `completeFin2Theory := Language.empty.completeTheory (Fin 2)`—where a maximal one-step Henkin extension `rigidityHenkinTheory`, a saturated ultrapower `rigidityGCarrier`, `CanonicalRep`, and the canonical natural isomorphism $\eta : F \cong G$ all exist—the nontrivial automorphism swapping the two elements of `Fin 2` yields another natural isomorphism $\theta : F \cong G$ with $\theta \neq \eta$. Moreover, in the functor bicategory `LocallyDiscrete CompleteFin2Cat ⥤ᵖ LocallyDiscrete SameTheoryModel`, a modification $\theta' \longrightarrow \eta'$ exists if and only if $\theta'$ and $\eta'$ agree componentwise (`locallyDiscrete_modification_iff`), so both $\mathrm{Hom}(\theta', \eta')$ and $\mathrm{Hom}(\eta', \theta')$ are empty rather than contractible, and $\theta' \not\cong \eta'$.
* **Formalization**:
  * Refuted by `Papers.arxiv_2504_03797.rigidity_1cat_false` and `Papers.arxiv_2504_03797.rigidity_2cat_false`.

### 9. Modal Kripke Semantics vs. First-Order Henkin Terms (Example 0.13, `main.tex:1503-1510`)

* **Source claim**: Example 0.13 (`main.tex:1503-1510`) states that for a modal theory $T$ interpreted over a Kripke frame $\mathcal{F} = (W, R)$, $G(T)$ assigns truth values to modal formulas at worlds $w \in W$, while $F(T)$ introduces Henkin constants to witness each modal operator, and $\eta_T([t]) := \llbracket t \rrbracket_{G(T)}$ ensures that if two terms are equivalent under $\sim_T$, their Kripke interpretations coincide.
* **Note**: As stated, the example conflates propositional modal logic over Kripke frames (where modal formulas evaluate to truth values at worlds $w \in W$) with first-order Henkin term quotients $\mathrm{Term}(T^*)/\sim_T$ (which require first-order terms rather than modal formulas). In modal logic, the genuine Henkin/Lindenbaum analogue is the canonical Kripke model over maximal $\Lambda$-consistent sets $\Gamma \in \mathrm{MaxConsistent}\;\Lambda$, where $\Lambda$-provable equivalence ($\varphi \leftrightarrow \psi \in \Lambda$) ensures identical truth values both in the canonical Kripke model (`kripke_canonical_truth_equivalence`, `kripke_canonical_logic_equivalence`) and across every Kripke model validating $\Lambda$ (`kripke_model_truth_equivalence_of_valid`). Conversely, equivalence merely inside a chosen maximal consistent extension $\Gamma$ ($\varphi \leftrightarrow \psi \in \Gamma$, the modal counterpart of $T^*$) does not transfer to arbitrary Kripke models of $\Lambda$ (`kripke_mcs_equiv_not_model_invariant`), mirroring `eta_well_defined_false_complete`.
* **Formalization**:
  * Rectified canonical Kripke truth, frame completeness, and general Kripke model equivalence: `Papers.arxiv_2504_03797.kripke_canonical_truth_equivalence`, `Papers.arxiv_2504_03797.kripke_canonical_logic_equivalence`, and `Papers.arxiv_2504_03797.kripke_model_truth_equivalence_of_valid`.
  * Refutation of MCS-equivalence transfer and non-vacuity witness: `Papers.arxiv_2504_03797.kripke_mcs_equiv_not_model_invariant`.

---

### Omitted Strictly Dependent Downstream Claims

The following unconditional downstream theorems in `arXiv:2504.03797v1` rely directly on the refuted cross-theory functoriality of `F, G : Th → Mod`, well-definedness of `η_T` on `G(T) ⊨ T`, `CanonicalRep` / `G(T)` uniqueness, or rigidity, and therefore cannot be instantiated unconditionally without changing the statements:

* Unconditional functorial naturality: Theorem 4.4 (`main.tex:729-782`) and Lemma 0.11 (`main.tex:1488-1494`) (replaced by the conditional per-translation theorem `Papers.arxiv_2504_03797.eta_naturality_conditional`).
* Unconditional natural equivalence: Theorem 4.5(i)–(iii) (`main.tex:787-822`) and Proposition 0.8 (`main.tex:1451-1460`) (replaced by the conditional theorem `Papers.arxiv_2504_03797.prop_eta_isomorphism_of_canonicalRep`).
* Unconditional 1-categorical and 2-categorical rigidity / homotopy equivalence: Theorem 5.1 (Rigidity) (`main.tex:963-1022`), Proposition 0.12 (`main.tex:1496-1499`), Theorem 5.2 (`main.tex:1033-1135`), Proposition 0.2 (`main.tex:1386-1393`), and Lemma 0.4 (2-Cat Homotopy Equivalence) (`main.tex:1407-1413`).

## Source & Attribution

- **Title**: *A 2-Categorical Bridge Between Henkin Constructions and Lawvere's Fixed-Point Theorem: Unifying Completeness and Compactness*
- **Author(s)**: Barreto Joaquim Reizi
- **Copyright**: Copyright © 2025 Barreto Joaquim Reizi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.03797 (`arXiv:2504.03797v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Refuted Key Results

All disproof theorems below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using genuine canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers; full details, non-vacuity witnesses, and sound conditional repairs are recorded in `## Formalization Notes`.

- **Cross-theory functoriality into $\mathbf{Mod}$ (Definition 2.6, `main.tex:391-412, 1258`, `arXiv:2504.03797v1`)**: refuted by `Papers.arxiv_2504_03797.def2_6_no_crossTheory_functor`, `Papers.arxiv_2504_03797.no_modelAssignment_with_hom`, and `Papers.arxiv_2504_03797.no_functor_to_fiberedModel` (even after repairing `SameTheoryModel` to `FiberedModel`; non-vacuity: `Papers.arxiv_2504_03797.consistentTheory_and_sameTheoryModel_nonempty`; see `## Formalization Notes`).
- **Lawvere's fixed-point theorem without point-surjectivity (Section 1.1 `main.tex:111-115`, Section 2.3 `main.tex:436-456`, `arXiv:2504.03797v1`)**: refuted by `Papers.arxiv_2504_03797.lawvere_without_pointSurjective_false` (sound version: `Papers.arxiv_2504_03797.lawvere_fixedPoint_of_isPointSurjective`; see `## Formalization Notes`).
- **One-step Henkin completeness and morphism functoriality $F(\phi)([t]) = [\phi(t)]$ (Section 1.1–1.2 `main.tex:88-99, 151-174`, Section 3.1 `main.tex:516-555`, Definition 0.5 `main.tex:1417-1429`, `arXiv:2504.03797v1`)**: refuted by `Papers.arxiv_2504_03797.one_step_henkin_not_model_false`, `Papers.arxiv_2504_03797.henkin_functor_morphisms_false`, and `Papers.arxiv_2504_03797.henkin_oneStep_functor_morphisms_false` (non-vacuity: `Papers.arxiv_2504_03797.henkin_extension_nonvacuity`; see `## Formalization Notes`).
- **Uniqueness of compactness/saturation model $G(T)$ and well-definedness of $G(\phi)$ (Section 1.2 `main.tex:185-197`, Section 3.2 `main.tex:577-610`, Lemma 0.3 `main.tex:1397-1403`, Definition 0.6 `main.tex:1431-1438`, `arXiv:2504.03797v1`)**: refuted by `Papers.arxiv_2504_03797.compactness_model_not_unique_incomplete`, `Papers.arxiv_2504_03797.compactness_saturated_ultrapowers_not_unique_complete`, `Papers.arxiv_2504_03797.trueArithmetic_nat_not_equiv_hyperfilter_ultrapower`, `Papers.arxiv_2504_03797.empty_lang_no_closed_terms`, and `Papers.arxiv_2504_03797.G_morphism_semantic_eq_not_preserved` (see `## Formalization Notes`).
- **Well-definedness of $\eta_T$ over $G(T) \models T$ (Proposition 4.2 `main.tex:649-666`, Lemma 0.9 `main.tex:1464-1475`, `arXiv:2504.03797v1`)**: refuted by `Papers.arxiv_2504_03797.eta_well_defined_false_complete` and `Papers.arxiv_2504_03797.eta_well_defined_L_terms_false` (sound conditional version for `M ⊨ T*`: `Papers.arxiv_2504_03797.eta_well_defined_of_models_extension`; see `## Formalization Notes`).
- **Endofunction surjection and Section 6.2 diagonal fixed-point evaluation (Lemma 4.3 `main.tex:671-723`, Proposition 0.10 `main.tex:1477-1486`, Section 6.2 `main.tex:1202-1246`, `arXiv:2504.03797v1`)**: refuted by `Papers.arxiv_2504_03797.henkin_no_surjection_to_endofunctions`, `Papers.arxiv_2504_03797.cantor_no_injection_endofunctions`, and `Papers.arxiv_2504_03797.sec6_2_evaluation_fixedPoint_false` (sound operation-preservation homomorphism: `Papers.arxiv_2504_03797.eta_preserves_operations`; see `## Formalization Notes`).
- **Canonical Representation Property and $F(T) \simeq G(T)$ (Theorem 4.5(ii) `main.tex:787-885`, Lemma 0.1 `main.tex:1365-1384`, Proposition 0.8 `main.tex:1451-1460`, Section 6.1 PA & ZF `main.tex:1151-1199, 1512-1556`, `arXiv:2504.03797v1`)**: refuted for every theory with an infinite model by `Papers.arxiv_2504_03797.canonical_representation_infinite_theory_false`, `Papers.arxiv_2504_03797.canonical_representation_hyperfilter_nat_false`, `Papers.arxiv_2504_03797.pa_canonical_representation_false`, `Papers.arxiv_2504_03797.pa_compactness_models_not_unique`, `Papers.arxiv_2504_03797.zf_canonical_representation_false`, and `Papers.arxiv_2504_03797.zf_compactness_models_not_unique` (conditional equivalence & non-vacuity: `Papers.arxiv_2504_03797.prop_eta_isomorphism_of_canonicalRep`, `Papers.arxiv_2504_03797.canonicalRep_nonvacuity`; see `## Formalization Notes`).
- **1-Categorical and 2-Categorical Rigidity (Theorem 5.1 (Rigidity) `main.tex:963-1022`, Theorem 5.2 `main.tex:1033-1135`, Proposition 0.2 `main.tex:1386-1393`, Lemma 0.4 (2-Cat Homotopy Equivalence) `main.tex:1407-1413`, Proposition 0.12 `main.tex:1496-1499`, Theorem 4.5 Step 5 `main.tex:886-898`, `arXiv:2504.03797v1`)**: refuted by `Papers.arxiv_2504_03797.rigidity_1cat_false` and `Papers.arxiv_2504_03797.rigidity_2cat_false` (using `Papers.arxiv_2504_03797.locallyDiscrete_modification_iff`; see `## Formalization Notes`).
- **Modal Kripke interpretation invariance from maximal-consistent equivalence (Example 0.13, `main.tex:1503-1510`, `arXiv:2504.03797v1`)**: rectified from the ill-posed first-order term conflation into canonical Kripke completeness (`Papers.arxiv_2504_03797.kripke_canonical_truth_equivalence`, `Papers.arxiv_2504_03797.kripke_canonical_logic_equivalence`, `Papers.arxiv_2504_03797.kripke_model_truth_equivalence_of_valid`), while transfer from a single maximal consistent extension $\Gamma$ to arbitrary Kripke models validating $\Lambda$ is refuted by `Papers.arxiv_2504_03797.kripke_mcs_equiv_not_model_invariant` (see `## Formalization Notes`).

Downstream results not formalized (depend on refuted cross-theory functoriality of `F, G : Th → Mod`, `G(T)` uniqueness, `CanonicalRep`, or rigidity): Theorem 4.4 (`main.tex:729-782`) and Lemma 0.11 (`main.tex:1488-1494`) as unconditional functorial statements, Theorem 4.5(i)–(iii) (`main.tex:787-822`) and Proposition 0.8 (`main.tex:1451-1460`) as unconditional natural equivalences, Theorem 5.1 (Rigidity) (`main.tex:963-1022`), Proposition 0.12 (`main.tex:1496-1499`), Theorem 5.2 (`main.tex:1033-1135`), Proposition 0.2 (`main.tex:1386-1393`), and Lemma 0.4 (2-Cat Homotopy Equivalence) (`main.tex:1407-1413`).

---

## Module Architecture & Formalized Sound Results

* **Shared reusable prerequisite (`PaperLib/CategoryTheory/Monoidal/LawvereFixedPoint.lean`)**:
  * Proves Lawvere's fixed-point theorem in cartesian monoidal and cartesian closed categories (`CategoryTheory.CartesianMonoidalCategory.exists_fixedPoint_of_rep_diag`, `CategoryTheory.CartesianClosed.exists_fixedPoint_of_isPointSurjective`), specializes to `Type u` and Cantor's theorem (`CategoryTheory.Types.cantor_not_surjective`), and proves hypothesis sharpness (`CategoryTheory.exists_cartesianClosed_endomorphism_without_fixedPoint`).
* **`Papers/arxiv_2504_03797/Categories.lean`**:
  * Sound formalizations of Definitions 2.1–2.5 (`categoryLawsVerified`, `cartesianCurry`, `existsUnique_cartesianClosed_triangle`, `TheoryObj`, `TheoryHom`, `ConsistentTheory`), `SameTheoryModel`, the repaired fibered category `FiberedModel`, Lawvere's fixed-point theorem with `IsPointSurjective`, the Appendix remark on quasi-categories (`quasicategory_weakKan_hornFilling`), and the rectified Appendix Kripke modal logic example (`kripke_canonical_truth_equivalence`, `kripke_canonical_logic_equivalence`, `kripke_model_truth_equivalence_of_valid`, `kripke_mcs_equiv_not_model_invariant`), plus the `Mod` and Lawvere refutations.
* **`Papers/arxiv_2504_03797/HenkinRefutations.lean`**:
  * Sound formalizations of Definition 0.5 term quotients, Lemma 0.7 (`lem_equiv_relation`, congruence lemmas `termRel_funcCong` and `termRel_relCong`, `TermQuotModel`), and Remark 0.16 (`termEvalHom`, `termEvalHom_mk`), plus refutations of one-step Henkin completeness and morphism functoriality.
* **`Papers/arxiv_2504_03797/CompactnessRefutations.lean`**:
  * Sound compactness ultraproducts (`compactness_ultraproduct_model`), Łoś ultrapower preservation (`ultrapower_models_theory`), saturated ultrapowers (`saturated_ultrapower_model_exists`), conditional well-definedness (`eta_well_defined_of_models_extension`), signature-homomorphism preservation (`eta_preserves_operations`), conditional isomorphism (`CanonicalRep`, `prop_eta_isomorphism_of_canonicalRep`), and conditional naturality (`eta_naturality_conditional`), plus the `G(T)`, `G(φ)`, `η_T`, evaluation-compatibility, and `CanonicalRep` refutations.
* **`Papers/arxiv_2504_03797/RigidityAndExamples.lean`**:
  * Sound Section 5.1 bicategory pentagon and triangle laws (`twoCategory_coherence_laws`), the 1-object full subcategory `CompleteFin2Cat` and `rigidityHenkinTheory`, Section 6.1 PA and syntactic ZF/ZFC consistency and soundness (`pa_consistent_and_sound`, `zfTheory`, `zfTheory_subset_zfcTheory`, `zfset_models_zfcTheory`, `zfTheory_subset_completeTheory_zfset`, `zf_theory_consistent_and_zfc_vonNeumann`), and the 1-categorical/2-categorical rigidity and PA/ZF refutations.
