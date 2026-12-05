module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Sariev, "On some properties of
   probability kernels", arXiv:2503.20489, https://arxiv.org/abs/2503.20489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20489.Introduction

import Mathlib.Probability.Kernel.CompProdEqIff
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.Probability.Kernel.PMF

/-!
# Relations Between Kernel Properties and Atoms

Formalization of Section 2 (`section:connections`) of Hristo Sariev, *On some properties of
probability kernels* (`arXiv:2503.20489`, 2025-03-26): the atom structure of $\sigma(R)$, the
equivalence between `(SR)` plus `(S)` on $\sigma(R)$ and `(T)` on $\sigma(R)$-atoms, and the
separating examples on countable spaces, $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$, and `Fin 3`.

## Main declarations

- `Papers.arxiv_2503_20489.measurableAtom_sigmaAlgebra_eq`,
  `Papers.arxiv_2503_20489.measurable_apply_measurableAtom_sigmaAlgebra`: Lemma 2
  (`lemma:connections:atoms_R`).
- `Papers.arxiv_2503_20489.measurableAtom_sigmaAlgebra_eq_of_everywhere_selfCompatible`: Remark
  after Lemma 2 under `(SC)` everywhere.
- `Papers.arxiv_2503_20489.subset_measurableAtom_sigmaAlgebra_iff`: Lemma 3
  (`lemma:connections:constant`).
- `Papers.arxiv_2503_20489.IsSelfReversible.isAETotalOnAtoms_sigmaAlgebra`,
  `Papers.arxiv_2503_20489.IsAETotalOnAtoms.isSelfReversible_and_isReversible_trim`: Theorem 4
  (`result:connections:reverse<->total`).
- `Papers.arxiv_2503_20489.countable_isSelfReversible_apply_measurableAtom_eq_zero_or_one`,
  `Papers.arxiv_2503_20489.countableCounterexampleKernel`: Example 5
  (`example:connections:countable`) and closing remark.
- `Papers.arxiv_2503_20489.diffuseMixMeasure`, `Papers.arxiv_2503_20489.nullOrFullSigmaAlgebra`,
  `Papers.arxiv_2503_20489.improperExampleKernel`: Example 6 (`example:connections:improper`).
- `Papers.arxiv_2503_20489.blockThreeKernel_isAETotalOnAtoms`,
  `Papers.arxiv_2503_20489.blockThreeKernel_invariant_iff`,
  `Papers.arxiv_2503_20489.blockThreeKernel_isReversible_iff`: Example 7
  (`example:connections:three_colors`).

## Source correspondence

- `proper_rcd.tex`, Section `\ref{section:connections}`
  (Lemma `\ref{lemma:connections:atoms_R}`, Remark, Lemma `\ref{lemma:connections:constant}`,
  Theorem `\ref{result:connections:reverse<->total}`, Examples
  `\ref{example:connections:countable}`, `\ref{example:connections:improper}`,
  `\ref{example:connections:three_colors}`, and closing remark).

## Formalization Notes

- In Example 7 (`example:connections:three_colors`, `proper_rcd.tex`, line 278), the paper claims
  `Kernel.blockThreeKernel` satisfies `(R)` or `(S)` only when $\nu$ is uniform on $\{1, 2, 3\}$.
  In fact, `(S)` and `(R)` hold iff $\nu(\{2\}) = \nu(\{3\})$ (in `Fin 3`, $\nu(\{1\}) =
  \nu(\{2\})$), allowing arbitrary mass on the first state (e.g. $\nu = \delta_0$).
-/

public section

namespace Papers.arxiv_2503_20489

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

section AtomsAndConstant

variable {X : Type*} [mX : MeasurableSpace X]

/-- **Lemma 2 (`lemma:connections:atoms_R`), part 1**: for every $x \in X$, the
`R.sigmaAlgebra`-atom $[x]_{\sigma(R)}$ coincides with the fiber $\{y \in X : R_y = R_x\}$. -/
theorem measurableAtom_sigmaAlgebra_eq (R : Kernel X X) (x : X) :
    @measurableAtom X R.sigmaAlgebra x = { y : X | R y = R x } :=
  R.measurableAtom_sigmaAlgebra_eq x

/-- **Lemma 2 (`lemma:connections:atoms_R`), part 2**: on a countably generated space, the map
$x \mapsto R_x([x]_{\sigma(R)})$ is $\sigma(R)$-measurable. -/
theorem measurable_apply_measurableAtom_sigmaAlgebra (R : Kernel X X) [CountablyGenerated X]
    [IsFiniteKernel R] :
    Measurable[R.sigmaAlgebra] (fun x : X ↦ R x (@measurableAtom X R.sigmaAlgebra x)) :=
  R.measurable_apply_measurableAtom_sigmaAlgebra

/-- **Remark after Lemma 2**: if `R` satisfies `(SC)` everywhere ($R \circ_{\mathrm{k}} R = R$),
then $\sigma(R)$-atoms are determined by agreement on $\sigma(R)$-measurable sets alone. -/
theorem measurableAtom_sigmaAlgebra_eq_of_everywhere_selfCompatible (R : Kernel X X)
    (hSC : R ∘ₖ R = R) (x : X) :
    @measurableAtom X R.sigmaAlgebra x =
      { y : X | ∀ A : Set X, MeasurableSet[R.sigmaAlgebra] A → R y A = R x A } :=
  R.measurableAtom_sigmaAlgebra_eq_of_comp_eq hSC x

/-- **Lemma 3 (`lemma:connections:constant`)**: for any sub-$\sigma$-algebra `m` and $x \in X$,
$[x]_m \subseteq [x]_{\sigma(R)}$ if and only if $R_{x'} = R_x$ for all $x' \in [x]_m$. -/
theorem subset_measurableAtom_sigmaAlgebra_iff (R : Kernel X X) (m : MeasurableSpace X)
    (x : X) :
    @measurableAtom X m x ⊆ @measurableAtom X (@Kernel.sigmaAlgebra X X mX mX R) x ↔
      ∀ x' ∈ @measurableAtom X m x, R x' = R x :=
  @Kernel.subset_measurableAtom_sigmaAlgebra_iff X X mX mX R m x

end AtomsAndConstant

section ReversibilityAndTotality

variable {X : Type*} [mX : MeasurableSpace X]

private lemma measurableSet_isReversible_apply [CountablyGenerated X]
    (R : Kernel X X) [IsMarkovKernel R] :
    MeasurableSet[R.sigmaAlgebra] { x : X | R.IsReversible (R x) } := by
  obtain ⟨𝒞, h𝒞_count, h𝒞_pi, h𝒞_univ, h𝒞_gen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := X)
  have h_eq : { x : X | R.IsReversible (R x) } =
      ⋂ A ∈ 𝒞, ⋂ B ∈ 𝒞,
        { x : X | ∫⁻ y in A, R y B ∂(R x) = ∫⁻ y in B, R y A ∂(R x) } := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hrev A hA B hB ↦ hrev (h𝒞_gen ▸ measurableSet_generateFrom hA)
      (h𝒞_gen ▸ measurableSet_generateFrom hB), fun h ↦ ?_⟩
    rw [isReversible_iff_map_swap_compProd]
    refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) 𝒞 𝒞) (fun _ ↦ Set.univ) ?_ ?_
        (iUnion_const _) (fun _ ↦ ⟨Set.univ, h𝒞_univ, Set.univ, h𝒞_univ, Set.univ_prod_univ⟩)
        (fun _ ↦ measure_ne_top _ _) ?_
    · exact (generateFrom_eq_prod h𝒞_gen.symm h𝒞_gen.symm
        ⟨fun _ ↦ Set.univ, fun _ ↦ h𝒞_univ, iUnion_const _⟩
        ⟨fun _ ↦ Set.univ, fun _ ↦ h𝒞_univ, iUnion_const _⟩).symm
    · exact h𝒞_pi.prod h𝒞_pi
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      have hA_m : MeasurableSet A := h𝒞_gen ▸ measurableSet_generateFrom hA
      have hB_m : MeasurableSet B := h𝒞_gen ▸ measurableSet_generateFrom hB
      rw [Measure.map_apply measurable_swap (hA_m.prod hB_m), Set.preimage_swap_prod,
        Measure.compProd_apply_prod hB_m hA_m, Measure.compProd_apply_prod hA_m hB_m]
      exact h B hB A hA
  rw [h_eq]
  have hm_int : ∀ U V : Set X, MeasurableSet U → MeasurableSet V →
      Measurable[R.sigmaAlgebra] (fun x ↦ ∫⁻ y in U, R y V ∂(R x)) := by
    intro U V hU hV
    have h_rew : (fun x ↦ ∫⁻ y in U, R y V ∂(R x)) =
        fun x ↦ ∫⁻ y, U.indicator (fun z ↦ R z V) y ∂(R x) :=
      funext fun x ↦ (lintegral_indicator hU _).symm
    rw [h_rew]
    exact R.measurable_lintegral_sigmaAlgebra ((R.measurable_coe hV).indicator hU)
  refine MeasurableSet.biInter h𝒞_count fun A hA ↦ MeasurableSet.biInter h𝒞_count fun B hB ↦ ?_
  have hA_m : MeasurableSet A := h𝒞_gen ▸ measurableSet_generateFrom hA
  have hB_m : MeasurableSet B := h𝒞_gen ▸ measurableSet_generateFrom hB
  exact measurableSet_eq_fun (hm_int A B hA_m hB_m) (hm_int B A hB_m hA_m)

private lemma exists_invariant_full_chain {R : Kernel X X} [IsMarkovKernel R]
    {ν : Measure X} [IsProbabilityMeasure ν]
    (hS : ∀ A : Set X, MeasurableSet[R.sigmaAlgebra] A → ∫⁻ x, R x A ∂ν = ν A)
    {C₀ : Set X} (hC₀m : MeasurableSet[R.sigmaAlgebra] C₀) (hC₀_one : ν C₀ = 1) :
    ∃ C_star : Set X, MeasurableSet[R.sigmaAlgebra] C_star ∧ ν C_star = 1 ∧
      C_star ⊆ C₀ ∧ ∀ x ∈ C_star, R x C_star = 1 := by
  let C : ℕ → Set X := Nat.rec C₀ (fun _ S ↦ S ∩ { x : X | R x S = 1 })
  have hC_meas : ∀ n : ℕ, MeasurableSet[R.sigmaAlgebra] (C n) := by
    intro n; induction n with
    | zero => exact hC₀m
    | succ n ih =>
      exact @MeasurableSet.inter X R.sigmaAlgebra _ _ ih
        (measurableSet_eq_fun (R.measurable_apply_sigmaAlgebra (R.sigmaAlgebra_le _ ih))
          measurable_const)
  have hC_one : ∀ n : ℕ, ν (C n) = 1 := by
    intro n; induction n with
    | zero => exact hC₀_one
    | succ n ih =>
      have hCn_mX : MeasurableSet (C n) := R.sigmaAlgebra_le _ (hC_meas n)
      have h_sum : ∫⁻ x, R x (C n) ∂ν + ∫⁻ x, (1 - R x (C n)) ∂ν = 1 := by
        rw [← lintegral_add_left (R.measurable_coe hCn_mX),
          (funext fun _ ↦ add_tsub_cancel_of_le prob_le_one :
            (fun x ↦ R x (C n) + (1 - R x (C n))) = fun _ ↦ (1 : ℝ≥0∞)),
          lintegral_const, measure_univ, one_mul]
      rw [hS (C n) (hC_meas n), ih] at h_sum
      have h_zero : ∫⁻ x, (1 - R x (C n)) ∂ν = 0 :=
        (ENNReal.add_right_inj (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).mp (h_sum.trans (add_zero 1).symm)
      have h_ae_eq : ∀ᵐ x ∂ν, R x (C n) = 1 :=
        ((lintegral_eq_zero_iff (measurable_const.sub (R.measurable_coe hCn_mX))).mp h_zero).mono
          fun _ hx ↦ le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hx)
      have h_ae_Cn : ∀ᵐ x ∂ν, x ∈ C n := ae_iff.mpr ((prob_compl_eq_zero_iff hCn_mX).mpr ih)
      have h_ae_succ : ∀ᵐ x ∂ν, x ∈ C (n + 1) := by
        filter_upwards [h_ae_Cn, h_ae_eq] with x hx1 hx2 using ⟨hx1, hx2⟩
      rw [← prob_compl_eq_zero_iff (R.sigmaAlgebra_le _ (hC_meas (n + 1)))]
      rwa [ae_iff] at h_ae_succ
  refine ⟨⋂ n : ℕ, C n, MeasurableSet.iInter hC_meas, ?_, iInter_subset C 0, fun x hx ↦ ?_⟩
  · rw [← prob_compl_eq_zero_iff (R.sigmaAlgebra_le _ (MeasurableSet.iInter hC_meas)), compl_iInter]
    exact measure_iUnion_null fun n ↦
      (prob_compl_eq_zero_iff (R.sigmaAlgebra_le _ (hC_meas n))).mpr (hC_one n)
  · rw [← prob_compl_eq_zero_iff (R.sigmaAlgebra_le _ (MeasurableSet.iInter hC_meas)), compl_iInter]
    refine measure_iUnion_null fun n ↦ ?_
    rw [prob_compl_eq_zero_iff (R.sigmaAlgebra_le _ (hC_meas n))]
    exact (mem_iInter.mp hx (n + 1)).2

private lemma lintegral_compProd_swap_mul {R : Kernel X X} [IsMarkovKernel R]
    {μ : Measure X} [IsFiniteMeasure μ] (hrev : R.IsReversible μ)
    {f : X → ℝ≥0∞} (hf : Measurable f)
    {g : X → X → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ a, f a * (∫⁻ b, g a b ∂(R a)) ∂μ = ∫⁻ b, (∫⁻ a, f a * g a b ∂(R b)) ∂μ := by
  have h1 : ∫⁻ p, f p.1 * g p.1 p.2 ∂(μ ⊗ₘ R) =
      ∫⁻ a, f a * (∫⁻ b, g a b ∂(R a)) ∂μ := by
    rw [Measure.lintegral_compProd
      (f := fun p : X × X ↦ f p.1 * g p.1 p.2) ((hf.comp measurable_fst).mul hg)]
    dsimp only
    exact lintegral_congr fun a ↦ lintegral_const_mul _ (hg.comp measurable_prodMk_left)
  have h2 : ∫⁻ p, f p.1 * g p.1 p.2 ∂((μ ⊗ₘ R).map Prod.swap) =
      ∫⁻ b, (∫⁻ a, f a * g a b ∂(R b)) ∂μ := by
    rw [lintegral_map (f := fun p : X × X ↦ f p.1 * g p.1 p.2)
        ((hf.comp measurable_fst).mul hg) measurable_swap]
    dsimp only [Prod.swap]
    rw [Measure.lintegral_compProd
      (f := fun p : X × X ↦ f p.2 * g p.2 p.1)
      (((hf.comp measurable_fst).mul hg).comp measurable_swap)]
  rw [← h1, ← h2, isReversible_iff_map_swap_compProd.mp hrev]

private lemma compProd_comap_apply_prod {R : Kernel X X} [IsMarkovKernel R]
    {μ : Measure X} [IsFiniteMeasure μ] {φ : X × X → X} (hφ : Measurable φ)
    {A B W : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hW : MeasurableSet W) :
    ((μ ⊗ₘ R) ⊗ₘ (R.comap φ hφ)) ((A ×ˢ B) ×ˢ W) =
      ∫⁻ y, A.indicator 1 y *
        (∫⁻ z, B.indicator 1 z * (∫⁻ v, W.indicator 1 v ∂(R (φ (y, z)))) ∂(R y)) ∂μ := by
  rw [Measure.compProd_apply_prod (hA.prod hB) hW, ← lintegral_indicator (hA.prod hB)]
  have h_rew : (fun p : X × X ↦ (A ×ˢ B).indicator (fun q ↦ (R.comap φ hφ) q W) p) =
      fun p : X × X ↦ A.indicator 1 p.1 *
        (B.indicator 1 p.2 * ∫⁻ v, W.indicator 1 v ∂(R (φ p))) := by
    ext ⟨y, z⟩
    simp only [Kernel.comap_apply, lintegral_indicator hW]
    by_cases hy : y ∈ A <;> by_cases hz : z ∈ B <;> simp [hy, hz]
  have hw : Measurable (W.indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator hW
  have h_prod_meas : Measurable fun p : X × X ↦
      A.indicator (1 : X → ℝ≥0∞) p.1 *
        (B.indicator (1 : X → ℝ≥0∞) p.2 * ∫⁻ v, W.indicator (1 : X → ℝ≥0∞) v ∂R (φ p)) :=
    ((measurable_const.indicator hA).comp measurable_fst).mul
      (((measurable_const.indicator hB).comp measurable_snd).mul
        ((Measure.measurable_lintegral hw).comp (R.measurable.comp hφ)))
  rw [h_rew, Measure.lintegral_compProd h_prod_meas]
  dsimp only
  exact lintegral_congr fun y ↦ lintegral_const_mul _
    ((measurable_const.indicator hB).mul
      ((Measure.measurable_lintegral hw).comp (R.measurable.comp (hφ.comp measurable_prodMk_left))))

private lemma compProd_comap_snd_eq_fst_of_isReversible {R : Kernel X X} [IsMarkovKernel R]
    {μ : Measure X} [IsFiniteMeasure μ] (hrev : R.IsReversible μ)
    (hrev_ae : ∀ᵐ y ∂μ, R.IsReversible (R y)) :
    (μ ⊗ₘ R) ⊗ₘ (R.comap Prod.snd measurable_snd) =
      (μ ⊗ₘ R) ⊗ₘ (R.comap Prod.fst measurable_fst) := by
  let 𝒞₁ : Set (Set X) := { W : Set X | MeasurableSet W }
  let 𝒞₂ : Set (Set (X × X)) := image2 (· ×ˢ ·) 𝒞₁ 𝒞₁
  have h_gen₁ : generateFrom 𝒞₁ = mX := generateFrom_measurableSet
  have h_univ₁ : Set.univ ∈ 𝒞₁ := MeasurableSet.univ
  have h_univ₂ : Set.univ ∈ 𝒞₂ := ⟨Set.univ, h_univ₁, Set.univ, h_univ₁, Set.univ_prod_univ⟩
  have h_prod : generateFrom 𝒞₂ = mX.prod mX :=
    generateFrom_eq_prod h_gen₁ h_gen₁
      ⟨fun _ ↦ Set.univ, fun _ ↦ h_univ₁, iUnion_const _⟩
      ⟨fun _ ↦ Set.univ, fun _ ↦ h_univ₁, iUnion_const _⟩
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) 𝒞₂ 𝒞₁) (fun _ ↦ Set.univ)
      ?_ ?_ (iUnion_const _) (fun _ ↦ ⟨Set.univ, h_univ₂, Set.univ, h_univ₁, Set.univ_prod_univ⟩)
      (fun _ ↦ measure_ne_top _ _) ?_
  · exact (generateFrom_eq_prod h_prod h_gen₁
      ⟨fun _ ↦ Set.univ, fun _ ↦ h_univ₂, iUnion_const _⟩
      ⟨fun _ ↦ Set.univ, fun _ ↦ h_univ₁, iUnion_const _⟩).symm
  · exact (IsPiSystem.prod (fun _ h₁ _ h₂ _ ↦ MeasurableSet.inter h₁ h₂)
      (fun _ h₁ _ h₂ _ ↦ MeasurableSet.inter h₁ h₂)).prod
      (fun _ h₁ _ h₂ _ ↦ MeasurableSet.inter h₁ h₂)
  · rintro _ ⟨_, ⟨A, hA, B, hB, rfl⟩, W, hW, rfl⟩
    rw [compProd_comap_apply_prod measurable_snd hA hB hW,
      compProd_comap_apply_prod measurable_fst hA hB hW]
    let a : X → ℝ≥0∞ := A.indicator 1
    let b : X → ℝ≥0∞ := B.indicator 1
    let w : X → ℝ≥0∞ := W.indicator 1
    have ha : Measurable a := measurable_const.indicator hA
    have hb : Measurable b := measurable_const.indicator hB
    have hw : Measurable w := measurable_const.indicator hW
    have hm_int : ∀ {f : X → ℝ≥0∞}, Measurable f → Measurable fun y ↦ ∫⁻ z, f z ∂(R y) :=
      fun hf ↦ (Measure.measurable_lintegral hf).comp R.measurable
    have h_swap_inner : ∀ {p q r : X → ℝ≥0∞}, Measurable q → Measurable r →
        ∫⁻ y, p y * (∫⁻ z, q z * (∫⁻ v, r v ∂(R z)) ∂(R y)) ∂μ =
          ∫⁻ y, p y * (∫⁻ v, r v * (∫⁻ z, q z ∂(R v)) ∂(R y)) ∂μ := by
      intro p q r hq hr
      refine lintegral_congr_ae (hrev_ae.mono fun y hy ↦ ?_)
      dsimp only; congr 1
      rw [lintegral_compProd_swap_mul hy (g := fun _ v ↦ r v) hq (hr.comp measurable_snd)]
      exact lintegral_congr fun v ↦ by rw [lintegral_mul_const _ hq, mul_comm _ (r v)]
    have h_swap_outer : ∀ {p q r : X → ℝ≥0∞}, Measurable p → Measurable q → Measurable r →
        ∫⁻ y, p y * (∫⁻ v, q v * (∫⁻ z, r z ∂(R v)) ∂(R y)) ∂μ =
          ∫⁻ v, q v * (∫⁻ y, p y * (∫⁻ z, r z ∂(R v)) ∂(R v)) ∂μ := by
      intro p q r hp hq hr
      rw [lintegral_compProd_swap_mul hrev (g := fun _ v ↦ q v * ∫⁻ z, r z ∂(R v)) hp
        ((hq.comp measurable_snd).mul ((hm_int hr).comp measurable_snd))]
      refine lintegral_congr fun v ↦ ?_
      simp_rw [mul_left_comm (p _) (q v)]
      exact lintegral_const_mul _ (hp.mul measurable_const)
    have h3 : ∫⁻ v, w v * (∫⁻ y, a y * (∫⁻ z, b z ∂(R v)) ∂(R v)) ∂μ =
        ∫⁻ z, b z * (∫⁻ v, w v * (∫⁻ y, a y ∂(R v)) ∂(R z)) ∂μ := by
      have h_sym : ∫⁻ v, w v * (∫⁻ y, a y * (∫⁻ z, b z ∂(R v)) ∂(R v)) ∂μ =
          ∫⁻ v, w v * (∫⁻ z, b z * (∫⁻ y, a y ∂(R v)) ∂(R v)) ∂μ := by
        refine lintegral_congr fun v ↦ ?_; congr 1
        rw [lintegral_mul_const _ ha, lintegral_mul_const _ hb, mul_comm]
      rw [h_sym, lintegral_compProd_swap_mul hrev (g := fun v z ↦ b z * ∫⁻ y, a y ∂(R v)) hw
        ((hb.comp measurable_snd).mul ((hm_int ha).comp measurable_fst))]
      refine lintegral_congr fun z ↦ ?_
      simp_rw [mul_left_comm (w _) (b z)]
      exact lintegral_const_mul _ (hw.mul (hm_int ha))
    exact (h_swap_inner hb hw).trans ((h_swap_outer ha hw hb).trans
      (h3.trans ((h_swap_inner hw ha).trans (h_swap_outer hb ha hw))))

private lemma ae_apply_measurableAtom_eq_one_of_isReversible [CountablyGenerated X]
    {R : Kernel X X} [IsMarkovKernel R] {μ : Measure X} [IsFiniteMeasure μ]
    (hrev : R.IsReversible μ) (hrev_ae : ∀ᵐ y ∂μ, R.IsReversible (R y)) :
    ∀ᵐ y ∂μ, R y (@measurableAtom X R.sigmaAlgebra y) = 1 := by
  have h_ae_ker := Kernel.ae_eq_of_compProd_eq
    (compProd_comap_snd_eq_fst_of_isReversible hrev hrev_ae)
  have hS_meas : MeasurableSet { p : X × X | R p.2 = R p.1 } :=
    measurable_swap ((MeasurableSpace.prod_mono R.sigmaAlgebra_le R.sigmaAlgebra_le) _
      R.measurableSet_prod_kernel_eq_sigmaAlgebra)
  have h_iter : ∀ᵐ y ∂μ, ∀ᵐ z ∂(R y), R z = R y :=
    (Measure.ae_compProd_iff hS_meas).mp h_ae_ker
  filter_upwards [h_iter] with y hy
  have h_atom_meas : MeasurableSet (@measurableAtom X R.sigmaAlgebra y) :=
    R.sigmaAlgebra_le _ (R.measurableSet_measurableAtom_sigmaAlgebra y)
  rw [← prob_compl_eq_zero_iff h_atom_meas, R.measurableAtom_sigmaAlgebra_eq y]
  rwa [ae_iff] at hy

/-- **Theorem 4 (`result:connections:reverse<->total`), part (i)**: on a countably generated space,
if a Markov kernel `R` satisfies `(SR)` w.r.t. a probability measure `ν` and `(S)` w.r.t.
`ν.trim R.sigmaAlgebra_le`, then `R` satisfies `(T)` w.r.t. `R.sigmaAlgebra`. -/
theorem IsSelfReversible.isAETotalOnAtoms_sigmaAlgebra [CountablyGenerated X]
    {R : Kernel X X} [IsMarkovKernel R] {ν : Measure X} [IsProbabilityMeasure ν]
    (hSR : IsSelfReversible R ν)
    (hS : (trimSelfKernel R R.sigmaAlgebra_le le_rfl).Invariant (ν.trim R.sigmaAlgebra_le)) :
    IsAETotalOnAtoms R ν R.sigmaAlgebra := by
  rw [isSelfReversible_def] at hSR
  have hS_iff := (invariant_trimSelfKernel_iff R R.sigmaAlgebra_le le_rfl ν).mp hS
  let C₀ : Set X := { x : X | R.IsReversible (R x) }
  have hC₀m : MeasurableSet[R.sigmaAlgebra] C₀ := measurableSet_isReversible_apply R
  have hC₀_one : ν C₀ = 1 :=
    (prob_compl_eq_zero_iff (R.sigmaAlgebra_le C₀ hC₀m)).mp (ae_iff.mp hSR)
  obtain ⟨C_star, hC_star_m, hC_star_one, hC_star_sub, hC_star_self⟩ :=
    exists_invariant_full_chain hS_iff hC₀m hC₀_one
  let G₀ : Set X := { y : X | R y (@measurableAtom X R.sigmaAlgebra y) = 1 }
  have hG₀m : MeasurableSet[R.sigmaAlgebra] G₀ :=
    measurableSet_eq_fun R.measurable_apply_measurableAtom_sigmaAlgebra measurable_const
  have hG₀_one : ν G₀ = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [← hS_iff G₀ hG₀m]
    calc (1 : ℝ≥0∞)
        = ν C_star := hC_star_one.symm
      _ = ∫⁻ _ in C_star, (1 : ℝ≥0∞) ∂ν := by rw [setLIntegral_const C_star 1, one_mul]
      _ ≤ ∫⁻ x in C_star, R x G₀ ∂ν := by
          refine setLIntegral_mono' (R.sigmaAlgebra_le C_star hC_star_m) fun x hx ↦ ?_
          have h_mem : ∀ᵐ y ∂(R x), y ∈ C_star := by
            rw [ae_iff]
            exact (prob_compl_eq_zero_iff (R.sigmaAlgebra_le C_star hC_star_m)).mpr
              (hC_star_self x hx)
          have hae := ae_apply_measurableAtom_eq_one_of_isReversible (hC_star_sub hx)
            (h_mem.mono fun _ hy ↦ hC_star_sub hy)
          exact le_of_eq
            ((prob_compl_eq_zero_iff (R.sigmaAlgebra_le G₀ hG₀m)).mp (ae_iff.mp hae)).symm
      _ ≤ ∫⁻ x, R x G₀ ∂ν := setLIntegral_le_lintegral _ _
  rw [isAETotalOnAtoms_def]
  exact ⟨G₀, hG₀m, hG₀_one, fun x hx ↦ ⟨R.measurableSet_measurableAtom_sigmaAlgebra x, hx⟩⟩

/-- **Theorem 4 (`result:connections:reverse<->total`), part (i) (full stationarity variant)**:
`(SR)` and `(S)` w.r.t. `ν` imply `(T)` w.r.t. `R.sigmaAlgebra`. -/
theorem IsSelfReversible.isAETotalOnAtoms_sigmaAlgebra_of_invariant [CountablyGenerated X]
    {R : Kernel X X} [IsMarkovKernel R] {ν : Measure X} [IsProbabilityMeasure ν]
    (hSR : IsSelfReversible R ν) (hS : R.Invariant ν) :
    IsAETotalOnAtoms R ν R.sigmaAlgebra :=
  hSR.isAETotalOnAtoms_sigmaAlgebra
    (invariant_trimSelfKernel_of_invariant R.sigmaAlgebra_le le_rfl hS)

/-- **Theorem 4 (`result:connections:reverse<->total`), part (ii)**: if a Markov kernel `R`
satisfies `(T)` w.r.t. `R.sigmaAlgebra`, then `R` satisfies `(SR)` (both on `(X, mX)` and on
`(X, R.sigmaAlgebra)`) and `(R)` w.r.t. `ν.trim R.sigmaAlgebra_le`. -/
theorem IsAETotalOnAtoms.isSelfReversible_and_isReversible_trim
    {R : Kernel X X} [IsMarkovKernel R] {ν : Measure X} [IsProbabilityMeasure ν]
    (hT : IsAETotalOnAtoms R ν R.sigmaAlgebra) :
    IsSelfReversible R ν ∧
      @IsSelfReversible X R.sigmaAlgebra
        (trimSelfKernel R R.sigmaAlgebra_le le_rfl) (ν.trim R.sigmaAlgebra_le) ∧
      (trimSelfKernel R R.sigmaAlgebra_le le_rfl).IsReversible (ν.trim R.sigmaAlgebra_le) := by
  obtain ⟨G, hGm, hG_one, h_atom⟩ := (isAETotalOnAtoms_def R ν R.sigmaAlgebra).mp hT
  have hG_mX : MeasurableSet G := R.sigmaAlgebra_le G hGm
  have hG_compl : ν Gᶜ = 0 := (prob_compl_eq_zero_iff (μ := ν) hG_mX).mpr hG_one
  have h_pt : ∀ x ∈ G, R.IsReversible (R x) := by
    intro x hx
    obtain ⟨h_am, h_a1⟩ := h_atom x hx
    have h_ae : ∀ᵐ y ∂(R x), R y = R x := by
      rw [ae_iff]
      have h_eq : { y : X | ¬ R y = R x } = (@measurableAtom X R.sigmaAlgebra x)ᶜ := by
        rw [R.measurableAtom_sigmaAlgebra_eq x]; rfl
      rw [h_eq, prob_compl_eq_zero_iff (R.sigmaAlgebra_le _ h_am)]
      exact h_a1
    intro A B hA hB
    have h_lhs : ∫⁻ y in A, R y B ∂(R x) = R x B * R x A := by
      rw [setLIntegral_congr_fun_ae hA (h_ae.mono fun y hy _ ↦ congrArg (fun κ ↦ κ B) hy),
        setLIntegral_const A (R x B)]
    have h_rhs : ∫⁻ y in B, R y A ∂(R x) = R x A * R x B := by
      rw [setLIntegral_congr_fun_ae hB (h_ae.mono fun y hy _ ↦ congrArg (fun κ ↦ κ A) hy),
        setLIntegral_const B (R x A)]
    rw [h_lhs, h_rhs, mul_comm]
  have hSR : IsSelfReversible R ν := by
    rw [isSelfReversible_def, ae_iff]
    exact measure_mono_null (show _ ⊆ Gᶜ from fun x hx hmem ↦ hx (h_pt x hmem)) hG_compl
  have hSR_trim : @IsSelfReversible X R.sigmaAlgebra
      (trimSelfKernel R R.sigmaAlgebra_le le_rfl) (ν.trim R.sigmaAlgebra_le) := by
    rw [@isSelfReversible_def X R.sigmaAlgebra, ae_iff]
    refine measure_mono_null (show _ ⊆ Gᶜ from fun x hx hmem ↦ hx fun A B hA hB ↦ ?_) ?_
    · have h_congr_B : (fun y ↦ trimSelfKernel R R.sigmaAlgebra_le le_rfl y B) =
          fun y ↦ R y B := funext fun y ↦ trimSelfKernel_apply_apply R _ _ y hB
      have h_congr_A : (fun y ↦ trimSelfKernel R R.sigmaAlgebra_le le_rfl y A) =
          fun y ↦ R y A := funext fun y ↦ trimSelfKernel_apply_apply R _ _ y hA
      rw [h_congr_B, h_congr_A, trimSelfKernel_apply,
        @setLIntegral_trim X R.sigmaAlgebra mX (R x) R.sigmaAlgebra_le _
          (R.measurable_apply_sigmaAlgebra (R.sigmaAlgebra_le B hB)) A hA,
        @setLIntegral_trim X R.sigmaAlgebra mX (R x) R.sigmaAlgebra_le _
          (R.measurable_apply_sigmaAlgebra (R.sigmaAlgebra_le A hA)) B hB]
      exact h_pt x hmem (R.sigmaAlgebra_le A hA) (R.sigmaAlgebra_le B hB)
    · rwa [trim_measurableSet_eq R.sigmaAlgebra_le (@MeasurableSet.compl X G R.sigmaAlgebra hGm)]
  obtain ⟨F, hFm, hF_one, hF_prop⟩ :=
    (isAEProper_def R ν R.sigmaAlgebra).mp (hT.isAEProper R.sigmaAlgebra_le)
  have h_ae_F : ∀ᵐ x ∂ν, x ∈ F :=
    ae_iff.mpr ((prob_compl_eq_zero_iff (μ := ν) (R.sigmaAlgebra_le F hFm)).mpr hF_one)
  have hR_trim :
      (trimSelfKernel R R.sigmaAlgebra_le le_rfl).IsReversible (ν.trim R.sigmaAlgebra_le) := by
    rw [isReversible_trimSelfKernel_iff]
    intro D E hD hE
    have hD_mX : MeasurableSet D := R.sigmaAlgebra_le D hD
    have hE_mX : MeasurableSet E := R.sigmaAlgebra_le E hE
    rw [setLIntegral_congr_fun_ae hD_mX (h_ae_F.mono fun x hx _ ↦ hF_prop x hx E hE),
      setLIntegral_congr_fun_ae hE_mX (h_ae_F.mono fun x hx _ ↦ hF_prop x hx D hD),
      setLIntegral_indicator hE_mX (1 : X → ℝ≥0∞),
      setLIntegral_indicator hD_mX (1 : X → ℝ≥0∞)]
    simp only [Pi.one_apply, setLIntegral_const, one_mul, inter_comm E D]
  exact ⟨hSR, hSR_trim, hR_trim⟩

end ReversibilityAndTotality

section CountableExample

variable {X : Type*} [mX : MeasurableSpace X]

private lemma countable_singleton_balance [MeasurableSingletonClass X]
    {R : Kernel X X} {ν : Measure X}
    (hν : ∀ x : X, 0 < ν {x}) (hSR : IsSelfReversible R ν) (x y z : X) :
    R x {y} * R y {z} = R x {z} * R z {y} := by
  rw [isSelfReversible_def] at hSR
  have hrev : R.IsReversible (R x) := by
    by_contra h_not
    have h_null : ν { w : X | ¬ R.IsReversible (R w) } = 0 := ae_iff.mp hSR
    have h_le : ν {x} ≤ ν { w : X | ¬ R.IsReversible (R w) } :=
      measure_mono (singleton_subset_iff.mpr h_not)
    exact (ne_of_gt (hν x)) (le_antisymm (h_le.trans h_null.le) zero_le)
  have h_eq := hrev (measurableSet_singleton y) (measurableSet_singleton z)
  rw [Measure.restrict_singleton, Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac] at h_eq
  simpa only [smul_eq_mul, mul_comm] using h_eq

private lemma countable_measure_eq_tsum_subtype [Countable X] [MeasurableSingletonClass X]
    (μ : Measure X) (S : Set X) :
    μ S = ∑' y : S, μ {y.1} := by
  have h_map : (μ.comap (Subtype.val : S → X)) Set.univ = μ S := by
    rw [← Subtype.coe_preimage_self S, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ _ ↦ MeasurableSet.of_discrete) _ MeasurableSet.of_discrete, Subtype.image_preimage_coe,
      inter_self]
  rw [← h_map, ← Measure.sum_smul_dirac (μ.comap (Subtype.val : S → X)),
    Measure.sum_apply _ MeasurableSet.univ]
  refine tsum_congr fun y ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' y MeasurableSet.univ, indicator_univ,
    Pi.one_apply, mul_one, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ _ ↦ MeasurableSet.of_discrete) _ MeasurableSet.of_discrete, Set.image_singleton]

/-- **Example 5 (`example:connections:countable`), general countable case**: if `X` is countable
and `ν {x} > 0` for every `x : X`, then `(SR)` implies $R_x([x]_{\sigma(R)}) \in \{0, 1\}$ for
every $x \in X$. -/
theorem countable_isSelfReversible_apply_measurableAtom_eq_zero_or_one
    [Countable X] [MeasurableSingletonClass X]
    {R : Kernel X X} [IsMarkovKernel R] {ν : Measure X}
    (hν : ∀ x : X, 0 < ν {x}) (hSR : IsSelfReversible R ν) (x : X) :
    R x (@measurableAtom X R.sigmaAlgebra x) = 0 ∨
      R x (@measurableAtom X R.sigmaAlgebra x) = 1 := by
  by_cases h0 : R x (@measurableAtom X R.sigmaAlgebra x) = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    have h_pos : 0 < R x (@measurableAtom X R.sigmaAlgebra x) := pos_iff_ne_zero.mpr h0
    rw [countable_measure_eq_tsum_subtype (R x)] at h_pos
    have hex : ∃ y : @measurableAtom X R.sigmaAlgebra x, R x {y.1} ≠ 0 := by
      by_contra h_all; push Not at h_all; simp [h_all] at h_pos
    obtain ⟨⟨x', hx'_mem⟩, hx'_ne⟩ := hex
    have hRx'_eq : R x' = R x := by
      rw [R.measurableAtom_sigmaAlgebra_eq x, mem_ofPred_eq] at hx'_mem
      exact hx'_mem
    have h_x'x'_pos : 0 < R x' {x'} := hRx'_eq ▸ pos_iff_ne_zero.mpr hx'_ne
    have h_compl_zero : R x' (@measurableAtom X R.sigmaAlgebra x')ᶜ = 0 := by
      rw [countable_measure_eq_tsum_subtype (R x'), tsum_eq_zero_iff]
      rintro ⟨y, hy⟩
      by_contra hy_ne
      have h_bal_x' := countable_singleton_balance hν hSR x' y x'
      rw [mul_comm (R x' {x'})] at h_bal_x'
      have h_ryx' : R y {x'} = R x' {x'} :=
        (ENNReal.mul_right_inj hy_ne (measure_ne_top (R x') {y})).mp h_bal_x'
      apply hy
      rw [R.measurableAtom_sigmaAlgebra_eq x', mem_ofPred_eq, Measure.ext_iff_singleton]
      intro z
      by_cases hz_atom : z ∈ @measurableAtom X R.sigmaAlgebra x'
      · have hRz : R z = R x' := by
          rw [R.measurableAtom_sigmaAlgebra_eq x', mem_ofPred_eq] at hz_atom
          exact hz_atom
        have h_bal := countable_singleton_balance hν hSR x' y z
        rw [hRz, mul_comm (R x' {z})] at h_bal
        exact (ENNReal.mul_right_inj hy_ne (measure_ne_top (R x') {y})).mp h_bal
      · by_cases hxz : R x' {z} = 0
        · have h_bal := countable_singleton_balance hν hSR x' y z
          rw [hxz, zero_mul, mul_eq_zero] at h_bal
          rcases h_bal with h_abs | h_yz
          · exact absurd h_abs hy_ne
          · rw [h_yz, hxz]
        · have h_bal_z := countable_singleton_balance hν hSR x' z x'
          rw [mul_comm (R x' {x'})] at h_bal_z
          have h_rzx' : R z {x'} = R x' {x'} :=
            (ENNReal.mul_right_inj hxz (measure_ne_top (R x') {z})).mp h_bal_z
          have h_bal_yz := countable_singleton_balance hν hSR y x' z
          rw [h_ryx', h_rzx', mul_comm (R y {z})] at h_bal_yz
          exact ((ENNReal.mul_right_inj (ne_of_gt h_x'x'_pos)
            (measure_ne_top (R x') {x'})).mp h_bal_yz).symm
    have h_atom_eq : @measurableAtom X R.sigmaAlgebra x = @measurableAtom X R.sigmaAlgebra x' := by
      rw [R.measurableAtom_sigmaAlgebra_eq x, R.measurableAtom_sigmaAlgebra_eq x', hRx'_eq]
    rw [h_atom_eq, ← hRx'_eq, ← prob_compl_eq_zero_iff MeasurableSet.of_discrete]
    exact h_compl_zero

/-- **Example 5 (`example:connections:countable`), a.e. triviality corollary**: on a countable
space with strictly positive point masses, `(SR)` implies a.e. triviality on
$\sigma(R)$-atoms. -/
theorem countable_isSelfReversible_isAETrivialOnAtoms
    [Countable X] [MeasurableSingletonClass X]
    {R : Kernel X X} [IsMarkovKernel R] {ν : Measure X}
    (hν : ∀ x : X, 0 < ν {x}) (hSR : IsSelfReversible R ν) :
    IsAETrivialOnAtoms R ν R.sigmaAlgebra := by
  rw [isAETrivialOnAtoms_def]
  exact Filter.Eventually.of_forall
    (countable_isSelfReversible_apply_measurableAtom_eq_zero_or_one hν hSR)

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private lemma fin4_lintegral_eq_sum (ν : Measure (Fin 4)) (f : Fin 4 → ℝ≥0∞) :
    ∫⁻ i, f i ∂ν = f 0 * ν {0} + f 1 * ν {1} + f 2 * ν {2} + f 3 * ν {3} := by
  conv_lhs => rw [← Measure.sum_smul_dirac ν, lintegral_sum_measure]
  simp [lintegral_smul_measure, tsum_fintype, Fin.sum_univ_four, mul_comm, add_assoc]

/-- Row PMFs for the 4-state Markov kernel in Example 5 (`example:connections:countable`):
$0 \mapsto (0, 1/3, 1/3, 1/3)$, $1 \mapsto (0, 1, 0, 0)$, $2, 3 \mapsto (0, 0, 1/2, 1/2)$. -/
noncomputable def countableCounterexamplePMF (i : Fin 4) : PMF (Fin 4) :=
  PMF.ofFintype
    (fun j : Fin 4 ↦
      if i = 0 then (if j = 0 then (0 : ℝ≥0∞) else 3⁻¹)
      else if i = 1 then (if j = 1 then 1 else 0)
      else (if j = 2 ∨ j = 3 then 2⁻¹ else 0))
    (by
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · simp only [Fin.sum_univ_four, Fin.isValue, ↓reduceIte, Fin.reduceEq]
        have h3 : (0 : ℝ≥0∞) + 3⁻¹ + 3⁻¹ + 3⁻¹ = 3 * 3⁻¹ := by ring
        rw [h3, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      · simp
      · simp [Fin.sum_univ_four, ENNReal.inv_two_add_inv_two]
      · simp [Fin.sum_univ_four, ENNReal.inv_two_add_inv_two])

/-- The 4-state counterexample kernel $R$ on `Fin 4` from Example 5
(`example:connections:countable`). -/
noncomputable def countableCounterexampleKernel : Kernel (Fin 4) (Fin 4) :=
  Kernel.ofPMF countableCounterexamplePMF

/-- Definitional unfolding of `countableCounterexampleKernel`. -/
theorem countableCounterexampleKernel_def :
    countableCounterexampleKernel = Kernel.ofPMF countableCounterexamplePMF := by
  rfl

/-- `countableCounterexampleKernel` is a Markov kernel. -/
instance instIsMarkovKernelCountableCounterexampleKernel :
    IsMarkovKernel countableCounterexampleKernel := by
  rw [countableCounterexampleKernel_def]
  infer_instance

/-- Singleton evaluation of `countableCounterexampleKernel`. -/
@[simp]
theorem countableCounterexampleKernel_apply_singleton (i j : Fin 4) :
    countableCounterexampleKernel i {j} =
      if i = 0 then (if j = 0 then (0 : ℝ≥0∞) else 3⁻¹)
      else if i = 1 then (if j = 1 then 1 else 0)
      else (if j = 2 ∨ j = 3 then 2⁻¹ else 0) := by
  rw [countableCounterexampleKernel_def, Kernel.ofPMF_apply_singleton, countableCounterexamplePMF,
    PMF.ofFintype_apply]

private lemma countableCounterexampleKernel_eq_iff (x y : Fin 4) :
    countableCounterexampleKernel y = countableCounterexampleKernel x ↔
      (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ ((x = 2 ∨ x = 3) ∧ (y = 2 ∨ y = 3)) := by
  rw [Measure.ext_iff_singleton]
  constructor
  · intro h
    have h1 := congrArg ENNReal.toReal (h 1)
    fin_cases x <;> fin_cases y <;> simp at h1 ⊢
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx, hy⟩) j
    · rfl
    · rfl
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp

/-- In Example 5 (`Fin 4`), the $\sigma(R)$-atom of `0` is `{0}`. -/
theorem measurableAtom_countableCounterexampleKernel_zero :
    @measurableAtom (Fin 4) countableCounterexampleKernel.sigmaAlgebra 0 = {0} := by
  rw [countableCounterexampleKernel.measurableAtom_sigmaAlgebra_eq 0]
  ext y; simp [countableCounterexampleKernel_eq_iff]

/-- In Example 5 (`Fin 4`), the $\sigma(R)$-atom of `1` is `{1}`. -/
theorem measurableAtom_countableCounterexampleKernel_one :
    @measurableAtom (Fin 4) countableCounterexampleKernel.sigmaAlgebra 1 = {1} := by
  rw [countableCounterexampleKernel.measurableAtom_sigmaAlgebra_eq 1]
  ext y; simp [countableCounterexampleKernel_eq_iff]

/-- In Example 5 (`Fin 4`), the $\sigma(R)$-atom of `2` is `{2, 3}`. -/
theorem measurableAtom_countableCounterexampleKernel_two :
    @measurableAtom (Fin 4) countableCounterexampleKernel.sigmaAlgebra 2 = {2, 3} := by
  rw [countableCounterexampleKernel.measurableAtom_sigmaAlgebra_eq 2]
  ext y; simp [countableCounterexampleKernel_eq_iff]

/-- `countableCounterexampleKernel` satisfies `(SR)` w.r.t. every measure `ν` on `Fin 4`. -/
theorem countableCounterexampleKernel_isSelfReversible (ν : Measure (Fin 4)) :
    IsSelfReversible countableCounterexampleKernel ν := by
  classical
  rw [isSelfReversible_def]
  refine Filter.Eventually.of_forall fun i A B _ _ ↦ ?_
  have h_meas : ∀ (u : Fin 4) (S : Set (Fin 4)),
      countableCounterexampleKernel u S =
        countableCounterexampleKernel u {0} * S.indicator (1 : Fin 4 → ℝ≥0∞) 0 +
          countableCounterexampleKernel u {1} * S.indicator (1 : Fin 4 → ℝ≥0∞) 1 +
          countableCounterexampleKernel u {2} * S.indicator (1 : Fin 4 → ℝ≥0∞) 2 +
          countableCounterexampleKernel u {3} * S.indicator (1 : Fin 4 → ℝ≥0∞) 3 := by
    intro u S
    rw [← lintegral_indicator_one (μ := countableCounterexampleKernel u) MeasurableSet.of_discrete,
      fin4_lintegral_eq_sum]
    simp [mul_comm, add_assoc]
  rw [← lintegral_indicator (μ := countableCounterexampleKernel i)
        (hs := MeasurableSet.of_discrete),
    ← lintegral_indicator (μ := countableCounterexampleKernel i)
        (hs := MeasurableSet.of_discrete),
    fin4_lintegral_eq_sum, fin4_lintegral_eq_sum]
  simp only [Set.indicator_apply, Fin.isValue]
  rw [h_meas 0 B, h_meas 1 B, h_meas 2 B, h_meas 3 B,
    h_meas 0 A, h_meas 1 A, h_meas 2 A, h_meas 3 A]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp only [Set.indicator_apply, Pi.one_apply, Fin.isValue,
      countableCounterexampleKernel_apply_singleton, ↓reduceIte, zero_ne_one, Fin.reduceEq,
      one_ne_zero, zero_mul, add_zero, zero_add, or_self, or_true, or_false] <;>
    (by_cases h1A : (1 : Fin 4) ∈ A <;> by_cases h2A : (2 : Fin 4) ∈ A <;>
     by_cases h3A : (3 : Fin 4) ∈ A <;> by_cases h1B : (1 : Fin 4) ∈ B <;>
     by_cases h2B : (2 : Fin 4) ∈ B <;> by_cases h3B : (3 : Fin 4) ∈ B <;>
     simp only [h1A, h2A, h3A, h1B, h2B, h3B, ↓reduceIte, zero_mul, add_zero] <;>
     ring)

/-- `countableCounterexampleKernel` is a.e. trivial on $\sigma(R)$-atoms for every measure `ν`. -/
theorem countableCounterexampleKernel_isAETrivialOnAtoms (ν : Measure (Fin 4)) :
    IsAETrivialOnAtoms countableCounterexampleKernel ν
      countableCounterexampleKernel.sigmaAlgebra := by
  rw [isAETrivialOnAtoms_def]
  refine Filter.Eventually.of_forall fun i ↦ ?_
  have h23 : countableCounterexampleKernel 2 {2, 3} = 1 := by
    rw [Set.insert_eq, measure_union (by simp) (measurableSet_singleton 3)]
    simp [ENNReal.inv_two_add_inv_two]
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · left; rw [measurableAtom_countableCounterexampleKernel_zero]; simp
  · right; rw [measurableAtom_countableCounterexampleKernel_one]; simp
  · right; rw [measurableAtom_countableCounterexampleKernel_two]; exact h23
  · right
    have h_eq : countableCounterexampleKernel 3 = countableCounterexampleKernel 2 :=
      (countableCounterexampleKernel_eq_iff 2 3).mpr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))
    rw [countableCounterexampleKernel.measurableAtom_sigmaAlgebra_eq 3, h_eq,
      ← countableCounterexampleKernel.measurableAtom_sigmaAlgebra_eq 2,
      measurableAtom_countableCounterexampleKernel_two]
    exact h23

/-- `countableCounterexampleKernel` fails `(T)` w.r.t. $\sigma(R)$ whenever $0 < \nu(\{0\})$. -/
theorem countableCounterexampleKernel_not_isAETotalOnAtoms {ν : Measure (Fin 4)}
    [IsProbabilityMeasure ν] (hν0 : 0 < ν {0}) :
    ¬ IsAETotalOnAtoms countableCounterexampleKernel ν
      countableCounterexampleKernel.sigmaAlgebra := by
  rw [isAETotalOnAtoms_def]
  rintro ⟨G₀, _, hG₀_one, h_atom⟩
  have h0_not : (0 : Fin 4) ∉ G₀ := by
    intro h0_mem
    have h1 := (h_atom 0 h0_mem).2
    rw [measurableAtom_countableCounterexampleKernel_zero] at h1
    simp at h1
  have h_le : ν {0} ≤ ν G₀ᶜ := measure_mono (singleton_subset_iff.mpr h0_not)
  have h_compl : ν G₀ᶜ = 0 :=
    (prob_compl_eq_zero_iff (μ := ν) MeasurableSet.of_discrete).mpr hG₀_one
  exact (ne_of_gt hν0) (le_antisymm (h_le.trans h_compl.le) zero_le)

/-- **Closing remark of Section 2**: for any probability measure `ν` on `Fin 4` with
$0 < \nu(\{0\})$, `countableCounterexampleKernel` is not a regular conditional distribution
for `ν` given any sub-$\sigma$-algebra `G`. -/
theorem countableCounterexampleKernel_not_isRegCondDistrib {ν : Measure (Fin 4)}
    [IsProbabilityMeasure ν] (hν0 : 0 < ν {0}) (G : MeasurableSpace (Fin 4)) :
    ¬ @IsRegCondDistrib (Fin 4) (Fin.instMeasurableSpace 4)
        countableCounterexampleKernel ν G := by
  intro hR
  have hR_sig := @IsRegCondDistrib.toSigmaAlgebra (Fin 4) G (Fin.instMeasurableSpace 4)
    countableCounterexampleKernel ν hR
  clear hR G
  have hcg : @MeasurableSpace.IsCountablyGeneratedUnder (Fin 4)
      countableCounterexampleKernel.sigmaAlgebra (Fin.instMeasurableSpace 4) ν :=
    ⟨Set.univ, @MeasurableSet.univ (Fin 4) countableCounterexampleKernel.sigmaAlgebra, by simp,
      @CountablyGenerated.comap Set.univ (Fin 4) countableCounterexampleKernel.sigmaAlgebra
        countableCounterexampleKernel.countablyGenerated_sigmaAlgebra Subtype.val⟩
  have hT := ((isCountablyGeneratedUnder_iff_isAEProper_and_isAETotalOnAtoms hR_sig).1.trans
    (isCountablyGeneratedUnder_iff_isAEProper_and_isAETotalOnAtoms hR_sig).2).mp hcg
  exact countableCounterexampleKernel_not_isAETotalOnAtoms hν0 hT

end CountableExample

section ImproperExample

/-- The mixture probability measure $\nu := \frac{1}{2}(\pi + \delta_0)$ on $\mathbb{R}$ from
Example 6 (`example:connections:improper`). -/
noncomputable def diffuseMixMeasure (π : Measure ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • (π + Measure.dirac 0)

/-- Definitional unfolding of `diffuseMixMeasure`. -/
theorem diffuseMixMeasure_def (π : Measure ℝ) :
    diffuseMixMeasure π = (1 / 2 : ℝ≥0∞) • (π + Measure.dirac 0) := by
  rfl

/-- Evaluation of `diffuseMixMeasure` on any set. -/
@[simp]
theorem diffuseMixMeasure_apply (π : Measure ℝ) (S : Set ℝ) :
    diffuseMixMeasure π S = (1 / 2 : ℝ≥0∞) * (π S + Measure.dirac 0 S) := by
  rfl

/-- `diffuseMixMeasure π` is a probability measure whenever `π` is a probability measure. -/
instance instIsProbabilityMeasureDiffuseMixMeasure (π : Measure ℝ) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (diffuseMixMeasure π) := by
  refine ⟨?_⟩
  simp only [diffuseMixMeasure_apply, measure_univ, one_add_one_eq_two, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The sub-$\sigma$-algebra $\mathcal{G} := \{B \in \mathcal{B}(\mathbb{R}) : \nu(B) \in
\{0, 1\}\}$ of $\nu$-null and $\nu$-full Borel sets from Example 6
(`example:connections:improper`). -/
@[instance_reducible]
def nullOrFullSigmaAlgebra (ν : Measure ℝ) [IsProbabilityMeasure ν] : MeasurableSpace ℝ where
  MeasurableSet' B := MeasurableSet B ∧ (ν B = 0 ∨ ν B = 1)
  measurableSet_empty := ⟨MeasurableSet.empty, Or.inl measure_empty⟩
  measurableSet_compl B hB := by
    refine ⟨hB.1.compl, ?_⟩
    rcases hB.2 with h0 | h1
    · right; rw [measure_compl hB.1 (measure_ne_top ν B), measure_univ, h0, tsub_zero]
    · exact Or.inl ((prob_compl_eq_zero_iff (μ := ν) hB.1).mpr h1)
  measurableSet_iUnion f hf := by
    refine ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, ?_⟩
    by_cases h_all : ∀ n, ν (f n) = 0
    · left; exact measure_iUnion_null h_all
    · right
      push Not at h_all
      obtain ⟨n₀, hn₀⟩ := h_all
      have h1 : ν (f n₀) = 1 := ((hf n₀).2).resolve_left hn₀
      exact le_antisymm prob_le_one (h1 ▸ measure_mono (subset_iUnion f n₀))

/-- Characterization of measurable sets in `nullOrFullSigmaAlgebra ν`. -/
@[simp]
theorem measurableSet_nullOrFullSigmaAlgebra_iff (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (B : Set ℝ) :
    MeasurableSet[nullOrFullSigmaAlgebra ν] B ↔ MeasurableSet B ∧ (ν B = 0 ∨ ν B = 1) :=
  Iff.rfl

/-- `nullOrFullSigmaAlgebra ν` is a sub-$\sigma$-algebra of the Borel $\sigma$-algebra on
$\mathbb{R}$. -/
theorem nullOrFullSigmaAlgebra_le (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    nullOrFullSigmaAlgebra ν ≤ borel ℝ :=
  fun _ hB ↦ hB.1

/-- The constant kernel $R_x = \nu$ on $\mathbb{R}$ from Example 6
(`example:connections:improper`). -/
noncomputable def improperExampleKernel (π : Measure ℝ) : Kernel ℝ ℝ :=
  Kernel.const ℝ (diffuseMixMeasure π)

/-- Definitional unfolding of `improperExampleKernel`. -/
theorem improperExampleKernel_def (π : Measure ℝ) :
    improperExampleKernel π = Kernel.const ℝ (diffuseMixMeasure π) := by
  rfl

/-- Pointwise evaluation of `improperExampleKernel`. -/
@[simp]
theorem improperExampleKernel_apply (π : Measure ℝ) (x : ℝ) :
    improperExampleKernel π x = diffuseMixMeasure π := by
  rfl

/-- `improperExampleKernel π` is a Markov kernel whenever `π` is a probability measure. -/
instance instIsMarkovKernelImproperExampleKernel (π : Measure ℝ) [IsProbabilityMeasure π] :
    IsMarkovKernel (improperExampleKernel π) := by
  rw [improperExampleKernel_def]; infer_instance

/-- In Example 6, every singleton `{x}` is the `nullOrFullSigmaAlgebra`-atom `[x]_{\mathcal{G}}`. -/
theorem measurableAtom_nullOrFullSigmaAlgebra (π : Measure ℝ) [IsProbabilityMeasure π]
    [NullSingletonClass π] (x : ℝ) :
    @measurableAtom ℝ (nullOrFullSigmaAlgebra (diffuseMixMeasure π)) x = {x} := by
  have h_ne_zero : ∀ y : ℝ, y ≠ 0 →
      MeasurableSet[nullOrFullSigmaAlgebra (diffuseMixMeasure π)] ({y} : Set ℝ) := fun y hy ↦
    ⟨measurableSet_singleton y, Or.inl (by simp [diffuseMixMeasure_apply, measure_singleton, hy])⟩
  by_cases hx : x = 0
  · subst hx
    refine Subset.antisymm ?_
      (singleton_subset_iff.mpr (@mem_measurableAtom_self ℝ (nullOrFullSigmaAlgebra _) 0))
    intro y hy; by_contra hy0
    have hy_meas : MeasurableSet[nullOrFullSigmaAlgebra (diffuseMixMeasure π)] ({y} : Set ℝ)ᶜ :=
      @MeasurableSet.compl ℝ ({y}) (nullOrFullSigmaAlgebra _) (h_ne_zero y hy0)
    exact @mem_of_mem_measurableAtom ℝ (nullOrFullSigmaAlgebra _) 0 y hy ({y}ᶜ) hy_meas
      (by simp [Ne.symm hy0]) rfl
  · exact Subset.antisymm
      (@measurableAtom_subset ℝ (nullOrFullSigmaAlgebra _) {x} x (h_ne_zero x hx) rfl)
      (singleton_subset_iff.mpr (@mem_measurableAtom_self ℝ (nullOrFullSigmaAlgebra _) x))

/-- In Example 6, `improperExampleKernel π` is a regular conditional distribution for
`diffuseMixMeasure π` given `nullOrFullSigmaAlgebra (diffuseMixMeasure π)`. -/
theorem improperExampleKernel_isRegCondDistrib (π : Measure ℝ) [IsProbabilityMeasure π] :
    IsRegCondDistrib (improperExampleKernel π) (diffuseMixMeasure π)
      (nullOrFullSigmaAlgebra (diffuseMixMeasure π)) := by
  rw [isRegCondDistrib_def]
  refine ⟨nullOrFullSigmaAlgebra_le _, ?_, fun A B hA hB ↦ ?_⟩
  · rw [improperExampleKernel_def, Kernel.sigmaAlgebra_const]; exact bot_le
  · simp only [improperExampleKernel_apply, setLIntegral_const]
    rcases hA.2 with hA0 | hA1
    · rw [hA0, measure_mono_null inter_subset_left hA0, mul_zero]
    · have hAc0 : diffuseMixMeasure π Aᶜ = 0 := (prob_compl_eq_zero_iff hA.1).mpr hA1
      have h_diff0 : diffuseMixMeasure π (B \ A) = 0 :=
        measure_mono_null (fun _ h ↦ h.2) hAc0
      have h_part := measure_inter_add_sdiff B hA.1 (μ := diffuseMixMeasure π)
      rw [h_diff0, add_zero, inter_comm] at h_part
      rw [hA1, h_part, mul_one]

/-- In Example 6, $R_0([0]_{\mathcal{G}}) = \nu(\{0\}) = 1/2$. -/
theorem improperExampleKernel_apply_measurableAtom_zero (π : Measure ℝ) [IsProbabilityMeasure π]
    [NullSingletonClass π] :
    improperExampleKernel π 0
      (@measurableAtom ℝ (nullOrFullSigmaAlgebra (diffuseMixMeasure π)) 0) = 1 / 2 := by
  rw [measurableAtom_nullOrFullSigmaAlgebra π 0, improperExampleKernel_apply,
    diffuseMixMeasure_apply, measure_singleton,
    Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton 0)]
  simp

/-- In Example 6, `improperExampleKernel π` is not a.e. trivial on $\mathcal{G}$-atoms. -/
theorem improperExampleKernel_not_isAETrivialOnAtoms (π : Measure ℝ) [IsProbabilityMeasure π]
    [NullSingletonClass π] :
    ¬ IsAETrivialOnAtoms (improperExampleKernel π) (diffuseMixMeasure π)
      (nullOrFullSigmaAlgebra (diffuseMixMeasure π)) := by
  rw [isAETrivialOnAtoms_def, ae_iff]
  intro h_null
  have h0_mem : (0 : ℝ) ∈ { x : ℝ | ¬ (improperExampleKernel π x
      (@measurableAtom ℝ (nullOrFullSigmaAlgebra (diffuseMixMeasure π)) x) = 0 ∨
      improperExampleKernel π x
      (@measurableAtom ℝ (nullOrFullSigmaAlgebra (diffuseMixMeasure π)) x) = 1) } := by
    simp only [mem_ofPred_eq, improperExampleKernel_apply_measurableAtom_zero]
    norm_num
  have h_le : diffuseMixMeasure π {0} ≤ 0 := h_null ▸ measure_mono (singleton_subset_iff.mpr h0_mem)
  rw [(by simp [diffuseMixMeasure_apply, measure_singleton] :
    diffuseMixMeasure π {0} = 1 / 2)] at h_le
  norm_num at h_le

/-- In Example 6, the atom $[0]_{\mathcal{G}} = \{0\}$ is not $\mathcal{G}$-measurable. -/
theorem not_measurableSet_measurableAtom_nullOrFullSigmaAlgebra_zero (π : Measure ℝ)
    [IsProbabilityMeasure π] [NullSingletonClass π] :
    ¬ MeasurableSet[nullOrFullSigmaAlgebra (diffuseMixMeasure π)]
      (@measurableAtom ℝ (nullOrFullSigmaAlgebra (diffuseMixMeasure π)) 0) := by
  rw [measurableAtom_nullOrFullSigmaAlgebra π 0, measurableSet_nullOrFullSigmaAlgebra_iff]
  rintro ⟨_, h | h⟩ <;> simp [diffuseMixMeasure_apply, measure_singleton] at h

/-- In Example 6, `improperExampleKernel π` is a.e. total on $\sigma(R)$-atoms. -/
theorem improperExampleKernel_isAETotalOnAtoms_sigmaAlgebra (π : Measure ℝ)
    [IsProbabilityMeasure π] :
    IsAETotalOnAtoms (improperExampleKernel π) (diffuseMixMeasure π)
      (improperExampleKernel π).sigmaAlgebra := by
  rw [isAETotalOnAtoms_def]
  have h_sig : (improperExampleKernel π).sigmaAlgebra = ⊥ := by
    rw [improperExampleKernel_def, Kernel.sigmaAlgebra_const]
  refine ⟨Set.univ, @MeasurableSet.univ ℝ (improperExampleKernel π).sigmaAlgebra, measure_univ,
    fun x _ ↦ ?_⟩
  have h_atom : @measurableAtom ℝ (improperExampleKernel π).sigmaAlgebra x = Set.univ := by
    rw [h_sig]
    refine Subset.antisymm (subset_univ _) fun y _ ↦ ?_
    dsimp only [measurableAtom]; simp only [mem_iInter]
    intro s hxs hs
    rw [MeasurableSpace.measurableSet_bot_iff] at hs
    rcases hs with rfl | rfl
    · exact absurd hxs (notMem_empty x)
    · exact mem_univ y
  rw [h_atom]
  exact ⟨@MeasurableSet.univ ℝ (improperExampleKernel π).sigmaAlgebra, measure_univ⟩

end ImproperExample

section ThreeColorsExample

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private lemma fin3_lintegral_eq_sum (ν : Measure (Fin 3)) (f : Fin 3 → ℝ≥0∞) :
    ∫⁻ i, f i ∂ν = f 0 * ν {0} + f 1 * ν {1} + f 2 * ν {2} := by
  conv_lhs => rw [← Measure.sum_smul_dirac ν, lintegral_sum_measure]
  simp [lintegral_smul_measure, tsum_fintype, Fin.sum_univ_three, mul_comm, add_assoc]

/-- **Example 7 (`example:connections:three_colors`), part 1**: `Kernel.blockThreeKernel` satisfies
`(T)` w.r.t. `Kernel.blockThreeKernel.sigmaAlgebra` for every probability measure `ν` on `Fin 3`. -/
theorem blockThreeKernel_isAETotalOnAtoms (ν : Measure (Fin 3)) [IsProbabilityMeasure ν] :
    IsAETotalOnAtoms Kernel.blockThreeKernel ν Kernel.blockThreeKernel.sigmaAlgebra := by
  rw [isAETotalOnAtoms_def]
  exact ⟨Set.univ, @MeasurableSet.univ (Fin 3) Kernel.blockThreeKernel.sigmaAlgebra, measure_univ,
    fun x _ ↦ ⟨Kernel.blockThreeKernel.measurableSet_measurableAtom_sigmaAlgebra x,
      Kernel.blockThreeKernel_apply_measurableAtom_eq_one x⟩⟩

/-- **Example 7 (`example:connections:three_colors`), sharp stationarity characterization**:
a finite measure `ν` on `Fin 3` is invariant under `Kernel.blockThreeKernel` if and only if
`ν {1} = ν {2}` (in particular, this holds for the uniform distribution, but also for any
distribution placing equal mass on states `1` and `2`). -/
theorem blockThreeKernel_invariant_iff (ν : Measure (Fin 3)) [IsFiniteMeasure ν] :
    Kernel.blockThreeKernel.Invariant ν ↔ ν {1} = ν {2} := by
  constructor
  · intro h
    rw [Kernel.Invariant] at h
    have h1 := Measure.ext_iff.mp h {1} (measurableSet_singleton 1)
    rw [Measure.bind_apply (measurableSet_singleton 1) (Kernel.aemeasurable _),
      fin3_lintegral_eq_sum] at h1
    simp only [Fin.isValue, Kernel.blockThreeKernel_apply_singleton, ↓reduceIte,
      zero_mul, one_ne_zero, Fin.reduceEq, zero_add] at h1
    have h_twice : ν {1} + ν {2} = ν {1} + ν {1} := by
      calc ν {1} + ν {2}
          = 2 * (2⁻¹ * ν {1} + 2⁻¹ * ν {2}) := by
              rw [← mul_add, ← mul_assoc,
                ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
        _ = 2 * ν {1} := by rw [h1]
        _ = ν {1} + ν {1} := two_mul _
    exact (ENNReal.add_right_inj (measure_ne_top ν {1})).mp h_twice.symm
  · intro h12
    rw [Kernel.Invariant, Measure.ext_iff_singleton]
    intro j
    rw [Measure.bind_apply (measurableSet_singleton j) (Kernel.aemeasurable _),
      fin3_lintegral_eq_sum]
    rcases fin3_cases j with rfl | rfl | rfl
    · simp [Kernel.blockThreeKernel_apply_singleton]
    · simp only [Fin.isValue, Kernel.blockThreeKernel_apply_singleton, ↓reduceIte,
        zero_mul, one_ne_zero, Fin.reduceEq, zero_add, ← h12, ← two_mul, ← mul_assoc]
      rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    · simp only [Fin.isValue, Kernel.blockThreeKernel_apply_singleton, Fin.reduceEq, ↓reduceIte,
        zero_mul, one_ne_zero, zero_add, ← h12, ← two_mul, ← mul_assoc]
      rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- **Example 7 (`example:connections:three_colors`), sharp reversibility characterization**:
`Kernel.blockThreeKernel` is reversible w.r.t. a finite measure `ν` on `Fin 3` if and only if
`ν {1} = ν {2}`. -/
theorem blockThreeKernel_isReversible_iff (ν : Measure (Fin 3)) [IsFiniteMeasure ν] :
    Kernel.blockThreeKernel.IsReversible ν ↔ ν {1} = ν {2} := by
  classical
  refine ⟨fun hrev ↦ (blockThreeKernel_invariant_iff ν).mp hrev.invariant, fun h12 ↦ ?_⟩
  intro A B _ _
  have h_meas : ∀ (i : Fin 3) (S : Set (Fin 3)),
      Kernel.blockThreeKernel i S =
        Kernel.blockThreeKernel i {0} * S.indicator (1 : Fin 3 → ℝ≥0∞) 0 +
          Kernel.blockThreeKernel i {1} * S.indicator (1 : Fin 3 → ℝ≥0∞) 1 +
          Kernel.blockThreeKernel i {2} * S.indicator (1 : Fin 3 → ℝ≥0∞) 2 := by
    intro i S
    rw [← lintegral_indicator_one (μ := Kernel.blockThreeKernel i) MeasurableSet.of_discrete,
      fin3_lintegral_eq_sum]
    simp [mul_comm, add_assoc]
  rw [← lintegral_indicator (μ := ν) (hs := MeasurableSet.of_discrete),
    ← lintegral_indicator (μ := ν) (hs := MeasurableSet.of_discrete),
    fin3_lintegral_eq_sum, fin3_lintegral_eq_sum]
  simp only [Set.indicator_apply, Fin.isValue]
  rw [h_meas 0 B, h_meas 1 B, h_meas 2 B, h_meas 0 A, h_meas 1 A, h_meas 2 A]
  simp only [Set.indicator_apply, Pi.one_apply, Fin.isValue,
    Kernel.blockThreeKernel_apply_singleton, ↓reduceIte, one_ne_zero, Fin.reduceEq,
    one_mul, zero_mul, add_zero, zero_add, h12]
  split_ifs <;> ring

/-- Uniform probability measures on `Fin 3` satisfy both `(S)` and `(R)` for
`Kernel.blockThreeKernel`. -/
theorem blockThreeKernel_invariant_and_isReversible_of_uniform {ν : Measure (Fin 3)}
    [IsFiniteMeasure ν] (h1 : ν {1} = 1 / 3) (h2 : ν {2} = 1 / 3) :
    Kernel.blockThreeKernel.Invariant ν ∧ Kernel.blockThreeKernel.IsReversible ν :=
  ⟨(blockThreeKernel_invariant_iff ν).mpr (h1.trans h2.symm),
    (blockThreeKernel_isReversible_iff ν).mpr (h1.trans h2.symm)⟩

/-- Non-uniform witness for Example 7: `Measure.dirac 1` fails both `(S)` and `(R)` under
`Kernel.blockThreeKernel`, confirming that `(T)` w.r.t. $\sigma(R)$ does not imply `(S)` or
`(R)`. -/
theorem blockThreeKernel_not_invariant_and_not_isReversible_dirac_one :
    ¬ Kernel.blockThreeKernel.Invariant (Measure.dirac (1 : Fin 3)) ∧
      ¬ Kernel.blockThreeKernel.IsReversible (Measure.dirac (1 : Fin 3)) := by
  have h_ne : (Measure.dirac (1 : Fin 3)) {1} ≠ (Measure.dirac (1 : Fin 3)) {2} := by simp
  exact ⟨fun h ↦ h_ne ((blockThreeKernel_invariant_iff _).mp h),
    fun h ↦ h_ne ((blockThreeKernel_isReversible_iff _).mp h)⟩

/-- Erratum counterexample for Example 7: `Measure.dirac 0` is a non-uniform probability measure on
`Fin 3` that satisfies both `(S)` and `(R)` under `Kernel.blockThreeKernel`. -/
theorem blockThreeKernel_invariant_and_isReversible_dirac_zero :
    Kernel.blockThreeKernel.Invariant (Measure.dirac (0 : Fin 3)) ∧
      Kernel.blockThreeKernel.IsReversible (Measure.dirac (0 : Fin 3)) ∧
      ¬ ((Measure.dirac (0 : Fin 3)) {0} = 1 / 3 ∧
        (Measure.dirac (0 : Fin 3)) {1} = 1 / 3 ∧
        (Measure.dirac (0 : Fin 3)) {2} = 1 / 3) := by
  have h12 : (Measure.dirac (0 : Fin 3)) {1} = (Measure.dirac (0 : Fin 3)) {2} := by simp
  refine ⟨(blockThreeKernel_invariant_iff _).mpr h12,
    (blockThreeKernel_isReversible_iff _).mpr h12, fun h ↦ ?_⟩
  have h0 := congrArg ENNReal.toReal h.1
  simp at h0

end ThreeColorsExample

end Papers.arxiv_2503_20489
