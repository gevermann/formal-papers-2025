module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Boundedness of
   Hausdorff-type operators with two-variable kernels on Lebesgue spaces", arXiv:2506.14333v1,
   https://arxiv.org/abs/2506.14333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_2506_14333.GroupOperators
public import Papers.arxiv_2506_14333.JointMeasurabilityCounterexamples

/-!
# Counterexamples for Section Measurability at `q = ∞` and Non-Second-Countable Compact Groups

Compiling counterexamples establishing two distinct measurability phenomena in Section 2 of
A. R. Mirotin, *Boundedness of Hausdorff-type operators with two-variable kernels on Lebesgue
spaces* (`arXiv:2506.14333v1`):

1. **Necessity of section measurability at `q = ∞`
   (`counterexample_top_without_measurable_sections`)**:
   Taking `Ω = Unit` with `μ = Measure.dirac ()`, `(S, ν) = (ℝ, volume.restrict (Set.Icc 0 1))`,
   `(S', ν')` equal to `ℝ` with the discrete `σ`-algebra `⊤` and counting measure, `A () x = x`,
   and `Φ () x = 1`, the family agrees weakly (every finite-counting-measure set is finite, hence
   Borel of Lebesgue measure `0`), `f = 1_{vitaliSubset} ∈ L^∞(ν')`, yet
   `hausdorffOp Φ A μ f = f` is not `ν`-a.e. strongly measurable and has `eLpNorm` equal to `⊤`.
2. **Failure of product Borel joint measurability for measurable (even continuous) Braconnier
   automorphism families on non-second-countable compact Hausdorff abelian groups
   (`counterexample_continuous_aut_not_jointly_measurable`)**:
   Let `κ = Set (ℕ → Bool)` (`|κ| = 2^𝔠`), `Ω = κ → Bool` (equipped with product topology, Borel
   `σ`-algebra `borel Ω`, and probability measure `Measure.dirac _`), and take the canonical
   uncountable Tychonoff torus product
   `G = (κ → AddCircle (1 : ℝ)) × (κ → AddCircle (1 : ℝ))` equipped with its standard product
   group structure, product topology, Borel `σ`-algebra `borel G`, and normalized additive Haar
   probability measure `Measure.addHaarMeasure ⟨Set.univ, isCompact_univ, by simp⟩`. The
   coordinatewise shear automorphism family `torusShearAut u : G ≃ₜ+ G` acting by
   `torusShearAut u (x, y) = (x, fun i ↦ y i + if u i then x i else 0)` is **continuous** into the
   Braconnier topology (hence Borel measurable `Measurable torusShearAut`), yet its uncurried action
   `(u, g) ↦ torusShearAut u g` is **not** measurable with respect to the product Borel `σ`-algebra
   `borel Ω × borel G`: pulling back the closed Borel subgroup `{g ∈ G | g.2 = 0}` restricts along
   2-torsion vectors (`halfCircle = ↑(1 / 2 : ℝ) ≠ 0`, `halfCircle + halfCircle = 0`) to a set with
   `2^{|κ|}` distinct `u`-slices, which cannot belong to any countably generated rectangle
   `σ`-algebra (`Function.cantor_injective`).

## Main declarations

* `Papers.arxiv_2506_14333.counterexample_top_without_measurable_sections`: failure at `q = ∞`
  without global section measurability.
* `Papers.arxiv_2506_14333.TorusShearIdx`, `Papers.arxiv_2506_14333.TorusShearOmega`,
  `Papers.arxiv_2506_14333.TorusShearGroup`, `Papers.arxiv_2506_14333.torusShearAut`,
  `Papers.arxiv_2506_14333.continuous_torusShearAut`,
  `Papers.arxiv_2506_14333.not_measurable_uncurry_torusShearAut`,
  `Papers.arxiv_2506_14333.counterexample_continuous_aut_not_jointly_measurable`: continuous
  Braconnier automorphism family on an uncountable Tychonoff torus whose uncurried action is not
  product-Borel measurable.

## Source correspondence

* Section 2, Lemma 2.3 (`Bdd_Lq_Lp_arXiv.tex:140-148`), Theorem 2.4
  (`Bdd_Lq_Lp_arXiv.tex:174-239`), Corollary 2.7 (`Bdd_Lq_Lp_arXiv.tex:280-286`), and Corollary 2.8
  (`Bdd_Lq_Lp_arXiv.tex:292-312`): `counterexample_top_without_measurable_sections`,
  `counterexample_continuous_aut_not_jointly_measurable`.
-/

public section

namespace Papers.arxiv_2506_14333

open MeasureTheory TopologicalSpace
open scoped Braconnier ENNReal NNReal

section SectionMeasurabilityCounterexample

/-- At `q = ∞`, when `ν'` is not `σ`-finite and `A ()` only preserves measurability of
finite-measure sets (`AgreesWeaklyWith`), a bounded `⊤`-measurable function can map to a
non-measurable function under `hausdorffOp`, violating `L^∞ → L^p` boundedness for every
`1 ≤ p ≤ ∞`. -/
theorem counterexample_top_without_measurable_sections {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsProbabilityMeasure (Measure.dirac ()) ∧
      IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      @AgreesWeaklyWith Unit ℝ ℝ inferInstance inferInstance ⊤
        (fun _ x ↦ x) (Measure.dirac ()) (volume.restrict (Set.Icc (0 : ℝ) 1))
        (@Measure.count ℝ ⊤) (fun _ ↦ 1) ∧
      hausdorffMixedNorm (fun (_ : Unit) (_ : ℝ) ↦ (1 : ℂ)) (Measure.dirac ())
        (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ ↦ 1) p ∞ = 1 ∧
      hausdorffOneVarNorm (fun _ : Unit ↦ (1 : ℂ)) (Measure.dirac ()) (fun _ ↦ 1) p = 1 ∧
      MemLp (m0 := ⊤) (Set.indicator vitaliSubset (fun _ ↦ (1 : ℂ))) ∞ (@Measure.count ℝ ⊤) ∧
      @eLpNorm ℝ ℂ _ _ ⊤ (Set.indicator vitaliSubset (fun _ ↦ (1 : ℂ))) ∞
        (@Measure.count ℝ ⊤) = 1 ∧
      ¬ @Measurable ℝ ℝ inferInstance ⊤ (fun x : ℝ ↦ x) ∧
      hausdorffOp (fun (_ : Unit) (_ : ℝ) ↦ (1 : ℂ)) (fun _ x ↦ x) (Measure.dirac ())
        (Set.indicator vitaliSubset (fun _ ↦ (1 : ℂ))) =
          Set.indicator vitaliSubset (fun _ ↦ (1 : ℂ)) ∧
      ¬ AEStronglyMeasurable (hausdorffOp (fun (_ : Unit) (_ : ℝ) ↦ (1 : ℂ)) (fun _ x ↦ x)
        (Measure.dirac ()) (Set.indicator vitaliSubset (fun _ ↦ (1 : ℂ))))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      ¬ MemLp (hausdorffOp (fun (_ : Unit) (_ : ℝ) ↦ (1 : ℂ)) (fun _ x ↦ x)
        (Measure.dirac ()) (Set.indicator vitaliSubset (fun _ ↦ (1 : ℂ)))) p
        (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      hausdorffMixedNorm (fun (_ : Unit) (_ : ℝ) ↦ (1 : ℂ)) (Measure.dirac ())
          (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ ↦ 1) p ∞ *
          @eLpNorm ℝ ℂ _ _ ⊤ (Set.indicator vitaliSubset (fun _ ↦ (1 : ℂ))) ∞
            (@Measure.count ℝ ⊤) <
        eLpNorm (hausdorffOp (fun (_ : Unit) (_ : ℝ) ↦ (1 : ℂ)) (fun _ x ↦ x) (Measure.dirac ())
          (Set.indicator vitaliSubset (fun _ ↦ (1 : ℂ)))) p
          (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let ν' : @Measure ℝ ⊤ := @Measure.count ℝ ⊤
  let f : ℝ → ℂ := Set.indicator vitaliSubset (fun _ ↦ (1 : ℂ))
  have hprob_ν : IsProbabilityMeasure ν := isProbabilityMeasure_volume_restrict_Icc
  have hprob_ν_ne0 : ν ≠ 0 := IsProbabilityMeasure.ne_zero ν
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hagree : @AgreesWeaklyWith Unit ℝ ℝ inferInstance inferInstance ⊤
      (fun _ x ↦ x) (Measure.dirac ()) ν ν' (fun _ ↦ 1) := by
    rw [@agreesWeaklyWith_iff Unit ℝ ℝ inferInstance inferInstance ⊤]
    refine ⟨measurable_const, fun _ ↦ zero_lt_one, fun _ E _ hE_fin ↦ ?_⟩
    have hfin : E.Finite := (@Measure.count_apply_lt_top' ℝ ⊤ E trivial).mp hE_fin
    have hpre : (fun x : ℝ ↦ x) ⁻¹' E = E := rfl
    rw [hpre]
    refine ⟨hfin.measurableSet, ?_⟩
    have hzero : ν E = 0 := by
      have hv0 : volume E = 0 := hfin.measure_zero volume
      have hle : ν E ≤ volume E := Measure.restrict_le_self.trans_eq rfl |> fun h ↦ h E
      exact le_antisymm (hle.trans_eq hv0) zero_le
    rw [hzero]
    exact zero_le
  have hmix : hausdorffMixedNorm (fun (_ : Unit) (_ : ℝ) ↦ (1 : ℂ)) (Measure.dirac ())
      ν (fun _ ↦ 1) p ∞ = 1 := by
    rcases eq_or_ne p ∞ with rfl | hptop
    · rw [hausdorffMixedNorm_top_top]
      have hint : (fun _ : ℝ ↦ ∫⁻ (_ : Unit), ‖(1 : ℂ)‖ₑ ∂Measure.dirac ()) = fun _ ↦ 1 := by
        ext _
        simp [eNorm_one]
      rw [hint, eLpNormEssSup_const (1 : ℝ≥0∞) hprob_ν_ne0]
      simp
    · rw [hausdorffMixedNorm_top_right _ _ _ _ hptop]
      have hsec : eLpNorm (fun _ : ℝ ↦ (1 : ℂ)) p ν = 1 := by
        rw [eLpNorm_const (1 : ℂ) hp0 hprob_ν_ne0, eNorm_one, one_mul, measure_univ,
          ENNReal.one_rpow]
      simp [hsec]
  have h1var : hausdorffOneVarNorm (fun _ : Unit ↦ (1 : ℂ)) (Measure.dirac ()) (fun _ ↦ 1) p =
      1 := by
    rcases eq_or_ne p ∞ with rfl | hptop
    · rw [hausdorffOneVarNorm_top]
      simp [eNorm_one]
    · rw [hausdorffOneVarNorm_of_ne_top _ _ _ hptop]
      simp [eNorm_one]
  have hf_sm : @StronglyMeasurable ℝ ℂ _ ⊤ f :=
    (measurable_from_top (α := ℝ) (β := ℂ) (f := f)).stronglyMeasurable
  have hf_norm : @eLpNorm ℝ ℂ _ _ ⊤ f ∞ ν' = 1 := by
    rw [eLpNorm_exponent_top (α := ℝ) (ε := ℂ) (m0 := ⊤) (f := f) (μ := ν')
      hf_sm.aestronglyMeasurable]
    refine le_antisymm ?_ ?_
    · refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ vitaliSubset <;> simp [f, hx]
    · obtain ⟨x₀, hx₀⟩ : vitaliSubset.Nonempty :=
        ⟨Int.fract (Quotient.out (Quotient.mk vitaliSetoid 0)),
          (mem_vitaliSubset_iff _).mpr ⟨Quotient.mk vitaliSetoid 0, rfl⟩⟩
      have hle : ‖f x₀‖ₑ ≤ eLpNormEssSup (m0 := ⊤) f ν' := by
        have hae := ae_le_eLpNormEssSup (α := ℝ) (ε := ℂ) (m0 := ⊤) (f := f) (μ := ν')
        rw [@Measure.ae_count_iff ℝ ⊤] at hae
        exact hae x₀
      simpa [f, hx₀] using hle
  have hf_mem : MemLp (m0 := ⊤) f ∞ ν' := by
    change @eLpNorm ℝ ℂ _ _ ⊤ f ∞ ν' < ⊤
    rw [hf_norm]
    exact ENNReal.one_lt_top
  have hnot_meas : ¬ @Measurable ℝ ℝ inferInstance ⊤ (fun x : ℝ ↦ x) := by
    intro hm
    have hpre : MeasurableSet (vitaliSubset : Set ℝ) := hm (t := vitaliSubset) trivial
    exact not_nullMeasurableSet_vitaliSubset hpre.nullMeasurableSet
  have hop_eq :
      hausdorffOp (fun (_ : Unit) (_ : ℝ) ↦ (1 : ℂ)) (fun _ x ↦ x) (Measure.dirac ()) f = f := by
    ext x
    simp [hausdorffOp_apply]
  have hop_not_asm :
      ¬ AEStronglyMeasurable
          (hausdorffOp (fun (_ : Unit) (_ : ℝ) ↦ (1 : ℂ)) (fun _ x ↦ x) (Measure.dirac ()) f)
          ν := by
    rw [hop_eq]
    exact not_aestronglyMeasurable_indicator_vitaliSubset_Icc
  have hop_not_mem :
      ¬ MemLp (hausdorffOp (fun (_ : Unit) (_ : ℝ) ↦ (1 : ℂ)) (fun _ x ↦ x) (Measure.dirac ()) f)
          p ν :=
    fun h ↦ hop_not_asm h.aestronglyMeasurable
  have hlt :
      hausdorffMixedNorm (fun (_ : Unit) (_ : ℝ) ↦ (1 : ℂ)) (Measure.dirac ()) ν (fun _ ↦ 1) p ∞ *
          @eLpNorm ℝ ℂ _ _ ⊤ f ∞ ν' <
        eLpNorm (hausdorffOp (fun (_ : Unit) (_ : ℝ) ↦ (1 : ℂ)) (fun _ x ↦ x) (Measure.dirac ()) f)
          p ν := by
    rw [hmix, hf_norm, one_mul, eLpNorm_of_not_aestronglyMeasurable hop_not_asm]
    exact ENNReal.one_lt_top
  exact ⟨inferInstance, hprob_ν, hagree, hmix, h1var, hf_mem, hf_norm, hnot_meas, hop_eq,
    hop_not_asm, hop_not_mem, hlt⟩

end SectionMeasurabilityCounterexample

section CompactGroupJointMeasurabilityCounterexample

/-- Uncountable index type `Set (ℕ → Bool)` of cardinality `2^𝔠`. -/
@[nolint defsWithUnderscore]
abbrev TorusShearIdx : Type := Set (ℕ → Bool)

/-- Compact Hausdorff Tychonoff index space `TorusShearIdx → Bool`. -/
@[nolint defsWithUnderscore]
abbrev TorusShearOmega : Type := TorusShearIdx → Bool

/-- Canonical uncountable compact Hausdorff abelian Tychonoff torus product
`(TorusShearIdx → AddCircle (1 : ℝ)) × (TorusShearIdx → AddCircle (1 : ℝ))`. -/
@[nolint defsWithUnderscore]
abbrev TorusShearGroup : Type :=
  (TorusShearIdx → AddCircle (1 : ℝ)) × (TorusShearIdx → AddCircle (1 : ℝ))

/-- Coordinatewise shear topological automorphism
`(x, y) ↦ (x, fun i ↦ y i + if u i then x i else 0)` of `TorusShearGroup`, with inverse
`(x, y) ↦ (x, fun i ↦ y i - if u i then x i else 0)`. -/
@[nolint defsWithUnderscore]
noncomputable def torusShearAut (u : TorusShearOmega) : TorusShearGroup ≃ₜ+ TorusShearGroup where
  toFun g := (g.1, fun i ↦ g.2 i + if u i then g.1 i else 0)
  invFun g := (g.1, fun i ↦ g.2 i - if u i then g.1 i else 0)
  left_inv g := by
    ext i
    · rfl
    · dsimp only
      exact add_sub_cancel_right _ _
  right_inv g := by
    ext i
    · rfl
    · dsimp only
      exact sub_add_cancel _ _
  map_add' g h := by
    ext i
    · rfl
    · dsimp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      cases u i <;> simp [add_assoc, add_left_comm, add_comm]
  continuous_toFun := by
    refine continuous_fst.prodMk (continuous_pi fun i ↦ ?_)
    have hy : Continuous (fun g : TorusShearGroup ↦ g.2 i) :=
      (continuous_apply i).comp continuous_snd
    have hx : Continuous (fun g : TorusShearGroup ↦ if u i then g.1 i else 0) := by
      cases u i
      · exact continuous_const
      · exact (continuous_apply i).comp continuous_fst
    exact hy.add hx
  continuous_invFun := by
    refine continuous_fst.prodMk (continuous_pi fun i ↦ ?_)
    have hy : Continuous (fun g : TorusShearGroup ↦ g.2 i) :=
      (continuous_apply i).comp continuous_snd
    have hx : Continuous (fun g : TorusShearGroup ↦ if u i then g.1 i else 0) := by
      cases u i
      · exact continuous_const
      · exact (continuous_apply i).comp continuous_fst
    exact hy.sub hx

@[simp]
theorem torusShearAut_fst (u : TorusShearOmega) (g : TorusShearGroup) :
    (torusShearAut u g).1 = g.1 := by
  rfl

@[simp]
theorem torusShearAut_snd (u : TorusShearOmega) (g : TorusShearGroup) (i : TorusShearIdx) :
    (torusShearAut u g).2 i = g.2 i + if u i then g.1 i else 0 := by
  rfl

@[simp]
theorem torusShearAut_symm_fst (u : TorusShearOmega) (g : TorusShearGroup) :
    ((torusShearAut u).symm g).1 = g.1 := by
  rfl

@[simp]
theorem torusShearAut_symm_snd (u : TorusShearOmega) (g : TorusShearGroup) (i : TorusShearIdx) :
    ((torusShearAut u).symm g).2 i = g.2 i - if u i then g.1 i else 0 := by
  rfl

private lemma continuous_bool_ite_torus {X : Type*} [TopologicalSpace X]
    {b : X → Bool} {f : X → AddCircle (1 : ℝ)} (hb : Continuous b) (hf : Continuous f) :
    Continuous (fun x : X ↦ if b x then f x else 0) := by
  have hcur : Continuous (fun p : Bool × AddCircle (1 : ℝ) ↦ if p.1 then p.2 else 0) :=
    continuous_prod_of_discrete_left.mpr fun a ↦ by
      cases a <;> [exact continuous_const; exact continuous_id]
  exact hcur.comp (hb.prodMk hf)

/-- Uncurried forward evaluation `(u, g) ↦ torusShearAut u g` is jointly continuous on
`TorusShearOmega × TorusShearGroup`. -/
theorem continuous_uncurry_torusShearAut :
    Continuous (Function.uncurry fun u g ↦ torusShearAut u g) := by
  refine (continuous_fst.comp continuous_snd).prodMk (continuous_pi fun i ↦ ?_)
  have hy : Continuous (fun p : TorusShearOmega × TorusShearGroup ↦ p.2.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have hu : Continuous (fun p : TorusShearOmega × TorusShearGroup ↦ p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hx : Continuous (fun p : TorusShearOmega × TorusShearGroup ↦ p.2.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  exact hy.add (continuous_bool_ite_torus hu hx)

private lemma continuous_uncurry_torusShearAut_symm :
    Continuous (Function.uncurry fun u g ↦ (torusShearAut u).symm g) := by
  refine (continuous_fst.comp continuous_snd).prodMk (continuous_pi fun i ↦ ?_)
  have hy : Continuous (fun p : TorusShearOmega × TorusShearGroup ↦ p.2.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have hu : Continuous (fun p : TorusShearOmega × TorusShearGroup ↦ p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hx : Continuous (fun p : TorusShearOmega × TorusShearGroup ↦ p.2.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  exact hy.sub (continuous_bool_ite_torus hu hx)

/-- `torusShearAut : TorusShearOmega → (TorusShearGroup ≃ₜ+ TorusShearGroup)` is continuous into
the Braconnier topology. -/
theorem continuous_torusShearAut : Continuous torusShearAut := by
  rw [ContinuousAddEquiv.isInducing_toHomeomorph.continuous_iff,
    Homeomorph.isEmbedding_bilateralEmbedding.isInducing.continuous_iff]
  have h1 : Continuous (Function.uncurry fun u g ↦
      (torusShearAut u).toHomeomorph.toContinuousMap g) := by
    have heq : (Function.uncurry fun u g ↦
        (torusShearAut u).toHomeomorph.toContinuousMap g) =
          Function.uncurry fun u g ↦ torusShearAut u g :=
      funext fun ⟨u, g⟩ ↦ Homeomorph.toContinuousMap_apply _ g
    rw [heq]
    exact continuous_uncurry_torusShearAut
  have h2 : Continuous (Function.uncurry fun u g ↦
      (torusShearAut u).toHomeomorph.symm.toContinuousMap g) := by
    have heq : (Function.uncurry fun u g ↦
        (torusShearAut u).toHomeomorph.symm.toContinuousMap g) =
          Function.uncurry fun u g ↦ (torusShearAut u).symm g :=
      funext fun ⟨u, g⟩ ↦ Homeomorph.toContinuousMap_apply _ g
    rw [heq]
    exact continuous_uncurry_torusShearAut_symm
  have hfwd : Continuous (fun u : TorusShearOmega ↦
      (torusShearAut u).toHomeomorph.toContinuousMap) :=
    ContinuousMap.continuous_of_continuous_uncurry _ h1
  have hinv : Continuous (fun u : TorusShearOmega ↦
      (torusShearAut u).toHomeomorph.symm.toContinuousMap) :=
    ContinuousMap.continuous_of_continuous_uncurry _ h2
  have hcomp : Homeomorph.bilateralEmbedding ∘ ContinuousAddEquiv.toHomeomorph ∘ torusShearAut =
      fun u ↦ ((torusShearAut u).toHomeomorph.toContinuousMap,
        (torusShearAut u).toHomeomorph.symm.toContinuousMap) :=
    funext fun u ↦ Homeomorph.bilateralEmbedding_def _
  rw [hcomp]
  exact hfwd.prodMk hinv

private lemma prod_le_generateFrom_rectangles {α β : Type*} (mα : MeasurableSpace α)
    (mβ : MeasurableSpace β) :
    mα.prod mβ ≤
      MeasurableSpace.generateFrom
        {R : Set (α × β) | ∃ (S : Set α) (T : Set β), R = S ×ˢ T} := by
  refine sup_le ?_ ?_
  · rintro _ ⟨S, _, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨S, Set.univ, by ext ⟨a, b⟩; simp⟩
  · rintro _ ⟨T, _, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, T, by ext ⟨a, b⟩; simp⟩

private lemma exists_countable_rectangles_of_mem_prod {α β : Type*} (mα : MeasurableSpace α)
    (mβ : MeasurableSpace β) {E : Set (α × β)} (hE : MeasurableSet[mα.prod mβ] E) :
    ∃ (S : ℕ → Set α) (T : ℕ → Set β),
      MeasurableSet[MeasurableSpace.generateFrom
        (Set.range fun n : ℕ ↦ S n ×ˢ T n)] E := by
  let C : Set (Set (α × β)) := {R | ∃ (S : Set α) (T : Set β), R = S ×ˢ T}
  have hEC : MeasurableSet[MeasurableSpace.generateFrom C] E :=
    prod_le_generateFrom_rectangles mα mβ E hE
  refine MeasurableSpace.generateFrom_induction (C := C)
    (p := fun D _ ↦ ∃ (S : ℕ → Set α) (T : ℕ → Set β),
      MeasurableSet[MeasurableSpace.generateFrom (Set.range fun n : ℕ ↦ S n ×ˢ T n)] D)
    ?_ ?_ ?_ ?_ E hEC
  · rintro D ⟨S₀, T₀, rfl⟩ _
    refine ⟨fun _ ↦ S₀, fun _ ↦ T₀, MeasurableSpace.measurableSet_generateFrom ⟨0, rfl⟩⟩
  · exact ⟨fun _ ↦ ∅, fun _ ↦ ∅,
      @MeasurableSet.empty _
        (MeasurableSpace.generateFrom (Set.range fun _ : ℕ ↦ (∅ : Set α) ×ˢ (∅ : Set β)))⟩
  · rintro D _ ⟨S, T, hD⟩
    exact ⟨S, T, hD.compl⟩
  · intro f _ ih
    choose S T hST using ih
    let e : ℕ ≃ ℕ × ℕ := (Denumerable.eqv (ℕ × ℕ)).symm
    refine ⟨fun k ↦ S (e k).1 (e k).2, fun k ↦ T (e k).1 (e k).2, ?_⟩
    refine @MeasurableSet.iUnion _ _
      (MeasurableSpace.generateFrom
        (Set.range fun k : ℕ ↦ S (e k).1 (e k).2 ×ˢ T (e k).1 (e k).2)) _ _ fun m ↦ ?_
    refine MeasurableSpace.generateFrom_mono ?_ _ (hST m)
    rintro _ ⟨n, rfl⟩
    exact ⟨e.symm (m, n), by simp⟩

private lemma eq_of_forall_mem_generateFrom_iff {α : Type*} {F : Set (Set α)} {x y : α}
    (hxy : ∀ B ∈ F, (x ∈ B ↔ y ∈ B)) :
    ∀ D, MeasurableSet[MeasurableSpace.generateFrom F] D → (x ∈ D ↔ y ∈ D) := by
  intro D hD
  refine MeasurableSpace.generateFrom_induction (C := F)
    (p := fun B _ ↦ x ∈ B ↔ y ∈ B)
    (fun B hBF _ ↦ hxy B hBF)
    (by simp)
    (fun B _ ih ↦ not_congr ih)
    (fun f _ ih ↦ by simp only [Set.mem_iUnion]; exact exists_congr ih)
    D hD

private lemma half_unitAddCircle_ne_zero :
    (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) ≠ 0 := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  intro h0
  have h12 : (1 / 2 : ℝ) = 0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h0
  norm_num at h12

private lemma half_unitAddCircle_add_self :
    (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) + (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = 0 := by
  rw [← QuotientAddGroup.mk_add]
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [h1]
  exact AddCircle.coe_period (1 : ℝ)

/-- Despite `torusShearAut` being continuous into the Braconnier topology, its uncurried action
`(u, g) ↦ torusShearAut u g` is **not** measurable from `(borel TorusShearOmega).prod
(borel TorusShearGroup)` to `borel TorusShearGroup`. -/
theorem not_measurable_uncurry_torusShearAut :
    ¬ @Measurable (TorusShearOmega × TorusShearGroup) TorusShearGroup
      ((borel TorusShearOmega).prod (borel TorusShearGroup)) (borel TorusShearGroup)
      (Function.uncurry fun u g ↦ torusShearAut u g) := by
  classical
  intro hjoint
  let H : Set TorusShearGroup := {g | g.2 = 0}
  have hH_closed : IsClosed H := isClosed_eq continuous_snd continuous_const
  have hH_borel : MeasurableSet[borel TorusShearGroup] H := by
    rw [borel_eq_generateFrom_isClosed]
    exact MeasurableSpace.measurableSet_generateFrom hH_closed
  have hpre_meas : MeasurableSet[(borel TorusShearOmega).prod (borel TorusShearGroup)]
      ((Function.uncurry fun u g ↦ torusShearAut u g) ⁻¹' H) :=
    hjoint hH_borel
  obtain ⟨S, T, hST⟩ :=
    exists_countable_rectangles_of_mem_prod (borel TorusShearOmega) (borel TorusShearGroup)
      hpre_meas
  let half : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  let x₀ : TorusShearIdx → AddCircle (1 : ℝ) := fun _ ↦ half
  let charOmega : Set TorusShearIdx → TorusShearOmega := fun A i ↦ decide (i ∈ A)
  let charTorus : Set TorusShearIdx → (TorusShearIdx → AddCircle (1 : ℝ)) :=
    fun A i ↦ if i ∈ A then half else 0
  let code : Set TorusShearIdx → (ℕ → Bool) := fun A n ↦ decide (charOmega A ∈ S n)
  have hcode_inj : Function.Injective code := by
    intro A B hAB
    let uA : TorusShearOmega := charOmega A
    let uB : TorusShearOmega := charOmega B
    let gA : TorusShearGroup := (x₀, charTorus A)
    have hrect : ∀ R ∈ Set.range (fun n : ℕ ↦ S n ×ˢ T n),
        ((uA, gA) ∈ R ↔ (uB, gA) ∈ R) := by
      rintro _ ⟨n, rfl⟩
      have hn : decide (uA ∈ S n) = decide (uB ∈ S n) := congrFun hAB n
      have hSn : uA ∈ S n ↔ uB ∈ S n := decide_eq_decide.mp hn
      exact and_congr_left fun _ ↦ hSn
    have hmem_iff := eq_of_forall_mem_generateFrom_iff hrect
      ((Function.uncurry fun u g ↦ torusShearAut u g) ⁻¹' H) hST
    have hleft : (uA, gA) ∈ (Function.uncurry fun u g ↦ torusShearAut u g) ⁻¹' H := by
      change (torusShearAut uA gA).2 = 0
      ext i
      by_cases hi : i ∈ A
      · simp only [torusShearAut_snd, Pi.zero_apply, gA, uA, charOmega, charTorus, x₀, hi,
          ↓reduceIte, decide_true]
        exact half_unitAddCircle_add_self
      · simp [gA, uA, charOmega, charTorus, x₀, hi]
    have hright := hmem_iff.mp hleft
    change (torusShearAut uB gA).2 = 0 at hright
    ext i
    have hi := congrFun hright i
    simp only [torusShearAut_snd, Pi.zero_apply, gA, x₀, uB, charOmega, charTorus] at hi
    constructor
    · intro hiA
      by_contra hiB
      simp only [hiA, hiB, ↓reduceIte, decide_false, Bool.false_eq_true, add_zero] at hi
      exact half_unitAddCircle_ne_zero hi
    · intro hiB
      by_contra hiA
      simp only [hiA, hiB, ↓reduceIte, decide_true, zero_add] at hi
      exact half_unitAddCircle_ne_zero hi
  have hinj : Function.Injective (fun A : Set TorusShearIdx ↦ ({code A} : TorusShearIdx)) :=
    fun A B hAB ↦ hcode_inj (Set.singleton_injective hAB)
  exact Function.cantor_injective _ hinj

/-- On the canonical compact Hausdorff abelian Tychonoff torus product `TorusShearGroup` equipped
with its Borel `σ`-algebra `borel TorusShearGroup` and normalized additive Haar probability measure,
the shear family `torusShearAut` is continuous into the Braconnier topology (hence Borel measurable)
and agrees weakly with its Haar modulus `1`, yet its uncurried action fails to be product-Borel
measurable because `TorusShearGroup` is not second-countable. -/
theorem counterexample_continuous_aut_not_jointly_measurable :
    let mΩ : MeasurableSpace TorusShearOmega := borel TorusShearOmega
    let mG : MeasurableSpace TorusShearGroup := borel TorusShearGroup
    let bG : @BorelSpace TorusShearGroup _ mG := ⟨rfl⟩
    let μ : @Measure TorusShearOmega mΩ := @Measure.dirac TorusShearOmega mΩ (fun _ ↦ false)
    let K₀ : TopologicalSpace.PositiveCompacts TorusShearGroup := ⊤
    let ν : @Measure TorusShearGroup mG :=
      @Measure.addHaarMeasure TorusShearGroup _ _ _ mG bG K₀
    CompactSpace TorusShearGroup ∧
      T2Space TorusShearGroup ∧
      SigmaCompactSpace TorusShearGroup ∧
      @IsProbabilityMeasure TorusShearOmega mΩ μ ∧
      @SigmaFinite TorusShearOmega mΩ μ ∧
      @Measure.IsAddHaarMeasure TorusShearGroup _ _ mG ν ∧
      @Measure.Regular TorusShearGroup mG _ ν ∧
      @IsProbabilityMeasure TorusShearGroup mG ν ∧
      @SigmaFinite TorusShearGroup mG ν ∧
      Continuous torusShearAut ∧
      @Measurable TorusShearOmega (TorusShearGroup ≃ₜ+ TorusShearGroup) mΩ
        ContinuousAddEquiv.instMeasurableSpace torusShearAut ∧
      @AgreesWeaklyWith TorusShearOmega TorusShearGroup TorusShearGroup mΩ mG mG
        (fun u g ↦ torusShearAut u g) μ ν ν
        (fun u ↦ (addEquivAddHaarChar (torusShearAut u) : ℝ)) ∧
      ¬ SecondCountableTopology TorusShearGroup ∧
      ¬ @Measurable (TorusShearOmega × TorusShearGroup) TorusShearGroup (mΩ.prod mG) mG
        (Function.uncurry fun u g ↦ torusShearAut u g) := by
  intro mΩ mG bG μ K₀ ν
  have hprob_μ : @IsProbabilityMeasure TorusShearOmega mΩ μ :=
    @Measure.dirac.isProbabilityMeasure TorusShearOmega mΩ (fun _ ↦ false)
  have hfin_μ : @IsFiniteMeasure TorusShearOmega mΩ μ :=
    { measure_univ_lt_top := by rw [hprob_μ.measure_univ]; exact ENNReal.one_lt_top }
  have hsf_μ : @SigmaFinite TorusShearOmega mΩ μ :=
    @IsFiniteMeasure.toSigmaFinite TorusShearOmega mΩ μ hfin_μ
  have hhaar_ν : @Measure.IsAddHaarMeasure TorusShearGroup _ _ mG ν :=
    @Measure.isAddHaarMeasure_addHaarMeasure TorusShearGroup _ _ _ mG bG K₀
  have hreg_ν : @Measure.Regular TorusShearGroup mG _ ν :=
    @Measure.regular_addHaarMeasure TorusShearGroup _ _ _ mG bG K₀
  have hprob_ν : @IsProbabilityMeasure TorusShearGroup mG ν :=
    { measure_univ := by
        simpa [K₀] using
          (@Measure.addHaarMeasure_self TorusShearGroup _ _ _ mG bG K₀) }
  have hfin_ν : @IsFiniteMeasure TorusShearGroup mG ν :=
    { measure_univ_lt_top := by rw [hprob_ν.measure_univ]; exact ENNReal.one_lt_top }
  have hsf_ν : @SigmaFinite TorusShearGroup mG ν :=
    @IsFiniteMeasure.toSigmaFinite TorusShearGroup mG ν hfin_ν
  have hmeas_A : @Measurable TorusShearOmega (TorusShearGroup ≃ₜ+ TorusShearGroup) mΩ
      ContinuousAddEquiv.instMeasurableSpace torusShearAut :=
    continuous_torusShearAut.borel_measurable
  have hagree : @AgreesWeaklyWith TorusShearOmega TorusShearGroup TorusShearGroup mΩ mG mG
      (fun u g ↦ torusShearAut u g) μ ν ν
      (fun u ↦ (addEquivAddHaarChar (torusShearAut u) : ℝ)) :=
    @agreesWeaklyWith_addEquivAddHaarChar TorusShearOmega TorusShearGroup mΩ _ _ _ _ mG bG
      μ ν hhaar_ν hreg_ν torusShearAut hmeas_A
  have hnot_sc : ¬ SecondCountableTopology TorusShearGroup := fun hsc ↦
    not_measurable_uncurry_torusShearAut
      (@measurable_uncurry_add_eval_of_measurable TorusShearGroup TorusShearOmega _ _ _
        hsc mG bG mΩ torusShearAut hmeas_A)
  exact ⟨inferInstance, inferInstance, inferInstance, hprob_μ, hsf_μ, hhaar_ν, hreg_ν,
    hprob_ν, hsf_ν, continuous_torusShearAut, hmeas_A, hagree, hnot_sc,
    not_measurable_uncurry_torusShearAut⟩

end CompactGroupJointMeasurabilityCounterexample

end Papers.arxiv_2506_14333
