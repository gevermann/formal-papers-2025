module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Matthew Kwan, Lisa Sauermann,
   Mehtaab Sawhney, "On random matrices with large corank", arXiv:2510.12933,
   https://arxiv.org/abs/2510.12933. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12933.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Thin Subspaces Bound and Weighted Odlyzko Lemma

Formalization of the weighted Odlyzko lemma (Tao–Vu 2007, Lemma 4.3, cited at `draft.tex:284`)
and Claim 2.2 (`clm:thin`, `draft.tex:241`, proof lines 259–267) of *On random matrices with
large corank* (`arXiv:2510.12933v1`), proved strictly under standard Lean axioms.

## Main declarations

- `weighted_odlyzko_lemma`: for $0 \le p \le 1 / 3$ and any linear subspace $W \subseteq
  \mathbb{Q}^n$, $\mathbf{P}_{Y \sim \mu_p^{\otimes n}}[Y \in W] \le (1 - 2p)^{n - \dim W} \le
  (1 - p)^{n - \dim W}$.
- `thin_subspaces_prob_le` (`clm:thin`): for $k \le n$, $p \le 1$, and independent columns
  $X_1, \dots, X_n \sim \mu_{1/2}^{\otimes n}$,
  $\mathbf{P}[\mathrm{span}(X_1, \dots, X_n) \in \mathcal{V}_{\mathrm{thin}}] \le
  2^n (1 - p)^{nk / 2}$.

## Source correspondence

- `draft.tex`:
  - `clm:thin` (lines 241–244, proof lines 259–267): `thin_subspaces_prob_le`.
  - Weighted Odlyzko lemma (line 284, citing Tao–Vu 2007, Lemma 4.3): `weighted_odlyzko_lemma`.
-/

public section

namespace Papers.arxiv_2510_12933

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section WeightedOdlyzko

private lemma measurePreserving_piSubtypeProd {ι α : Type*} [Fintype ι]
    [MeasurableSpace α] (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] (p : ι → Prop)
    [DecidablePred p] (inst₁ : Fintype (Subtype p)) (inst₂ : Fintype {i : ι // ¬ p i}) :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ α) p)
      (Measure.pi μ)
      ((@Measure.pi _ (fun _ ↦ α) inst₁ _ fun i : Subtype p ↦ μ i.1).prod
        (@Measure.pi _ (fun _ ↦ α) inst₂ _ fun i : {i : ι // ¬ p i} ↦ μ i.1)) := by
  convert measurePreserving_piEquivPiSubtypeProd μ p

private lemma mul_prod_measure_singleton_le {p : ℝ} (hp1 : p ≤ 1 / 3) (x : ℚ) :
    lazyRademacherRatMeasure p {x} ≤ ENNReal.ofReal (1 - 2 * p) := by
  rw [lazyRademacherRatMeasure_singleton]
  split_ifs
  · exact ENNReal.ofReal_le_ofReal (by linarith)
  · exact le_rfl
  · exact bot_le

/-- Weighted Odlyzko lemma (`draft.tex`, line 284; citing Tao–Vu 2007, Lemma 4.3): for
$0 \le p \le 1 / 3$ and any linear subspace $W \subseteq \mathbb{Q}^n$,
$\mathbf{P}_{Y \sim \mu_p^{\otimes n}}[Y \in W] \le (1 - 2p)^{n - \dim W} \le
(1 - p)^{n - \dim W}$. -/
theorem weighted_odlyzko_lemma {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3)
    (W : Submodule ℚ (Fin n → ℚ)) :
    (lazyRademacherVecLaw n p).real (W : Set (Fin n → ℚ)) ≤
        (1 - 2 * p) ^ (n - Module.finrank ℚ W) ∧
      (1 - 2 * p) ^ (n - Module.finrank ℚ W) ≤ (1 - p) ^ (n - Module.finrank ℚ W) := by
  have h12p : 0 ≤ 1 - 2 * p := by linarith
  have hpow_mono :
      (1 - 2 * p) ^ (n - Module.finrank ℚ W) ≤ (1 - p) ^ (n - Module.finrank ℚ W) :=
    pow_le_pow_left₀ h12p (by linarith) _
  refine ⟨?_, hpow_mono⟩
  classical
  have : IsProbabilityMeasure (lazyRademacherRatMeasure p) :=
    isProbabilityMeasure_lazyRademacherRatMeasure hp0 (hp1.trans (by norm_num))
  set d : ℕ := Module.finrank ℚ W
  let b : Module.Basis (Fin d) ℚ W := Module.finBasis ℚ W
  let A : Matrix (Fin d) (Fin n) ℚ := Matrix.of fun k j ↦ (b k : Fin n → ℚ) j
  have hA_li : LinearIndependent ℚ A.row :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  obtain ⟨e, he_det⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hA_li
  let B : Matrix (Fin d) (Fin d) ℚ := A.submatrix id e
  have hB_unit : IsUnit B.transpose :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by simpa [Matrix.det_transpose] using isUnit_iff_ne_zero.mpr he_det)
  have hfiber_inj : ∀ v₁ v₂ : Fin n → ℚ, v₁ ∈ W → v₂ ∈ W →
      (∀ k : Fin d, v₁ (e k) = v₂ (e k)) → v₁ = v₂ := by
    intro v₁ v₂ hv₁ hv₂ heq
    have hw : v₁ - v₂ ∈ W := W.sub_mem hv₁ hv₂
    let c : Fin d → ℚ := b.repr ⟨v₁ - v₂, hw⟩
    have hc_eq : (∑ k : Fin d, c k • (b k : Fin n → ℚ)) = v₁ - v₂ := by
      have hsum : ((∑ k : Fin d, c k • b k : W) : Fin n → ℚ) = v₁ - v₂ :=
        congrArg Subtype.val (b.sum_repr ⟨v₁ - v₂, hw⟩)
      rw [Submodule.coe_sum] at hsum
      simp_rw [SetLike.val_smul] at hsum
      exact hsum
    have hmul : B.transpose.mulVec c = 0 := by
      ext m
      have hm0 : (v₁ - v₂) (e m) = 0 := sub_eq_zero.mpr (heq m)
      calc (B.transpose.mulVec c) m
          = ∑ k : Fin d, B k m * c k := by simp [Matrix.mulVec, dotProduct]
        _ = ∑ k : Fin d, c k * (b k : Fin n → ℚ) (e m) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [B, A, mul_comm]
        _ = (∑ k : Fin d, c k • (b k : Fin n → ℚ)) (e m) := by
            simp [Finset.sum_apply, smul_eq_mul]
        _ = (v₁ - v₂) (e m) := by rw [hc_eq]
        _ = 0 := hm0
    have hc0 : c = 0 := Matrix.mulVec_injective_of_isUnit hB_unit (by simpa using hmul)
    have hdiff0 : v₁ - v₂ = 0 := by rw [← hc_eq, hc0]; simp
    exact sub_eq_zero.mp hdiff0
  let q : Fin n → Prop := fun j ↦ j ∈ Set.range e
  let φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℚ) q
  let μ : Fin n → Measure ℚ := fun _ ↦ lazyRademacherRatMeasure p
  let μq : Measure (Subtype q → ℚ) := Measure.pi fun i : Subtype q ↦ μ i.1
  let μqc : Measure ({i : Fin n // ¬ q i} → ℚ) := Measure.pi fun i : {i : Fin n // ¬ q i} ↦ μ i.1
  have hmp : MeasurePreserving φ (Measure.pi μ) (μq.prod μqc) :=
    measurePreserving_piSubtypeProd μ q _ _
  let S : Set ((Subtype q → ℚ) × ({i : Fin n // ¬ q i} → ℚ)) :=
    φ.symm ⁻¹' (W : Set (Fin n → ℚ))
  have hS_meas : MeasurableSet S := Set.Countable.measurableSet (Set.to_countable _)
  have hW_eq : (lazyRademacherVecLaw n p) (W : Set (Fin n → ℚ)) = (μq.prod μqc) S := by
    rw [lazyRademacherVecLaw_def, ← hmp.map_eq, Measure.map_apply φ.measurable hS_meas]
    congr 1
    ext x
    simp [S]
  have hcard_q : Fintype.card (Subtype q) = d := by
    have heq : (Finset.univ.filter q) = Finset.univ.image e := by ext j; simp [q]
    rw [Fintype.card_subtype, heq, Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  have hcard_qc : Fintype.card {i : Fin n // ¬ q i} = n - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard_q]
  have hslice_le : ∀ x₀ : Subtype q → ℚ,
      μqc (Prod.mk x₀ ⁻¹' S) ≤ ENNReal.ofReal (1 - 2 * p) ^ (n - d) := by
    intro x₀
    by_cases hne : (Prod.mk x₀ ⁻¹' S).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      have hsub : Prod.mk x₀ ⁻¹' S ⊆ {y₀} := by
        intro y hy
        have hv1 : φ.symm (x₀, y) ∈ W := hy
        have hv2 : φ.symm (x₀, y₀) ∈ W := hy₀
        have heq_coords : ∀ k : Fin d,
            (φ.symm (x₀, y)) (e k) = (φ.symm (x₀, y₀)) (e k) := by
          intro k
          have hk_q : q (e k) := ⟨k, rfl⟩
          have hx1 : φ.symm (x₀, y) (e k) = x₀ ⟨e k, hk_q⟩ := by
            simp [φ, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hk_q]
          have hx2 : φ.symm (x₀, y₀) (e k) = x₀ ⟨e k, hk_q⟩ := by
            simp [φ, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hk_q]
          rw [hx1, hx2]
        have hv_eq := hfiber_inj _ _ hv1 hv2 heq_coords
        have hpair := congrArg φ hv_eq
        rw [φ.apply_symm_apply, φ.apply_symm_apply] at hpair
        exact congrArg Prod.snd hpair
      calc μqc (Prod.mk x₀ ⁻¹' S)
          ≤ μqc {y₀} := measure_mono hsub
        _ = ∏ i : {i : Fin n // ¬ q i}, lazyRademacherRatMeasure p {y₀ i} := by
            have hpi : ({y₀} : Set ({i : Fin n // ¬ q i} → ℚ)) =
                Set.pi Set.univ fun i ↦ {y₀ i} := by
              ext y; simp [funext_iff]
            rw [hpi, Measure.pi_pi]
        _ ≤ ∏ _ : {i : Fin n // ¬ q i}, ENNReal.ofReal (1 - 2 * p) :=
            Finset.prod_le_prod fun i _ ↦ mul_prod_measure_singleton_le hp1 (y₀ i)
        _ = ENNReal.ofReal (1 - 2 * p) ^ (n - d) := by
            rw [Finset.prod_const, Finset.card_univ, hcard_qc]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact bot_le
  have hle_enn : (lazyRademacherVecLaw n p) (W : Set (Fin n → ℚ)) ≤
      ENNReal.ofReal (1 - 2 * p) ^ (n - d) := by
    rw [hW_eq, Measure.prod_apply hS_meas]
    calc ∫⁻ x₀, μqc (Prod.mk x₀ ⁻¹' S) ∂μq
        ≤ ∫⁻ _ : Subtype q → ℚ, ENNReal.ofReal (1 - 2 * p) ^ (n - d) ∂μq :=
          lintegral_mono hslice_le
      _ = ENNReal.ofReal (1 - 2 * p) ^ (n - d) := by simp
  have hfin : ENNReal.ofReal (1 - 2 * p) ^ (n - d) ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top _ _) hfin).mpr hle_enn
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal h12p] at hreal
  exact hreal

end WeightedOdlyzko

section ThinClaim

private lemma map_pi_of_iIndepFun {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) {n : ℕ}
    {X : Fin n → Ω → α} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (ν : Measure α) [IsProbabilityMeasure ν]
    (hX_law : ∀ i, P.map (X i) = ν) :
    P.map (fun ω i ↦ X i ω) = Measure.pi (fun _ : Fin n ↦ ν) := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas_fun : Measurable (fun ω (i : Fin n) ↦ X i ω) := measurable_pi_iff.mpr hX_meas
  rw [Measure.map_apply hmeas_fun (MeasurableSet.univ_pi hs)]
  have hpre : (fun ω (i : Fin n) ↦ X i ω) ⁻¹' Set.pi Set.univ s =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), X i ⁻¹' s i := by
    ext ω; simp
  rw [hpre, hX_indep.measure_inter_preimage_eq_mul Finset.univ (fun i _ ↦ hs i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← hX_law i, Measure.map_apply (hX_meas i) (hs i)]

private lemma measure_pi_compl_pmOneZero_eq_zero (n : ℕ) (p : ℝ) :
    (Measure.pi (fun _ : Fin n ↦ lazyRademacherVecLaw n p))
      {x : Fin n → (Fin n → ℚ) | ∀ i j, x i j ∈ pmOneZeroFinset}ᶜ = 0 := by
  have hsub : {x : Fin n → (Fin n → ℚ) | ∀ i j, x i j ∈ pmOneZeroFinset}ᶜ ⊆
      ⋃ i : Fin n, (fun x : Fin n → (Fin n → ℚ) ↦ x i) ⁻¹'
        {v : Fin n → ℚ | ∀ j, v j ∈ pmOneZeroFinset}ᶜ := by
    intro x hx
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, mem_iUnion, mem_preimage] at hx ⊢
    rcases hx with ⟨i, j, hij⟩
    exact ⟨i, j, hij⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  exact Measure.pi_eval_preimage_null _ (lazyRademacherVecLaw_compl_pmOneZero n p)

private lemma measureReal_inter_eq_of_compl_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (E G : Set α) (hG : MeasurableSet G) (hG0 : μ Gᶜ = 0) :
    μ.real E = μ.real (E ∩ G) := by
  have hdiff : μ (E \ G) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hG0
  have h := measure_inter_add_sdiff (μ := μ) E hG
  rw [hdiff, add_zero] at h
  rw [Measure.real_def, Measure.real_def, ← h]

private lemma exists_basis_finset_of_span {n k : ℕ} {x : Fin n → (Fin n → ℚ)}
    {V : Submodule ℚ (Fin n → ℚ)} (hspan : Submodule.span ℚ (Set.range x) = V)
    (hrank : Module.finrank ℚ V = n - k) :
    ∃ S ∈ Finset.univ.powersetCard (n - k),
      Submodule.span ℚ (Set.range fun i : S ↦ x i.1) = V ∧ ∀ i ∉ S, x i ∈ V := by
  classical
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℚ (Set.range x)
  have hfin : Finite b := LinearIndependent.finite hb_li
  let _ : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = n - k := by
    rw [← hrank, ← hspan, ← hb_span, linearIndependent_iff_card_eq_finrank_span.mp hb_li,
      Set.finrank, Subtype.range_coe]
  let ι : b → Fin n := fun v ↦ Classical.choose (hb_sub v.2)
  have hι_spec : ∀ v : b, x (ι v) = v.1 := fun v ↦ Classical.choose_spec (hb_sub v.2)
  have hι_inj : Function.Injective ι := fun v₁ v₂ h ↦ by
    apply Subtype.ext
    rw [← hι_spec v₁, ← hι_spec v₂, h]
  let S : Finset (Fin n) := Finset.univ.image ι
  have hS_card : S.card = n - k := by
    rw [Finset.card_image_of_injective _ hι_inj, Finset.card_univ, hcard]
  refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩, ?_, fun i _ ↦ ?_⟩
  · rw [← hspan, ← hb_span]
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      rcases Finset.mem_image.mp i.2 with ⟨v, _, hv⟩
      change x i.1 ∈ Submodule.span ℚ (b : Set (Fin n → ℚ))
      rw [← hv, hι_spec v]
      exact Submodule.subset_span v.2
    · refine Submodule.span_le.mpr ?_
      intro u hu
      have hi : ι ⟨u, hu⟩ ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hux : x (ι ⟨u, hu⟩) = u := hι_spec ⟨u, hu⟩
      rw [← hux]
      exact Submodule.subset_span ⟨⟨ι ⟨u, hu⟩, hi⟩, rfl⟩
  · rw [← hspan]
    exact Submodule.subset_span ⟨i, rfl⟩

/-- **Claim 2.2 (`clm:thin`, `draft.tex:241`)**: for $k \le n$ and $p \le 1$, if
$X_1, \dots, X_n \sim \mu_{1/2}^{\otimes n}$ are mutually independent, then
$\mathbf{P}[\mathrm{span}(X_1, \dots, X_n) \in \mathcal{V}_{\mathrm{thin}}] \le
2^n \cdot (1 - p)^{nk / 2}$. -/
theorem thin_subspaces_prob_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n k : ℕ} (hk : k ≤ n) {p : ℝ} (hp1 : p ≤ 1)
    {X : Fin n → Ω → (Fin n → ℚ)}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = lazyRademacherVecLaw n (1 / 2)) :
    P.real {ω | Submodule.span ℚ (Set.range fun i ↦ X i ω) ∈ thinSubspaces n k p} ≤
      (2 : ℝ) ^ n * (1 - p) ^ ((n * k : ℝ) / 2) := by
  classical
  have : IsProbabilityMeasure (lazyRademacherRatMeasure (1 / 2)) :=
    isProbabilityMeasure_lazyRademacherRatMeasure (by norm_num) (le_refl _)
  have : IsProbabilityMeasure (lazyRademacherVecLaw n (1 / 2)) :=
    isProbabilityMeasure_lazyRademacherVecLaw n (by norm_num) (le_refl _)
  let μX : Measure (Fin n → (Fin n → ℚ)) :=
    Measure.pi (fun _ : Fin n ↦ lazyRademacherVecLaw n (1 / 2))
  have hmapX : P.map (fun ω i ↦ X i ω) = μX :=
    map_pi_of_iIndepFun P hX_meas hX_indep (lazyRademacherVecLaw n (1 / 2)) hX_law
  have hmeas_fun : Measurable (fun ω (i : Fin n) ↦ X i ω) := measurable_pi_iff.mpr hX_meas
  let E_thin : Set (Fin n → (Fin n → ℚ)) :=
    {x | Submodule.span ℚ (Set.range x) ∈ thinSubspaces n k p}
  have hE_thin_meas : MeasurableSet E_thin := Set.Countable.measurableSet (Set.to_countable _)
  have hprob_eq : P.real {ω | Submodule.span ℚ (Set.range fun i ↦ X i ω) ∈ thinSubspaces n k p} =
      μX.real E_thin := by
    change P.real ((fun ω i ↦ X i ω) ⁻¹' E_thin) = _
    rw [← map_measureReal_apply hmeas_fun hE_thin_meas, hmapX]
  rw [hprob_eq]
  let F_thin : Finset (Submodule ℚ (Fin n → ℚ)) :=
    (spannedSubspaces n k).filter (fun V ↦ V ∈ thinSubspaces n k p)
  let G_pm : Set (Fin n → (Fin n → ℚ)) :=
    {x | ∀ i j, x i j ∈ pmOneZeroFinset}
  have hae_pm : μX G_pmᶜ = 0 := measure_pi_compl_pmOneZero_eq_zero n (1 / 2)
  have heq_inter : μX.real E_thin = μX.real (E_thin ∩ G_pm) :=
    measureReal_inter_eq_of_compl_null E_thin G_pm
      (Set.Countable.measurableSet (Set.to_countable _)) hae_pm
  rw [heq_inter]
  let P_nk : Finset (Finset (Fin n)) := Finset.univ.powersetCard (n - k)
  let ev (S : Finset (Fin n)) (V : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → (Fin n → ℚ)) :=
    {x | Submodule.span ℚ (Set.range fun i : S ↦ x i.1) = V ∧ ∀ i ∉ S, x i ∈ V}
  have hcover : E_thin ∩ G_pm ⊆ ⋃ S ∈ P_nk, ⋃ V ∈ F_thin, ev S V := by
    rintro x ⟨hx_thin, hx_pm⟩
    have hrank : Module.finrank ℚ (Submodule.span ℚ (Set.range x)) = n - k :=
      ((mem_thinSubspaces_iff n k p _).mp hx_thin).1
    have hV_mem : Submodule.span ℚ (Set.range x) ∈ F_thin :=
      Finset.mem_filter.mpr ⟨mem_spannedSubspaces_of_forall_mem hx_pm hrank, hx_thin⟩
    obtain ⟨S, hS_mem, hS_span, hS_rest⟩ := exists_basis_finset_of_span rfl hrank
    exact Set.mem_iUnion₂.mpr ⟨S, hS_mem, Set.mem_iUnion₂.mpr ⟨_, hV_mem, hS_span, hS_rest⟩⟩
  have hunion_le : μX.real (E_thin ∩ G_pm) ≤ ∑ S ∈ P_nk, ∑ V ∈ F_thin, μX.real (ev S V) := by
    refine (measureReal_mono hcover (measure_ne_top _ _)).trans ?_
    refine (measureReal_biUnion_finset_le P_nk _).trans ?_
    exact Finset.sum_le_sum fun S _ ↦ measureReal_biUnion_finset_le F_thin _
  have hS_bound : ∀ S ∈ P_nk, ∑ V ∈ F_thin, μX.real (ev S V) ≤ (1 - p) ^ ((n * k : ℝ) / 2) := by
    intro S hS
    have hS_card : S.card = n - k := (Finset.mem_powersetCard.mp hS).2
    let q : Fin n → Prop := fun i ↦ i ∈ S
    let φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ (Fin n → ℚ)) q
    let μv : Fin n → Measure (Fin n → ℚ) := fun _ ↦ lazyRademacherVecLaw n (1 / 2)
    let μS : Measure (Subtype q → (Fin n → ℚ)) := Measure.pi fun i : Subtype q ↦ μv i.1
    let μSc : Measure ({i : Fin n // ¬ q i} → (Fin n → ℚ)) :=
      Measure.pi fun i : {i : Fin n // ¬ q i} ↦ μv i.1
    have hmp : MeasurePreserving φ μX (μS.prod μSc) :=
      measurePreserving_piSubtypeProd μv q _ _
    have hcard_Sc : Fintype.card {i : Fin n // ¬ q i} = k := by
      have hq_card : Fintype.card (Subtype q) = n - k := by
        simpa [q, Fintype.card_coe] using hS_card
      rw [Fintype.card_subtype_compl, Fintype.card_fin, hq_card]
      omega
    let A (V : Submodule ℚ (Fin n → ℚ)) : Set (Subtype q → (Fin n → ℚ)) :=
      {xS | Submodule.span ℚ (Set.range xS) = V}
    have hterm : ∀ V ∈ F_thin,
        μX.real (ev S V) = μS.real (A V) * (subspaceProb n V) ^ k := by
      intro V _
      let B : Set ({i : Fin n // ¬ q i} → (Fin n → ℚ)) :=
        Set.univ.pi (fun _ ↦ (V : Set (Fin n → ℚ)))
      have heq_pre : ev S V = φ ⁻¹' (A V ×ˢ B) := by
        ext x
        simp only [ev, A, B, mem_preimage, mem_prod, mem_ofPred_eq, mem_univ_pi, SetLike.mem_coe,
          φ, MeasurableEquiv.piEquivPiSubtypeProd_apply]
        constructor
        · rintro ⟨hsp, hrest⟩
          exact ⟨hsp, fun i ↦ hrest i.1 i.2⟩
        · rintro ⟨hsp, hrest⟩
          exact ⟨hsp, fun i hi ↦ hrest ⟨i, hi⟩⟩
      have hA_meas : MeasurableSet (A V) := Set.Countable.measurableSet (Set.to_countable _)
      have hB_meas : MeasurableSet B := Set.Countable.measurableSet (Set.to_countable _)
      have hpre_enn : μX (φ ⁻¹' (A V ×ˢ B)) = (μS.prod μSc) (A V ×ˢ B) :=
        hmp.measure_preimage (hA_meas.prod hB_meas).nullMeasurableSet
      have hB_enn : μSc B = (lazyRademacherVecLaw n (1 / 2) (V : Set (Fin n → ℚ))) ^ k := by
        dsimp [μSc, μv]
        rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, hcard_Sc]
      rw [heq_pre]
      simp only [Measure.real, hpre_enn, Measure.prod_prod, ENNReal.toReal_mul, hB_enn,
        ENNReal.toReal_pow, subspaceProb_def]
    have hpow_le : ∀ V ∈ F_thin, (subspaceProb n V) ^ k ≤ (1 - p) ^ ((n * k : ℝ) / 2) := by
      intro V hV
      have hV_thin : subspaceProb n V ≤ (1 - p) ^ ((n : ℝ) / 2) :=
        ((mem_thinSubspaces_iff n k p V).mp (Finset.mem_filter.mp hV).2).2
      have h1 : (subspaceProb n V) ^ k ≤ ((1 - p) ^ ((n : ℝ) / 2)) ^ k :=
        pow_le_pow_left₀ (subspaceProb_nonneg n V) hV_thin k
      refine h1.trans_eq ?_
      rw [← Real.rpow_natCast ((1 - p) ^ ((n : ℝ) / 2)) k, ← Real.rpow_mul (by linarith [hp1])]
      congr 1
      ring
    have hdisj : Set.PairwiseDisjoint (F_thin : Set (Submodule ℚ (Fin n → ℚ))) A := by
      intro V₁ _ V₂ _ hne
      refine Set.disjoint_left.mpr fun xS hx1 hx2 ↦ hne ?_
      exact hx1.symm.trans hx2
    have hsum_A : ∑ V ∈ F_thin, μS.real (A V) ≤ 1 := by
      rw [← measureReal_biUnion_finset hdisj
        (fun V _ ↦ Set.Countable.measurableSet (Set.to_countable _))]
      exact measureReal_le_one
    calc ∑ V ∈ F_thin, μX.real (ev S V)
        = ∑ V ∈ F_thin, μS.real (A V) * (subspaceProb n V) ^ k :=
          Finset.sum_congr rfl hterm
      _ ≤ ∑ V ∈ F_thin, μS.real (A V) * (1 - p) ^ ((n * k : ℝ) / 2) := by
          refine Finset.sum_le_sum fun V hV ↦ ?_
          exact mul_le_mul_of_nonneg_left (hpow_le V hV) measureReal_nonneg
      _ = (∑ V ∈ F_thin, μS.real (A V)) * (1 - p) ^ ((n * k : ℝ) / 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (1 - p) ^ ((n * k : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hsum_A (Real.rpow_nonneg (by linarith [hp1]) _)
      _ = (1 - p) ^ ((n * k : ℝ) / 2) := one_mul _
  have hcard_P : (P_nk.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hsub : P_nk ⊆ (Finset.univ : Finset (Fin n)).powerset := fun s hs ↦
      Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at hle
    exact_mod_cast hle
  calc μX.real (E_thin ∩ G_pm)
      ≤ ∑ S ∈ P_nk, ∑ V ∈ F_thin, μX.real (ev S V) := hunion_le
    _ ≤ ∑ _ ∈ P_nk, (1 - p) ^ ((n * k : ℝ) / 2) := Finset.sum_le_sum hS_bound
    _ = (P_nk.card : ℝ) * (1 - p) ^ ((n * k : ℝ) / 2) := by simp
    _ ≤ (2 : ℝ) ^ n * (1 - p) ^ ((n * k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hcard_P (Real.rpow_nonneg (by linarith [hp1]) _)

end ThinClaim

end Papers.arxiv_2510_12933
