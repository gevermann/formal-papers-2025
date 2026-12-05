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
import Papers.arxiv_2510_12933.RelativeConcentration
import Papers.arxiv_2510_12933.ThinSubspaces
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Thick Subspaces Bound via Relative Concentration

Formalization of Claim 2.3 (`clm:thick`, `draft.tex:245`, proof lines 270–299) of *On random
matrices with large corank* (`arXiv:2510.12933v1`), proved strictly under standard Lean axioms.

## Main declarations

- `thick_subspaces_prob_le_of_relative`: parametric form of `clm:thick` given constants
  $\gamma \in (0, 1)$ and $k_0 \ge 1$ witnessing `prop:relative` at $t = 0$.
- `thick_subspaces_prob_le` (`clm:thick`): unconditional instantiation via
  `relative_subspace_concentration`, yielding constants $\gamma \in (0, 1)$ and $k_0 \ge 1$ with
  $\mathbf{P}[\mathrm{span}(X_1, \dots, X_n) \in \mathcal{V}_{\mathrm{thick}}] \le
  n \cdot 2^{2n} \cdot \gamma^{nk / 2}$ for all $k_0 \le k \le n$ and $0 < p \le 1 / 32$.

## Source correspondence

- `draft.tex`:
  - `clm:thick` (lines 245–248, proof lines 270–299):
    `thick_subspaces_prob_le_of_relative`, `thick_subspaces_prob_le`.
-/

public section

namespace Papers.arxiv_2510_12933

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

section ThickClaim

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
    {μ : Measure α} (E G : Set α) (hG : MeasurableSet G)
    (hG0 : μ Gᶜ = 0) :
    μ.real E = μ.real (E ∩ G) := by
  have hdiff : μ (E \ G) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hG0
  have h := measure_inter_add_sdiff (μ := μ) E hG
  rw [hdiff, add_zero] at h
  rw [Measure.real_def, Measure.real_def, ← h]

private lemma measurePreserving_piSubtypeProd {ι α : Type*} [Fintype ι]
    [MeasurableSpace α] (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] (p : ι → Prop)
    [DecidablePred p] (inst₁ : Fintype (Subtype p)) (inst₂ : Fintype {i : ι // ¬ p i}) :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ α) p)
      (Measure.pi μ)
      ((@Measure.pi _ (fun _ ↦ α) inst₁ _ fun i : Subtype p ↦ μ i.1).prod
        (@Measure.pi _ (fun _ ↦ α) inst₂ _ fun i : {i : ι // ¬ p i} ↦ μ i.1)) := by
  convert measurePreserving_piEquivPiSubtypeProd μ p

private lemma exists_decomp_of_jointSpan {n m k : ℕ} {x : Fin n → (Fin n → ℚ)}
    {y : Fin m → (Fin n → ℚ)} {V : Submodule ℚ (Fin n → ℚ)}
    (hspan : Submodule.span ℚ (Set.range x ∪ Set.range y) = V)
    (hrank : Module.finrank ℚ V = n - k) :
    ∃ r ≤ min m (n - k), ∃ J ∈ Finset.univ.powersetCard r,
      ∃ I ∈ Finset.univ.powersetCard (n - k - r),
        Submodule.span ℚ
            (Set.range (fun j : J ↦ y j.1) ∪ Set.range (fun i : I ↦ x i.1)) = V ∧
        (∀ j ∉ J, y j ∈ Submodule.span ℚ (Set.range fun j' : J ↦ y j'.1)) ∧
        (∀ i ∉ I, x i ∈ V) := by
  classical
  let WY : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range y)
  obtain ⟨bY, hbY_sub, hbY_span, hbY_li⟩ := exists_linearIndependent ℚ (Set.range y)
  have hfinY : Finite bY := LinearIndependent.finite hbY_li
  let _ : Fintype bY := Fintype.ofFinite bY
  let ιY : bY → Fin m := fun v ↦ Classical.choose (hbY_sub v.2)
  have hιY_spec : ∀ v : bY, y (ιY v) = v.1 := fun v ↦ Classical.choose_spec (hbY_sub v.2)
  have hιY_inj : Function.Injective ιY := fun v₁ v₂ h ↦
    Subtype.ext (by rw [← hιY_spec v₁, ← hιY_spec v₂, h])
  let J : Finset (Fin m) := Finset.univ.image ιY
  have hJ_span : Submodule.span ℚ (Set.range fun j : J ↦ y j.1) = WY := by
    change _ = Submodule.span ℚ (Set.range y)
    rw [← hbY_span]
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      rcases Finset.mem_image.mp j.2 with ⟨v, _, hv⟩
      change y j.1 ∈ Submodule.span ℚ (bY : Set (Fin n → ℚ))
      rw [← hv, hιY_spec v]
      exact Submodule.subset_span v.2
    · refine Submodule.span_le.mpr ?_
      intro u hu
      have hj : ιY ⟨u, hu⟩ ∈ J := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have huy : y (ιY ⟨u, hu⟩) = u := hιY_spec ⟨u, hu⟩
      rw [← huy]
      exact Submodule.subset_span ⟨⟨ιY ⟨u, hu⟩, hj⟩, rfl⟩
  have hWY_le_V : WY ≤ V := by
    rw [← hspan]
    exact Submodule.span_mono Set.subset_union_right
  have hrank_WY : Module.finrank ℚ WY = J.card := by
    change Module.finrank ℚ (Submodule.span ℚ (Set.range y)) = J.card
    rw [← hbY_span]
    symm
    rw [Finset.card_image_of_injective _ hιY_inj, Finset.card_univ,
      linearIndependent_iff_card_eq_finrank_span.mp hbY_li, Set.finrank, Subtype.range_coe]
  let π := WY.mkQ
  obtain ⟨bX, hbX_sub, hbX_span, hbX_li⟩ := exists_linearIndependent ℚ (π '' Set.range x)
  have hfinX : Finite bX := LinearIndependent.finite hbX_li
  let _ : Fintype bX := Fintype.ofFinite bX
  have hbX_ex : ∀ u : bX, ∃ i : Fin n, π (x i) = u.1 := fun u ↦ by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hbX_sub u.2
    exact ⟨i, hi⟩
  let ιX : bX → Fin n := fun u ↦ Classical.choose (hbX_ex u)
  have hιX_spec : ∀ u : bX, π (x (ιX u)) = u.1 := fun u ↦ Classical.choose_spec (hbX_ex u)
  have hιX_inj : Function.Injective ιX := fun u₁ u₂ h ↦
    Subtype.ext (by rw [← hιX_spec u₁, ← hιX_spec u₂, h])
  let I : Finset (Fin n) := Finset.univ.image ιX
  have hI_card : I.card = Fintype.card bX := by
    rw [Finset.card_image_of_injective _ hιX_inj, Finset.card_univ]
  have hmap_V : Submodule.map π V = Submodule.span ℚ bX := by
    rw [hbX_span, ← hspan, Submodule.span_union, Submodule.map_sup]
    have hmap_WY : Submodule.map π (Submodule.span ℚ (Set.range y)) = ⊥ := by
      change Submodule.map WY.mkQ WY = ⊥
      rw [eq_bot_iff]
      rintro _ ⟨v, hv, rfl⟩
      simpa [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] using hv
    rw [Submodule.map_span, hmap_WY, sup_bot_eq]
  have hrank_mapV : Module.finrank ℚ (Submodule.map π V) = I.card := by
    rw [hmap_V]
    symm
    rw [hI_card, linearIndependent_iff_card_eq_finrank_span.mp hbX_li,
      Set.finrank, Subtype.range_coe]
  have hrank_add : J.card + I.card = n - k := by
    have hker : LinearMap.ker (π.domRestrict V) = WY.comap V.subtype := by
      ext ⟨v, hv⟩
      simp [π, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
    have hker_dim : Module.finrank ℚ (LinearMap.ker (π.domRestrict V)) = Module.finrank ℚ WY := by
      rw [hker]
      exact (Submodule.comapSubtypeEquivOfLe hWY_le_V).finrank_eq
    have hrng_dim : Module.finrank ℚ (LinearMap.range (π.domRestrict V)) =
        Module.finrank ℚ (Submodule.map π V) := by
      have hrng : LinearMap.range (π.domRestrict V) = Submodule.map π V := by
        ext y; simp [Submodule.mem_map]
      rw [hrng]
    have hrn := LinearMap.finrank_range_add_finrank_ker (π.domRestrict V)
    rw [hrng_dim, hker_dim, hrank_mapV, hrank_WY, hrank] at hrn
    omega
  let r : ℕ := J.card
  have hr_le_m : r ≤ m := by
    simpa [r] using Finset.card_le_univ J
  have hr_le_nk : r ≤ n - k := by omega
  have hI_eq : I.card = n - k - r := by omega
  refine ⟨r, le_min hr_le_m hr_le_nk, J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
    I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI_eq⟩, ?_, fun j _ ↦ ?_, fun i _ ↦ ?_⟩
  · let S := Submodule.span ℚ
      (Set.range (fun j : J ↦ y j.1) ∪ Set.range (fun i : I ↦ x i.1))
    have hWY_le_S : WY ≤ S := by
      rw [← hJ_span]
      exact Submodule.span_mono Set.subset_union_left
    have hS_le_V : S ≤ V := by
      rw [← hspan]
      refine Submodule.span_le.mpr ?_
      rintro v (⟨j, rfl⟩ | ⟨i, rfl⟩)
      · exact Submodule.subset_span (Set.mem_union_right _ ⟨j.1, rfl⟩)
      · exact Submodule.subset_span (Set.mem_union_left _ ⟨i.1, rfl⟩)
    have hmap_S : Submodule.map π S = Submodule.map π V := by
      refine le_antisymm (Submodule.map_mono hS_le_V) ?_
      rw [hmap_V]
      refine Submodule.span_le.mpr ?_
      intro u hu
      have hi : ιX ⟨u, hu⟩ ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hxS : x (ιX ⟨u, hu⟩) ∈ S :=
        Submodule.subset_span (Set.mem_union_right _ ⟨⟨ιX ⟨u, hu⟩, hi⟩, rfl⟩)
      exact ⟨x (ιX ⟨u, hu⟩), hxS, hιX_spec ⟨u, hu⟩⟩
    refine le_antisymm hS_le_V fun v hv ↦ ?_
    have hv_map : π v ∈ Submodule.map π S := hmap_S ▸ Submodule.mem_map_of_mem hv
    obtain ⟨w, hwS, hweq⟩ := hv_map
    have hdiff : v - w ∈ LinearMap.ker π := LinearMap.mem_ker.mpr (by rw [map_sub, hweq, sub_self])
    have hdiff_WY : v - w ∈ WY := by simpa [π] using hdiff
    have hv_mem : v ∈ S := by
      simpa [sub_add_cancel] using S.add_mem (hWY_le_S hdiff_WY) hwS
    exact hv_mem
  · rw [hJ_span]
    exact Submodule.subset_span ⟨j, rfl⟩
  · rw [← hspan]
    exact Submodule.subset_span (Set.mem_union_left _ ⟨i, rfl⟩)

private lemma thick_single_event_bound {n m k r : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32)
    (hk : k ≤ n) (hr_m : r ≤ m) (hr_nk : r ≤ n - k) (hm_le : 2 * m ≤ n + 1)
    {V : Submodule ℚ (Fin n → ℚ)} (hV_thick : (1 - p) ^ ((n : ℝ) / 2) < subspaceProb n V)
    (J : Finset (Fin m)) (hJ : J.card = r) (I : Finset (Fin n)) (hI : I.card = n - k - r) :
    let μX : Measure (Fin n → (Fin n → ℚ)) :=
      Measure.pi (fun _ : Fin n ↦ lazyRademacherVecLaw n (1 / 2))
    let μY : Measure (Fin m → (Fin n → ℚ)) :=
      Measure.pi (fun _ : Fin m ↦ lazyRademacherVecLaw n p)
    let E : Set ((Fin n → (Fin n → ℚ)) × (Fin m → (Fin n → ℚ))) :=
      {xy | Submodule.span ℚ
          (Set.range (fun j : J ↦ xy.2 j.1) ∪ Set.range (fun i : I ↦ xy.1 i.1)) = V ∧
        (∀ j ∉ J, xy.2 j ∈ Submodule.span ℚ (Set.range fun j' : J ↦ xy.2 j'.1)) ∧
        (∀ i ∉ I, xy.1 i ∈ V)}
    (μX.prod μY).real E ≤ (subspaceProb n V) ^ m *
      ((Measure.pi (fun _ : {i : Fin n // i ∈ I} ↦ lazyRademacherVecLaw n (1 / 2))).prod
        (Measure.pi (fun _ : {j : Fin m // j ∈ J} ↦ lazyRademacherVecLaw n p))).real
        {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V} := by
  classical
  have : IsProbabilityMeasure (lazyRademacherRatMeasure (1 / 2)) :=
    isProbabilityMeasure_lazyRademacherRatMeasure (by norm_num) (le_refl _)
  have : IsProbabilityMeasure (lazyRademacherRatMeasure p) :=
    isProbabilityMeasure_lazyRademacherRatMeasure hp0.le (hp.trans (by norm_num))
  have : IsProbabilityMeasure (lazyRademacherVecLaw n (1 / 2)) :=
    isProbabilityMeasure_lazyRademacherVecLaw n (by norm_num) (le_refl _)
  have : IsProbabilityMeasure (lazyRademacherVecLaw n p) :=
    isProbabilityMeasure_lazyRademacherVecLaw n hp0.le (hp.trans (by norm_num))
  let qI : Fin n → Prop := fun i ↦ i ∈ I
  let qJ : Fin m → Prop := fun j ↦ j ∈ J
  let φI := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ (Fin n → ℚ)) qI
  let φJ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ (Fin n → ℚ)) qJ
  let μXv : Fin n → Measure (Fin n → ℚ) := fun _ ↦ lazyRademacherVecLaw n (1 / 2)
  let μYv : Fin m → Measure (Fin n → ℚ) := fun _ ↦ lazyRademacherVecLaw n p
  let μXI : Measure (Subtype qI → (Fin n → ℚ)) := Measure.pi fun i : Subtype qI ↦ μXv i.1
  let μXIc : Measure ({i : Fin n // ¬ qI i} → (Fin n → ℚ)) :=
    Measure.pi fun i : {i : Fin n // ¬ qI i} ↦ μXv i.1
  let μYJ : Measure (Subtype qJ → (Fin n → ℚ)) := Measure.pi fun j : Subtype qJ ↦ μYv j.1
  let μYJc : Measure ({j : Fin m // ¬ qJ j} → (Fin n → ℚ)) :=
    Measure.pi fun j : {j : Fin m // ¬ qJ j} ↦ μYv j.1
  let μX := Measure.pi μXv
  let μY := Measure.pi μYv
  have hmpI : MeasurePreserving φI μX (μXI.prod μXIc) :=
    measurePreserving_piSubtypeProd μXv qI _ _
  have hmpJ : MeasurePreserving φJ μY (μYJ.prod μYJc) :=
    measurePreserving_piSubtypeProd μYv qJ _ _
  have hmpIJ : MeasurePreserving (φI.prodCongr φJ) (μX.prod μY)
      ((μXI.prod μXIc).prod (μYJ.prod μYJc)) := hmpI.prod hmpJ
  have hcard_Ic : Fintype.card {i : Fin n // ¬ qI i} = k + r := by
    have hq_card : Fintype.card (Subtype qI) = n - k - r := by
      simpa [qI, Fintype.card_coe] using hI
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hq_card]
    omega
  have hcard_Jc : Fintype.card {j : Fin m // ¬ qJ j} = m - r := by
    have hq_card : Fintype.card (Subtype qJ) = r := by
      simpa [qJ, Fintype.card_coe] using hJ
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hq_card]
  let S : Set (((Subtype qI → (Fin n → ℚ)) × ({i : Fin n // ¬ qI i} → (Fin n → ℚ))) ×
      ((Subtype qJ → (Fin n → ℚ)) × ({j : Fin m // ¬ qJ j} → (Fin n → ℚ)))) :=
    {z | Submodule.span ℚ (Set.range z.2.1 ∪ Set.range z.1.1) = V ∧
      (∀ j : {j : Fin m // ¬ qJ j}, z.2.2 j ∈ Submodule.span ℚ (Set.range z.2.1)) ∧
      (∀ i : {i : Fin n // ¬ qI i}, z.1.2 i ∈ V)}
  let E : Set ((Fin n → (Fin n → ℚ)) × (Fin m → (Fin n → ℚ))) :=
    {xy | Submodule.span ℚ
        (Set.range (fun j : J ↦ xy.2 j.1) ∪ Set.range (fun i : I ↦ xy.1 i.1)) = V ∧
      (∀ j ∉ J, xy.2 j ∈ Submodule.span ℚ (Set.range fun j' : J ↦ xy.2 j'.1)) ∧
      (∀ i ∉ I, xy.1 i ∈ V)}
  have hE_pre : E = (φI.prodCongr φJ) ⁻¹' S := by
    ext ⟨x, y⟩
    have hpair : (φI.prodCongr φJ) (x, y) = (φI x, φJ y) := rfl
    simp only [E, S, mem_preimage, mem_ofPred_eq, hpair, φI, φJ,
      MeasurableEquiv.piEquivPiSubtypeProd_apply]
    constructor
    · rintro ⟨hsp, hyJ, hxI⟩
      exact ⟨hsp, fun j ↦ hyJ j.1 j.2, fun i ↦ hxI i.1 i.2⟩
    · rintro ⟨hsp, hyJ, hxI⟩
      exact ⟨hsp, fun j hj ↦ hyJ ⟨j, hj⟩, fun i hi ↦ hxI ⟨i, hi⟩⟩
  have hS_meas : MeasurableSet S := Set.Countable.measurableSet (Set.to_countable _)
  have hE_eq : (μX.prod μY) E = ((μXI.prod μXIc).prod (μYJ.prod μYJc)) S := by
    rw [hE_pre, hmpIJ.measure_preimage hS_meas.nullMeasurableSet]
  let c₁ : ℝ := (1 - p) ^ ((n - r) * (m - r))
  have hc₁_nn : 0 ≤ c₁ := pow_nonneg (by linarith) _
  have hslice_y : ∀ xI xIc,
      (μYJ.prod μYJc) (Prod.mk (xI, xIc) ⁻¹' S) ≤
        Set.indicator {xIc | ∀ i, xIc i ∈ V}
          (fun _ ↦ ENNReal.ofReal c₁ *
            μYJ {yJ | Submodule.span ℚ (Set.range yJ ∪ Set.range xI) = V}) xIc := by
    intro xI xIc
    by_cases hxIc : ∀ i : {i : Fin n // ¬ qI i}, xIc i ∈ V
    · rw [Set.indicator_of_mem hxIc]
      let T : Set ((Subtype qJ → (Fin n → ℚ)) × ({j : Fin m // ¬ qJ j} → (Fin n → ℚ))) :=
        {q | Submodule.span ℚ (Set.range q.1 ∪ Set.range xI) = V ∧
          ∀ j, q.2 j ∈ Submodule.span ℚ (Set.range q.1)}
      have hset_eq : Prod.mk (xI, xIc) ⁻¹' S = T := by
        ext q
        simp [S, T, hxIc]
      rw [hset_eq, Measure.prod_apply (Set.Countable.measurableSet (Set.to_countable _))]
      let ind : (Subtype qJ → (Fin n → ℚ)) → ℝ≥0∞ :=
        Set.indicator {yJ | Submodule.span ℚ (Set.range yJ ∪ Set.range xI) = V}
          (fun _ ↦ ENNReal.ofReal c₁)
      have hmono : ∀ yJ, μYJc (Prod.mk yJ ⁻¹' T) ≤ ind yJ := by
        intro yJ
        by_cases hsp : Submodule.span ℚ (Set.range yJ ∪ Set.range xI) = V
        · dsimp only [ind]
          rw [Set.indicator_of_mem hsp]
          have hpre : Prod.mk yJ ⁻¹' T =
              Set.univ.pi (fun _ : {j : Fin m // ¬ qJ j} ↦
                (Submodule.span ℚ (Set.range yJ) : Set (Fin n → ℚ))) := by
            ext yJc
            simp only [T, mem_preimage, mem_ofPred_eq, mem_univ_pi, SetLike.mem_coe, hsp, true_and]
          dsimp [μYJc, μYv]
          rw [hpre, Measure.pi_pi, Finset.prod_const, Finset.card_univ, hcard_Jc]
          let W := Submodule.span ℚ (Set.range yJ)
          have hW_dim : Module.finrank ℚ W ≤ r := by
            have h1 := finrank_span_le_card (R := ℚ) (Set.range yJ)
            have h2 : (Set.range yJ).toFinset.card ≤ Fintype.card (Subtype qJ) := by
              rw [Set.toFinset_range]
              exact Finset.card_image_le.trans (by simp)
            have h3 : Fintype.card (Subtype qJ) = r := by simpa [qJ, Fintype.card_coe] using hJ
            exact h1.trans (h2.trans h3.le)
          have hW_odl := weighted_odlyzko_lemma hp0.le (hp.trans (by norm_num)) W
          have hW_prob : (lazyRademacherVecLaw n p).real (W : Set (Fin n → ℚ)) ≤
              (1 - p) ^ (n - r) :=
            (hW_odl.1.trans hW_odl.2).trans (pow_le_pow_of_le_one (by linarith) (by linarith)
              (by omega : n - r ≤ n - Module.finrank ℚ W))
          have hW_enn : lazyRademacherVecLaw n p (W : Set (Fin n → ℚ)) ≤
              ENNReal.ofReal ((1 - p) ^ (n - r)) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal hW_prob
          calc (lazyRademacherVecLaw n p (W : Set (Fin n → ℚ))) ^ (m - r)
              ≤ (ENNReal.ofReal ((1 - p) ^ (n - r))) ^ (m - r) :=
                ENNReal.pow_le_pow_left hW_enn
            _ = ENNReal.ofReal (((1 - p) ^ (n - r)) ^ (m - r)) :=
                (ENNReal.ofReal_pow (pow_nonneg (by linarith) _) _).symm
            _ = ENNReal.ofReal c₁ := by rw [← pow_mul]
        · have hpre : Prod.mk yJ ⁻¹' T = ∅ := by
            ext yJc
            simp only [T, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            rintro ⟨h1, _⟩
            exact hsp h1
          rw [hpre, measure_empty]
          exact bot_le
      calc ∫⁻ yJ, μYJc _ ∂μYJ
          ≤ ∫⁻ yJ, ind yJ ∂μYJ := lintegral_mono hmono
        _ = ENNReal.ofReal c₁ * μYJ {yJ | Submodule.span ℚ (Set.range yJ ∪ Set.range xI) = V} :=
            lintegral_indicator_const (Set.Countable.measurableSet (Set.to_countable _)) _
    · rw [Set.indicator_of_notMem hxIc]
      have hpre : Prod.mk (xI, xIc) ⁻¹' S = ∅ := by
        ext q
        simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun _ _ ↦ hxIc
      rw [hpre, measure_empty]
  have hc₁_le : c₁ * (subspaceProb n V) ^ (k + r) ≤ (subspaceProb n V) ^ m := by
    have hρ_nn : 0 ≤ subspaceProb n V := subspaceProb_nonneg n V
    have hρ_le1 : subspaceProb n V ≤ 1 := subspaceProb_le_one n V
    by_cases hrm : r = m
    · subst hrm
      simp only [c₁, Nat.sub_self, mul_zero, pow_zero, one_mul]
      exact pow_le_pow_of_le_one hρ_nn hρ_le1 (by omega)
    · have hr_lt : r < m := lt_of_le_of_ne hr_m hrm
      have hn_le_2nr : (n : ℝ) / 2 ≤ ((n - r : ℕ) : ℝ) := by
        have : n ≤ 2 * (n - r) := by omega
        have : (n : ℝ) ≤ 2 * ((n - r : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have h1p_le_ρ : (1 - p) ^ (n - r) ≤ subspaceProb n V := by
        have h1 : (1 - p) ^ (n - r) = (1 - p) ^ ((n - r : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        have h2 : (1 - p) ^ ((n - r : ℕ) : ℝ) ≤ (1 - p) ^ ((n : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) hn_le_2nr
        exact (h1.trans_le h2).trans hV_thick.le
      have hc₁_le_pow : c₁ ≤ (subspaceProb n V) ^ (m - r) := by
        dsimp [c₁]
        rw [pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) h1p_le_ρ (m - r)
      calc c₁ * (subspaceProb n V) ^ (k + r)
          ≤ (subspaceProb n V) ^ (m - r) * (subspaceProb n V) ^ (k + r) :=
            mul_le_mul_of_nonneg_right hc₁_le_pow (pow_nonneg hρ_nn _)
        _ = (subspaceProb n V) ^ ((m - r) + (k + r)) := (pow_add _ _ _).symm
        _ ≤ (subspaceProb n V) ^ m := pow_le_pow_of_le_one hρ_nn hρ_le1 (by omega)
  have hprod_enn : (μX.prod μY) E ≤ ENNReal.ofReal ((subspaceProb n V) ^ m) *
      (μXI.prod μYJ) {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V} := by
    rw [hE_eq, Measure.prod_apply hS_meas]
    have houter : ∫⁻ p, (μYJ.prod μYJc) (Prod.mk p ⁻¹' S) ∂(μXI.prod μXIc) ≤
        ∫⁻ p : (Subtype qI → (Fin n → ℚ)) × ({i : Fin n // ¬ qI i} → (Fin n → ℚ)),
          Set.indicator {xIc | ∀ i, xIc i ∈ V}
            (fun _ ↦ ENNReal.ofReal c₁ *
              μYJ {yJ | Submodule.span ℚ (Set.range yJ ∪ Set.range p.1) = V}) p.2
          ∂(μXI.prod μXIc) :=
      lintegral_mono fun p ↦ hslice_y p.1 p.2
    calc ∫⁻ p, (μYJ.prod μYJc) (Prod.mk p ⁻¹' S) ∂(μXI.prod μXIc)
        ≤ ∫⁻ p : (Subtype qI → (Fin n → ℚ)) × ({i : Fin n // ¬ qI i} → (Fin n → ℚ)),
            Set.indicator {xIc | ∀ i, xIc i ∈ V}
              (fun _ ↦ ENNReal.ofReal c₁ *
                μYJ {yJ | Submodule.span ℚ (Set.range yJ ∪ Set.range p.1) = V}) p.2
            ∂(μXI.prod μXIc) := houter
      _ = ENNReal.ofReal (c₁ * (subspaceProb n V) ^ (k + r)) *
            (μXI.prod μYJ) {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V} := by
          rw [lintegral_prod _ (Measurable.of_discrete.aemeasurable)]
          have hconst_xIc : ∀ xI : Subtype qI → (Fin n → ℚ),
              ∫⁻ xIc : {i : Fin n // ¬ qI i} → (Fin n → ℚ),
                Set.indicator {xIc | ∀ i, xIc i ∈ V}
                  (fun _ ↦ ENNReal.ofReal c₁ *
                    μYJ {yJ | Submodule.span ℚ (Set.range yJ ∪ Set.range xI) = V}) xIc ∂μXIc =
                ENNReal.ofReal (c₁ * (subspaceProb n V) ^ (k + r)) *
                  μYJ {yJ | Submodule.span ℚ (Set.range yJ ∪ Set.range xI) = V} := by
            intro xI
            rw [lintegral_indicator_const (Set.Countable.measurableSet (Set.to_countable _))]
            have hμIc :
                μXIc {xIc | ∀ i, xIc i ∈ V} = ENNReal.ofReal ((subspaceProb n V) ^ (k + r)) := by
              have hpi : ({xIc : {i : Fin n // ¬ qI i} → (Fin n → ℚ) | ∀ i, xIc i ∈ V}) =
                  Set.univ.pi (fun _ ↦ (V : Set (Fin n → ℚ))) := by ext x; simp
              dsimp [μXIc, μXv]
              rw [hpi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, hcard_Ic,
                ENNReal.ofReal_pow (subspaceProb_nonneg n V), subspaceProb_def, Measure.real,
                ENNReal.ofReal_toReal (measure_ne_top _ _)]
            rw [hμIc, ENNReal.ofReal_mul hc₁_nn]
            ring
          simp_rw [hconst_xIc, lintegral_const_mul _ Measurable.of_discrete]
          rw [Measure.prod_apply (Set.Countable.measurableSet (Set.to_countable _))]
          rfl
      _ ≤ ENNReal.ofReal ((subspaceProb n V) ^ m) *
            (μXI.prod μYJ) {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V} :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hc₁_le) bot_le
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mpr hprod_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (subspaceProb_nonneg n V) _)] at hreal
  rw [← Measure.real_def, ← Measure.real_def] at hreal
  dsimp only [E, qI, qJ, μX, μY, μXI, μYJ, μXv, μYv] at hreal
  convert hreal

/-- Parametric form of **Claim 2.3 (`clm:thick`, `draft.tex:245`)**: given constants `γ ∈ (0, 1)`
and `k₀ ≥ 1` witnessing `prop:relative` at $t = 0$, we have
$\mathbf{P}[\mathrm{span}(X_1, \dots, X_n) \in \mathcal{V}_{\mathrm{thick}}] \le
n \cdot 2^{2n} \cdot \gamma^{nk / 2}$ for all $k_0 \le k \le n$ and $0 < p \le 1/32$. -/
theorem thick_subspaces_prob_le_of_relative {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hrel : ∀ {n k : ℕ}, k₀ ≤ k → k ≤ n → ∀ {p : ℝ}, 0 < p → p ≤ 1 / 32 →
      ∀ (V : Submodule ℚ (Fin n → ℚ)), Module.finrank ℚ V = n - k →
        subspaceProb n V ≤ γ ^ k * (lazyRademacherVecLaw n p).real (V : Set (Fin n → ℚ)))
    {n k : ℕ} (hk_ge : k₀ ≤ k) (hk_le : k ≤ n) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32)
    {X : Fin n → Ω → (Fin n → ℚ)}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = lazyRademacherVecLaw n (1 / 2)) :
    P.real {ω | Submodule.span ℚ (Set.range fun i ↦ X i ω) ∈ thickSubspaces n k p} ≤
      (n : ℝ) * (2 : ℝ) ^ (2 * n) * γ ^ ((n * k : ℝ) / 2) := by
  classical
  have hn_pos : 1 ≤ n := hk₀.trans (hk_ge.trans hk_le)
  by_cases hn1 : n = 1
  · subst hn1
    have hk1 : k = 1 := by omega
    subst hk1
    have hV_empty : ∀ V : Submodule ℚ (Fin 1 → ℚ), V ∉ thickSubspaces 1 1 p := by
      intro V hV
      have hV_mem := (mem_thickSubspaces_iff 1 1 p V).mp hV
      have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hV_mem.1
      subst hbot
      have hsub_zero : subspaceProb 1 (⊥ : Submodule ℚ (Fin 1 → ℚ)) = 0 := by
        rw [subspaceProb_def]
        have hbot_set : ((⊥ : Submodule ℚ (Fin 1 → ℚ)) : Set (Fin 1 → ℚ)) = {0} := by
          ext v; simp
        rw [hbot_set, lazyRademacherVecLaw_real_apply_singleton, Fin.prod_univ_one, Pi.zero_apply,
          lazyRademacherRatMeasure_real_singleton_zero (le_refl _)]
        norm_num
      have hpos : (0 : ℝ) < (1 - p) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
      linarith [hV_mem.2]
    have hzero :
        {ω | Submodule.span ℚ (Set.range fun i ↦ X i ω) ∈ thickSubspaces 1 1 p} = ∅ := by
      ext ω; simp [hV_empty]
    rw [hzero, measureReal_empty]
    positivity
  have hn2 : 2 ≤ n := by omega
  have : IsProbabilityMeasure (lazyRademacherRatMeasure (1 / 2)) :=
    isProbabilityMeasure_lazyRademacherRatMeasure (by norm_num) (le_refl _)
  have : IsProbabilityMeasure (lazyRademacherRatMeasure p) :=
    isProbabilityMeasure_lazyRademacherRatMeasure hp0.le (hp.trans (by norm_num))
  have : IsProbabilityMeasure (lazyRademacherVecLaw n (1 / 2)) :=
    isProbabilityMeasure_lazyRademacherVecLaw n (by norm_num) (le_refl _)
  have : IsProbabilityMeasure (lazyRademacherVecLaw n p) :=
    isProbabilityMeasure_lazyRademacherVecLaw n hp0.le (hp.trans (by norm_num))
  let μX : Measure (Fin n → (Fin n → ℚ)) :=
    Measure.pi (fun _ : Fin n ↦ lazyRademacherVecLaw n (1 / 2))
  have hmapX : P.map (fun ω i ↦ X i ω) = μX :=
    map_pi_of_iIndepFun P hX_meas hX_indep (lazyRademacherVecLaw n (1 / 2)) hX_law
  have hmeas_fun : Measurable (fun ω (i : Fin n) ↦ X i ω) := measurable_pi_iff.mpr hX_meas
  let E_thick : Set (Fin n → (Fin n → ℚ)) :=
    {x | Submodule.span ℚ (Set.range x) ∈ thickSubspaces n k p}
  have hprob_eq :
      P.real {ω | Submodule.span ℚ (Set.range fun i ↦ X i ω) ∈ thickSubspaces n k p} =
        μX.real E_thick := by
    change P.real ((fun ω i ↦ X i ω) ⁻¹' E_thick) = _
    rw [← map_measureReal_apply hmeas_fun (Set.Countable.measurableSet (Set.to_countable _)),
      hmapX]
  rw [hprob_eq]
  let F_thick : Finset (Submodule ℚ (Fin n → ℚ)) :=
    (spannedSubspaces n k).filter (fun V ↦ V ∈ thickSubspaces n k p)
  let G_pm : Set (Fin n → (Fin n → ℚ)) := {x | ∀ i j, x i j ∈ pmOneZeroFinset}
  have hae_pm : μX G_pmᶜ = 0 := measure_pi_compl_pmOneZero_eq_zero n (1 / 2)
  have heq_inter : μX.real E_thick = μX.real (E_thick ∩ G_pm) :=
    measureReal_inter_eq_of_compl_null E_thick G_pm
      (Set.Countable.measurableSet (Set.to_countable _)) hae_pm
  rw [heq_inter]
  have hcov : E_thick ∩ G_pm ⊆ ⋃ V ∈ F_thick, {x | Submodule.span ℚ (Set.range x) = V} := by
    rintro x ⟨hx_thick, hx_pm⟩
    have hrank := ((mem_thickSubspaces_iff n k p _).mp hx_thick).1
    have hV_mem : Submodule.span ℚ (Set.range x) ∈ F_thick :=
      Finset.mem_filter.mpr ⟨mem_spannedSubspaces_of_forall_mem hx_pm hrank, hx_thick⟩
    exact Set.mem_iUnion₂.mpr ⟨_, hV_mem, rfl⟩
  have hsum_V_le : μX.real (E_thick ∩ G_pm) ≤
      ∑ V ∈ F_thick, μX.real {x | Submodule.span ℚ (Set.range x) = V} :=
    (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le F_thick _)
  let m : ℕ := (n + 1) / 2
  have hm_ge : n ≤ 2 * m := by omega
  have hm_le : m ≤ n := by omega
  have hm1_le : m + 1 ≤ n := by omega
  let μY : Measure (Fin m → (Fin n → ℚ)) := Measure.pi (fun _ : Fin m ↦ lazyRademacherVecLaw n p)
  let R_range := Finset.Icc 0 (min m (n - k))
  let ev (J : Finset (Fin m)) (I : Finset (Fin n)) (V : Submodule ℚ (Fin n → ℚ)) :
      Set ((Fin n → (Fin n → ℚ)) × (Fin m → (Fin n → ℚ))) :=
    {xy | Submodule.span ℚ
        (Set.range (fun j : J ↦ xy.2 j.1) ∪ Set.range (fun i : I ↦ xy.1 i.1)) = V ∧
      (∀ j ∉ J, xy.2 j ∈ Submodule.span ℚ (Set.range fun j' : J ↦ xy.2 j'.1)) ∧
      (∀ i ∉ I, xy.1 i ∈ V)}
  have hV_bound : ∀ V ∈ F_thick, μX.real {x | Submodule.span ℚ (Set.range x) = V} ≤
      γ ^ (k * m) * ∑ r ∈ R_range, ∑ J ∈ Finset.univ.powersetCard r,
        ∑ I ∈ Finset.univ.powersetCard (n - k - r),
          ((Measure.pi (fun _ : {i : Fin n // i ∈ I} ↦ lazyRademacherVecLaw n (1 / 2))).prod
            (Measure.pi (fun _ : {j : Fin m // j ∈ J} ↦ lazyRademacherVecLaw n p))).real
            {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V} := by
    intro V hV
    have hV_mem : V ∈ thickSubspaces n k p := (Finset.mem_filter.mp hV).2
    rcases (mem_thickSubspaces_iff n k p V).mp hV_mem with ⟨hV_rank, hV_thick⟩
    have hρ_pos : 0 < subspaceProb n V :=
      (Real.rpow_pos_of_pos (by linarith) _).trans hV_thick
    have hρm_pos : 0 < (subspaceProb n V) ^ m := pow_pos hρ_pos m
    have hrel_V := hrel hk_ge hk_le hp0 hp V hV_rank
    have hlower : (subspaceProb n V) ^ m * μX.real {x | Submodule.span ℚ (Set.range x) = V} ≤
        γ ^ (k * m) *
          (μX.prod μY).real {xy | Submodule.span ℚ (Set.range xy.1 ∪ Set.range xy.2) = V} := by
      have hpow_rel : (subspaceProb n V) ^ m ≤
          γ ^ (k * m) * ((lazyRademacherVecLaw n p).real (V : Set (Fin n → ℚ))) ^ m := by
        calc (subspaceProb n V) ^ m
            ≤ (γ ^ k * (lazyRademacherVecLaw n p).real (V : Set (Fin n → ℚ))) ^ m :=
              pow_le_pow_left₀ hρ_pos.le hrel_V m
          _ = γ ^ (k * m) * ((lazyRademacherVecLaw n p).real (V : Set (Fin n → ℚ))) ^ m := by
              rw [mul_pow, ← pow_mul]
      have hprod_sub : {x | Submodule.span ℚ (Set.range x) = V} ×ˢ
          (Set.univ.pi (fun _ : Fin m ↦ (V : Set (Fin n → ℚ)))) ⊆
          {xy : (Fin n → (Fin n → ℚ)) × (Fin m → (Fin n → ℚ)) |
            Submodule.span ℚ (Set.range xy.1 ∪ Set.range xy.2) = V} := by
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        simp only [mem_univ_pi, SetLike.mem_coe] at hx hy ⊢
        refine le_antisymm ?_ ?_
        · refine Submodule.span_le.mpr ?_
          rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
          · change x i ∈ V; rw [← hx]; exact Submodule.subset_span ⟨i, rfl⟩
          · exact hy j
        · rw [← hx]
          exact Submodule.span_mono Set.subset_union_left
      have hprod_eq : μX.real {x | Submodule.span ℚ (Set.range x) = V} *
          ((lazyRademacherVecLaw n p).real (V : Set (Fin n → ℚ))) ^ m =
          (μX.prod μY).real ({x | Submodule.span ℚ (Set.range x) = V} ×ˢ
            (Set.univ.pi (fun _ : Fin m ↦ (V : Set (Fin n → ℚ))))) := by
        have hpi : μY (Set.univ.pi (fun _ : Fin m ↦ (V : Set (Fin n → ℚ)))) =
            (lazyRademacherVecLaw n p (V : Set (Fin n → ℚ))) ^ m := by
          rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, hpi, ENNReal.toReal_pow]
      calc (subspaceProb n V) ^ m * μX.real {x | Submodule.span ℚ (Set.range x) = V}
          ≤ (γ ^ (k * m) * ((lazyRademacherVecLaw n p).real (V : Set (Fin n → ℚ))) ^ m) *
              μX.real {x | Submodule.span ℚ (Set.range x) = V} :=
            mul_le_mul_of_nonneg_right hpow_rel measureReal_nonneg
        _ = γ ^ (k * m) * (μX.real {x | Submodule.span ℚ (Set.range x) = V} *
              ((lazyRademacherVecLaw n p).real (V : Set (Fin n → ℚ))) ^ m) := by ring
        _ = γ ^ (k * m) * (μX.prod μY).real ({x | Submodule.span ℚ (Set.range x) = V} ×ˢ
              (Set.univ.pi (fun _ : Fin m ↦ (V : Set (Fin n → ℚ))))) := by rw [hprod_eq]
        _ ≤ γ ^ (k * m) *
              (μX.prod μY).real {xy | Submodule.span ℚ (Set.range xy.1 ∪ Set.range xy.2) = V} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hprod_sub (measure_ne_top _ _))
              (pow_nonneg hγ0.le _)
    have hcov_joint : {xy : (Fin n → (Fin n → ℚ)) × (Fin m → (Fin n → ℚ)) |
        Submodule.span ℚ (Set.range xy.1 ∪ Set.range xy.2) = V} ⊆
        ⋃ r ∈ R_range, ⋃ J ∈ Finset.univ.powersetCard r,
          ⋃ I ∈ Finset.univ.powersetCard (n - k - r), ev J I V := by
      rintro ⟨x, y⟩ hxy
      obtain ⟨r, hr, J, hJ, I, hI, hsp, hyJ, hxI⟩ := exists_decomp_of_jointSpan hxy hV_rank
      exact Set.mem_iUnion₂.mpr ⟨r, Finset.mem_Icc.mpr ⟨Nat.zero_le r, hr⟩,
        Set.mem_iUnion₂.mpr ⟨J, hJ, Set.mem_iUnion₂.mpr ⟨I, hI, hsp, hyJ, hxI⟩⟩⟩
    have hupper_joint :
        (μX.prod μY).real {xy | Submodule.span ℚ (Set.range xy.1 ∪ Set.range xy.2) = V} ≤
          (subspaceProb n V) ^ m * ∑ r ∈ R_range, ∑ J ∈ Finset.univ.powersetCard r,
            ∑ I ∈ Finset.univ.powersetCard (n - k - r),
              ((Measure.pi (fun _ : {i : Fin n // i ∈ I} ↦ lazyRademacherVecLaw n (1 / 2))).prod
                (Measure.pi (fun _ : {j : Fin m // j ∈ J} ↦ lazyRademacherVecLaw n p))).real
                {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V} := by
      refine (measureReal_mono hcov_joint (measure_ne_top _ _)).trans ?_
      refine (measureReal_biUnion_finset_le R_range _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hr_m : r ≤ m := (Finset.mem_Icc.mp hr).2.trans (min_le_left _ _)
      have hr_nk : r ≤ n - k := (Finset.mem_Icc.mp hr).2.trans (min_le_right _ _)
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun J hJ ↦ ?_
      have hJ_card : J.card = r := (Finset.mem_powersetCard.mp hJ).2
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun I hI ↦ ?_
      have hI_card : I.card = n - k - r := (Finset.mem_powersetCard.mp hI).2
      exact thick_single_event_bound hp0 hp hk_le hr_m hr_nk (by omega) hV_thick J hJ_card I hI_card
    have hcomb : (subspaceProb n V) ^ m * μX.real {x | Submodule.span ℚ (Set.range x) = V} ≤
        (subspaceProb n V) ^ m * (γ ^ (k * m) * ∑ r ∈ R_range, ∑ J ∈ Finset.univ.powersetCard r,
          ∑ I ∈ Finset.univ.powersetCard (n - k - r),
            ((Measure.pi (fun _ : {i : Fin n // i ∈ I} ↦ lazyRademacherVecLaw n (1 / 2))).prod
              (Measure.pi (fun _ : {j : Fin m // j ∈ J} ↦ lazyRademacherVecLaw n p))).real
              {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V}) :=
      calc (subspaceProb n V) ^ m * μX.real {x | Submodule.span ℚ (Set.range x) = V}
          ≤ γ ^ (k * m) *
              (μX.prod μY).real {xy | Submodule.span ℚ (Set.range xy.1 ∪ Set.range xy.2) = V} :=
            hlower
        _ ≤ γ ^ (k * m) * ((subspaceProb n V) ^ m * ∑ r ∈ R_range,
              ∑ J ∈ Finset.univ.powersetCard r, ∑ I ∈ Finset.univ.powersetCard (n - k - r),
                ((Measure.pi (fun _ : {i : Fin n // i ∈ I} ↦ lazyRademacherVecLaw n (1 / 2))).prod
                  (Measure.pi (fun _ : {j : Fin m // j ∈ J} ↦ lazyRademacherVecLaw n p))).real
                  {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V}) :=
            mul_le_mul_of_nonneg_left hupper_joint (pow_nonneg hγ0.le _)
        _ = (subspaceProb n V) ^ m * (γ ^ (k * m) * ∑ r ∈ R_range,
              ∑ J ∈ Finset.univ.powersetCard r, ∑ I ∈ Finset.univ.powersetCard (n - k - r),
                ((Measure.pi (fun _ : {i : Fin n // i ∈ I} ↦ lazyRademacherVecLaw n (1 / 2))).prod
                  (Measure.pi (fun _ : {j : Fin m // j ∈ J} ↦ lazyRademacherVecLaw n p))).real
                  {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V}) := by ring
    exact le_of_mul_le_mul_left hcomb hρm_pos
  have hsum_swap : ∑ V ∈ F_thick, ∑ r ∈ R_range, ∑ J ∈ Finset.univ.powersetCard r,
      ∑ I ∈ Finset.univ.powersetCard (n - k - r),
        ((Measure.pi (fun _ : {i : Fin n // i ∈ I} ↦ lazyRademacherVecLaw n (1 / 2))).prod
          (Measure.pi (fun _ : {j : Fin m // j ∈ J} ↦ lazyRademacherVecLaw n p))).real
          {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V} ≤
      (n : ℝ) * (2 : ℝ) ^ (2 * n) := by
    simp_rw [Finset.sum_comm (s := F_thick) (t := R_range)]
    have hinner_r : ∀ r ∈ R_range, ∑ V ∈ F_thick, ∑ J ∈ Finset.univ.powersetCard r,
        ∑ I ∈ Finset.univ.powersetCard (n - k - r),
          ((Measure.pi (fun _ : {i : Fin n // i ∈ I} ↦ lazyRademacherVecLaw n (1 / 2))).prod
            (Measure.pi (fun _ : {j : Fin m // j ∈ J} ↦ lazyRademacherVecLaw n p))).real
            {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V} ≤
        (2 : ℝ) ^ m * (2 : ℝ) ^ n := by
      intro r _
      rw [Finset.sum_comm]
      calc ∑ J ∈ Finset.univ.powersetCard r, ∑ V ∈ F_thick,
            ∑ I ∈ Finset.univ.powersetCard (n - k - r),
              ((Measure.pi (fun _ : {i : Fin n // i ∈ I} ↦ lazyRademacherVecLaw n (1 / 2))).prod
                (Measure.pi (fun _ : {j : Fin m // j ∈ J} ↦ lazyRademacherVecLaw n p))).real
                {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V}
          = ∑ J ∈ Finset.univ.powersetCard r, ∑ I ∈ Finset.univ.powersetCard (n - k - r),
              ∑ V ∈ F_thick,
                ((Measure.pi (fun _ : {i : Fin n // i ∈ I} ↦ lazyRademacherVecLaw n (1 / 2))).prod
                  (Measure.pi (fun _ : {j : Fin m // j ∈ J} ↦ lazyRademacherVecLaw n p))).real
                  {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V} :=
              Finset.sum_congr rfl fun J _ ↦ Finset.sum_comm
        _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
              ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - k - r), (1 : ℝ) := by
            refine Finset.sum_le_sum fun J _ ↦ Finset.sum_le_sum fun I _ ↦ ?_
            have hdisj : Set.PairwiseDisjoint (F_thick : Set (Submodule ℚ (Fin n → ℚ)))
                fun V ↦ {pxy : ({i : Fin n // i ∈ I} → Fin n → ℚ) ×
                  ({j : Fin m // j ∈ J} → Fin n → ℚ) |
                  Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V} := by
              intro V₁ _ V₂ _ hne
              refine Set.disjoint_left.mpr fun pxy h1 h2 ↦ hne (h1.symm.trans h2)
            rw [← measureReal_biUnion_finset hdisj
              (fun V _ ↦ Set.Countable.measurableSet (Set.to_countable _))]
            exact measureReal_le_one
        _ = (((Finset.univ : Finset (Fin m)).powersetCard r).card : ℝ) *
              (((Finset.univ : Finset (Fin n)).powersetCard (n - k - r)).card : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ n := by
            have hcm : ((Finset.univ : Finset (Fin m)).powersetCard r).card ≤ 2 ^ m := by
              have hsub : (Finset.univ : Finset (Fin m)).powersetCard r ⊆
                  (Finset.univ : Finset (Fin m)).powerset := fun s hs ↦
                Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
              have hle := Finset.card_le_card hsub
              rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at hle
              exact hle
            have hcn : ((Finset.univ : Finset (Fin n)).powersetCard (n - k - r)).card ≤ 2 ^ n := by
              have hsub : (Finset.univ : Finset (Fin n)).powersetCard (n - k - r) ⊆
                  (Finset.univ : Finset (Fin n)).powerset := fun s hs ↦
                Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
              have hle := Finset.card_le_card hsub
              rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at hle
              exact hle
            exact mul_le_mul (by exact_mod_cast hcm) (by exact_mod_cast hcn)
              (by positivity) (by positivity)
    have hR_card : (R_range.card : ℝ) ≤ n := by
      have h1 : R_range.card ≤ m + 1 := by
        dsimp [R_range]
        rw [Nat.card_Icc]
        exact Nat.succ_le_succ (min_le_left m (n - k))
      exact_mod_cast h1.trans hm1_le
    have h2mn : (2 : ℝ) ^ m * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc ∑ r ∈ R_range, ∑ V ∈ F_thick, ∑ J ∈ Finset.univ.powersetCard r,
          ∑ I ∈ Finset.univ.powersetCard (n - k - r),
            ((Measure.pi (fun _ : {i : Fin n // i ∈ I} ↦ lazyRademacherVecLaw n (1 / 2))).prod
              (Measure.pi (fun _ : {j : Fin m // j ∈ J} ↦ lazyRademacherVecLaw n p))).real
              {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V}
        ≤ ∑ _ ∈ R_range, ((2 : ℝ) ^ m * (2 : ℝ) ^ n) := Finset.sum_le_sum hinner_r
      _ = (R_range.card : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ n) := by simp
      _ ≤ (n : ℝ) * (2 : ℝ) ^ (2 * n) :=
          mul_le_mul hR_card h2mn (by positivity) (by positivity)
  have hγ_pow : γ ^ (k * m) ≤ γ ^ ((n * k : ℝ) / 2) := by
    rw [← Real.rpow_natCast γ (k * m)]
    refine Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1.le ?_
    have hle_nat : n * k ≤ 2 * (k * m) := by
      calc n * k ≤ (2 * m) * k := Nat.mul_le_mul_right k hm_ge
        _ = 2 * (k * m) := by ring
    have hle_real : (n * k : ℝ) ≤ 2 * ((k * m : ℕ) : ℝ) := by exact_mod_cast hle_nat
    linarith
  calc μX.real (E_thick ∩ G_pm)
      ≤ ∑ V ∈ F_thick, μX.real {x | Submodule.span ℚ (Set.range x) = V} := hsum_V_le
    _ ≤ ∑ V ∈ F_thick, γ ^ (k * m) * ∑ r ∈ R_range, ∑ J ∈ Finset.univ.powersetCard r,
          ∑ I ∈ Finset.univ.powersetCard (n - k - r),
            ((Measure.pi (fun _ : {i : Fin n // i ∈ I} ↦ lazyRademacherVecLaw n (1 / 2))).prod
              (Measure.pi (fun _ : {j : Fin m // j ∈ J} ↦ lazyRademacherVecLaw n p))).real
              {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V} :=
        Finset.sum_le_sum hV_bound
    _ = γ ^ (k * m) * ∑ V ∈ F_thick, ∑ r ∈ R_range, ∑ J ∈ Finset.univ.powersetCard r,
          ∑ I ∈ Finset.univ.powersetCard (n - k - r),
            ((Measure.pi (fun _ : {i : Fin n // i ∈ I} ↦ lazyRademacherVecLaw n (1 / 2))).prod
              (Measure.pi (fun _ : {j : Fin m // j ∈ J} ↦ lazyRademacherVecLaw n p))).real
              {pxy | Submodule.span ℚ (Set.range pxy.2 ∪ Set.range pxy.1) = V} :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ γ ^ (k * m) * ((n : ℝ) * (2 : ℝ) ^ (2 * n)) :=
        mul_le_mul_of_nonneg_left hsum_swap (pow_nonneg hγ0.le _)
    _ ≤ γ ^ ((n * k : ℝ) / 2) * ((n : ℝ) * (2 : ℝ) ^ (2 * n)) :=
        mul_le_mul_of_nonneg_right hγ_pow (by positivity)
    _ = (n : ℝ) * (2 : ℝ) ^ (2 * n) * γ ^ ((n * k : ℝ) / 2) := by ring

/-- **Claim 2.3 (`clm:thick`, `draft.tex:245`)**: there exist absolute constants $\gamma \in (0, 1)$
and $k_0 \ge 1$ such that for all $k_0 \le k \le n$, $0 < p \le 1 / 32$, and independent
$X_1, \dots, X_n \sim \mu_{1/2}^{\otimes n}$,
$\mathbf{P}[\mathrm{span}(X_1, \dots, X_n) \in \mathcal{V}_{\mathrm{thick}}] \le
n \cdot 2^{2n} \cdot \gamma^{nk / 2}$. -/
theorem thick_subspaces_prob_le.{u} :
    ∃ (γ : ℝ) (k₀ : ℕ), 0 < γ ∧ γ < 1 ∧ 1 ≤ k₀ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
        {n k : ℕ}, k₀ ≤ k → k ≤ n → ∀ {p : ℝ}, 0 < p → p ≤ 1 / 32 →
        ∀ {X : Fin n → Ω → (Fin n → ℚ)},
          (∀ i, Measurable (X i)) →
          iIndepFun X P →
          (∀ i, P.map (X i) = lazyRademacherVecLaw n (1 / 2)) →
          P.real {ω | Submodule.span ℚ (Set.range fun i ↦ X i ω) ∈ thickSubspaces n k p} ≤
            (n : ℝ) * (2 : ℝ) ^ (2 * n) * γ ^ ((n * k : ℝ) / 2) := by
  obtain ⟨γ, k₀, hγ0, hγ1, hk₀, hrel⟩ := relative_subspace_concentration
  refine ⟨γ, k₀, hγ0, hγ1, hk₀, ?_⟩
  intro Ω _ P n k hk_ge hk_le p hp0 hp X hX_meas hX_indep hX_law
  exact thick_subspaces_prob_le_of_relative P hγ0 hγ1 hk₀
    (fun {n k} hk1 hk2 {p} hp1 hp2 V hV ↦ by
      simpa [subspaceProb_def] using hrel hk1 hk2 hp1 hp2 V hV 0)
    hk_ge hk_le hp0 hp hX_meas hX_indep hX_law

end ThickClaim

end Papers.arxiv_2510_12933
