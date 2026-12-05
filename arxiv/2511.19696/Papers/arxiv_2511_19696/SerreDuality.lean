module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides Kontogeorgis, Orestis Lygdas, "On
   the de Rham cohomology of cyclic covers", arXiv:2511.19696, https://arxiv.org/abs/2511.19696.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19696.DeRhamCohomology
public import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
public import TauCeti.FieldTheory.FunctionField.Differential.LocalOrder
public import TauCeti.FieldTheory.FunctionField.SeparablyGenerated

/-!
# Serre Duality, Hodge–de Rham Surjectivity, and Dual-Basis Lifting

This module proves surjectivity of the Hodge–de Rham projection `p : H¹_dR(X/k) → H¹(X, 𝒪_X)`
over an algebraically closed field, deduces `dim_k H¹_dR(X/k) = 2 * genus k F`, constructs
Serre's residue pairing `H⁰(X, Ω_X) × H¹(X, 𝒪_X) → k` supported above `∞`, and proves the
dual-basis lifting theorem used for both Kummer and Artin–Schreier curves.

## Main declarations

* `Papers.«arxiv-2511.19696».hodgeDeRhamP_surjective`: surjectivity of
  `p : H¹_dR(X/k) → H¹(X, 𝒪_X)`.
* `Papers.«arxiv-2511.19696».finrank_deRhamH1`: `dim_k H¹_dR(X/k) = 2 * genus k F`.
* `Papers.«arxiv-2511.19696».serreResiduePairing` and
  `Papers.«arxiv-2511.19696».serreResiduePairing_apply`: the residue pairing
  `⟨ω, [f]⟩ = c * ∑_{P ∣ ∞} Res_P(f ω)`.
* `Papers.«arxiv-2511.19696».bases_of_serreResiduePairing`: simultaneous extraction of `k`-bases
  of `H⁰(X, Ω_X)`, `H¹(X, 𝒪_X)`, and `H¹_dR(X/k)` from dual families and Čech de Rham lifts.

## Source correspondence

* `DeRhamCohomologyCyclicCovers-Part1.tex` (§2.2 L380–456, §2.3 L515–528, §3.2 L717–725,
  §3.3 L788–792).
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.twoChartModel

namespace Papers.arxiv_2511_19696

section SerreDualityAndBases

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0)

private noncomputable def resInfty [IsAlgClosed k] (x : F) (ω : Ω[F⁄k]) : k :=
  ∑ᶠ (P : Place k F) (_ : x ∉ P.integers),
    P.kaehlerResidueOfPerfectField (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) hF ω

private lemma resInfty_finite [IsAlgClosed k] (x : F) (ω : Ω[F⁄k])
    [∀ P : Place k F, Decidable (x ∉ P.integers)] :
    (Function.support fun P : Place k F ↦ if x ∉ P.integers then
      P.kaehlerResidueOfPerfectField (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) hF ω
      else 0).Finite :=
  (finite_support_kaehlerResidueOfPerfectField hF ω).subset fun P hP ↦ by
    rw [Function.mem_support, ne_eq] at hP ⊢
    by_cases hxP : x ∉ P.integers <;> simp_all

private lemma resInfty_add [IsAlgClosed k] (x : F) (ω₁ ω₂ : Ω[F⁄k]) :
    resInfty hF x ω₁ + resInfty hF x ω₂ = resInfty hF x (ω₁ + ω₂) := by
  classical
  simp only [resInfty, finsum_eq_if]
  rw [← finsum_add_distrib (resInfty_finite hF x ω₁) (resInfty_finite hF x ω₂)]
  congr 1 with P
  split_ifs <;> simp [map_add]

private lemma resInfty_sub [IsAlgClosed k] (x : F) (ω₁ ω₂ : Ω[F⁄k]) :
    resInfty hF x ω₁ - resInfty hF x ω₂ = resInfty hF x (ω₁ - ω₂) := by
  classical
  simp only [resInfty, finsum_eq_if]
  rw [← finsum_sub_distrib (resInfty_finite hF x ω₁) (resInfty_finite hF x ω₂)]
  congr 1 with P
  split_ifs <;> simp [map_sub]

private lemma resInfty_smul [IsAlgClosed k] (x : F) (c : k) (ω : Ω[F⁄k]) :
    resInfty hF x (c • ω) = c * resInfty hF x ω := by
  classical
  simp only [resInfty, finsum_eq_if]
  have hfun : (fun P : Place k F ↦ if x ∉ P.integers then
      P.kaehlerResidueOfPerfectField (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) hF
        (c • ω) else 0) =
      fun P ↦ c • (if x ∉ P.integers then P.kaehlerResidueOfPerfectField
        (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) hF ω else 0) := by
    ext P
    split_ifs <;> simp [map_smul, smul_eq_mul]
  rw [hfun, ← smul_finsum' c (resInfty_finite hF x ω), smul_eq_mul]

private lemma resInfty_eq_zero_of_chartZero [IsAlgClosed k] (x : F) (ω : Ω[F⁄k])
    (hω : ∀ P : Place k F, x⁻¹ ∈ P.integers →
      ω ∈ (KaehlerDifferential.map k k P.integers F).range) :
    resInfty hF x ω = 0 := by
  classical
  rw [resInfty]
  simp_rw [finsum_eq_if]
  refine finsum_eq_zero_of_forall_eq_zero fun P ↦ ite_eq_right_iff.mpr fun hxP ↦ ?_
  exact kaehlerResidue_eq_zero_of_mem_range_map hF _
    (hω P ((P.integers.mem_or_inv_mem x).resolve_left hxP))

private lemma resInfty_eq_zero_of_chartInfty [IsAlgClosed k] (x : F) (ω : Ω[F⁄k])
    (hω : ∀ P : Place k F, x ∈ P.integers → ω ∈ (KaehlerDifferential.map k k P.integers F).range) :
    resInfty hF x ω = 0 := by
  classical
  rw [resInfty, ← finsum_kaehlerResidueOfPerfectField_eq_zero hF ω]
  simp_rw [finsum_eq_if]
  refine finsum_congr fun P ↦ ite_eq_left_iff.mpr fun hxP ↦ ?_
  exact (kaehlerResidue_eq_zero_of_mem_range_map hF _ (hω P (not_not.mp hxP))).symm

private lemma smooth_twoChartModel [PerfectField k] (hxt : Transcendental k x) :
    Smooth (twoChartModel hF hx ↘ Spec (.of k)) :=
  ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
    (f := twoChartModel hF hx ↘ Spec (.of k)) 1).mp
      (smoothOfRelativeDimension_one_of_perfectField (hF := hF) (hx := hx) hxt)).1

/-- Surjectivity of `p : H¹_dR(X/k) → H¹(X, 𝒪_X)` over an algebraically closed field `k`. -/
theorem hodgeDeRhamP_surjective [IsAlgClosed k] (hxt : Transcendental k x) :
    Function.Surjective (hodgeDeRhamP hF hx) := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  have : Smooth (twoChartModel hF hx ↘ Spec (.of k)) := smooth_twoChartModel hF hx hxt
  have hinv := twoChartModel.isInvertible_relativeDifferentials (hF := hF) (hx := hx) hxt
  let ΩX := (twoChartModel hF hx).relativeDifferentials k
  have hqc : ΩX.IsQuasicoherent := InvertibleSheaf.isQuasicoherent_obj ⟨ΩX, hinv⟩
  let W : (twoChartModel hF hx).Opens := chartZero hF hx ⊓ chartInfty hF hx
  let _ : Nonempty W := nonempty_chartOverlap hF hx
  let eCoh := sectionsQuotientLinearEquivCohomologyOne ΩX (chartZero hF hx) (chartInfty hF hx)
    (chartZero_sup_chartInfty_eq_top hF hx)
    (subsingleton_cohomologyOn_one_chartZero hF hx ΩX)
    (subsingleton_cohomologyOn_one_chartInfty hF hx ΩX)
  let mvAdd : Γ(ΩX, W) →+ k :=
    { toFun := fun ξ ↦ resInfty hF x (kaehlerOfDiffSection hxt W ξ)
      map_zero' := by simp [resInfty]
      map_add' := fun ξ₁ ξ₂ ↦ by rw [map_add, ← resInfty_add] }
  let φQAdd : (Γ(ΩX, W) ⧸
      (LinearMap.range (mayerVietorisSectionsDifferenceLinear ΩX (chartZero hF hx)
        (chartInfty hF hx))).toAddSubgroup) →+ k :=
    QuotientAddGroup.lift _ mvAdd fun ξ hξ ↦ by
      rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range] at hξ
      obtain ⟨⟨ω₀, ωInf⟩, rfl⟩ := hξ
      rw [mayerVietorisSectionsDifferenceLinear_apply, mayerVietorisSectionsDifference_apply]
      simp only [AddMonoidHom.mem_ker, mvAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      change resInfty hF x (kaehlerOfDiffSection hxt W
          (ΩX.presheaf.map (homOfLE (inf_le_left : W ≤ chartZero hF hx)).op ω₀ -
           ΩX.presheaf.map (homOfLE (inf_le_right : W ≤ chartInfty hF hx)).op ωInf)) = 0
      rw [map_sub, ← resInfty_sub, kaehlerOfDiffSection_map, kaehlerOfDiffSection_map]
      rw [resInfty_eq_zero_of_chartZero hF x _
        ((mem_range_kaehlerOfDiffSection_chartZero_iff hxt _).mp ⟨ω₀, rfl⟩),
        resInfty_eq_zero_of_chartInfty hF x _
        ((mem_range_kaehlerOfDiffSection_chartInfty_iff hxt _).mp ⟨ωInf, rfl⟩), sub_zero]
  let φ : Scheme.Modules.Cohomology ΩX 1 →ₗ[k] k :=
    { toFun := fun y ↦ φQAdd (eCoh.symm y)
      map_add' := fun y₁ y₂ ↦ by rw [map_add]; exact map_add φQAdd (eCoh.symm y₁) (eCoh.symm y₂)
      map_smul' := fun c y ↦ by
        obtain ⟨q, rfl⟩ := eCoh.surjective y
        obtain ⟨ξ, rfl⟩ := Quotient.exists_rep q
        simp only [LinearEquiv.symm_apply_apply, RingHom.id_apply, smul_eq_mul]
        rw [Scheme.Modules.base_smul_cohomology, ← eCoh.map_smul, eCoh.symm_apply_apply]
        change φQAdd (Scheme.Modules.baseRingToGlobalSections k (twoChartModel hF hx) c •
            Submodule.Quotient.mk (M := Γ(ΩX, W))
              (p := LinearMap.range (mayerVietorisSectionsDifferenceLinear ΩX
                (chartZero hF hx) (chartInfty hF hx))) ξ) =
          c * φQAdd (QuotientAddGroup.mk ξ)
        rw [← Submodule.Quotient.mk_smul]
        change φQAdd (QuotientAddGroup.mk _) = c * φQAdd (QuotientAddGroup.mk ξ)
        rw [QuotientAddGroup.lift_mk, QuotientAddGroup.lift_mk]
        change resInfty hF x (kaehlerOfDiffSection hxt W
            ((Scheme.Modules.baseRingToGlobalSections k (twoChartModel hF hx) c :
              Γ(twoChartModel hF hx, ⊤)) • ξ)) =
          c * resInfty hF x (kaehlerOfDiffSection hxt W ξ)
        have hbr :
            (twoChartModel hF hx).presheaf.map W.leTop.op
                (Scheme.Modules.baseRingToGlobalSections k (twoChartModel hF hx) c) =
              ((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op W) c :=
          (ConcreteCategory.congr_hom
            (Scheme.baseRingToStructurePresheaf_app (R := k) (X := twoChartModel hF hx) (op W))
            c).symm
        rw [Scheme.Modules.sectionsGlobal_smul, hbr, kaehlerOfDiffSection_base_smul,
          resInfty_smul] }
  have hφ_ne : φ ≠ 0 := by
    obtain ⟨z, hzt, hsep⟩ :=
      IsFunctionField.exists_transcendental_and_isSeparable_adjoin_of_perfectField hF
    let _ := hsep
    let eW := kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hzt
    let ω₀ := weilDifferentialOfSeparating hF hzt
    let K := weilDifferentialDivisor hF hex ω₀.2 (coe_weilDifferentialOfSeparating_ne_zero hF hzt)
    obtain ⟨P₀, hP₀_ord⟩ := Place.exists_ord_pos hF hxt
    have hP₀ : x⁻¹ ∉ P₀.integers := by
      rw [Place.mem_integers_iff_ord_nonneg, Place.ord_inv]
      omega
    have hP₀_mem : x ∈ P₀.integers := P₀.mem_integers_iff_ord_nonneg.mpr (le_of_lt hP₀_ord)
    obtain ⟨Q₁, hQ₁_ord⟩ := Place.exists_ord_neg hF hxt
    have hQ₁ : x ∉ Q₁.integers := by
      rw [Place.mem_integers_iff_ord_nonneg]
      omega
    have hnePQ : Q₁ ≠ P₀ := fun h ↦ hQ₁ (h ▸ hP₀_mem)
    let D' := K + WeilDivisor.ofPoint P₀
    let D := D' + WeilDivisor.ofPoint Q₁
    have hdegK : Divisor.degree K = 2 * (genus k F : ℤ) - 2 :=
      degree_weilDifferentialDivisor hF hex ω₀.2 _
    have hdegP₀ : P₀.degree = 1 := P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
    have hdegQ₁ : Q₁.degree = 1 := Q₁.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
    have hdegD' : Divisor.degree D' = 2 * (genus k F : ℤ) - 1 := by
      simp [D', hdegK, hdegP₀, Divisor.degree_ofPoint]; ring
    have hdegD : Divisor.degree D = 2 * (genus k F : ℤ) := by
      simp [D, hdegD', hdegQ₁, Divisor.degree_ofPoint]
    have hdimD' : (Divisor.dim D' : ℤ) = genus k F := by
      have h := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
        (D := D') (by omega)
      omega
    have hdimD : (Divisor.dim D : ℤ) = genus k F + 1 := by
      have h := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
        (D := D) (by omega)
      omega
    have hsub : riemannRochSpace D' ≤ riemannRochSpace D :=
      riemannRochSpace_mono (le_add_of_nonneg_right (WeilDivisor.ofPoint_nonneg Q₁))
    have hlt : riemannRochSpace D' < riemannRochSpace D := by
      refine lt_of_le_of_ne hsub fun heq ↦ ?_
      have hfin := congrArg (fun S : Submodule k F ↦ Module.finrank k S) heq
      rw [← Divisor.dim_def D', ← Divisor.dim_def D] at hfin
      omega
    obtain ⟨g, hgD, hgD'⟩ := IsConcreteLE.exists_of_lt hlt
    have hg0 : g ≠ 0 := fun hg0 ↦ hgD' (hg0 ▸ Submodule.zero_mem _)
    let ω₁dual : Module.Dual k ↥(repartitionSpace k F) := repartitionDualMul hF g ω₀.1
    have hω₁_mem : ω₁dual ∈ weilDifferentialSpace k F :=
      repartitionDualMul_mem_weilDifferentialSpace hF g ω₀.2
    have hω₁_ne : ω₁dual ≠ 0 :=
      repartitionDualMul_ne_zero hF hg0 (coe_weilDifferentialOfSeparating_ne_zero hF hzt)
    let ω₁ : weilDifferentialSpace k F := ⟨ω₁dual, hω₁_mem⟩
    let η : Ω[F⁄k] := eW.symm ω₁
    have hord_eq (P : Place k F) :
        weilDifferentialOrder hF hex hω₁_mem hω₁_ne P = P.ord g + K.coeff P := by
      let gU : Fˣ := Units.mk0 g hg0
      have hord := weilDifferentialOrder_repartitionDualMul hF hex ω₀.2
        (coe_weilDifferentialOfSeparating_ne_zero hF hzt) gU P
      have hK : K.coeff P =
          weilDifferentialOrder hF hex ω₀.2 (coe_weilDifferentialOfSeparating_ne_zero hF hzt) P :=
        coeff_weilDifferentialDivisor hF hex ω₀.2 _ P
      rw [hK]
      exact hord
    have hη_reg : ∀ P : Place k F, P ≠ P₀ → P ≠ Q₁ →
        η ∈ (KaehlerDifferential.map k k P.integers F).range := by
      intro P hP0 hPQ
      rw [Place.mem_range_map_iff_weilDifferentialOrder_nonneg (hω := hω₁_ne)]
      have hgP := (mem_riemannRochSpace_iff_neg_le_ord hg0).mp hgD P
      have hDP : D.coeff P = K.coeff P := by
        simp [D, D', WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_of_ne hP0,
          WeilDivisor.coeff_ofPoint_of_ne hPQ]
      have hord_nn : 0 ≤ P.ord g + K.coeff P := by rw [← hDP]; omega
      rw [hord_eq P]
      exact hord_nn
    have hη_ov : η ∈ Set.range (kaehlerOfDiffSection hxt W) := by
      rw [mem_range_kaehlerOfDiffSection_iff]
      intro p hp
      have hp' : (p : twoChartModel hF hx) ∈ chartOverlap hF hx := hp
      obtain ⟨hPinv, hPx⟩ := (mem_chartOverlap_iff hxt p).mp hp'
      exact hη_reg (equivPlace hxt p) (fun h ↦ hP₀ (h ▸ hPinv)) (fun h ↦ hQ₁ (h ▸ hPx))
    let ξ := diffSectionOfKaehler hxt W η hη_ov
    have hres_Q₁ : Q₁.kaehlerResidueOfPerfectField hdegQ₁ hF η ≠ 0 := by
      have hord_g_Q₁ : Q₁.ord g = -D.coeff Q₁ :=
        Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hgD (by simpa [D] using hgD')
      have hDQ₁ : D.coeff Q₁ = K.coeff Q₁ + 1 := by
        simp [D, D', WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_self,
          WeilDivisor.coeff_ofPoint_of_ne hnePQ]
      have hord_Q₁ : weilDifferentialOrder hF hex hω₁_mem hω₁_ne Q₁ = -(0 : ℕ) - 1 := by
        rw [hord_eq, hord_g_Q₁, hDQ₁]; omega
      obtain ⟨t, ht, -⟩ := Q₁.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
      have hnz := repartitionDualComponent_uniformizer_zpow_ne_zero hF hex hω₁_mem hω₁_ne hdegQ₁
        (Q₁.isUniformizer_iff_ord_eq_one.mpr ht)
      rw [hord_Q₁] at hnz
      norm_num at hnz
      have hres := Q₁.kaehlerResidueOfPerfectField_smul_eq_repartitionDualComponent hF hex hzt
        hdegQ₁ η 1
      rw [one_smul] at hres
      have heη : (eW η : Module.Dual k ↥(repartitionSpace k F)) = ω₁dual :=
        congrArg Subtype.val (eW.apply_symm_apply ω₁)
      rw [heη] at hres
      simpa [ω₁dual, hres] using hnz
    have hsum_val : resInfty hF x η = Q₁.kaehlerResidueOfPerfectField hdegQ₁ hF η := by
      classical
      rw [resInfty]
      simp_rw [finsum_eq_if]
      rw [finsum_eq_single _ Q₁]
      · simp [hQ₁]
      · intro P hPQ
        by_cases hxP : x ∈ P.integers
        · simp [hxP]
        · simp only [hxP, not_false_eq_true, ↓reduceIte]
          exact kaehlerResidue_eq_zero_of_mem_range_map hF _
            (hη_reg P (fun h ↦ hxP (h ▸ hP₀_mem)) hPQ)
    intro h0
    have hval0 : φ (eCoh (Submodule.Quotient.mk ξ)) = 0 := by rw [h0]; rfl
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply] at hval0
    change φQAdd (QuotientAddGroup.mk ξ) = 0 at hval0
    rw [QuotientAddGroup.lift_mk] at hval0
    change resInfty hF x (kaehlerOfDiffSection hxt W ξ) = 0 at hval0
    rw [kaehlerOfDiffSection_diffSectionOfKaehler] at hval0
    exact hres_Q₁ (hsum_val ▸ hval0)
  have hfin1 : Module.finrank k (Scheme.Modules.Cohomology ΩX 1) = 1 :=
    twoChartModel.finrank_cohomology_one_relativeDifferentials (hF := hF) (hx := hx) hxt hex
  have _ : Module.Free k (Scheme.Modules.Cohomology ΩX 1) := Module.Free.of_divisionRing k _
  have _ : FiniteDimensional k (Scheme.Modules.Cohomology ΩX 1) :=
    Module.finite_of_finrank_pos (by rw [hfin1]; exact Nat.one_pos)
  have hker : LinearMap.ker φ = ⊥ := by
    have hle : LinearMap.ker φ < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hφ_ne
      ext y
      exact (LinearMap.ker_eq_top.mp htop) ▸ rfl
    have hlt := Submodule.finrank_lt_finrank_of_lt (t := (⊤ : Submodule k _)) hle
    rw [finrank_top, hfin1] at hlt
    exact Submodule.finrank_eq_zero.mp (by omega)
  intro y
  obtain ⟨f, rfl⟩ := cechH1OMk_surjective hF hx y
  let fW : Γ(twoChartModel hF hx, W) := f
  let df : Γ(ΩX, W) := ((twoChartModel hF hx).universalDerivation k).d fW
  have hres0 : resInfty hF x (kaehlerOfDiffSection hxt W df) = 0 := by
    classical
    rw [kaehlerOfDiffSection_d, resInfty]
    simp_rw [finsum_eq_if]
    refine finsum_eq_zero_of_forall_eq_zero fun P ↦ ite_eq_right_iff.mpr fun _ ↦ ?_
    exact P.kaehlerResidueOfPerfectField_D _ hF _
  have hφ0 : φ (eCoh (Submodule.Quotient.mk df)) = 0 := by
    dsimp only [φ, φQAdd, mvAdd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearEquiv.symm_apply_apply]
    exact hres0
  have hmem0 : eCoh (Submodule.Quotient.mk df) ∈ LinearMap.ker φ := hφ0
  rw [hker, Submodule.mem_bot, map_eq_zero_iff _ eCoh.injective,
    Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hmem0
  obtain ⟨⟨ω₀, ωInf⟩, hω⟩ := hmem0
  rw [mayerVietorisSectionsDifferenceLinear_apply, mayerVietorisSectionsDifference_apply] at hω
  refine ⟨deRhamH1Mk hF hx ⟨ω₀, ωInf, f, hω⟩, ?_⟩
  rw [hodgeDeRhamP_deRhamH1Mk]

private lemma finiteDimensional_globalDifferentials [PerfectField k]
    (hxt : Transcendental k x) (hk : IsIntegrallyClosedIn k F) :
    FiniteDimensional k Γ((twoChartModel hF hx).relativeDifferentials k, ⊤) := by
  have _ := isCurveOver (hF := hF) (hx := hx) hxt
  have : Smooth (twoChartModel hF hx ↘ Spec (.of k)) := smooth_twoChartModel hF hx hxt
  have := twoChartModel.isInvertible_relativeDifferentials (hF := hF) (hx := hx) hxt
  obtain ⟨ecan⟩ := nonempty_iso_relativeDifferentials_canonicalBundle (hF := hF) (hx := hx) hxt hk
  have hle : ∀ y : twoChartModel hF hx, coheight y ≤ 1 := fun y ↦ coheight_le_one y
  have _ : FiniteDimensional k
      (Scheme.Modules.Cohomology (canonicalBundle (hF := hF) (hx := hx) hxt hk).obj 0) :=
    InvertibleSheaf.finiteDimensional_cohomology_zero k hle _
  have _ : FiniteDimensional k
      (Scheme.Modules.Cohomology ((twoChartModel hF hx).relativeDifferentials k) 0) :=
    (Scheme.Modules.finiteDimensional_cohomology_congr k ecan 0).mpr inferInstance
  exact (Scheme.Modules.cohomologyZeroBaseLinearEquiv k (twoChartModel hF hx)
    ((twoChartModel hF hx).relativeDifferentials k)).finiteDimensional

private lemma finiteDimensional_deRhamH1 [IsAlgClosed k] (hxt : Transcendental k x) :
    FiniteDimensional k (DeRhamH1 hF hx) := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  have _ := finiteDimensional_globalDifferentials hF hx hxt hex
  have _ := finiteDimensional_cechH1O hF hx hxt
  let eker : Γ((twoChartModel hF hx).relativeDifferentials k, ⊤) ≃ₗ[k]
      LinearMap.ker (hodgeDeRhamP hF hx) :=
    (LinearEquiv.ofInjective (hodgeDeRhamI hF hx) (hodgeDeRhamI_injective hF hx hxt hex)).trans
      (LinearEquiv.ofEq _ _ (range_hodgeDeRhamI_eq_ker_hodgeDeRhamP hF hx hxt))
  have _ : Module.Finite k ↥(LinearMap.ker (hodgeDeRhamP hF hx)) := eker.finiteDimensional
  let equot : (DeRhamH1 hF hx ⧸ LinearMap.ker (hodgeDeRhamP hF hx)) ≃ₗ[k] CechH1O hF hx :=
    ((LinearMap.quotKerEquivRange (hodgeDeRhamP hF hx)).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_eq_top.mpr (hodgeDeRhamP_surjective hF hx hxt)))).trans
      Submodule.topEquiv
  have _ : Module.Finite k (DeRhamH1 hF hx ⧸ LinearMap.ker (hodgeDeRhamP hF hx)) :=
    equot.symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient (LinearMap.ker (hodgeDeRhamP hF hx))

/-- Dimension formula `dim_k H¹_dR(X/k) = 2 * g`. -/
theorem finrank_deRhamH1 [IsAlgClosed k] (hxt : Transcendental k x) :
    Module.finrank k (DeRhamH1 hF hx) = 2 * genus k F := by
  have _ := finiteDimensional_deRhamH1 hF hx hxt
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  have hfin_O : Module.finrank k (CechH1O hF hx) = genus k F :=
    finrank_cechH1O hF hx hxt hex
  have : Smooth (twoChartModel hF hx ↘ Spec (.of k)) := smooth_twoChartModel hF hx hxt
  have := twoChartModel.isInvertible_relativeDifferentials (hF := hF) (hx := hx) hxt
  have hfin_Ω : Module.finrank k (Γ((twoChartModel hF hx).relativeDifferentials k, ⊤)) =
      genus k F := by
    let e0 := (Scheme.Modules.cohomologyZeroBaseLinearEquiv k (twoChartModel hF hx)
      ((twoChartModel hF hx).relativeDifferentials k)).symm
    rw [e0.finrank_eq]
    exact twoChartModel.finrank_cohomology_zero_relativeDifferentials hxt hex
  have hnull := LinearMap.finrank_range_add_finrank_ker (hodgeDeRhamP hF hx)
  rw [LinearMap.range_eq_top.mpr (hodgeDeRhamP_surjective hF hx hxt), finrank_top,
    ← range_hodgeDeRhamI_eq_ker_hodgeDeRhamP hF hx hxt,
    LinearMap.finrank_range_of_inj (hodgeDeRhamI_injective hF hx hxt hex), hfin_Ω, hfin_O] at hnull
  omega

private noncomputable def resInftyPairingHom [IsAlgClosed k] (hxt : Transcendental k x) (c : k)
    (ω : Γ((twoChartModel hF hx).relativeDifferentials k, ⊤)) :
    Γ(twoChartModel hF hx, chartOverlap hF hx) →+ k where
  toFun f := c * resInfty hF x
    (functionOfSection hxt (chartOverlap hF hx) f • kaehlerOfDiffSection hxt ⊤ ω)
  map_zero' := by
    rw [map_zero, zero_smul]
    simp [resInfty]
  map_add' f₁ f₂ := by
    rw [map_add, add_smul, ← resInfty_add, mul_add]

private lemma resInftyPairingHom_ker [IsAlgClosed k] (hxt : Transcendental k x) (c : k)
    (ω : Γ((twoChartModel hF hx).relativeDifferentials k, ⊤))
    (f₀ : Γ(twoChartModel hF hx, chartZero hF hx))
    (fInf : Γ(twoChartModel hF hx, chartInfty hF hx)) :
    resInftyPairingHom hF hx hxt c ω
      ((twoChartModel hF hx).presheaf.map (homOfLE (chartOverlap_le_chartZero hF hx)).op f₀ -
        (twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartInfty hF hx)).op fInf) = 0 := by
  change c * resInfty hF x (functionOfSection hxt (chartOverlap hF hx)
      ((twoChartModel hF hx).presheaf.map (homOfLE (chartOverlap_le_chartZero hF hx)).op f₀ -
        (twoChartModel hF hx).presheaf.map
          (homOfLE (chartOverlap_le_chartInfty hF hx)).op fInf) • _) = 0
  rw [map_sub, functionOfSection_map, functionOfSection_map, sub_smul, ← resInfty_sub]
  have hω_reg := (mem_range_kaehlerOfDiffSection_top_iff hxt _).mp ⟨ω, rfl⟩
  have h0 : resInfty hF x (functionOfSection hxt (chartZero hF hx) f₀ •
      kaehlerOfDiffSection hxt ⊤ ω) = 0 := by
    refine resInfty_eq_zero_of_chartZero hF x _ fun P hinv ↦ ?_
    obtain ⟨ωP, hωP⟩ := hω_reg P
    have hf₀ := (mem_range_functionOfSection_chartZero_iff hxt _).mp ⟨f₀, rfl⟩ P hinv
    exact ⟨(⟨_, hf₀⟩ : P.integers) • ωP, by rw [map_smul, hωP]; rfl⟩
  have hInf : resInfty hF x (functionOfSection hxt (chartInfty hF hx) fInf •
      kaehlerOfDiffSection hxt ⊤ ω) = 0 := by
    refine resInfty_eq_zero_of_chartInfty hF x _ fun P hxP ↦ ?_
    obtain ⟨ωP, hωP⟩ := hω_reg P
    have hfInf := (mem_range_functionOfSection_chartInfty_iff hxt _).mp ⟨fInf, rfl⟩ P hxP
    exact ⟨(⟨_, hfInf⟩ : P.integers) • ωP, by rw [map_smul, hωP]; rfl⟩
  rw [h0, hInf, sub_zero, mul_zero]

private lemma resInftyPairingHom_base_mul [IsAlgClosed k] (hxt : Transcendental k x) (c : k)
    (ω : Γ((twoChartModel hF hx).relativeDifferentials k, ⊤)) (r : k)
    (f : Γ(twoChartModel hF hx, chartOverlap hF hx)) :
    resInftyPairingHom hF hx hxt c ω
        (((twoChartModel hF hx).baseRingToStructurePresheaf k).app
            (op (chartOverlap hF hx)) r * f : Γ(twoChartModel hF hx, chartOverlap hF hx)) =
      r * resInftyPairingHom hF hx hxt c ω f := by
  change c * resInfty hF x (functionOfSection hxt (chartOverlap hF hx)
      (((twoChartModel hF hx).baseRingToStructurePresheaf k).app (op (chartOverlap hF hx)) r * f) •
      kaehlerOfDiffSection hxt ⊤ ω) =
    r * (c * resInfty hF x (functionOfSection hxt (chartOverlap hF hx) f •
      kaehlerOfDiffSection hxt ⊤ ω))
  rw [map_mul, functionOfSection_baseRing, mul_smul, algebraMap_smul, resInfty_smul]
  ring

/-- The Čech Serre duality residue pairing
`⟨ω, [f]⟩ = c * ∑_{P ∣ ∞} Res_P(f ω)` on `H⁰(X, Ω_X) × H¹(X, 𝒪_X)`. -/
noncomputable def serreResiduePairing [IsAlgClosed k] (hxt : Transcendental k x) (c : k) :
    Γ((twoChartModel hF hx).relativeDifferentials k, ⊤) →ₗ[k] CechH1O hF hx →ₗ[k] k where
  toFun ω := cechH1OLift hF hx (resInftyPairingHom hF hx hxt c ω)
    (resInftyPairingHom_base_mul hF hx hxt c ω)
    (resInftyPairingHom_ker hF hx hxt c ω)
  map_add' ω₁ ω₂ := by
    ext z
    obtain ⟨f, rfl⟩ := cechH1OMk_surjective hF hx z
    rw [LinearMap.add_apply, cechH1OLift_cechH1OMk, cechH1OLift_cechH1OMk,
      cechH1OLift_cechH1OMk]
    change c * resInfty hF x (functionOfSection hxt (chartOverlap hF hx) f •
        kaehlerOfDiffSection hxt ⊤ (ω₁ + ω₂)) =
      c * resInfty hF x (functionOfSection hxt (chartOverlap hF hx) f •
        kaehlerOfDiffSection hxt ⊤ ω₁) +
      c * resInfty hF x (functionOfSection hxt (chartOverlap hF hx) f •
        kaehlerOfDiffSection hxt ⊤ ω₂)
    rw [map_add, smul_add, ← resInfty_add, mul_add]
  map_smul' r ω := by
    ext z
    obtain ⟨f, rfl⟩ := cechH1OMk_surjective hF hx z
    rw [LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, cechH1OLift_cechH1OMk,
      cechH1OLift_cechH1OMk]
    change c * resInfty hF x (functionOfSection hxt (chartOverlap hF hx) f •
        kaehlerOfDiffSection hxt ⊤ (r • ω)) =
      r * (c * resInfty hF x (functionOfSection hxt (chartOverlap hF hx) f •
        kaehlerOfDiffSection hxt ⊤ ω))
    rw [kaehlerOfDiffSection_top_smul,
      smul_comm (functionOfSection hxt (chartOverlap hF hx) f) r, resInfty_smul]
    ring

/-- Formula for `serreResiduePairing` on explicit regular functions/differentials. -/
theorem serreResiduePairing_apply [IsAlgClosed k] (hxt : Transcendental k x) (c : k)
    (ω : Ω[F⁄k]) (hω : ω ∈ Set.range (kaehlerOfDiffSection hxt ⊤))
    (f : F) (hf : f ∈ Set.range (functionOfSection hxt (chartOverlap hF hx))) :
    serreResiduePairing hF hx hxt c
        (diffSectionOfKaehler hxt ⊤ ω hω) (cechH1OOfFunction hF hx hxt f hf) =
      c * ∑ᶠ (P : Place k F) (_ : x ∉ P.integers),
        P.kaehlerResidueOfPerfectField (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) hF
          (f • ω) := by
  rw [serreResiduePairing]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [cechH1OOfFunction_def, cechH1OLift_cechH1OMk]
  change c * resInfty hF x
    (functionOfSection hxt (chartOverlap hF hx)
        (sectionOfFunction hxt (chartOverlap hF hx) f hf) •
      kaehlerOfDiffSection hxt ⊤ (diffSectionOfKaehler hxt ⊤ ω hω)) = _
  rw [functionOfSection_sectionOfFunction, kaehlerOfDiffSection_diffSectionOfKaehler, resInfty]

/-- If two families `(ω_i)` in `H⁰(X, Ω_X)` and `(h_j)` in `H¹(X, 𝒪_X)` satisfy
`⟨ω_i, h_j⟩ = δ_{ij}` under `serreResiduePairing` and `Fintype.card ι = genus k F`, together
with lifts `p(a_j) = h_j` in `H¹_dR(X/k)`, then `(ω_i)`, `(h_j)`, and `(i(ω_i), a_j)` form
`k`-bases of `H⁰(X, Ω_X)`, `H¹(X, 𝒪_X)`, and `H¹_dR(X/k)` respectively. -/
theorem bases_of_serreResiduePairing [IsAlgClosed k] (hxt : Transcendental k x) (c : k)
    {ι κ : Type*} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ)
    (hcard : Fintype.card ι = genus k F)
    (ω : ι → Γ((twoChartModel hF hx).relativeDifferentials k, ⊤))
    (h : κ → CechH1O hF hx)
    (a : κ → DeRhamH1 hF hx)
    (hdual : ∀ i j, serreResiduePairing hF hx hxt c (ω i) (h j) = if e i = j then 1 else 0)
    (hlift : ∀ j, hodgeDeRhamP hF hx (a j) = h j) :
    LinearIndependent k ω ∧ Submodule.span k (Set.range ω) = ⊤ ∧
      LinearIndependent k h ∧ Submodule.span k (Set.range h) = ⊤ ∧
      LinearIndependent k (Sum.elim (fun i ↦ hodgeDeRhamI hF hx (ω i)) a) ∧
      Submodule.span k (Set.range (Sum.elim (fun i ↦ hodgeDeRhamI hF hx (ω i)) a)) = ⊤ := by
  classical
  let _ : Fintype κ := Fintype.ofEquiv ι e
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  have _ := finiteDimensional_globalDifferentials hF hx hxt hex
  have _ := finiteDimensional_cechH1O hF hx hxt
  have _ := finiteDimensional_deRhamH1 hF hx hxt
  have : Smooth (twoChartModel hF hx ↘ Spec (.of k)) := smooth_twoChartModel hF hx hxt
  have := twoChartModel.isInvertible_relativeDifferentials (hF := hF) (hx := hx) hxt
  have hω_ind : LinearIndependent k ω := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have hev := congrArg (fun ξ ↦ serreResiduePairing hF hx hxt c ξ (h (e i))) hf
    simp only [map_sum, LinearMap.map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, hdual, map_zero, LinearMap.zero_apply] at hev
    simpa [e.apply_eq_iff_eq] using hev
  have hh_ind : LinearIndependent k h := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hev := congrArg (fun z ↦ serreResiduePairing hF hx hxt c (ω (e.symm j)) z) hg
    simp only [map_sum, map_smul, smul_eq_mul, hdual, map_zero] at hev
    simpa using hev
  have hfin_Ω : Fintype.card ι =
      Module.finrank k (Γ((twoChartModel hF hx).relativeDifferentials k, ⊤)) := by
    rw [hcard]
    let e0 := (Scheme.Modules.cohomologyZeroBaseLinearEquiv k (twoChartModel hF hx)
      ((twoChartModel hF hx).relativeDifferentials k)).symm
    rw [e0.finrank_eq]
    exact (twoChartModel.finrank_cohomology_zero_relativeDifferentials hxt hex).symm
  have hfin_O : Fintype.card κ = Module.finrank k (CechH1O hF hx) := by
    rw [← Fintype.card_congr e, hcard]
    exact (finrank_cechH1O hF hx hxt hex).symm
  have hω_span : Submodule.span k (Set.range ω) = ⊤ :=
    hω_ind.span_eq_top_of_card_eq_finrank' hfin_Ω
  have hh_span : Submodule.span k (Set.range h) = ⊤ :=
    hh_ind.span_eq_top_of_card_eq_finrank' hfin_O
  have ha_ind : LinearIndependent k (Sum.elim (fun i ↦ hodgeDeRhamI hF hx (ω i)) a) := by
    rw [Fintype.linearIndependent_iff]
    intro coef hcoef
    have hp := congrArg (hodgeDeRhamP hF hx) hcoef
    simp only [Fintype.sum_sum_type, map_add, map_sum, map_smul, Sum.elim_inl, Sum.elim_inr,
      map_zero] at hp
    have hi0 : ∀ i, hodgeDeRhamP hF hx (hodgeDeRhamI hF hx (ω i)) = 0 := fun i ↦
      LinearMap.congr_fun (hodgeDeRhamP_comp_hodgeDeRhamI hF hx) (ω i)
    simp only [hi0, smul_zero, Finset.sum_const_zero, zero_add, hlift] at hp
    have hcoef_r : ∀ j, coef (Sum.inr j) = 0 := Fintype.linearIndependent_iff.mp hh_ind _ hp
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hcoef_r, zero_smul,
      Finset.sum_const_zero, add_zero] at hcoef
    simp_rw [← map_smul] at hcoef
    rw [← map_sum] at hcoef
    have hsum0 : ∑ i, coef (Sum.inl i) • ω i = 0 :=
      (injective_iff_map_eq_zero _).mp (hodgeDeRhamI_injective hF hx hxt hex) _ hcoef
    have hcoef_l : ∀ i, coef (Sum.inl i) = 0 := Fintype.linearIndependent_iff.mp hω_ind _ hsum0
    rintro (i | j)
    · exact hcoef_l i
    · exact hcoef_r j
  have ha_span :
      Submodule.span k (Set.range (Sum.elim (fun i ↦ hodgeDeRhamI hF hx (ω i)) a)) = ⊤ := by
    apply ha_ind.span_eq_top_of_card_eq_finrank'
    rw [finrank_deRhamH1 hF hx hxt, Fintype.card_sum, ← Fintype.card_congr e, hcard, two_mul]
  exact ⟨hω_ind, hω_span, hh_ind, hh_span, ha_ind, ha_span⟩

end SerreDualityAndBases

end Papers.arxiv_2511_19696
