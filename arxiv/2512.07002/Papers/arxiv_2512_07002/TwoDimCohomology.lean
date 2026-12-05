module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdenacer Makhlouf, Andrés
   Pérez-Rodríguez, "On formal deformations and degenerations of evolution algebras",
   arXiv:2512.07002, https://arxiv.org/abs/2512.07002v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07002.Defs
public import Papers.arxiv_2512_07002.DegenerationDefs
public import Papers.arxiv_2512_07002.TwoDimClassification

/-!
# Explicit Second Cohomology and Infinitesimal Normal Forms in Dimension Two

Explicit computation of $\mathcal{B}^2(\mathcal{E})$, $\mathcal{H}^2(\mathcal{E})$, and
$\mathrm{InfDef}(\mathcal{E})/{\sim}$ from Section 4.1 (Theorem 4.5, Table 2) and Appendix A of
Makhlouf and Pérez-Rodríguez (`arXiv:2512.07002v1`), including `mu2_1` and the locus $a_2 a_3 = 1$,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_07002.infDefOfMatrix`
- `Papers.arxiv_2512_07002.coboundaryMatrixSubmodule_mu2_1`,
  `Papers.arxiv_2512_07002.finrank_secondCohomology_mu2_1`,
  `Papers.arxiv_2512_07002.existsUnique_infDefEquiv_mu2_1`
- `Papers.arxiv_2512_07002.coboundaryMatrixSubmodule_matE1`,
  `Papers.arxiv_2512_07002.coboundaryMatrixSubmodule_matE2`,
  `Papers.arxiv_2512_07002.coboundaryMatrixSubmodule_matE3`,
  `Papers.arxiv_2512_07002.coboundaryMatrixSubmodule_matE4`,
  `Papers.arxiv_2512_07002.coboundaryMatrixSubmodule_matE5`,
  `Papers.arxiv_2512_07002.coboundaryMatrixSubmodule_matE5_of_mul_eq_one`,
  `Papers.arxiv_2512_07002.coboundaryMatrixSubmodule_matE6`
- `Papers.arxiv_2512_07002.finrank_secondCohomology_matE1`–`matE6`,
  `Papers.arxiv_2512_07002.finrank_secondCohomology_matE5_one_one`,
  `Papers.arxiv_2512_07002.existsUnique_infDefEquiv_matE1`–`matE6`

## Source correspondence

- `deformation_evolution.tex` (`arXiv:2512.07002v1`):
  - Theorem 4.5 (`\label{th:cohom_2}`, lines 522–646), Table 2 (`\label{table:inf_def}`, lines
    524–604), and Appendix A (`\label{appen:1}`, lines 1077–1278).

## Formalization notes

- Table 2 omits the abelian 2-dimensional algebra `mu2_1` ($\dim \mathcal{B}^2 = 0$,
  $\dim \mathcal{H}^2 = 4$) and omits the condition $1 - a_2 a_3 \ne 0$ for `matE5 a₂ a₃`
  (captured at the singular point $a_2 = a_3 = 1$ in `finrank_secondCohomology_matE5_one_one`).
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2512_07002

open EvolutionAlgebra

/-! ### 1. Infinitesimal deformation matrix constructor and 2-dimensional cohomology engine -/

/-- Infinitesimal deformation $\mu + \varepsilon N$ of `OfMatrix M` with cocycle matrix `N`. -/
noncomputable def infDefOfMatrix {n : ℕ} {R : Type*} [CommRing R]
    (M N : Matrix (Fin n) (Fin n) R) : InfinitesimalDeformation (stdBasis M) :=
  InfinitesimalDeformation.ofCocycle (stdBasis M) (isNaturalBasis_stdBasis M)
    ((cocycleMatrixEquiv (stdBasis M)).symm N)

@[simp] theorem cocycleMatrixEquiv_toCocycle_infDefOfMatrix {n : ℕ} {R : Type*} [CommRing R]
    (M N : Matrix (Fin n) (Fin n) R) :
    cocycleMatrixEquiv (stdBasis M) (infDefOfMatrix M N).toCocycle = N := by simp [infDefOfMatrix]

@[simp] theorem infDefOfMatrix_snd_stdBasis_same {n : ℕ} {R : Type*} [CommRing R]
    (M N : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    ((infDefOfMatrix M N).mulDual (DualExt.inl R (OfMatrix M) (stdBasis M i))
      (DualExt.inl R (OfMatrix M) (stdBasis M i))).snd = ∑ j : Fin n, N i j • stdBasis M j := by
  rw [← InfinitesimalDeformation.toCocycle_apply, infDefOfMatrix,
    InfinitesimalDeformation.toCocycle_ofCocycle, cocycleMatrixEquiv_symm_apply_same]

private def endOfMat2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (p q r s : R) :
    Module.End R (OfMatrix M) where
  toFun x := vec2 M (p * coord2 M 0 x + q * coord2 M 1 x) (r * coord2 M 0 x + s * coord2 M 1 x)
  map_add' _ _ := ofMatrix2_ext (by simp; ring) (by simp; ring)
  map_smul' _ _ := ofMatrix2_ext (by simp; ring) (by simp; ring)

@[simp] private theorem coord2_endOfMat2_zero {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (p q r s : R) (x : OfMatrix M) :
    coord2 M 0 (endOfMat2 M p q r s x) = p * coord2 M 0 x + q * coord2 M 1 x := by simp [endOfMat2]
@[simp] private theorem coord2_endOfMat2_one {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (p q r s : R) (x : OfMatrix M) :
    coord2 M 1 (endOfMat2 M p q r s x) = r * coord2 M 0 x + s * coord2 M 1 x := by simp [endOfMat2]

private theorem eq_endOfMat2 {R : Type*} [CommRing R] {M : Matrix (Fin 2) (Fin 2) R}
    (φ : Module.End R (OfMatrix M)) :
    φ = endOfMat2 M (coord2 M 0 (φ (stdBasis M 0))) (coord2 M 0 (φ (stdBasis M 1)))
      (coord2 M 1 (φ (stdBasis M 0))) (coord2 M 1 (φ (stdBasis M 1))) := by
  refine (stdBasis M).ext fun i ↦ ofMatrix2_ext ?_ ?_ <;> fin_cases i <;> simp

private abbrev cobMat {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (p q r s : R) :
    Matrix (Fin 2) (Fin 2) R :=
  mat2 (-M 0 0 * p + M 0 1 * q) (M 0 0 * r + M 0 1 * (s - 2 * p))
    (M 1 0 * (p - 2 * s) + M 1 1 * q) (M 1 0 * r - M 1 1 * s)

private theorem coboundaryMap_endOfMat2_cocycle_iff {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (p q r s : R) :
    coboundaryMap R (OfMatrix M) (endOfMat2 M p q r s) ∈ cocycleSubmodule (stdBasis M) ↔
      q * M 0 0 + r * M 1 0 = 0 ∧ q * M 0 1 + r * M 1 1 = 0 := by
  have h01 : coboundaryMap R (OfMatrix M) (endOfMat2 M p q r s) (stdBasis M 0) (stdBasis M 1) =
      vec2 M (-(q * M 0 0 + r * M 1 0)) (-(q * M 0 1 + r * M 1 1)) := by
    rw [coboundaryMap_apply, isNaturalBasis_stdBasis M 0 1 (by decide), map_zero]
    exact ofMatrix2_ext (by simp; ring) (by simp; ring)
  have h10 : coboundaryMap R (OfMatrix M) (endOfMat2 M p q r s) (stdBasis M 1) (stdBasis M 0) =
      coboundaryMap R (OfMatrix M) (endOfMat2 M p q r s) (stdBasis M 0) (stdBasis M 1) := by
    simp only [coboundaryMap_apply, mul_comm]; abel
  rw [mem_cocycleSubmodule_iff]; refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ i j hij ↦ ?_⟩
  · have hz := h 0 1 (by decide); rw [h01] at hz
    exact ⟨neg_eq_zero.mp (by simpa using congrArg (coord2 M 0) hz),
      neg_eq_zero.mp (by simpa using congrArg (coord2 M 1) hz)⟩
  · have hz : vec2 M (-(q * M 0 0 + r * M 1 0)) (-(q * M 0 1 + r * M 1 1)) = 0 :=
      ofMatrix2_ext (by simp [h0]) (by simp [h1])
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01.trans hz
    · exact h10.trans (h01.trans hz)
    · exact (hij rfl).elim

private theorem repr_coboundaryMap_endOfMat2_same {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (p q r s : R) (i j : Fin 2) :
    (stdBasis M).repr
      (coboundaryMap R (OfMatrix M) (endOfMat2 M p q r s) (stdBasis M i) (stdBasis M i)) j =
      cobMat M p q r s i j := by
  rw [stdBasis_repr_eq_coord2]; fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem mem_coboundaryMatrixSubmodule_fin2_iff {R : Type*} [CommRing R]
    (M N : Matrix (Fin 2) (Fin 2) R) :
    N ∈ coboundaryMatrixSubmodule (stdBasis M) ↔
      ∃ p q r s : R, q * M 0 0 + r * M 1 0 = 0 ∧ q * M 0 1 + r * M 1 1 = 0 ∧
        N = cobMat M p q r s := by
  rw [mem_coboundaryMatrixSubmodule_iff]; refine ⟨fun ⟨φ, hcoc, hN⟩ ↦ ?_, ?_⟩
  · rw [eq_endOfMat2 φ] at hcoc hN
    obtain ⟨h0, h1⟩ := (coboundaryMap_endOfMat2_cocycle_iff M _ _ _ _).mp hcoc
    exact ⟨_, _, _, _, h0, h1,
      mat2_ext ((hN 0 0).symm.trans (repr_coboundaryMap_endOfMat2_same M _ _ _ _ 0 0))
        ((hN 0 1).symm.trans (repr_coboundaryMap_endOfMat2_same M _ _ _ _ 0 1))
        ((hN 1 0).symm.trans (repr_coboundaryMap_endOfMat2_same M _ _ _ _ 1 0))
        ((hN 1 1).symm.trans (repr_coboundaryMap_endOfMat2_same M _ _ _ _ 1 1))⟩
  · rintro ⟨p, q, r, s, h0, h1, rfl⟩
    exact ⟨endOfMat2 M p q r s, (coboundaryMap_endOfMat2_cocycle_iff M p q r s).mpr ⟨h0, h1⟩,
      repr_coboundaryMap_endOfMat2_same M p q r s⟩

private theorem mem_coboundary_of_params {R : Type*} [CommRing R] {M N : Matrix (Fin 2) (Fin 2) R}
    (p q r s : R) (h0 : q * M 0 0 + r * M 1 0 = 0) (h1 : q * M 0 1 + r * M 1 1 = 0)
    (hN : N = cobMat M p q r s) : N ∈ coboundaryMatrixSubmodule (stdBasis M) :=
  (mem_coboundaryMatrixSubmodule_fin2_iff M N).mpr ⟨p, q, r, s, h0, h1, hN⟩

private structure Fin2Split (P : Type*) {K : Type*} [Field K] [AddCommGroup P] [Module K P]
    (M : Matrix (Fin 2) (Fin 2) K) where
  normLin : P →ₗ[K] Matrix (Fin 2) (Fin 2) K
  projLin : Matrix (Fin 2) (Fin 2) K →ₗ[K] P
  proj_norm : ∀ p : P, projLin (normLin p) = p
  le_ker : coboundaryMatrixSubmodule (stdBasis M) ≤ LinearMap.ker projLin
  sub_mem : ∀ X : Matrix (Fin 2) (Fin 2) K,
    X - normLin (projLin X) ∈ coboundaryMatrixSubmodule (stdBasis M)

private theorem split_mem_coboundary_iff {K P : Type*} [Field K] [AddCommGroup P] [Module K P]
    {M : Matrix (Fin 2) (Fin 2) K} (s : Fin2Split P M) (θ : cocycleSubmodule (stdBasis M)) :
    θ ∈ coboundarySubmodule (stdBasis M) ↔ s.projLin (cocycleMatrixEquiv (stdBasis M) θ) = 0 := by
  have hmat : ∀ X : Matrix (Fin 2) (Fin 2) K,
      X ∈ coboundaryMatrixSubmodule (stdBasis M) ↔ s.projLin X = 0 :=
    fun X ↦ ⟨fun hX ↦ s.le_ker hX, fun h0 ↦ by simpa [h0] using s.sub_mem X⟩
  rw [← hmat, mem_coboundarySubmodule_iff, mem_coboundaryMatrixSubmodule_iff]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, hφ.symm ▸ θ.2, fun i j ↦ by rw [hφ, cocycleMatrixEquiv_apply]⟩,
    fun ⟨φ, hφ, hrepr⟩ ↦ ⟨φ, cocycle_ext_basis hφ θ.2 fun i ↦ (stdBasis M).repr.injective <| by
      ext j; rw [hrepr i j, cocycleMatrixEquiv_apply]⟩⟩

private noncomputable def splitSecondCohomologyEquiv {K P : Type*} [Field K] [AddCommGroup P]
    [Module K P] {M : Matrix (Fin 2) (Fin 2) K} (s : Fin2Split P M) :
    P ≃ₗ[K] SecondCohomology (stdBasis M) where
  toLinearMap := (mkSecondCohomology (stdBasis M)).comp
    ((cocycleMatrixEquiv (stdBasis M)).symm.toLinearMap.comp s.normLin)
  invFun := Submodule.liftQ (coboundarySubmodule (stdBasis M))
    (s.projLin.comp (cocycleMatrixEquiv (stdBasis M)).toLinearMap)
    fun θ hθ ↦ (split_mem_coboundary_iff s θ).mp hθ
  left_inv p := by
    change s.projLin (cocycleMatrixEquiv (stdBasis M)
      ((cocycleMatrixEquiv (stdBasis M)).symm (s.normLin p))) = p
    simp [s.proj_norm]
  right_inv q := by
    obtain ⟨θ, rfl⟩ := surjective_mkSecondCohomology (stdBasis M) q
    change mkSecondCohomology (stdBasis M) ((cocycleMatrixEquiv (stdBasis M)).symm
      (s.normLin (s.projLin (cocycleMatrixEquiv (stdBasis M) θ)))) =
      mkSecondCohomology (stdBasis M) θ
    rw [← sub_eq_zero, ← map_sub, mkSecondCohomology_eq_zero_iff, split_mem_coboundary_iff s,
      map_sub, LinearEquiv.apply_symm_apply, map_sub, s.proj_norm, sub_self]

private theorem split_finrank_secondCohomology {K P : Type*} [Field K] [AddCommGroup P]
    [Module K P] {M : Matrix (Fin 2) (Fin 2) K} (s : Fin2Split P M) {d : ℕ}
    (hd : Module.finrank K P = d) : Module.finrank K (SecondCohomology (stdBasis M)) = d :=
  (splitSecondCohomologyEquiv s).symm.finrank_eq.trans hd

private theorem split_finrank_coboundary {K P : Type*} [Field K] [AddCommGroup P] [Module K P]
    {M : Matrix (Fin 2) (Fin 2) K} (s : Fin2Split P M)
    {d c : ℕ} (hd : Module.finrank K P = d) (hdc : d + c = 4) :
    Module.finrank K (coboundarySubmodule (stdBasis M)) = c := by
  let _ : AddCommGroup (cocycleSubmodule (stdBasis M)) := Submodule.addCommGroup _
  let _ : Module K (cocycleSubmodule (stdBasis M)) := Submodule.module _
  have : Module.Finite K (cocycleSubmodule (stdBasis M)) :=
    Module.Finite.equiv (cocycleMatrixEquiv (stdBasis M)).symm
  have hsum := Submodule.finrank_quotient_add_finrank (coboundarySubmodule (stdBasis M))
  have hq : Module.finrank K
      (cocycleSubmodule (stdBasis M) ⧸ coboundarySubmodule (stdBasis M)) = d :=
    split_finrank_secondCohomology s hd
  rw [finrank_cocycleSubmodule (stdBasis M), Fintype.card_fin, hq] at hsum; omega

private theorem split_infDefEquiv_iff {K P : Type*} [Field K] [AddCommGroup P] [Module K P]
    {M : Matrix (Fin 2) (Fin 2) K} (s : Fin2Split P M)
    (ν : InfinitesimalDeformation (stdBasis M)) (p : P) :
    InfDefEquiv ν (infDefOfMatrix M (s.normLin p)) ↔
      p = s.projLin (cocycleMatrixEquiv (stdBasis M) ν.toCocycle) := by
  rw [infDefEquiv_iff_sub_mem_coboundary (isNaturalBasis_stdBasis M), split_mem_coboundary_iff s,
    map_sub, cocycleMatrixEquiv_toCocycle_infDefOfMatrix, map_sub, s.proj_norm, sub_eq_zero]

private theorem split_existsUnique_infDefEquiv {K P : Type*} [Field K] [AddCommGroup P]
    [Module K P] {M : Matrix (Fin 2) (Fin 2) K} (s : Fin2Split P M)
    (ν : InfinitesimalDeformation (stdBasis M)) :
    ∃! p : P, InfDefEquiv ν (infDefOfMatrix M (s.normLin p)) :=
  ⟨s.projLin (cocycleMatrixEquiv (stdBasis M) ν.toCocycle),
    (split_infDefEquiv_iff s ν _).mpr rfl, fun p hp ↦ (split_infDefEquiv_iff s ν p).mp hp⟩

private noncomputable def splitInfDefQuotEquiv {K P : Type*} [Field K] [AddCommGroup P]
    [Module K P] {M : Matrix (Fin 2) (Fin 2) K} (s : Fin2Split P M) :
    P ≃ InfDefQuot (stdBasis M) (isNaturalBasis_stdBasis M) where
  toFun p := Quotient.mk (infDefSetoid (stdBasis M) (isNaturalBasis_stdBasis M))
    (infDefOfMatrix M (s.normLin p))
  invFun := Quotient.lift (fun ν ↦ s.projLin (cocycleMatrixEquiv (stdBasis M) ν.toCocycle))
    fun ν₁ ν₂ h₁₂ ↦ by
      have heq := (infDefSetoid_rel (stdBasis M) (isNaturalBasis_stdBasis M) ν₁ ν₂).mp h₁₂
      have h0 := (split_mem_coboundary_iff s _).mp
        ((infDefEquiv_iff_sub_mem_coboundary (isNaturalBasis_stdBasis M) ν₁ ν₂).mp heq)
      rw [map_sub, map_sub, sub_eq_zero] at h0; exact h0.symm
  left_inv p := by simp [s.proj_norm]
  right_inv q := Quotient.inductionOn q fun ν ↦
    (InfDefQuot.mk_eq_mk (isNaturalBasis_stdBasis M) _ _).mpr <|
      (infDefSetoid_rel (stdBasis M) (isNaturalBasis_stdBasis M) _ _).mp <|
        (infDefSetoid (stdBasis M) (isNaturalBasis_stdBasis M)).iseqv.symm <|
          (infDefSetoid_rel (stdBasis M) (isNaturalBasis_stdBasis M) _ _).mpr <|
            (split_infDefEquiv_iff s ν _).mpr rfl

private def linMat2 {K P : Type*} [CommRing K] [AddCommGroup P] [Module K P]
    (f₀₀ f₀₁ f₁₀ f₁₁ : P →ₗ[K] K) : P →ₗ[K] Matrix (Fin 2) (Fin 2) K where
  toFun p := mat2 (f₀₀ p) (f₀₁ p) (f₁₀ p) (f₁₁ p)
  map_add' _ _ := mat2_ext (by simp) (by simp) (by simp) (by simp)
  map_smul' _ _ := mat2_ext (by simp) (by simp) (by simp) (by simp)

private def linForm2 {K : Type*} [CommRing K] (a b c d : K) :
    Matrix (Fin 2) (Fin 2) K →ₗ[K] K where
  toFun X := a * X 0 0 + b * X 0 1 + c * X 1 0 + d * X 1 1
  map_add' _ _ := by dsimp; ring
  map_smul' _ _ := by dsimp; ring

@[simp] private theorem linForm2_apply {K : Type*} [CommRing K] (a b c d : K)
    (X : Matrix (Fin 2) (Fin 2) K) :
    linForm2 a b c d X = a * X 0 0 + b * X 0 1 + c * X 1 0 + d * X 1 1 := rfl

private theorem prod_linForm2_zero {K : Type*} [CommRing K]
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ x₀₀ x₀₁ x₁₀ x₁₁ : K)
    (h₁ : a₁ * x₀₀ + b₁ * x₀₁ + c₁ * x₁₀ + d₁ * x₁₁ = 0)
    (h₂ : a₂ * x₀₀ + b₂ * x₀₁ + c₂ * x₁₀ + d₂ * x₁₁ = 0) :
    ((linForm2 a₁ b₁ c₁ d₁).prod (linForm2 a₂ b₂ c₂ d₂)) (mat2 x₀₀ x₀₁ x₁₀ x₁₁) = 0 :=
  Prod.ext (by simpa using h₁) (by simpa using h₂)

private theorem span2_mem {K : Type*} [CommRing K] (G₁ G₂ : Matrix (Fin 2) (Fin 2) K) (c₁ c₂ : K) :
    c₁ • G₁ + c₂ • G₂ ∈ Submodule.span K ({G₁, G₂} : Set (Matrix (Fin 2) (Fin 2) K)) :=
  add_mem (Submodule.smul_mem _ c₁ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ c₂ (Submodule.subset_span (by simp)))

private theorem span3_mem {K : Type*} [CommRing K] (G₁ G₂ G₃ : Matrix (Fin 2) (Fin 2) K)
    (c₁ c₂ c₃ : K) : c₁ • G₁ + c₂ • G₂ + c₃ • G₃ ∈
      Submodule.span K ({G₁, G₂, G₃} : Set (Matrix (Fin 2) (Fin 2) K)) :=
  add_mem (add_mem (Submodule.smul_mem _ c₁ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ c₂ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ c₃ (Submodule.subset_span (by simp)))

private noncomputable def mkSplit2 {K : Type*} [Field K] {M G₁ G₂ : Matrix (Fin 2) (Fin 2) K}
    (hspan : coboundaryMatrixSubmodule (stdBasis M) = Submodule.span K {G₁, G₂})
    (nL : (K × K) →ₗ[K] Matrix (Fin 2) (Fin 2) K) (pL : Matrix (Fin 2) (Fin 2) K →ₗ[K] K × K)
    (hpn : ∀ p : K × K, pL (nL p) = p) (hG₁ : pL G₁ = 0) (hG₂ : pL G₂ = 0)
    (c₁ c₂ : Matrix (Fin 2) (Fin 2) K → K)
    (hsub : ∀ X, X - nL (pL X) = c₁ X • G₁ + c₂ X • G₂) : Fin2Split (K × K) M where
  normLin := nL; projLin := pL; proj_norm := hpn
  le_ker := by rw [hspan, Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
  sub_mem X := by rw [hspan, hsub X]; exact span2_mem G₁ G₂ _ _

private noncomputable def mkSplit1 {K : Type*} [Field K] {M G₁ G₂ G₃ : Matrix (Fin 2) (Fin 2) K}
    (hspan : coboundaryMatrixSubmodule (stdBasis M) = Submodule.span K {G₁, G₂, G₃})
    (nL : K →ₗ[K] Matrix (Fin 2) (Fin 2) K) (pL : Matrix (Fin 2) (Fin 2) K →ₗ[K] K)
    (hpn : ∀ α : K, pL (nL α) = α) (hG₁ : pL G₁ = 0) (hG₂ : pL G₂ = 0) (hG₃ : pL G₃ = 0)
    (c₁ c₂ c₃ : Matrix (Fin 2) (Fin 2) K → K)
    (hsub : ∀ X, X - nL (pL X) = c₁ X • G₁ + c₂ X • G₂ + c₃ X • G₃) : Fin2Split K M where
  normLin := nL; projLin := pL; proj_norm := hpn
  le_ker := by rw [hspan, Submodule.span_le]; rintro _ (rfl | rfl | rfl) <;> assumption
  sub_mem X := by rw [hspan, hsub X]; exact span3_mem G₁ G₂ G₃ _ _ _

/-! ### 2. Explicit 2-coboundary spaces, second cohomology, and infinitesimal normal forms -/

section CohomologyAnyField

variable {K : Type*} [Field K]

/-- For the 2-dimensional abelian evolution algebra $\mu_{2,1}$, $\mathcal{B}^2(\mu_{2,1}) = 0$. -/
theorem coboundaryMatrixSubmodule_mu2_1 :
    coboundaryMatrixSubmodule (stdBasis (mu2_1 K)) = ⊥ := by
  rw [eq_bot_iff]; intro N hN
  obtain ⟨_, _, _, _, _, _, rfl⟩ := (mem_coboundaryMatrixSubmodule_fin2_iff _ _).mp hN
  exact mat2_ext (by simp) (by simp) (by simp) (by simp)

private noncomputable def splitMu21 : Fin2Split (K × K × K × K) (mu2_1 K) where
  normLin := linMat2 (LinearMap.fst K K (K × K × K))
    ((LinearMap.fst K K (K × K)).comp (LinearMap.snd K K (K × K × K)))
    ((LinearMap.fst K K K).comp ((LinearMap.snd K K (K × K)).comp (LinearMap.snd K K (K × K × K))))
    ((LinearMap.snd K K K).comp ((LinearMap.snd K K (K × K)).comp (LinearMap.snd K K (K × K × K))))
  projLin := (linForm2 1 0 0 0).prod
    ((linForm2 0 1 0 0).prod ((linForm2 0 0 1 0).prod (linForm2 0 0 0 1)))
  proj_norm := fun ⟨_, _, _, _⟩ ↦ by simp [linMat2]
  le_ker := by rw [coboundaryMatrixSubmodule_mu2_1]; exact bot_le
  sub_mem _ := by
    rw [coboundaryMatrixSubmodule_mu2_1, Submodule.mem_bot]
    exact mat2_ext (by simp [linMat2]) (by simp [linMat2]) (by simp [linMat2]) (by simp [linMat2])

/-- $\dim_K \mathcal{B}^2(\mu_{2,1}) = 0$. -/
theorem finrank_coboundarySubmodule_mu2_1 :
    Module.finrank K (coboundarySubmodule (stdBasis (mu2_1 K))) = 0 :=
  split_finrank_coboundary (splitMu21 (K := K)) (by simp) rfl

/-- $\dim_K \mathcal{H}^2(\mu_{2,1}) = 4$. -/
theorem finrank_secondCohomology_mu2_1 :
    Module.finrank K (SecondCohomology (stdBasis (mu2_1 K))) = 4 :=
  split_finrank_secondCohomology (splitMu21 (K := K)) (by simp)

/-- Linear isomorphism $K^4 \simeq_K \mathcal{H}^2(\mu_{2,1})$. -/
noncomputable def secondCohomologyEquivMu21 :
    (K × K × K × K) ≃ₗ[K] SecondCohomology (stdBasis (mu2_1 K)) :=
  splitSecondCohomologyEquiv splitMu21

@[simp] theorem secondCohomologyEquivMu21_apply (p : K × K × K × K) :
    secondCohomologyEquivMu21 p = mkSecondCohomology (stdBasis (mu2_1 K))
      ((cocycleMatrixEquiv (stdBasis (mu2_1 K))).symm (mat2 p.1 p.2.1 p.2.2.1 p.2.2.2)) := by rfl

/-- Bijection $K^4 \simeq \mathrm{InfDef}(\mu_{2,1})/{\sim}$. -/
noncomputable def infDefQuotEquivMu21 :
    (K × K × K × K) ≃ InfDefQuot (stdBasis (mu2_1 K)) (isNaturalBasis_stdBasis (mu2_1 K)) :=
  splitInfDefQuotEquiv splitMu21

@[simp] theorem infDefQuotEquivMu21_apply (p : K × K × K × K) : infDefQuotEquivMu21 p =
    Quotient.mk (infDefSetoid _ _) (infDefOfMatrix (mu2_1 K) (mat2 p.1 p.2.1 p.2.2.1 p.2.2.2)) := by
  rfl

/-- Every infinitesimal deformation of $\mu_{2,1}$ is equivalent to a unique matrix deformation. -/
theorem existsUnique_infDefEquiv_mu2_1 (ν : InfinitesimalDeformation (stdBasis (mu2_1 K))) :
    ∃! p : K × K × K × K,
      InfDefEquiv ν (infDefOfMatrix (mu2_1 K) (mat2 p.1 p.2.1 p.2.2.1 p.2.2.2)) :=
  split_existsUnique_infDefEquiv splitMu21 ν

/-- Explicit basis span of $\mathcal{B}^2(\mathcal{E}_1)$ in $M_2(K)$ (Theorem 4.5, Table 2). -/
theorem coboundaryMatrixSubmodule_matE1 : coboundaryMatrixSubmodule (stdBasis (matE1 K)) =
    Submodule.span K {mat2 1 0 0 0, mat2 0 1 0 0} := by
  refine le_antisymm (fun N hN ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨p, q, r, s, _, _, rfl⟩ := (mem_coboundaryMatrixSubmodule_fin2_iff _ _).mp hN
    convert span2_mem (K := K) (mat2 1 0 0 0) (mat2 0 1 0 0) (-p) r using 1
    exact mat2_ext (by simp) (by simp) (by simp) (by simp)
  · rintro _ (rfl | rfl)
    · exact mem_coboundary_of_params (-1) 0 0 0 (by simp) (by simp)
        (mat2_ext (by simp) (by simp) (by simp) (by simp))
    · exact mem_coboundary_of_params 0 0 1 0 (by simp) (by simp)
        (mat2_ext (by simp) (by simp) (by simp) (by simp))

private noncomputable def splitE1 : Fin2Split (K × K) (matE1 K) :=
  mkSplit2 coboundaryMatrixSubmodule_matE1
    (linMat2 0 0 (LinearMap.fst K K K) (LinearMap.snd K K K))
    ((linForm2 0 0 1 0).prod (linForm2 0 0 0 1)) (fun ⟨_, _⟩ ↦ by simp [linMat2])
    (prod_linForm2_zero _ _ _ _ _ _ _ _ _ _ _ _ (by ring) (by ring))
    (prod_linForm2_zero _ _ _ _ _ _ _ _ _ _ _ _ (by ring) (by ring)) (· 0 0) (· 0 1)
    fun _ ↦ mat2_ext (by simp [linMat2]) (by simp [linMat2]) (by simp [linMat2]) (by simp [linMat2])

/-- $\dim_K \mathcal{B}^2(\mathcal{E}_1) = 2$. -/
theorem finrank_coboundarySubmodule_matE1 :
    Module.finrank K (coboundarySubmodule (stdBasis (matE1 K))) = 2 :=
  split_finrank_coboundary (splitE1 (K := K)) (by simp) rfl

/-- $\dim_K \mathcal{H}^2(\mathcal{E}_1) = 2$. -/
theorem finrank_secondCohomology_matE1 :
    Module.finrank K (SecondCohomology (stdBasis (matE1 K))) = 2 :=
  split_finrank_secondCohomology (splitE1 (K := K)) (by simp)

/-- Linear parameterization $K^2 \simeq_K \mathcal{H}^2(\mathcal{E}_1)$ (Theorem 4.5). -/
noncomputable def secondCohomologyEquivE1 :
    (K × K) ≃ₗ[K] SecondCohomology (stdBasis (matE1 K)) := splitSecondCohomologyEquiv splitE1

@[simp] theorem secondCohomologyEquivE1_apply (p : K × K) :
    secondCohomologyEquivE1 p = mkSecondCohomology (stdBasis (matE1 K))
      ((cocycleMatrixEquiv (stdBasis (matE1 K))).symm (mat2 0 0 p.1 p.2)) := by rfl

/-- Bijection $K^2 \simeq \mathrm{InfDef}(\mathcal{E}_1)/{\sim}$ (Table 2). -/
noncomputable def infDefQuotEquivE1 :
    (K × K) ≃ InfDefQuot (stdBasis (matE1 K)) (isNaturalBasis_stdBasis (matE1 K)) :=
  splitInfDefQuotEquiv splitE1

@[simp] theorem infDefQuotEquivE1_apply (p : K × K) : infDefQuotEquivE1 p =
    Quotient.mk (infDefSetoid _ _) (infDefOfMatrix (matE1 K) (mat2 0 0 p.1 p.2)) := by rfl

/-- Unique normal-form representative up to `InfDefEquiv` for $\mathcal{E}_1$ (Table 2). -/
theorem existsUnique_infDefEquiv_matE1 (ν : InfinitesimalDeformation (stdBasis (matE1 K))) :
    ∃! p : K × K, InfDefEquiv ν (infDefOfMatrix (matE1 K) (mat2 0 0 p.1 p.2)) :=
  split_existsUnique_infDefEquiv splitE1 ν

/-- Explicit basis span of $\mathcal{B}^2(\mathcal{E}_2)$ in $M_2(K)$ (Table 2, Appendix A). -/
theorem coboundaryMatrixSubmodule_matE2 : coboundaryMatrixSubmodule (stdBasis (matE2 K)) =
    Submodule.span K {mat2 (-1) 0 1 0, mat2 0 1 0 1, mat2 0 0 (-2) 0} := by
  refine le_antisymm (fun N hN ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨p, q, r, s, _, _, rfl⟩ := (mem_coboundaryMatrixSubmodule_fin2_iff _ _).mp hN
    convert span3_mem (K := K) (mat2 (-1) 0 1 0) (mat2 0 1 0 1) (mat2 0 0 (-2) 0) p r s using 1
    exact mat2_ext (by simp) (by simp) (by simp; ring) (by simp)
  · rintro _ (rfl | rfl | rfl)
    · exact mem_coboundary_of_params 1 0 0 0 (by simp) (by simp)
        (mat2_ext (by simp) (by simp) (by simp) (by simp))
    · exact mem_coboundary_of_params 0 (-1) 1 0 (by simp) (by simp)
        (mat2_ext (by simp) (by simp) (by simp) (by simp))
    · exact mem_coboundary_of_params 0 0 0 1 (by simp) (by simp)
        (mat2_ext (by simp) (by simp) (by simp) (by simp))

/-- Explicit basis span of $\mathcal{B}^2(\mathcal{E}_3)$ in $M_2(K)$ (Table 2, Appendix A). -/
theorem coboundaryMatrixSubmodule_matE3 : coboundaryMatrixSubmodule (stdBasis (matE3 K)) =
    Submodule.span K {mat2 1 1 (-1) (-1), mat2 0 1 2 1} := by
  refine le_antisymm (fun N hN ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨p, q, r, s, hqr, _, rfl⟩ := (mem_coboundaryMatrixSubmodule_fin2_iff _ _).mp hN
    have hrq : r = q := by simp at hqr; linear_combination -hqr
    convert span2_mem (K := K) (mat2 1 1 (-1) (-1)) (mat2 0 1 2 1) (q - p) (s - p) using 1
    exact mat2_ext (by simp; ring) (by simp [hrq]; ring) (by simp; ring) (by simp [hrq]; ring)
  · rintro _ (rfl | rfl)
    · exact mem_coboundary_of_params 0 1 1 0 (by simp) (by simp)
        (mat2_ext (by simp) (by simp) (by simp) (by simp))
    · exact mem_coboundary_of_params 0 0 0 1 (by simp) (by simp)
        (mat2_ext (by simp) (by simp) (by simp) (by simp))

private noncomputable def splitE3 : Fin2Split (K × K) (matE3 K) :=
  mkSplit2 coboundaryMatrixSubmodule_matE3
    (linMat2 0 0 (LinearMap.fst K K K) (LinearMap.snd K K K))
    ((linForm2 3 (-2) 1 0).prod (linForm2 2 (-1) 0 1)) (fun ⟨_, _⟩ ↦ by ext <;> simp [linMat2])
    (prod_linForm2_zero _ _ _ _ _ _ _ _ _ _ _ _ (by ring) (by ring))
    (prod_linForm2_zero _ _ _ _ _ _ _ _ _ _ _ _ (by ring) (by ring))
    (· 0 0) (fun X ↦ X 0 1 - X 0 0) fun _ ↦ mat2_ext (by simp [linMat2]) (by simp [linMat2])
      (by simp [linMat2]; ring) (by simp [linMat2]; ring)

/-- $\dim_K \mathcal{B}^2(\mathcal{E}_3) = 2$. -/
theorem finrank_coboundarySubmodule_matE3 :
    Module.finrank K (coboundarySubmodule (stdBasis (matE3 K))) = 2 :=
  split_finrank_coboundary (splitE3 (K := K)) (by simp) rfl

/-- $\dim_K \mathcal{H}^2(\mathcal{E}_3) = 2$. -/
theorem finrank_secondCohomology_matE3 :
    Module.finrank K (SecondCohomology (stdBasis (matE3 K))) = 2 :=
  split_finrank_secondCohomology (splitE3 (K := K)) (by simp)

/-- Linear parameterization $K^2 \simeq_K \mathcal{H}^2(\mathcal{E}_3)$ (Appendix A). -/
noncomputable def secondCohomologyEquivE3 :
    (K × K) ≃ₗ[K] SecondCohomology (stdBasis (matE3 K)) := splitSecondCohomologyEquiv splitE3

@[simp] theorem secondCohomologyEquivE3_apply (p : K × K) :
    secondCohomologyEquivE3 p = mkSecondCohomology (stdBasis (matE3 K))
      ((cocycleMatrixEquiv (stdBasis (matE3 K))).symm (mat2 0 0 p.1 p.2)) := by rfl

/-- Bijection $K^2 \simeq \mathrm{InfDef}(\mathcal{E}_3)/{\sim}$ (Table 2). -/
noncomputable def infDefQuotEquivE3 :
    (K × K) ≃ InfDefQuot (stdBasis (matE3 K)) (isNaturalBasis_stdBasis (matE3 K)) :=
  splitInfDefQuotEquiv splitE3

@[simp] theorem infDefQuotEquivE3_apply (p : K × K) : infDefQuotEquivE3 p =
    Quotient.mk (infDefSetoid _ _) (infDefOfMatrix (matE3 K) (mat2 0 0 p.1 p.2)) := by rfl

/-- Unique normal-form representative up to `InfDefEquiv` for $\mathcal{E}_3$ (Table 2). -/
theorem existsUnique_infDefEquiv_matE3 (ν : InfinitesimalDeformation (stdBasis (matE3 K))) :
    ∃! p : K × K, InfDefEquiv ν (infDefOfMatrix (matE3 K) (mat2 0 0 p.1 p.2)) :=
  split_existsUnique_infDefEquiv splitE3 ν

/-- Explicit basis span of $\mathcal{B}^2(\mathcal{E}_4)$ in $M_2(K)$ (Table 2, Appendix A). -/
theorem coboundaryMatrixSubmodule_matE4 :
    coboundaryMatrixSubmodule (stdBasis (matE4 K)) = Submodule.span K {mat2 0 1 0 0} := by
  refine le_antisymm (fun N hN ↦ ?_) ?_
  · obtain ⟨p, q, r, s, _, hq, rfl⟩ := (mem_coboundaryMatrixSubmodule_fin2_iff _ _).mp hN
    have hq0 : q = 0 := by simpa using hq
    rw [Submodule.mem_span_singleton]
    exact ⟨s - 2 * p, mat2_ext (by simp [hq0]) (by simp) (by simp) (by simp)⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact mem_coboundary_of_params 0 0 0 1 (by simp) (by simp)
      (mat2_ext (by simp) (by simp) (by simp) (by simp))

private noncomputable def splitE4 : Fin2Split (K × K × K) (matE4 K) where
  normLin := linMat2 (LinearMap.fst K K (K × K)) 0
    ((LinearMap.fst K K K).comp (LinearMap.snd K K (K × K)))
    ((LinearMap.snd K K K).comp (LinearMap.snd K K (K × K)))
  projLin := (linForm2 1 0 0 0).prod ((linForm2 0 0 1 0).prod (linForm2 0 0 0 1))
  proj_norm := fun ⟨_, _, _⟩ ↦ by simp [linMat2]
  le_ker := by
    rw [coboundaryMatrixSubmodule_matE4, Submodule.span_singleton_le_iff_mem]; ext <;> simp
  sub_mem X := by
    rw [coboundaryMatrixSubmodule_matE4, Submodule.mem_span_singleton]
    exact ⟨X 0 1,
      mat2_ext (by simp [linMat2]) (by simp [linMat2]) (by simp [linMat2]) (by simp [linMat2])⟩

/-- $\dim_K \mathcal{B}^2(\mathcal{E}_4) = 1$. -/
theorem finrank_coboundarySubmodule_matE4 :
    Module.finrank K (coboundarySubmodule (stdBasis (matE4 K))) = 1 :=
  split_finrank_coboundary (splitE4 (K := K)) (by simp) rfl

/-- $\dim_K \mathcal{H}^2(\mathcal{E}_4) = 3$. -/
theorem finrank_secondCohomology_matE4 :
    Module.finrank K (SecondCohomology (stdBasis (matE4 K))) = 3 :=
  split_finrank_secondCohomology (splitE4 (K := K)) (by simp)

/-- Linear parameterization $K^3 \simeq_K \mathcal{H}^2(\mathcal{E}_4)$ (Appendix A). -/
noncomputable def secondCohomologyEquivE4 :
    (K × K × K) ≃ₗ[K] SecondCohomology (stdBasis (matE4 K)) := splitSecondCohomologyEquiv splitE4

@[simp] theorem secondCohomologyEquivE4_apply (p : K × K × K) :
    secondCohomologyEquivE4 p = mkSecondCohomology (stdBasis (matE4 K))
      ((cocycleMatrixEquiv (stdBasis (matE4 K))).symm (mat2 p.1 0 p.2.1 p.2.2)) := by rfl

/-- Bijection $K^3 \simeq \mathrm{InfDef}(\mathcal{E}_4)/{\sim}$ (Table 2). -/
noncomputable def infDefQuotEquivE4 :
    (K × K × K) ≃ InfDefQuot (stdBasis (matE4 K)) (isNaturalBasis_stdBasis (matE4 K)) :=
  splitInfDefQuotEquiv splitE4

@[simp] theorem infDefQuotEquivE4_apply (p : K × K × K) : infDefQuotEquivE4 p =
    Quotient.mk (infDefSetoid _ _) (infDefOfMatrix (matE4 K) (mat2 p.1 0 p.2.1 p.2.2)) := by rfl

/-- Unique normal-form representative up to `InfDefEquiv` for $\mathcal{E}_4$ (Table 2). -/
theorem existsUnique_infDefEquiv_matE4 (ν : InfinitesimalDeformation (stdBasis (matE4 K))) :
    ∃! p : K × K × K, InfDefEquiv ν (infDefOfMatrix (matE4 K) (mat2 p.1 0 p.2.1 p.2.2)) :=
  split_existsUnique_infDefEquiv splitE4 ν

/-- Explicit basis span of $\mathcal{B}^2(\mathcal{E}_5(a_2, a_3))$ when $1 - a_2 a_3 \ne 0$
(Table 2, Appendix A). -/
theorem coboundaryMatrixSubmodule_matE5 {a₂ a₃ : K} (ha : 1 - a₂ * a₃ ≠ 0) :
    coboundaryMatrixSubmodule (stdBasis (matE5 a₂ a₃)) =
      Submodule.span K {mat2 (-1) (-2 * a₂) a₃ 0, mat2 0 a₂ (-2 * a₃) (-1)} := by
  refine le_antisymm (fun N hN ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨p, q, r, s, h0, h1, rfl⟩ := (mem_coboundaryMatrixSubmodule_fin2_iff _ _).mp hN
    simp only [matE5_apply, ↓reduceIte, Fin.isValue, one_ne_zero] at h0 h1
    have hr0 : r = 0 :=
      (mul_eq_zero.mp (show (1 - a₂ * a₃) * r = 0 by linear_combination h1 - a₂ * h0)).resolve_left
        ha
    have hq0 : q = 0 := by linear_combination h0 - a₃ * hr0
    convert span2_mem (K := K) (mat2 (-1) (-2 * a₂) a₃ 0) (mat2 0 a₂ (-2 * a₃) (-1)) p s using 1
    exact mat2_ext (by simp [hq0]) (by simp [hr0]; ring) (by simp [hq0]; ring) (by simp [hr0])
  · rintro _ (rfl | rfl)
    · exact mem_coboundary_of_params 1 0 0 0 (by simp) (by simp)
        (mat2_ext (by simp) (by simp; ring) (by simp) (by simp))
    · exact mem_coboundary_of_params 0 0 0 1 (by simp) (by simp)
        (mat2_ext (by simp) (by simp) (by simp; ring) (by simp))

private noncomputable def splitE5OffDiag (a₂ a₃ : K) (ha : 1 - a₂ * a₃ ≠ 0) :
    Fin2Split (K × K) (matE5 a₂ a₃) :=
  mkSplit2 (coboundaryMatrixSubmodule_matE5 ha)
    (linMat2 0 (LinearMap.fst K K K) (LinearMap.snd K K K) 0)
    ((linForm2 (-2 * a₂) 1 0 a₂).prod (linForm2 a₃ 0 1 (-2 * a₃)))
    (fun ⟨_, _⟩ ↦ by ext <;> simp [linMat2])
    (prod_linForm2_zero _ _ _ _ _ _ _ _ _ _ _ _ (by ring) (by ring))
    (prod_linForm2_zero _ _ _ _ _ _ _ _ _ _ _ _ (by ring) (by ring))
    (fun X ↦ -X 0 0) (fun X ↦ -X 1 1) fun _ ↦ mat2_ext (by simp [linMat2])
      (by simp [linMat2]; ring) (by simp [linMat2]; ring) (by simp [linMat2])

/-- $\dim_K \mathcal{B}^2(\mathcal{E}_5(a_2, a_3)) = 2$ whenever $1 - a_2 a_3 \ne 0$. -/
theorem finrank_coboundarySubmodule_matE5 {a₂ a₃ : K} (ha : 1 - a₂ * a₃ ≠ 0) :
    Module.finrank K (coboundarySubmodule (stdBasis (matE5 a₂ a₃))) = 2 :=
  split_finrank_coboundary (splitE5OffDiag a₂ a₃ ha) (by simp) rfl

/-- $\dim_K \mathcal{H}^2(\mathcal{E}_5(a_2, a_3)) = 2$ whenever $1 - a_2 a_3 \ne 0$. -/
theorem finrank_secondCohomology_matE5 {a₂ a₃ : K} (ha : 1 - a₂ * a₃ ≠ 0) :
    Module.finrank K (SecondCohomology (stdBasis (matE5 a₂ a₃))) = 2 :=
  split_finrank_secondCohomology (splitE5OffDiag a₂ a₃ ha) (by simp)

private noncomputable def splitE5Case1 {a₂ a₃ : K} (ha : 1 - a₂ * a₃ ≠ 0) (ha₂ : a₂ ≠ 0) :
    Fin2Split (K × K) (matE5 a₂ a₃) :=
  mkSplit2 (coboundaryMatrixSubmodule_matE5 ha)
    (linMat2 0 0 (LinearMap.fst K K K) (LinearMap.snd K K K))
    ((linForm2 (-3 * a₃) (2 * a₃ * a₂⁻¹) 1 0).prod (linForm2 (-2) a₂⁻¹ 0 1))
    (fun ⟨_, _⟩ ↦ by ext <;> simp [linMat2])
    (prod_linForm2_zero _ _ _ _ _ _ _ _ _ _ _ _ (by field_simp [ha₂]; ring)
      (by field_simp [ha₂]; ring))
    (prod_linForm2_zero _ _ _ _ _ _ _ _ _ _ _ _ (by field_simp [ha₂]; ring)
      (by field_simp [ha₂]; ring))
    (fun X ↦ -X 0 0) (fun X ↦ a₂⁻¹ * X 0 1 - 2 * X 0 0)
    fun _ ↦ mat2_ext (by simp [linMat2]) (by simp [linMat2]; field_simp [ha₂]; ring)
      (by simp [linMat2]; ring) (by simp [linMat2]; ring)

/-- Linear parameterization $K^2 \simeq_K \mathcal{H}^2(\mathcal{E}_5(a_2, a_3))$ in Case 1
($1 - a_2 a_3 \ne 0,\; a_2 \ne 0$). -/
noncomputable def secondCohomologyEquivE5Case1 {a₂ a₃ : K} (ha : 1 - a₂ * a₃ ≠ 0) (ha₂ : a₂ ≠ 0) :
    (K × K) ≃ₗ[K] SecondCohomology (stdBasis (matE5 a₂ a₃)) :=
  splitSecondCohomologyEquiv (splitE5Case1 ha ha₂)

@[simp] theorem secondCohomologyEquivE5Case1_apply {a₂ a₃ : K} (ha : 1 - a₂ * a₃ ≠ 0)
    (ha₂ : a₂ ≠ 0) (p : K × K) :
    secondCohomologyEquivE5Case1 ha ha₂ p = mkSecondCohomology (stdBasis (matE5 a₂ a₃))
      ((cocycleMatrixEquiv (stdBasis (matE5 a₂ a₃))).symm (mat2 0 0 p.1 p.2)) := by rfl

/-- Bijection $K^2 \simeq \mathrm{InfDef}(\mathcal{E}_5(a_2, a_3))/{\sim}$ in Case 1 (Table 2). -/
noncomputable def infDefQuotEquivE5Case1 {a₂ a₃ : K} (ha : 1 - a₂ * a₃ ≠ 0) (ha₂ : a₂ ≠ 0) :
    (K × K) ≃ InfDefQuot (stdBasis (matE5 a₂ a₃)) (isNaturalBasis_stdBasis (matE5 a₂ a₃)) :=
  splitInfDefQuotEquiv (splitE5Case1 ha ha₂)

@[simp] theorem infDefQuotEquivE5Case1_apply {a₂ a₃ : K} (ha : 1 - a₂ * a₃ ≠ 0) (ha₂ : a₂ ≠ 0)
    (p : K × K) : infDefQuotEquivE5Case1 ha ha₂ p =
      Quotient.mk (infDefSetoid _ _) (infDefOfMatrix (matE5 a₂ a₃) (mat2 0 0 p.1 p.2)) := by rfl

/-- Unique normal-form representative up to `InfDefEquiv` for $\mathcal{E}_5(a_2, a_3)$ in Case 1
($1 - a_2 a_3 \ne 0,\; a_2 \ne 0$, Table 2). -/
theorem existsUnique_infDefEquiv_matE5_case1 {a₂ a₃ : K} (ha : 1 - a₂ * a₃ ≠ 0) (ha₂ : a₂ ≠ 0)
    (ν : InfinitesimalDeformation (stdBasis (matE5 a₂ a₃))) :
    ∃! p : K × K, InfDefEquiv ν (infDefOfMatrix (matE5 a₂ a₃) (mat2 0 0 p.1 p.2)) :=
  split_existsUnique_infDefEquiv (splitE5Case1 ha ha₂) ν

private noncomputable def splitE5Case2 {a₂ a₃ : K} (ha₂ : a₂ = 0) (ha₃ : a₃ = 0) :
    Fin2Split (K × K) (matE5 a₂ a₃) :=
  mkSplit2 (coboundaryMatrixSubmodule_matE5 (by simp [ha₂, ha₃]))
    (linMat2 0 (LinearMap.fst K K K) (LinearMap.snd K K K) 0)
    ((linForm2 0 1 0 0).prod (linForm2 0 0 1 0)) (fun ⟨_, _⟩ ↦ by simp [linMat2])
    (prod_linForm2_zero _ _ _ _ _ _ _ _ _ _ _ _ (by rw [ha₂]; ring) (by rw [ha₃]; ring))
    (prod_linForm2_zero _ _ _ _ _ _ _ _ _ _ _ _ (by rw [ha₂]; ring) (by rw [ha₃]; ring))
    (fun X ↦ -X 0 0) (fun X ↦ -X 1 1) fun _ ↦ mat2_ext (by simp [linMat2])
      (by simp [linMat2, ha₂]) (by simp [linMat2, ha₃]) (by simp [linMat2])

/-- Linear parameterization $K^2 \simeq_K \mathcal{H}^2(\mathcal{E}_5(0, 0))$ in Case 2
($a_2 = a_3 = 0$). -/
noncomputable def secondCohomologyEquivE5Case2 {a₂ a₃ : K} (ha₂ : a₂ = 0) (ha₃ : a₃ = 0) :
    (K × K) ≃ₗ[K] SecondCohomology (stdBasis (matE5 a₂ a₃)) :=
  splitSecondCohomologyEquiv (splitE5Case2 ha₂ ha₃)

@[simp] theorem secondCohomologyEquivE5Case2_apply {a₂ a₃ : K} (ha₂ : a₂ = 0) (ha₃ : a₃ = 0)
    (p : K × K) :
    secondCohomologyEquivE5Case2 ha₂ ha₃ p = mkSecondCohomology (stdBasis (matE5 a₂ a₃))
      ((cocycleMatrixEquiv (stdBasis (matE5 a₂ a₃))).symm (mat2 0 p.1 p.2 0)) := by rfl

/-- Bijection $K^2 \simeq \mathrm{InfDef}(\mathcal{E}_5(0, 0))/{\sim}$ in Case 2 (Table 2). -/
noncomputable def infDefQuotEquivE5Case2 {a₂ a₃ : K} (ha₂ : a₂ = 0) (ha₃ : a₃ = 0) :
    (K × K) ≃ InfDefQuot (stdBasis (matE5 a₂ a₃)) (isNaturalBasis_stdBasis (matE5 a₂ a₃)) :=
  splitInfDefQuotEquiv (splitE5Case2 ha₂ ha₃)

@[simp] theorem infDefQuotEquivE5Case2_apply {a₂ a₃ : K} (ha₂ : a₂ = 0) (ha₃ : a₃ = 0)
    (p : K × K) : infDefQuotEquivE5Case2 ha₂ ha₃ p =
      Quotient.mk (infDefSetoid _ _) (infDefOfMatrix (matE5 a₂ a₃) (mat2 0 p.1 p.2 0)) := by rfl

/-- Unique normal-form representative up to `InfDefEquiv` for $\mathcal{E}_5(a_2, a_3)$ in Case 2
($a_2 = a_3 = 0$, Table 2). -/
theorem existsUnique_infDefEquiv_matE5_case2 {a₂ a₃ : K} (ha₂ : a₂ = 0) (ha₃ : a₃ = 0)
    (ν : InfinitesimalDeformation (stdBasis (matE5 a₂ a₃))) :
    ∃! p : K × K, InfDefEquiv ν (infDefOfMatrix (matE5 a₂ a₃) (mat2 0 p.1 p.2 0)) :=
  split_existsUnique_infDefEquiv (splitE5Case2 ha₂ ha₃) ν

/-- Boundary coboundary span when $a_2 a_3 = 1$, acquiring a third generator from off-diagonal
endomorphisms ($\xi_{21} = -a_2 \xi_{12}$). -/
theorem coboundaryMatrixSubmodule_matE5_of_mul_eq_one {a₂ a₃ : K} (ha : a₂ * a₃ = 1) :
    coboundaryMatrixSubmodule (stdBasis (matE5 a₂ a₃)) = Submodule.span K
      {mat2 (-1) (-2 * a₂) a₃ 0, mat2 0 a₂ (-2 * a₃) (-1), mat2 a₂ (-a₂) 1 (-1)} := by
  refine le_antisymm (fun N hN ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨p, q, r, s, _, h1, rfl⟩ := (mem_coboundaryMatrixSubmodule_fin2_iff _ _).mp hN
    simp only [matE5_apply, ↓reduceIte, Fin.isValue, one_ne_zero] at h1
    have hr : r = -a₂ * q := by linear_combination h1
    have ha₃r : a₃ * r = -q := by rw [hr]; linear_combination -q * ha
    convert span3_mem (K := K) (mat2 (-1) (-2 * a₂) a₃ 0) (mat2 0 a₂ (-2 * a₃) (-1))
      (mat2 a₂ (-a₂) 1 (-1)) p s q using 1
    exact mat2_ext (by simp; ring) (by simp [hr]; ring) (by simp; ring) (by simp [ha₃r]; ring)
  · rintro _ (rfl | rfl | rfl)
    · exact mem_coboundary_of_params 1 0 0 0 (by simp) (by simp)
        (mat2_ext (by simp) (by simp; ring) (by simp) (by simp))
    · exact mem_coboundary_of_params 0 0 0 1 (by simp) (by simp)
        (mat2_ext (by simp) (by simp) (by simp; ring) (by simp))
    · exact mem_coboundary_of_params 0 1 (-a₂) 0 (by simp; linear_combination -ha) (by simp)
        (mat2_ext (by simp) (by simp) (by simp) (by simp [mul_comm a₃ a₂, ha]))

/-- Explicit basis span of $\mathcal{B}^2(\mathcal{E}_6(a_4))$ in $M_2(K)$ (Table 2, Appendix A). -/
theorem coboundaryMatrixSubmodule_matE6 (a₄ : K) :
    coboundaryMatrixSubmodule (stdBasis (matE6 a₄)) =
      Submodule.span K {mat2 0 1 (-2) (-a₄), mat2 0 (-2) 1 0} := by
  refine le_antisymm (fun N hN ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨p, q, r, s, hr, hq, rfl⟩ := (mem_coboundaryMatrixSubmodule_fin2_iff _ _).mp hN
    have hr0 : r = 0 := by simpa using hr
    have hq0 : q = 0 := by simpa [hr0] using hq
    convert span2_mem (K := K) (mat2 0 1 (-2) (-a₄)) (mat2 0 (-2) 1 0) s p using 1
    exact mat2_ext (by simp [hq0]) (by simp; ring) (by simp [hq0]; ring) (by simp [hr0]; ring)
  · rintro _ (rfl | rfl)
    · exact mem_coboundary_of_params 0 0 0 1 (by simp) (by simp)
        (mat2_ext (by simp) (by simp) (by simp) (by simp))
    · exact mem_coboundary_of_params 1 0 0 0 (by simp) (by simp)
        (mat2_ext (by simp) (by simp) (by simp) (by simp))

end CohomologyAnyField

section CohomologyCharZero

variable {K : Type*} [Field K] [CharZero K]

private noncomputable def splitE2 : Fin2Split K (matE2 K) :=
  mkSplit1 coboundaryMatrixSubmodule_matE2
    (linMat2 0 0 0 LinearMap.id) (linForm2 0 (-1) 0 1) (fun _ ↦ by simp [linMat2])
    (by simp) (by simp) (by simp)
    (fun X ↦ -X 0 0) (· 0 1) (fun X ↦ (-2 : K)⁻¹ * (X 1 0 + X 0 0))
    fun _ ↦ by
      have h2 : (-2 : K) ≠ 0 := by norm_num
      exact mat2_ext (by simp [linMat2]) (by simp [linMat2])
        (by simp [linMat2]; field_simp [h2]; ring) (by simp [linMat2])

/-- $\dim_K \mathcal{B}^2(\mathcal{E}_2) = 3$. -/
theorem finrank_coboundarySubmodule_matE2 :
    Module.finrank K (coboundarySubmodule (stdBasis (matE2 K))) = 3 :=
  split_finrank_coboundary (splitE2 (K := K)) (by simp) rfl

/-- $\dim_K \mathcal{H}^2(\mathcal{E}_2) = 1$. -/
theorem finrank_secondCohomology_matE2 :
    Module.finrank K (SecondCohomology (stdBasis (matE2 K))) = 1 :=
  split_finrank_secondCohomology (splitE2 (K := K)) (by simp)

/-- Linear parameterization $K \simeq_K \mathcal{H}^2(\mathcal{E}_2)$ (Appendix A). -/
noncomputable def secondCohomologyEquivE2 : K ≃ₗ[K] SecondCohomology (stdBasis (matE2 K)) :=
  splitSecondCohomologyEquiv splitE2

@[simp] theorem secondCohomologyEquivE2_apply (α : K) :
    secondCohomologyEquivE2 α = mkSecondCohomology (stdBasis (matE2 K))
      ((cocycleMatrixEquiv (stdBasis (matE2 K))).symm (mat2 0 0 0 α)) := by rfl

/-- Bijection $K \simeq \mathrm{InfDef}(\mathcal{E}_2)/{\sim}$ (Table 2). -/
noncomputable def infDefQuotEquivE2 :
    K ≃ InfDefQuot (stdBasis (matE2 K)) (isNaturalBasis_stdBasis (matE2 K)) :=
  splitInfDefQuotEquiv splitE2

@[simp] theorem infDefQuotEquivE2_apply (α : K) : infDefQuotEquivE2 α =
    Quotient.mk (infDefSetoid _ _) (infDefOfMatrix (matE2 K) (mat2 0 0 0 α)) := by rfl

/-- Unique normal-form representative up to `InfDefEquiv` for $\mathcal{E}_2$ (Table 2). -/
theorem existsUnique_infDefEquiv_matE2 (ν : InfinitesimalDeformation (stdBasis (matE2 K))) :
    ∃! α : K, InfDefEquiv ν (infDefOfMatrix (matE2 K) (mat2 0 0 0 α)) :=
  split_existsUnique_infDefEquiv splitE2 ν

private noncomputable def splitE5Case3 {a₂ a₃ : K} (ha₂ : a₂ = 0) (ha₃ : a₃ ≠ 0) :
    Fin2Split (K × K) (matE5 a₂ a₃) :=
  have h2 : (2 : K) ≠ 0 := by norm_num
  mkSplit2 (coboundaryMatrixSubmodule_matE5 (by simp [ha₂]))
    (linMat2 0 (LinearMap.fst K K K) 0 (LinearMap.snd K K K))
    ((linForm2 0 1 0 0).prod (linForm2 (-(2 : K)⁻¹) 0 (-(2 : K)⁻¹ * a₃⁻¹) 1))
    (fun ⟨_, _⟩ ↦ by ext <;> simp [linMat2])
    (prod_linForm2_zero _ _ _ _ _ _ _ _ _ _ _ _ (by rw [ha₂]; ring) (by field_simp [h2, ha₃]; ring))
    (prod_linForm2_zero _ _ _ _ _ _ _ _ _ _ _ _ (by rw [ha₂]; ring) (by field_simp [h2, ha₃]; ring))
    (fun X ↦ -X 0 0) (fun X ↦ -(2 : K)⁻¹ * (X 0 0 + a₃⁻¹ * X 1 0))
    fun _ ↦ mat2_ext (by simp [linMat2]) (by simp [linMat2, ha₂])
      (by simp [linMat2]; field_simp [h2, ha₃]; ring) (by simp [linMat2]; ring)

/-- Linear parameterization $K^2 \simeq_K \mathcal{H}^2(\mathcal{E}_5(0, a_3))$ in Case 3
($a_2 = 0,\; a_3 \ne 0$). -/
noncomputable def secondCohomologyEquivE5Case3 {a₂ a₃ : K} (ha₂ : a₂ = 0) (ha₃ : a₃ ≠ 0) :
    (K × K) ≃ₗ[K] SecondCohomology (stdBasis (matE5 a₂ a₃)) :=
  splitSecondCohomologyEquiv (splitE5Case3 ha₂ ha₃)

@[simp] theorem secondCohomologyEquivE5Case3_apply {a₂ a₃ : K} (ha₂ : a₂ = 0) (ha₃ : a₃ ≠ 0)
    (p : K × K) :
    secondCohomologyEquivE5Case3 ha₂ ha₃ p = mkSecondCohomology (stdBasis (matE5 a₂ a₃))
      ((cocycleMatrixEquiv (stdBasis (matE5 a₂ a₃))).symm (mat2 0 p.1 0 p.2)) := by rfl

/-- Bijection $K^2 \simeq \mathrm{InfDef}(\mathcal{E}_5(0, a_3))/{\sim}$ in Case 3 (Table 2). -/
noncomputable def infDefQuotEquivE5Case3 {a₂ a₃ : K} (ha₂ : a₂ = 0) (ha₃ : a₃ ≠ 0) :
    (K × K) ≃ InfDefQuot (stdBasis (matE5 a₂ a₃)) (isNaturalBasis_stdBasis (matE5 a₂ a₃)) :=
  splitInfDefQuotEquiv (splitE5Case3 ha₂ ha₃)

@[simp] theorem infDefQuotEquivE5Case3_apply {a₂ a₃ : K} (ha₂ : a₂ = 0) (ha₃ : a₃ ≠ 0)
    (p : K × K) : infDefQuotEquivE5Case3 ha₂ ha₃ p =
      Quotient.mk (infDefSetoid _ _) (infDefOfMatrix (matE5 a₂ a₃) (mat2 0 p.1 0 p.2)) := by rfl

/-- Unique normal-form representative up to `InfDefEquiv` for $\mathcal{E}_5(a_2, a_3)$ in Case 3
($a_2 = 0,\; a_3 \ne 0$, Table 2). -/
theorem existsUnique_infDefEquiv_matE5_case3 {a₂ a₃ : K} (ha₂ : a₂ = 0) (ha₃ : a₃ ≠ 0)
    (ν : InfinitesimalDeformation (stdBasis (matE5 a₂ a₃))) :
    ∃! p : K × K, InfDefEquiv ν (infDefOfMatrix (matE5 a₂ a₃) (mat2 0 p.1 0 p.2)) :=
  split_existsUnique_infDefEquiv (splitE5Case3 ha₂ ha₃) ν

private noncomputable def splitE5OneOne : Fin2Split K (matE5 (1 : K) 1) :=
  let c₃ (X : Matrix (Fin 2) (Fin 2) K) := (4 : K)⁻¹ * (3 * X 0 0 - 2 * X 0 1 - X 1 0)
  mkSplit1 (coboundaryMatrixSubmodule_matE5_of_mul_eq_one (mul_one (1 : K)))
    (linMat2 0 0 0 LinearMap.id) (linForm2 1 (-1) (-1) 1) (fun _ ↦ by simp [linMat2])
    (by simp; ring) (by simp; ring) (by simp)
    (fun X ↦ c₃ X - X 0 0) (fun X ↦ -c₃ X + X 0 0 - X 0 1 - X 1 0) c₃
    fun _ ↦ by
      have h4 : (4 : K) ≠ 0 := by norm_num
      exact mat2_ext (by simp [linMat2]) (by simp [linMat2, c₃]; field_simp [h4]; ring)
        (by simp [linMat2, c₃]; field_simp [h4]; ring) (by simp [linMat2]; ring)

/-- At the excluded singular boundary $a_2 = a_3 = 1$, $\dim_K \mathcal{B}^2 = 3 \ne 2$. -/
theorem finrank_coboundarySubmodule_matE5_one_one :
    Module.finrank K (coboundarySubmodule (stdBasis (matE5 (1 : K) 1))) = 3 :=
  split_finrank_coboundary (splitE5OneOne (K := K)) (by simp) rfl

/-- At the excluded singular boundary $a_2 = a_3 = 1$, $\dim_K \mathcal{H}^2 = 1 \ne 2$. -/
theorem finrank_secondCohomology_matE5_one_one :
    Module.finrank K (SecondCohomology (stdBasis (matE5 (1 : K) 1))) = 1 :=
  split_finrank_secondCohomology (splitE5OneOne (K := K)) (by simp)

private noncomputable def splitE6 (a₄ : K) : Fin2Split (K × K) (matE6 a₄) :=
  have h3 : (3 : K) ≠ 0 := by norm_num
  mkSplit2 (coboundaryMatrixSubmodule_matE6 a₄)
    (linMat2 (LinearMap.fst K K K) 0 0 (LinearMap.snd K K K))
    ((linForm2 1 0 0 0).prod (linForm2 0 (-(a₄ * (3 : K)⁻¹)) (-(2 * a₄ * (3 : K)⁻¹)) 1))
    (fun ⟨_, _⟩ ↦ by ext <;> simp [linMat2])
    (prod_linForm2_zero _ _ _ _ _ _ _ _ _ _ _ _ (by ring) (by field_simp [h3]; ring))
    (prod_linForm2_zero _ _ _ _ _ _ _ _ _ _ _ _ (by ring) (by field_simp [h3]; ring))
    (fun X ↦ -(3 : K)⁻¹ * (X 0 1 + 2 * X 1 0)) (fun X ↦ -(3 : K)⁻¹ * (2 * X 0 1 + X 1 0))
    fun _ ↦ mat2_ext (by simp [linMat2]) (by simp [linMat2]; field_simp [h3]; ring)
      (by simp [linMat2]; field_simp [h3]; ring) (by simp [linMat2]; ring)

/-- $\dim_K \mathcal{B}^2(\mathcal{E}_6(a_4)) = 2$. -/
theorem finrank_coboundarySubmodule_matE6 (a₄ : K) :
    Module.finrank K (coboundarySubmodule (stdBasis (matE6 a₄))) = 2 :=
  split_finrank_coboundary (splitE6 a₄) (by simp) rfl

/-- $\dim_K \mathcal{H}^2(\mathcal{E}_6(a_4)) = 2$. -/
theorem finrank_secondCohomology_matE6 (a₄ : K) :
    Module.finrank K (SecondCohomology (stdBasis (matE6 a₄))) = 2 :=
  split_finrank_secondCohomology (splitE6 a₄) (by simp)

/-- Linear parameterization $K^2 \simeq_K \mathcal{H}^2(\mathcal{E}_6(a_4))$ (Appendix A). -/
noncomputable def secondCohomologyEquivE6 (a₄ : K) :
    (K × K) ≃ₗ[K] SecondCohomology (stdBasis (matE6 a₄)) :=
  splitSecondCohomologyEquiv (splitE6 a₄)

@[simp] theorem secondCohomologyEquivE6_apply (a₄ : K) (p : K × K) :
    secondCohomologyEquivE6 a₄ p = mkSecondCohomology (stdBasis (matE6 a₄))
      ((cocycleMatrixEquiv (stdBasis (matE6 a₄))).symm (mat2 p.1 0 0 p.2)) := by rfl

/-- Bijection $K^2 \simeq \mathrm{InfDef}(\mathcal{E}_6(a_4))/{\sim}$ (Table 2). -/
noncomputable def infDefQuotEquivE6 (a₄ : K) :
    (K × K) ≃ InfDefQuot (stdBasis (matE6 a₄)) (isNaturalBasis_stdBasis (matE6 a₄)) :=
  splitInfDefQuotEquiv (splitE6 a₄)

@[simp] theorem infDefQuotEquivE6_apply (a₄ : K) (p : K × K) : infDefQuotEquivE6 a₄ p =
    Quotient.mk (infDefSetoid _ _) (infDefOfMatrix (matE6 a₄) (mat2 p.1 0 0 p.2)) := by rfl

/-- Unique normal-form representative up to `InfDefEquiv` for $\mathcal{E}_6(a_4)$ (Table 2). -/
theorem existsUnique_infDefEquiv_matE6 (a₄ : K)
    (ν : InfinitesimalDeformation (stdBasis (matE6 a₄))) :
    ∃! p : K × K, InfDefEquiv ν (infDefOfMatrix (matE6 a₄) (mat2 p.1 0 0 p.2)) :=
  split_existsUnique_infDefEquiv (splitE6 a₄) ν

end CohomologyCharZero

section Theorem4_5

/-- **Theorem 4.5 (repaired for $\mu_{2,1}$ and $1 - a_2 a_3 \ne 0$, Table 2)**:
Every 2-dimensional complex evolution algebra $A$ falls into one of seven explicit isomorphism
classes (`mu2_1 ℂ` when $A^2 = 0$, or `matE1 ℂ`–`matE6 a₄` when $A^2 \ne 0$), each with its
explicit 2-coboundary submodule $\mathcal{B}^2$, dimensions of $\mathcal{B}^2$ and
$\mathcal{H}^2$, and unique normal-form representatives of $\mathrm{InfDef} / {\sim}$. -/
theorem theorem4_5_twoDim_cohomology {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (hA : IsEvolutionAlgebra ℂ A) (hfd : FiniteDimensional ℂ A) (hdim : Module.finrank ℂ A = 2) :
    (NonAssocAlgebra.squareSubmodule ℂ A = ⊥ ∧
      Nonempty (A ≃ₙₐ[ℂ] OfMatrix (mu2_1 ℂ)) ∧
      coboundaryMatrixSubmodule (stdBasis (mu2_1 ℂ)) = ⊥ ∧
      Module.finrank ℂ (coboundarySubmodule (stdBasis (mu2_1 ℂ))) = 0 ∧
      Module.finrank ℂ (SecondCohomology (stdBasis (mu2_1 ℂ))) = 4 ∧
      (∀ ν : InfinitesimalDeformation (stdBasis (mu2_1 ℂ)),
        ∃! p : ℂ × ℂ × ℂ × ℂ,
          InfDefEquiv ν (infDefOfMatrix (mu2_1 ℂ) (mat2 p.1 p.2.1 p.2.2.1 p.2.2.2)))) ∨
    (NonAssocAlgebra.squareSubmodule ℂ A ≠ ⊥ ∧
      ((Nonempty (A ≃ₙₐ[ℂ] OfMatrix (matE1 ℂ)) ∧
        coboundaryMatrixSubmodule (stdBasis (matE1 ℂ)) =
          Submodule.span ℂ {mat2 1 0 0 0, mat2 0 1 0 0} ∧
        Module.finrank ℂ (coboundarySubmodule (stdBasis (matE1 ℂ))) = 2 ∧
        Module.finrank ℂ (SecondCohomology (stdBasis (matE1 ℂ))) = 2 ∧
        (∀ ν : InfinitesimalDeformation (stdBasis (matE1 ℂ)),
          ∃! p : ℂ × ℂ, InfDefEquiv ν (infDefOfMatrix (matE1 ℂ) (mat2 0 0 p.1 p.2)))) ∨
      (Nonempty (A ≃ₙₐ[ℂ] OfMatrix (matE2 ℂ)) ∧
        coboundaryMatrixSubmodule (stdBasis (matE2 ℂ)) =
          Submodule.span ℂ {mat2 (-1) 0 1 0, mat2 0 1 0 1, mat2 0 0 (-2) 0} ∧
        Module.finrank ℂ (coboundarySubmodule (stdBasis (matE2 ℂ))) = 3 ∧
        Module.finrank ℂ (SecondCohomology (stdBasis (matE2 ℂ))) = 1 ∧
        (∀ ν : InfinitesimalDeformation (stdBasis (matE2 ℂ)),
          ∃! α : ℂ, InfDefEquiv ν (infDefOfMatrix (matE2 ℂ) (mat2 0 0 0 α)))) ∨
      (Nonempty (A ≃ₙₐ[ℂ] OfMatrix (matE3 ℂ)) ∧
        coboundaryMatrixSubmodule (stdBasis (matE3 ℂ)) =
          Submodule.span ℂ {mat2 1 1 (-1) (-1), mat2 0 1 2 1} ∧
        Module.finrank ℂ (coboundarySubmodule (stdBasis (matE3 ℂ))) = 2 ∧
        Module.finrank ℂ (SecondCohomology (stdBasis (matE3 ℂ))) = 2 ∧
        (∀ ν : InfinitesimalDeformation (stdBasis (matE3 ℂ)),
          ∃! p : ℂ × ℂ, InfDefEquiv ν (infDefOfMatrix (matE3 ℂ) (mat2 0 0 p.1 p.2)))) ∨
      (Nonempty (A ≃ₙₐ[ℂ] OfMatrix (matE4 ℂ)) ∧
        coboundaryMatrixSubmodule (stdBasis (matE4 ℂ)) = Submodule.span ℂ {mat2 0 1 0 0} ∧
        Module.finrank ℂ (coboundarySubmodule (stdBasis (matE4 ℂ))) = 1 ∧
        Module.finrank ℂ (SecondCohomology (stdBasis (matE4 ℂ))) = 3 ∧
        (∀ ν : InfinitesimalDeformation (stdBasis (matE4 ℂ)),
          ∃! p : ℂ × ℂ × ℂ,
            InfDefEquiv ν (infDefOfMatrix (matE4 ℂ) (mat2 p.1 0 p.2.1 p.2.2)))) ∨
      (∃ a₂ a₃ : ℂ, 1 - a₂ * a₃ ≠ 0 ∧ Nonempty (A ≃ₙₐ[ℂ] OfMatrix (matE5 a₂ a₃)) ∧
        coboundaryMatrixSubmodule (stdBasis (matE5 a₂ a₃)) =
          Submodule.span ℂ {mat2 (-1) (-2 * a₂) a₃ 0, mat2 0 a₂ (-2 * a₃) (-1)} ∧
        Module.finrank ℂ (coboundarySubmodule (stdBasis (matE5 a₂ a₃))) = 2 ∧
        Module.finrank ℂ (SecondCohomology (stdBasis (matE5 a₂ a₃))) = 2 ∧
        ((a₂ ≠ 0 ∧ ∀ ν : InfinitesimalDeformation (stdBasis (matE5 a₂ a₃)),
            ∃! p : ℂ × ℂ,
              InfDefEquiv ν (infDefOfMatrix (matE5 a₂ a₃) (mat2 0 0 p.1 p.2))) ∨
          (a₂ = 0 ∧ a₃ = 0 ∧ ∀ ν : InfinitesimalDeformation (stdBasis (matE5 a₂ a₃)),
            ∃! p : ℂ × ℂ,
              InfDefEquiv ν (infDefOfMatrix (matE5 a₂ a₃) (mat2 0 p.1 p.2 0))) ∨
          (a₂ = 0 ∧ a₃ ≠ 0 ∧ ∀ ν : InfinitesimalDeformation (stdBasis (matE5 a₂ a₃)),
            ∃! p : ℂ × ℂ,
              InfDefEquiv ν (infDefOfMatrix (matE5 a₂ a₃) (mat2 0 p.1 0 p.2))))) ∨
      (∃ a₄ : ℂ, Nonempty (A ≃ₙₐ[ℂ] OfMatrix (matE6 a₄)) ∧
        coboundaryMatrixSubmodule (stdBasis (matE6 a₄)) =
          Submodule.span ℂ {mat2 0 1 (-2) (-a₄), mat2 0 (-2) 1 0} ∧
        Module.finrank ℂ (coboundarySubmodule (stdBasis (matE6 a₄))) = 2 ∧
        Module.finrank ℂ (SecondCohomology (stdBasis (matE6 a₄))) = 2 ∧
        (∀ ν : InfinitesimalDeformation (stdBasis (matE6 a₄)),
          ∃! p : ℂ × ℂ,
            InfDefEquiv ν (infDefOfMatrix (matE6 a₄) (mat2 p.1 0 0 p.2)))))) := by
  rcases twoDim_complex_classification hA hfd hdim with
    ⟨hbot, hiso⟩ | ⟨hne, h1 | h2 | h3 | h4 | ⟨a₂, a₃, ha, hiso⟩ | ⟨a₄, hiso⟩⟩
  · exact Or.inl ⟨hbot, hiso, coboundaryMatrixSubmodule_mu2_1, finrank_coboundarySubmodule_mu2_1,
      finrank_secondCohomology_mu2_1, existsUnique_infDefEquiv_mu2_1⟩
  · exact Or.inr ⟨hne, Or.inl ⟨h1, coboundaryMatrixSubmodule_matE1,
      finrank_coboundarySubmodule_matE1, finrank_secondCohomology_matE1,
      existsUnique_infDefEquiv_matE1⟩⟩
  · exact Or.inr ⟨hne, Or.inr (Or.inl ⟨h2, coboundaryMatrixSubmodule_matE2,
      finrank_coboundarySubmodule_matE2, finrank_secondCohomology_matE2,
      existsUnique_infDefEquiv_matE2⟩)⟩
  · exact Or.inr ⟨hne, Or.inr (Or.inr (Or.inl ⟨h3, coboundaryMatrixSubmodule_matE3,
      finrank_coboundarySubmodule_matE3, finrank_secondCohomology_matE3,
      existsUnique_infDefEquiv_matE3⟩))⟩
  · exact Or.inr ⟨hne, Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, coboundaryMatrixSubmodule_matE4,
      finrank_coboundarySubmodule_matE4, finrank_secondCohomology_matE4,
      existsUnique_infDefEquiv_matE4⟩)))⟩
  · refine Or.inr ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a₂, a₃, ha, hiso,
      coboundaryMatrixSubmodule_matE5 ha, finrank_coboundarySubmodule_matE5 ha,
      finrank_secondCohomology_matE5 ha, ?_⟩))))⟩
    by_cases ha₂ : a₂ = 0
    · by_cases ha₃ : a₃ = 0
      · exact Or.inr (Or.inl ⟨ha₂, ha₃, existsUnique_infDefEquiv_matE5_case2 ha₂ ha₃⟩)
      · exact Or.inr (Or.inr ⟨ha₂, ha₃, existsUnique_infDefEquiv_matE5_case3 ha₂ ha₃⟩)
    · exact Or.inl ⟨ha₂, existsUnique_infDefEquiv_matE5_case1 ha ha₂⟩
  · exact Or.inr ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a₄, hiso,
      coboundaryMatrixSubmodule_matE6 a₄, finrank_coboundarySubmodule_matE6 a₄,
      finrank_secondCohomology_matE6 a₄, existsUnique_infDefEquiv_matE6 a₄⟩))))⟩

end Theorem4_5

end Papers.arxiv_2512_07002
