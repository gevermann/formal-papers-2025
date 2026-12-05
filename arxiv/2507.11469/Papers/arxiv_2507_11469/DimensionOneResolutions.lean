module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Harman, "The permutation dimension of
   the Klein 4-group", arXiv:2507.11469, https://arxiv.org/abs/2507.11469, DOI:
   https://doi.org/10.1007/s10468-026-10424-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11469.Duality
public import Papers.arxiv_2507_11469.PermutationDimZero
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Self-Duality of Permutation Modules and Dimension-One Resolutions

Formalization of Recollection 2.3(iii) (self-duality of `p`-permutation `k[V₄]`-modules) and
Theorem 3.1 (`\label{thm:dim1}`, Section 3.A: all 8 dimension-1 resolutions and forward `ppdim = 1`
proofs) of Henry Harman, *"The permutation dimension of the Klein 4-group"* (`arXiv:2507.11469`).
All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`. Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open Polynomial
open scoped MonoidAlgebra

section PolyHelpers

variable (k : Type*) [Field k]

private lemma poly_X_add_one_monic : (Polynomial.X + 1 : k[X]).Monic := by
  rw [← Polynomial.C_1]; exact Polynomial.monic_X_add_C 1

private lemma poly_X_add_one_natDegree : (Polynomial.X + 1 : k[X]).natDegree = 1 := by
  rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_add_C 1

private lemma poly_X_add_one_irreducible : Irreducible (Polynomial.X + 1 : k[X]) := by
  rw [← Polynomial.C_1]; exact Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C 1)

private lemma poly_X_add_one_sq [CharP k 2] :
    (Polynomial.X + 1 : k[X]) ^ 2 = Polynomial.X ^ 2 + 1 := by
  have h2 : (2 : k[X]) = 0 := by
    rw [← one_add_one_eq_two, ← C_1, ← map_add, CharTwo.add_self_eq_zero, map_zero]
  calc (Polynomial.X + 1 : k[X]) ^ 2 = Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by ring
    _ = Polynomial.X ^ 2 + 1 := by rw [h2, zero_mul, add_zero]

private lemma poly_X_add_one_sq_natDegree [CharP k 2] :
    ((Polynomial.X + 1 : k[X]) ^ 2).natDegree = 2 := by
  rw [poly_X_add_one_sq, ← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]

end PolyHelpers

section RecollectionDualPerm

private lemma isDimZeroIndec_dualEquivSelf {k G N : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (hN : IsDimZeroIndec k hσ hτ hστ N) :
    Nonempty (DualMod k G N ≃ₗ[k[G]] N) := by
  rcases hN with h | h | h | h | h <;> obtain ⟨e⟩ := h
  · obtain ⟨eD⟩ := dualMod_trivialMod k G; exact ⟨(dualMapEquiv e.symm).trans (eD.trans e.symm)⟩
  · obtain ⟨eD⟩ := dualMod_ePolyMod k hσ hτ hστ Polynomial.monic_X (n := 1) (by simp)
    exact ⟨(dualMapEquiv e.symm).trans (eD.trans e.symm)⟩
  · obtain ⟨eD⟩ := dualMod_ePolyMod k hσ hτ hστ (poly_X_add_one_monic k)
      (by rw [pow_one, poly_X_add_one_natDegree]; exact zero_lt_one)
    exact ⟨(dualMapEquiv e.symm).trans (eD.trans e.symm)⟩
  · obtain ⟨eD⟩ := dualMod_eInfMod k hσ hτ hστ 1
    exact ⟨(dualMapEquiv e.symm).trans (eD.trans e.symm)⟩
  · obtain ⟨eD⟩ := dualMod_regMod k G; exact ⟨(dualMapEquiv e.symm).trans (eD.trans e.symm)⟩

/-- **Recollection 2.3(iii)**: Any `p`-permutation `k[V₄]`-module in characteristic `2` is
self-dual. -/
theorem isPermModule_dualEquivSelf {k G M : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (hM : IsPermModule k G M) : Nonempty (DualMod k G M ≃ₗ[k[G]] M) := by
  obtain ⟨σ, τ, hσ, hτ, hστ⟩ := klein_exists_gens (G := G)
  have : FiniteDimensional k M := hM.finiteDimensional
  obtain ⟨n, N, _, _, _, _, hN, ⟨eDS⟩⟩ := (isPermModule_iff_directSum_dim0 k hσ hτ hστ).mp hM
  let ePi : M ≃ₗ[k[G]] (∀ i : Fin n, N i) :=
    eDS.trans (DirectSum.linearEquivFunOnFintype k[G] (Fin n) N)
  let eSelf : ∀ i : Fin n, DualMod k G (N i) ≃ₗ[k[G]] N i := fun i ↦
    Classical.choice (isDimZeroIndec_dualEquivSelf (hN i))
  exact ⟨(dualMapEquiv ePi.symm).trans ((dualMod_pi k G N).trans
    ((LinearEquiv.piCongrRight eSelf).trans ePi.symm))⟩

end RecollectionDualPerm

/-- An indecomposable `k[V₄]`-module outside `IsDimZeroIndec` is not `p`-permutation. -/
theorem not_isPermModule_of_not_isDimZeroIndec {k G M : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (hInd : TauCeti.IsIndecomposableModule k[G] M)
    (hNot : ¬ IsDimZeroIndec k hσ hτ hστ M) : ¬ IsPermModule k G M :=
  fun hPerm ↦ hNot ((dim0_classification k hσ hτ hστ).mp ⟨hPerm, hInd⟩)

/-- A composable pair `(ι, φ)` of `k[G]`-linear maps between finite-dimensional modules is short
exact if `ι` is injective, `φ` is surjective, `φ ∘ ι = 0`, and `dim K + dim M = dim P`. -/
theorem exact_of_inj_comp_finrank {k G K P M : Type*} [Field k] [Group G]
    [AddCommGroup K] [Module k K] [Module k[G] K] [IsScalarTower k k[G] K]
    [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [FiniteDimensional k P] {ι : K →ₗ[k[G]] P} {φ : P →ₗ[k[G]] M}
    (hι : Function.Injective ι) (hφ : Function.Surjective φ) (hcomp : φ.comp ι = 0)
    (hdim : Module.finrank k K + Module.finrank k M = Module.finrank k P) :
    Function.Exact ι φ := by
  let ιk := ι.restrictScalars k; let φk := φ.restrictScalars k
  have hle : LinearMap.range ιk ≤ LinearMap.ker φk := fun _ ⟨x, hx⟩ ↦
    LinearMap.mem_ker.mpr (hx ▸ LinearMap.congr_fun hcomp x)
  have hrι := LinearMap.finrank_range_of_inj (f := ιk) hι
  have hrφ : Module.finrank k (LinearMap.range φk) = Module.finrank k M := by
    rw [(LinearMap.range_eq_top (f := φk)).mpr hφ, finrank_top]
  have hrn := LinearMap.finrank_range_add_finrank_ker φk
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  intro p; change φk p = 0 ↔ p ∈ Set.range ιk; rw [← LinearMap.mem_ker (f := φk), ← heq]; rfl

private lemma ppdim_one_of_ses {k G K P M : Type*} [Field k] [Group G]
    [AddCommGroup K] [Module k K] [Module k[G] K] [IsScalarTower k k[G] K]
    [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    {ι : K →ₗ[k[G]] P} {φ : P →ₗ[k[G]] M}
    (hses : Function.Injective ι ∧ Function.Exact ι φ ∧ Function.Surjective φ)
    (hK : IsPermModule k G K) (hP : IsPermModule k G P) (hM : ¬ IsPermModule k G M) :
    ppdim k G M = 1 := ppdim_eq_one_of_shortExact hses.1 hses.2.1 hses.2.2 hK hP hM

section EPolyActionHelpers

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

lemma eMod_X_bGen_u_2_zero (h0 : 0 < ((Polynomial.X : k[X]) ^ 2).natDegree)
    (h1 : 1 < ((Polynomial.X : k[X]) ^ 2).natDegree) :
    bGen k τ • ePolyU k hσ hτ hστ ⟨0, h0⟩ = ePolyV k hσ hτ hστ ⟨1, h1⟩ :=
  ePolyMod_bGen_u_lt k hσ hτ hστ (i := ⟨0, h0⟩) h1

lemma eMod_X_bGen_u_2_one (h1 : 1 < ((Polynomial.X : k[X]) ^ 2).natDegree) :
    bGen k τ • ePolyU k hσ hτ hστ ⟨1, h1⟩ = 0 := by
  have hdeg : ((Polynomial.X : k[X]) ^ 2).natDegree = 2 := by simp
  have h := ePolyMod_bGen_u_last k hσ hτ hστ Polynomial.monic_X (n := 2) (by omega)
  have hidx : (⟨((Polynomial.X : k[X]) ^ 2).natDegree - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :
      Fin ((Polynomial.X : k[X]) ^ 2).natDegree) = ⟨1, h1⟩ := Fin.ext (by simp [hdeg])
  rw [← hidx, h]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases (by have := i.isLt; omega : i.val = 0 ∨ i.val = 1) with h' | h' <;> simp [h']

lemma eMod_X_add_one_bGen_u_2_zero (h0 : 0 < ((Polynomial.X + 1 : k[X]) ^ 2).natDegree)
    (h1 : 1 < ((Polynomial.X + 1 : k[X]) ^ 2).natDegree) :
    bGen k τ • ePolyU k hσ hτ hστ ⟨0, h0⟩ = ePolyV k hσ hτ hστ ⟨1, h1⟩ :=
  ePolyMod_bGen_u_lt k hσ hτ hστ (i := ⟨0, h0⟩) h1

lemma eMod_X_add_one_bGen_u_2_one (h0 : 0 < ((Polynomial.X + 1 : k[X]) ^ 2).natDegree)
    (h1 : 1 < ((Polynomial.X + 1 : k[X]) ^ 2).natDegree) :
    bGen k τ • ePolyU k hσ hτ hστ ⟨1, h1⟩ = ePolyV k hσ hτ hστ ⟨0, h0⟩ := by
  have hdeg : ((Polynomial.X + 1 : k[X]) ^ 2).natDegree = 2 := poly_X_add_one_sq_natDegree k
  have h := ePolyMod_bGen_u_last k hσ hτ hστ (poly_X_add_one_monic k) (n := 2) (by omega)
  have hidx : (⟨((Polynomial.X + 1 : k[X]) ^ 2).natDegree - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :
      Fin ((Polynomial.X + 1 : k[X]) ^ 2).natDegree) = ⟨1, h1⟩ := Fin.ext (by simp [hdeg])
  rw [← hidx, h, Finset.sum_eq_single ⟨0, h0⟩]
  · simp [poly_X_add_one_sq]
  · intro i _ hne
    have hi : i.val = 1 := by have := i.isLt; have : i.val ≠ 0 := fun hz ↦ hne (Fin.ext hz); omega
    simp [poly_X_add_one_sq, hi, Polynomial.coeff_one]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end EPolyActionHelpers

section ProductAndBasisHelpers

/-- Coproduct of three `R`-linear maps out of `A × B × C`. -/
def coprod3 {R A B C M : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C] [AddCommMonoid M] [Module R M]
    (f : A →ₗ[R] M) (g : B →ₗ[R] M) (h : C →ₗ[R] M) : A × B × C →ₗ[R] M :=
  f.coprod (g.coprod h)

@[simp]
lemma coprod3_apply {R A B C M : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C] [AddCommMonoid M] [Module R M]
    (f : A →ₗ[R] M) (g : B →ₗ[R] M) (h : C →ₗ[R] M) (p : A × B × C) :
    coprod3 f g h p = f p.1 + (g p.2.1 + h p.2.2) := rfl

/-- Construct `(Fin n → RegMod k G) →ₗ[k[G]] M` from images `m i` of the standard generators. -/
noncomputable def homFromPiReg {k G M : Type*} [Field k] [Group G] [AddCommGroup M]
    [Module k[G] M] {n : ℕ} (m : Fin n → M) : (Fin n → RegMod k G) →ₗ[k[G]] M :=
  ∑ i : Fin n, (homFromReg k (m i)).comp (LinearMap.proj i)

lemma homFromPiReg_apply {k G M : Type*} [Field k] [Group G] [AddCommGroup M]
    [Module k[G] M] {n : ℕ} (m : Fin n → M) (w : Fin n → RegMod k G) :
    homFromPiReg m w = ∑ i : Fin n, w i • m i := by simp [homFromPiReg]

@[simp]
lemma homFromPiReg_single {k G M : Type*} [Field k] [Group G] [AddCommGroup M]
    [Module k[G] M] {n : ℕ} (m : Fin n → M) (i : Fin n) (r : RegMod k G) :
    homFromPiReg m (Pi.single i r) = r • m i := by
  rw [homFromPiReg_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji; rw [Pi.single_eq_of_ne hji, zero_smul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma coprod_comp_eq_zero {R A B P M : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [AddCommMonoid P] [Module R P] [AddCommMonoid M] [Module R M]
    {f : A →ₗ[R] P} {g : B →ₗ[R] P} {φ : P →ₗ[R] M}
    (hf : φ.comp f = 0) (hg : φ.comp g = 0) : φ.comp (f.coprod g) = 0 :=
  LinearMap.ext fun ⟨a, b⟩ ↦ by
    change φ (f a + g b) = 0
    rw [map_add, show φ (f a) = 0 from LinearMap.congr_fun hf a,
      show φ (g b) = 0 from LinearMap.congr_fun hg b, add_zero]

private lemma aGen_mul_abSum {k G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    (σ τ : G) : aGen k σ * (aGen k σ + bGen k τ) = aGen k σ * bGen k τ := by
  rw [mul_add, aGen_sq, zero_add]

private lemma klein_smul_eq_zero_iff {k G : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) {c₁ c₂ c₃ : k} :
    c₁ • aGen k σ + c₂ • bGen k τ + c₃ • (aGen k σ * bGen k τ) = 0 ↔
      c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by simp [h1, h2, h3]⟩
  let B := kleinBasis k hσ hτ hστ
  have hsum : (∑ i : Fin 4, (![0, c₁, c₂, c₃] i) • B i) = 0 := by
    rw [Fin.sum_univ_four]; simpa [B, kleinBasis_apply, add_assoc] using h
  have hlin := Fintype.linearIndependent_iff.mp B.linearIndependent ![0, c₁, c₂, c₃] hsum
  exact ⟨hlin 1, hlin 2, hlin 3⟩

private lemma eMod_degOne_decomp {k G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    {f : k[X]} (hf : f.Monic) (hdeg : f.natDegree = 1) (x : EMod k hσ hτ hστ f) :
    let h0 : 0 < (f ^ 1).natDegree := by rw [pow_one, hdeg]; exact zero_lt_one
    ∃ c₀ c₁ : k, x = c₀ • ePolyU k hσ hτ hστ ⟨0, h0⟩ + c₁ • ePolyV k hσ hτ hστ ⟨0, h0⟩ := by
  intro h0; have hdeg1 : (f ^ 1).natDegree = 1 := by rw [pow_one, hdeg]
  let B := ePolyBasis k hσ hτ hστ hf 1
  have hsum : ∀ g : Fin (f ^ 1).natDegree → EMod k hσ hτ hστ f, (∑ i, g i) = g ⟨0, h0⟩ :=
    fun g ↦ Finset.sum_eq_single ⟨0, h0⟩
      (fun i _ hi ↦ absurd (Fin.ext (by have := i.isLt; omega)) hi) (by simp)
  refine ⟨B.repr x (Sum.inl ⟨0, h0⟩), B.repr x (Sum.inr ⟨0, h0⟩), ?_⟩
  conv_lhs => rw [← B.sum_repr x]
  rw [Fintype.sum_sum_type, hsum, hsum]
  dsimp only [B]; rw [ePolyBasis_inl, ePolyBasis_inr]

private lemma eInfMod_one_decomp {k G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ} (x : EInfMod k hσ hτ hστ 1) :
    ∃ c₀ c₁ : k, x = c₀ • eInfU k hσ hτ hστ 0 + c₁ • eInfV k hσ hτ hστ 0 := by
  let B := eInfBasis k hσ hτ hστ 1
  refine ⟨B.repr x (Sum.inl 0), B.repr x (Sum.inr 0), ?_⟩
  conv_lhs => rw [← B.sum_repr x]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
  dsimp only [B]; rw [eInfBasis_inl, eInfBasis_inr]

private lemma injective_of_trivial_map {k G P : Type*} [Field k] [Group G] [AddCommGroup P]
    [Module k P] [Module k[G] P] [IsScalarTower k k[G] P] {f : TrivialMod k G →ₗ[k[G]] P}
    (hf : f ((trivialModEquiv k G).symm 1) ≠ 0) : Function.Injective f :=
  (injective_iff_map_eq_zero f).mpr fun x hx ↦ by
    have hfx : f x = (trivialModEquiv k G x) • f ((trivialModEquiv k G).symm 1) := by
      rw [← LinearMap.map_smul_of_tower]
      exact congrArg f ((trivialModEquiv k G).injective (by simp))
    rw [hx] at hfx
    rcases smul_eq_zero.mp hfx.symm with hc | h0
    · exact (trivialModEquiv k G).injective (hc.trans (map_zero _).symm)
    · exact absurd h0 hf

private lemma surjective_of_basis_mem_range {k G P M ι : Type*} [Field k] [Group G] [Finite ι]
    [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (φ : P →ₗ[k[G]] M) (B : Module.Basis ι k M) (h : ∀ i, ∃ p : P, φ p = B i) :
    Function.Surjective φ := fun m ↦ by
  let _ := Fintype.ofFinite ι; rw [← B.sum_repr m]
  exact Submodule.sum_mem (LinearMap.range (φ.restrictScalars k)) fun i _ ↦ by
    obtain ⟨p, hp⟩ := h i
    exact ⟨(B.repr m i) • p, by
      rw [LinearMap.restrictScalars_apply, LinearMap.map_smul_of_tower, hp]⟩

private lemma charTwo_cancel3 {k M : Type*} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
    (a b c : M) : a + ((a + b + c) + c) = b := by
  rw [show a + ((a + b + c) + c) = (a + a) + b + (c + c) by abel,
    charTwo_add_self_smul k, charTwo_add_self_smul k, zero_add, add_zero]

private lemma charTwo_cancel2 {k M : Type*} [Field k] [CharP k 2] [AddCommGroup M] [Module k M]
    (a b : M) : a + ((a + b) + b) = 0 := by simpa using charTwo_cancel3 (k := k) a 0 b

private lemma fd_trivial (k G : Type*) [Field k] [Group G] : FiniteDimensional k (TrivialMod k G) :=
  Module.Finite.equiv (trivialModEquiv k G).symm

private lemma fd_reg (k G : Type*) [Field k] [CharP k 2] [Group G] [IsKleinFour G] :
    FiniteDimensional k (RegMod k G) := by
  obtain ⟨_, _, hσ, hτ, hστ⟩ := klein_exists_gens (G := G)
  exact Module.Finite.of_basis (kleinBasis k hσ hτ hστ)

private lemma finrank_fin3_reg (k G : Type*) [Field k] [CharP k 2] [Group G] [IsKleinFour G] :
    Module.finrank k (Fin 3 → RegMod k G) = 12 := by
  let _ := fd_reg k G; rw [Module.finrank_pi_fintype k, regMod_finrank]; simp

section KleinActionAndFdHelpers

variable {k G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}

private lemma wMod_b0 {n : ℕ} :
    bGen k τ • wU k hσ hτ hστ (0 : Fin (n + 2)) = wV k hσ hτ hστ 0 :=
  wMod_bGen_u_castSucc k hσ hτ hστ (0 : Fin (n + 1))
private lemma wMod_a1 {n : ℕ} :
    aGen k σ • wU k hσ hτ hστ (1 : Fin (n + 2)) = wV k hσ hτ hστ 0 :=
  wMod_aGen_u_succ k hσ hτ hστ (0 : Fin (n + 1))
private lemma wMod2_b1 : bGen k τ • wU k hσ hτ hστ (1 : Fin 3) = wV k hσ hτ hστ 1 :=
  wMod_bGen_u_castSucc k hσ hτ hστ (1 : Fin 2)
private lemma wMod2_a2 : aGen k σ • wU k hσ hτ hστ (2 : Fin 3) = wV k hσ hτ hστ 1 :=
  wMod_aGen_u_succ k hσ hτ hστ (1 : Fin 2)

end KleinActionAndFdHelpers

section NonPermutationHelpers

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

private lemma fd_mMod (n : ℕ) : FiniteDimensional k (MMod k hσ hτ hστ n) :=
  Module.Finite.of_basis (mBasis k hσ hτ hστ n)
private lemma fd_wMod (n : ℕ) : FiniteDimensional k (WMod k hσ hτ hστ n) :=
  Module.Finite.of_basis (wBasis k hσ hτ hστ n)
private lemma fd_ePoly {f : k[X]} (hf : f.Monic) (n : ℕ) :
    FiniteDimensional k (EPolyMod k hσ hτ hστ f n) :=
  Module.Finite.of_basis (ePolyBasis k hσ hτ hστ hf n)
private lemma fd_eInf (n : ℕ) : FiniteDimensional k (EInfMod k hσ hτ hστ n) :=
  Module.Finite.of_basis (eInfBasis k hσ hτ hστ n)

theorem not_isDimZeroIndec_mMod {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsDimZeroIndec k hσ hτ hστ (MMod k hσ hτ hστ n) := by
  rintro (h | h | h | h | h) <;> obtain ⟨e⟩ := h
  exacts [trivialMod_not_equiv_mMod k hσ hτ hστ hn ⟨e.symm⟩,
    mMod_not_equiv_ePolyMod k hσ hτ hστ Polynomial.monic_X n 1 ⟨e⟩,
    mMod_not_equiv_ePolyMod k hσ hτ hστ (poly_X_add_one_monic k) n 1 ⟨e⟩,
    mMod_not_equiv_eInfMod k hσ hτ hστ n 1 ⟨e⟩,
    regMod_not_equiv_mMod k hσ hτ hστ n ⟨e.symm⟩]

theorem not_isDimZeroIndec_wMod {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsDimZeroIndec k hσ hτ hστ (WMod k hσ hτ hστ n) := by
  rintro (h | h | h | h | h) <;> obtain ⟨e⟩ := h
  exacts [trivialMod_not_equiv_wMod k hσ hτ hστ hn ⟨e.symm⟩,
    wMod_not_equiv_ePolyMod k hσ hτ hστ Polynomial.monic_X n 1 ⟨e⟩,
    wMod_not_equiv_ePolyMod k hσ hτ hστ (poly_X_add_one_monic k) n 1 ⟨e⟩,
    wMod_not_equiv_eInfMod k hσ hτ hστ n 1 ⟨e⟩,
    regMod_not_equiv_wMod k hσ hτ hστ n ⟨e.symm⟩]

theorem not_isDimZeroIndec_ePolyMod_two {f : k[X]} (hf : f.Monic) (hfi : Irreducible f) :
    ¬ IsDimZeroIndec k hσ hτ hστ (EPolyMod k hσ hτ hστ f 2) := by
  rintro (h | h | h | h | h) <;> obtain ⟨e⟩ := h
  exacts [trivialMod_not_equiv_ePolyMod k hσ hτ hστ hf 2 ⟨e.symm⟩,
    ePolyMod_not_equiv_ePolyMod_of_ne k hσ hτ hστ hf hfi (by omega)
      Polynomial.monic_X Polynomial.irreducible_X le_rfl (by simp) ⟨e⟩,
    ePolyMod_not_equiv_ePolyMod_of_ne k hσ hτ hστ hf hfi (by omega)
      (poly_X_add_one_monic k) (poly_X_add_one_irreducible k) le_rfl (by simp) ⟨e⟩,
    eInfMod_not_equiv_ePolyMod k hσ hτ hστ le_rfl f 2 ⟨e.symm⟩,
    regMod_not_equiv_ePolyMod k hσ hτ hστ f 2 ⟨e.symm⟩]

theorem not_isDimZeroIndec_eInfMod_two : ¬ IsDimZeroIndec k hσ hτ hστ (EInfMod k hσ hτ hστ 2) := by
  rintro (h | h | h | h | h) <;> obtain ⟨e⟩ := h
  exacts [trivialMod_not_equiv_eInfMod k hσ hτ hστ 2 ⟨e.symm⟩,
    eInfMod_not_equiv_ePolyMod k hσ hτ hστ (by omega) Polynomial.X 1 ⟨e⟩,
    eInfMod_not_equiv_ePolyMod k hσ hτ hστ (by omega) (Polynomial.X + 1) 1 ⟨e⟩,
    eInfMod_not_equiv_eInfMod_of_ne k hσ hτ hστ (by omega : 2 ≠ 1) ⟨e⟩,
    regMod_not_equiv_eInfMod k hσ hτ hστ 2 ⟨e.symm⟩]

theorem not_isPermModule_mMod {n : ℕ} (hn : 1 ≤ n) : ¬ IsPermModule k G (MMod k hσ hτ hστ n) :=
  not_isPermModule_of_not_isDimZeroIndec (mMod_indecomposable k hσ hτ hστ hn)
    (not_isDimZeroIndec_mMod k hσ hτ hστ hn)

theorem not_isPermModule_wMod {n : ℕ} (hn : 1 ≤ n) : ¬ IsPermModule k G (WMod k hσ hτ hστ n) :=
  not_isPermModule_of_not_isDimZeroIndec (wMod_indecomposable k hσ hτ hστ hn)
    (not_isDimZeroIndec_wMod k hσ hτ hστ hn)

theorem not_isPermModule_ePolyMod_two {f : k[X]} (hf : f.Monic) (hfi : Irreducible f) :
    ¬ IsPermModule k G (EPolyMod k hσ hτ hστ f 2) :=
  not_isPermModule_of_not_isDimZeroIndec (ePolyMod_indecomposable k hσ hτ hστ hfi (by omega))
    (not_isDimZeroIndec_ePolyMod_two k hσ hτ hστ hf hfi)

theorem not_isPermModule_eInfMod_two : ¬ IsPermModule k G (EInfMod k hσ hτ hστ 2) :=
  not_isPermModule_of_not_isDimZeroIndec (eInfMod_indecomposable k hσ hτ hστ (by omega))
    (not_isDimZeroIndec_eInfMod_two k hσ hτ hστ)

end NonPermutationHelpers

end ProductAndBasisHelpers

section DimensionOneResolutions

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

/-! ### (i) `M₃`: `0 → k → kV₄ → M₃ → 0` -/

/-- Inclusion `k → kV₄` sending `θ ↦ z = ab`. -/
noncomputable def mModOneIncl : TrivialMod k G →ₗ[k[G]] RegMod k G :=
  homFromTrivial k hσ hτ hστ (aGen k σ * bGen k τ)
    (by rw [smul_eq_mul, ← mul_assoc, aGen_sq, zero_mul])
    (by rw [smul_eq_mul, ← mul_assoc, ← aGen_mul_bGen_comm, mul_assoc, bGen_sq, mul_zero])

/-- Surjection `kV₄ → M₃` sending `w = 1 ↦ u₁`. -/
noncomputable def mModOneProj : RegMod k G →ₗ[k[G]] MMod k hσ hτ hστ 1 :=
  homFromReg k (mU k hσ hτ hστ 0)

theorem mModOne_shortExact :
    Function.Injective (mModOneIncl k hσ hτ hστ) ∧
    Function.Exact (mModOneIncl k hσ hτ hστ) (mModOneProj k hσ hτ hστ) ∧
    Function.Surjective (mModOneProj k hσ hτ hστ) := by
  let _ := fd_trivial k G; let _ := fd_reg k G; let _ := fd_mMod k hσ hτ hστ 1
  have hinj : Function.Injective (mModOneIncl k hσ hτ hστ) :=
    injective_of_trivial_map (by simp [mModOneIncl, aGen_mul_bGen_ne_zero k hσ hτ hστ])
  have hsurj : Function.Surjective (mModOneProj k hσ hτ hστ) :=
    surjective_of_basis_mem_range _ (mBasis k hσ hτ hστ 1) fun
      | Sum.inl 0 => ⟨1, by simp [mModOneProj]⟩
      | Sum.inr 0 => ⟨aGen k σ, by simp [mModOneProj]⟩
      | Sum.inr 1 => ⟨bGen k τ, by simp [mModOneProj]⟩
  refine ⟨hinj, exact_of_inj_comp_finrank hinj hsurj ?_ ?_, hsurj⟩
  · apply homFromTrivial_ext; simp [mModOneProj, mModOneIncl, mMod_ab_eq_zero]
  · rw [trivialMod_finrank, mMod_finrank, regMod_finrank]

/-- `ppdim(M₃) = 1` (Theorem 3.1(i)). -/
theorem ppdim_mMod_one : ppdim k G (MMod k hσ hτ hστ 1) = 1 :=
  let _ := IsKleinFour.instFinite (G := G)
  ppdim_one_of_ses (mModOne_shortExact k hσ hτ hστ) isPermModule_trivial isPermModule_regular
    (not_isPermModule_mMod k hσ hτ hστ le_rfl)

/-! ### (ii) `M₅`: `0 → E_t ⊕ E_∞ → kV₄ ⊕ k ⊕ kV₄ → M₅ → 0` -/

/-- Inclusion `E_t × E_∞ → kV₄ × k × kV₄` sending `w_t ↦ y₁ + θ` and `w_∞ ↦ θ + x₂`. -/
noncomputable def mModTwoIncl :
    (EMod k hσ hτ hστ Polynomial.X × EInfMod k hσ hτ hστ 1) →ₗ[k[G]]
      (RegMod k G × TrivialMod k G × RegMod k G) :=
  let θ : TrivialMod k G := (trivialModEquiv k G).symm 1
  (homFromEt k hσ hτ hστ (bGen k τ, θ, 0) (by ext <;> simp [smul_eq_mul, bGen_sq, θ])).coprod
    (homFromEInf k hσ hτ hστ (0, θ, aGen k σ) (by ext <;> simp [smul_eq_mul, aGen_sq, θ]))

/-- Surjection `kV₄ × k × kV₄ → M₅` sending `(w₁, θ, w₂) ↦ w₁•u₁ + θ•v₁ + w₂•u₂`. -/
noncomputable def mModTwoProj :
    (RegMod k G × TrivialMod k G × RegMod k G) →ₗ[k[G]] MMod k hσ hτ hστ 2 :=
  coprod3 (homFromReg k (mU k hσ hτ hστ 0)) (homFromTrivial k hσ hτ hστ (mV k hσ hτ hστ 1)
    (mMod_aGen_v k hσ hτ hστ 1) (mMod_bGen_v k hσ hτ hστ 1)) (homFromReg k (mU k hσ hτ hστ 1))

theorem mModTwo_shortExact :
    Function.Injective (mModTwoIncl k hσ hτ hστ) ∧
    Function.Exact (mModTwoIncl k hσ hτ hστ) (mModTwoProj k hσ hτ hστ) ∧
    Function.Surjective (mModTwoProj k hσ hτ hστ) := by
  let _ := fd_trivial k G; let _ := fd_reg k G; let _ := fd_mMod k hσ hτ hστ 2
  let _ := fd_ePoly k hσ hτ hστ Polynomial.monic_X 1; let _ := fd_eInf k hσ hτ hστ 1
  have hinj : Function.Injective (mModTwoIncl k hσ hτ hστ) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨p, q⟩ hpq ↦ by
      obtain ⟨c₀, c₁, rfl⟩ := eMod_degOne_decomp Polynomial.monic_X Polynomial.natDegree_X p
      obtain ⟨d₀, d₁, rfl⟩ := eInfMod_one_decomp q
      obtain ⟨_, hc0, hc1⟩ := (klein_smul_eq_zero_iff hσ hτ hστ (c₁ := (0 : k))).mp (by
        simpa [mModTwoIncl, smul_algebra_smul_comm, smul_eq_mul] using congrArg Prod.fst hpq)
      obtain ⟨hd0, _, hd1⟩ := (klein_smul_eq_zero_iff hσ hτ hστ (c₂ := (0 : k))).mp (by
        simpa [mModTwoIncl, smul_algebra_smul_comm, smul_eq_mul, aGen_mul_bGen_comm] using
          congrArg (Prod.snd ∘ Prod.snd) hpq)
      simp [hc0, hc1, hd0, hd1]
  have hsurj : Function.Surjective (mModTwoProj k hσ hτ hστ) :=
    surjective_of_basis_mem_range _ (mBasis k hσ hτ hστ 2) fun
      | Sum.inl 0 => ⟨(1, 0, 0), by simp [mModTwoProj]⟩
      | Sum.inl 1 => ⟨(0, 0, 1), by simp [mModTwoProj]⟩
      | Sum.inr 0 => ⟨(aGen k σ, 0, 0), by simp [mModTwoProj]⟩
      | Sum.inr 1 => ⟨(bGen k τ, 0, 0), by simp [mModTwoProj]⟩
      | Sum.inr 2 => ⟨(0, 0, bGen k τ), by simp [mModTwoProj]⟩
  refine ⟨hinj, exact_of_inj_comp_finrank hinj hsurj ?_ ?_, hsurj⟩
  · refine coprod_comp_eq_zero (by apply homFromEt_ext; simpa [mModTwoProj,
      homFromTrivial_apply_gen] using charTwo_add_self_smul k (mV k hσ hτ hστ 1))
      (by apply homFromEInf_ext; simpa [mModTwoProj, homFromTrivial_apply_gen] using
        charTwo_add_self_smul k (mV k hσ hτ hστ 1))
  · rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, ePolyMod_finrank _ _ _ _
      Polynomial.monic_X, eInfMod_finrank, mMod_finrank, regMod_finrank, trivialMod_finrank]; simp

/-- `ppdim(M₅) = 1` (Theorem 3.1(ii)). -/
theorem ppdim_mMod_two : ppdim k G (MMod k hσ hτ hστ 2) = 1 :=
  let _ := IsKleinFour.instFinite (G := G)
  ppdim_one_of_ses (mModTwo_shortExact k hσ hτ hστ)
    ((isPermModule_eMod_X k hσ hτ hστ).prod (isPermModule_eInfMod_one k hσ hτ hστ))
    (isPermModule_regular.prod (isPermModule_trivial.prod isPermModule_regular))
    (not_isPermModule_mMod k hσ hτ hστ (by omega))

/-! ### (iii) `M₇`: `0 → E_t ⊕ E_{t+1} ⊕ E_∞ → k ⊕ kV₄³ → M₇ → 0` -/

/-- Inclusion `E_t × E_{t+1} × E_∞ → k × (Fin 3 → kV₄)` matching Harman's diagram for `M₇`. -/
noncomputable def mModThreeIncl :
    (EMod k hσ hτ hστ Polynomial.X ×
      EMod k hσ hτ hστ (Polynomial.X + 1) × EInfMod k hσ hτ hστ 1) →ₗ[k[G]]
      (TrivialMod k G × (Fin 3 → RegMod k G)) :=
  let θ : TrivialMod k G := (trivialModEquiv k G).symm 1
  let v1 := (θ, Pi.single 0 (bGen k τ) + Pi.single 1 (bGen k τ))
  let v2 := (θ, Pi.single (1 : Fin 3) (aGen k σ + bGen k τ))
  let v3 := (θ, Pi.single 1 (aGen k σ) + Pi.single 2 (aGen k σ))
  coprod3 (homFromEt k hσ hτ hστ v1 (Prod.ext (by simp [v1, θ])
      (funext fun i ↦ by fin_cases i <;> simp [v1, smul_eq_mul, bGen_sq])))
    (homFromEt1 k hσ hτ hστ v2 (Prod.ext (by simp [v2, θ, add_smul])
      (funext fun i ↦ by fin_cases i <;> simp [v2, smul_eq_mul, aGen_add_bGen_sq])))
    (homFromEInf k hσ hτ hστ v3 (Prod.ext (by simp [v3, θ])
      (funext fun i ↦ by fin_cases i <;> simp [v3, smul_eq_mul, aGen_sq])))

/-- Surjection `k × (Fin 3 → kV₄) → M₇` sending `(θ, w) ↦ θ•(v₁+v₂) + ∑ i, w i • uᵢ`. -/
noncomputable def mModThreeProj :
    (TrivialMod k G × (Fin 3 → RegMod k G)) →ₗ[k[G]] MMod k hσ hτ hστ 3 :=
  (homFromTrivial k hσ hτ hστ (mV k hσ hτ hστ 1 + mV k hσ hτ hστ 2) (by simp) (by simp)).coprod
    (homFromPiReg (mU k hσ hτ hστ))

theorem mModThree_shortExact :
    Function.Injective (mModThreeIncl k hσ hτ hστ) ∧
    Function.Exact (mModThreeIncl k hσ hτ hστ) (mModThreeProj k hσ hτ hστ) ∧
    Function.Surjective (mModThreeProj k hσ hτ hστ) := by
  let _ := fd_trivial k G; let _ := fd_reg k G; let _ := fd_mMod k hσ hτ hστ 3
  let _ := fd_ePoly k hσ hτ hστ Polynomial.monic_X 1; let _ := fd_eInf k hσ hτ hστ 1
  let _ := fd_ePoly k hσ hτ hστ (poly_X_add_one_monic k) 1
  have hinj : Function.Injective (mModThreeIncl k hσ hτ hστ) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨p, q, r⟩ hpqr ↦ by
      obtain ⟨c₀, c₁, rfl⟩ := eMod_degOne_decomp Polynomial.monic_X Polynomial.natDegree_X p
      obtain ⟨d₀, d₁, rfl⟩ :=
        eMod_degOne_decomp (poly_X_add_one_monic k) (poly_X_add_one_natDegree k) q
      obtain ⟨e₀, e₁, rfl⟩ := eInfMod_one_decomp r
      obtain ⟨_, hc0, hc1⟩ := (klein_smul_eq_zero_iff hσ hτ hστ (c₁ := (0 : k))).mp (by
        simpa [mModThreeIncl, smul_algebra_smul_comm, smul_eq_mul] using congrArg (·.2 0) hpqr)
      obtain ⟨he0, _, he1⟩ := (klein_smul_eq_zero_iff hσ hτ hστ (c₂ := (0 : k))).mp (by
        simpa [mModThreeIncl, smul_algebra_smul_comm, smul_eq_mul, aGen_mul_bGen_comm] using
          congrArg (·.2 2) hpqr)
      obtain ⟨hd0, _, hd1⟩ := (klein_smul_eq_zero_iff hσ hτ hστ).mp (by
        simpa [mModThreeIncl, hc0, hc1, he0, he1, smul_algebra_smul_comm, smul_eq_mul,
          aGen_mul_abSum, add_assoc] using congrArg (·.2 1) hpqr)
      simp [hc0, hc1, hd0, hd1, he0, he1]
  have hsurj : Function.Surjective (mModThreeProj k hσ hτ hστ) :=
    surjective_of_basis_mem_range _ (mBasis k hσ hτ hστ 3) fun
      | Sum.inl 0 => ⟨(0, Pi.single 0 1), by simp [mModThreeProj]⟩
      | Sum.inl 1 => ⟨(0, Pi.single 1 1), by simp [mModThreeProj]⟩
      | Sum.inl 2 => ⟨(0, Pi.single 2 1), by simp [mModThreeProj]⟩
      | Sum.inr 0 => ⟨(0, Pi.single 0 (aGen k σ)), by simp [mModThreeProj]⟩
      | Sum.inr 1 => ⟨(0, Pi.single 0 (bGen k τ)), by simp [mModThreeProj]⟩
      | Sum.inr 2 => ⟨(0, Pi.single 1 (bGen k τ)), by simp [mModThreeProj]⟩
      | Sum.inr 3 => ⟨(0, Pi.single 2 (bGen k τ)), by simp [mModThreeProj]⟩
  refine ⟨hinj, exact_of_inj_comp_finrank hinj hsurj ?_ ?_, hsurj⟩
  · refine coprod_comp_eq_zero
      (by apply homFromEt_ext; simp [mModThreeProj, charTwo_add_self_smul k])
      (coprod_comp_eq_zero (by
        apply homFromEt1_ext
        simp only [LinearMap.comp_apply, LinearMap.coprod_apply, homFromEt1_apply_u, mModThreeProj,
          homFromTrivial_apply_gen, homFromPiReg_single, LinearMap.zero_apply]
        rw [add_smul, mMod_aGen_u, mMod_bGen_u]; exact charTwo_add_self_smul k _)
        (by apply homFromEInf_ext; simp [mModThreeProj, charTwo_add_self_smul k]))
  · rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, ePolyMod_finrank _ _ _ _
      Polynomial.monic_X, ePolyMod_finrank _ _ _ _ (poly_X_add_one_monic k), eInfMod_finrank,
      mMod_finrank, trivialMod_finrank, finrank_fin3_reg k G, poly_X_add_one_natDegree]
    simp

/-- `ppdim(M₇) = 1` (Theorem 3.1(iii)). -/
theorem ppdim_mMod_three : ppdim k G (MMod k hσ hτ hστ 3) = 1 :=
  let _ := IsKleinFour.instFinite (G := G)
  ppdim_one_of_ses (mModThree_shortExact k hσ hτ hστ)
    ((isPermModule_eMod_X k hσ hτ hστ).prod
      ((isPermModule_eMod_X_add_one k hσ hτ hστ).prod (isPermModule_eInfMod_one k hσ hτ hστ)))
    (isPermModule_trivial.prod (IsPermModule.pi fun _ ↦ isPermModule_regular))
    (not_isPermModule_mMod k hσ hτ hστ (by omega))

/-! ### (iv) `W₃`: `0 → k → E_∞ ⊕ E_t → W₃ → 0` -/

/-- Inclusion `k → E_∞ × E_t` sending `θ ↦ (y₀, x₁)`. -/
noncomputable def wModOneIncl :
    TrivialMod k G →ₗ[k[G]] (EInfMod k hσ hτ hστ 1 × EMod k hσ hτ hστ Polynomial.X) :=
  let m := (eInfV k hσ hτ hστ 0, ePolyV k hσ hτ hστ (f := Polynomial.X) ⟨0, by simp⟩)
  homFromTrivial k hσ hτ hστ m (by simp [m]) (by simp [m])

/-- Surjection `E_∞ × E_t → W₃` sending `(w₀, w₁) ↦ w₀•u₀ + w₁•u₁`. -/
noncomputable def wModOneProj :
    (EInfMod k hσ hτ hστ 1 × EMod k hσ hτ hστ Polynomial.X) →ₗ[k[G]] WMod k hσ hτ hστ 1 :=
  (homFromEInf k hσ hτ hστ (wU k hσ hτ hστ 0) (wMod_aGen_u_zero k hσ hτ hστ 1)).coprod
    (homFromEt k hσ hτ hστ (wU k hσ hτ hστ 1) (wMod_bGen_u_last k hσ hτ hστ 1))

theorem wModOne_shortExact :
    Function.Injective (wModOneIncl k hσ hτ hστ) ∧
    Function.Exact (wModOneIncl k hσ hτ hστ) (wModOneProj k hσ hτ hστ) ∧
    Function.Surjective (wModOneProj k hσ hτ hστ) := by
  let _ := fd_trivial k G; let _ := fd_eInf k hσ hτ hστ 1
  let _ := fd_ePoly k hσ hτ hστ Polynomial.monic_X 1; let _ := fd_wMod k hσ hτ hστ 1
  have hinj : Function.Injective (wModOneIncl k hσ hτ hστ) :=
    injective_of_trivial_map fun h ↦ (eInfBasis k hσ hτ hστ 1).ne_zero (Sum.inr 0)
      (by simpa [wModOneIncl, eInfBasis_inr] using congrArg Prod.fst h)
  have hsurj : Function.Surjective (wModOneProj k hσ hτ hστ) :=
    surjective_of_basis_mem_range _ (wBasis k hσ hτ hστ 1) fun
      | Sum.inl 0 => ⟨(eInfU k hσ hτ hστ 0, 0), by simp [wModOneProj]⟩
      | Sum.inl 1 => ⟨(0, ePolyU k hσ hτ hστ ⟨0, by simp⟩), by simp [wModOneProj]⟩
      | Sum.inr 0 => ⟨(eInfV k hσ hτ hστ 0, 0), by simp [wModOneProj, wMod_b0]⟩
  refine ⟨hinj, exact_of_inj_comp_finrank hinj hsurj ?_ ?_, hsurj⟩
  · apply homFromTrivial_ext
    simp only [LinearMap.comp_apply, wModOneIncl, homFromTrivial_apply_gen, wModOneProj,
      LinearMap.coprod_apply, homFromEInf_apply_v, homFromEt_apply_v, LinearMap.zero_apply]
    rw [wMod_b0, wMod_a1]; exact charTwo_add_self_smul k _
  · rw [Module.finrank_prod, trivialMod_finrank, wMod_finrank, eInfMod_finrank,
      ePolyMod_finrank _ _ _ _ Polynomial.monic_X]; simp

/-- `ppdim(W₃) = 1` (Theorem 3.1(iv)). -/
theorem ppdim_wMod_one : ppdim k G (WMod k hσ hτ hστ 1) = 1 :=
  ppdim_one_of_ses (wModOne_shortExact k hσ hτ hστ) isPermModule_trivial
    ((isPermModule_eInfMod_one k hσ hτ hστ).prod (isPermModule_eMod_X k hσ hτ hστ))
    (not_isPermModule_wMod k hσ hτ hστ le_rfl)

/-! ### (v) `W₅`: `0 → k → E_∞ ⊕ E_{t+1} ⊕ E_t → W₅ → 0` -/

/-- Inclusion `k → E_∞ × E_{t+1} × E_t` sending `θ ↦ (y₀, x₁, x₂)`. -/
noncomputable def wModTwoIncl :
    TrivialMod k G →ₗ[k[G]] (EInfMod k hσ hτ hστ 1 ×
      EMod k hσ hτ hστ (Polynomial.X + 1) × EMod k hσ hτ hστ Polynomial.X) :=
  let h0 : 0 < ((Polynomial.X + 1 : k[X]) ^ 1).natDegree := by
    rw [pow_one, ← Polynomial.C_1, Polynomial.natDegree_X_add_C]; exact zero_lt_one
  let m := (eInfV k hσ hτ hστ 0, ePolyV k hσ hτ hστ (f := Polynomial.X + 1) ⟨0, h0⟩,
    ePolyV k hσ hτ hστ (f := Polynomial.X) ⟨0, by simp⟩)
  homFromTrivial k hσ hτ hστ m (by simp [m]) (by simp [m])

/-- Surjection `E_∞ × E_{t+1} × E_t → W₅` sending
`(w₀, w₁, w₂) ↦ w₀•u₀ + w₁•(u₀+u₁+u₂) + w₂•u₂`. -/
noncomputable def wModTwoProj :
    (EInfMod k hσ hτ hστ 1 × EMod k hσ hτ hστ (Polynomial.X + 1) ×
      EMod k hσ hτ hστ Polynomial.X) →ₗ[k[G]] WMod k hσ hτ hστ 2 :=
  let uSum := wU k hσ hτ hστ 0 + wU k hσ hτ hστ 1 + wU k hσ hτ hστ 2
  coprod3 (homFromEInf k hσ hτ hστ (wU k hσ hτ hστ 0) (wMod_aGen_u_zero k hσ hτ hστ 2))
    (homFromEt1 k hσ hτ hστ uSum (by
      have ha : aGen k σ • uSum = wV k hσ hτ hστ 0 + wV k hσ hτ hστ 1 := by
        simp [uSum, smul_add, wMod_a1, wMod2_a2]
      have hb : bGen k τ • uSum = wV k hσ hτ hστ 0 + wV k hσ hτ hστ 1 := by
        dsimp only [uSum]
        rw [smul_add, smul_add, wMod_b0, wMod2_b1,
          show (2 : Fin 3) = Fin.last 2 from rfl, wMod_bGen_u_last, add_zero]
      rw [add_smul, ha, hb]; exact charTwo_add_self_smul k _))
    (homFromEt k hσ hτ hστ (wU k hσ hτ hστ 2) (wMod_bGen_u_last k hσ hτ hστ 2))

theorem wModTwo_shortExact :
    Function.Injective (wModTwoIncl k hσ hτ hστ) ∧
    Function.Exact (wModTwoIncl k hσ hτ hστ) (wModTwoProj k hσ hτ hστ) ∧
    Function.Surjective (wModTwoProj k hσ hτ hστ) := by
  let _ := fd_trivial k G; let _ := fd_eInf k hσ hτ hστ 1; let _ := fd_wMod k hσ hτ hστ 2
  let _ := fd_ePoly k hσ hτ hστ (poly_X_add_one_monic k) 1
  let _ := fd_ePoly k hσ hτ hστ Polynomial.monic_X 1
  have hinj : Function.Injective (wModTwoIncl k hσ hτ hστ) :=
    injective_of_trivial_map fun h ↦ (eInfBasis k hσ hτ hστ 1).ne_zero (Sum.inr 0)
      (by simpa [wModTwoIncl, eInfBasis_inr] using congrArg Prod.fst h)
  have hsurj : Function.Surjective (wModTwoProj k hσ hτ hστ) :=
    surjective_of_basis_mem_range _ (wBasis k hσ hτ hστ 2) fun
      | Sum.inl 0 => ⟨(eInfU k hσ hτ hστ 0, 0, 0), by simp [wModTwoProj]⟩
      | Sum.inl 1 => ⟨(eInfU k hσ hτ hστ 0, ePolyU k hσ hτ hστ ⟨0, by
          rw [pow_one, poly_X_add_one_natDegree]; exact zero_lt_one⟩, ePolyU k hσ hτ hστ
          ⟨0, by simp⟩), by simpa [wModTwoProj] using charTwo_cancel3 (k := k) _ _ _⟩
      | Sum.inl 2 => ⟨(0, 0, ePolyU k hσ hτ hστ ⟨0, by simp⟩), by simp [wModTwoProj]⟩
      | Sum.inr 0 => ⟨(eInfV k hσ hτ hστ 0, 0, 0), by simp [wModTwoProj, wMod_b0]⟩
      | Sum.inr 1 => ⟨(0, 0, ePolyV k hσ hτ hστ ⟨0, by simp⟩), by simp [wModTwoProj, wMod2_a2]⟩
  refine ⟨hinj, exact_of_inj_comp_finrank hinj hsurj ?_ ?_, hsurj⟩
  · apply homFromTrivial_ext
    simp only [LinearMap.comp_apply, wModTwoIncl, homFromTrivial_apply_gen, wModTwoProj,
      coprod3_apply, homFromEInf_apply_v, homFromEt1_apply_v, homFromEt_apply_v]
    rw [wMod_b0, smul_add, smul_add, wMod_aGen_u_zero, zero_add, wMod_a1, wMod2_a2]
    exact charTwo_cancel2 (k := k) _ _
  · rw [Module.finrank_prod, Module.finrank_prod, trivialMod_finrank, wMod_finrank,
      eInfMod_finrank, ePolyMod_finrank _ _ _ _ (poly_X_add_one_monic k),
      ePolyMod_finrank _ _ _ _ Polynomial.monic_X, poly_X_add_one_natDegree]; simp

/-- `ppdim(W₅) = 1` (Theorem 3.1(v)). -/
theorem ppdim_wMod_two : ppdim k G (WMod k hσ hτ hστ 2) = 1 :=
  ppdim_one_of_ses (wModTwo_shortExact k hσ hτ hστ) isPermModule_trivial
    ((isPermModule_eInfMod_one k hσ hτ hστ).prod
      ((isPermModule_eMod_X_add_one k hσ hτ hστ).prod (isPermModule_eMod_X k hσ hτ hστ)))
    (not_isPermModule_wMod k hσ hτ hστ (by omega))

/-! ### (vi) `E_{t,2}`: `0 → E_t → kV₄ ⊕ E_t → E_{t,2} → 0` -/

/-- Inclusion `E_t → kV₄ × E_t` sending `w ↦ (y₀, x₁)`. -/
noncomputable def ePolyXTwoIncl :
    EMod k hσ hτ hστ Polynomial.X →ₗ[k[G]] (RegMod k G × EMod k hσ hτ hστ Polynomial.X) :=
  homFromEt k hσ hτ hστ (bGen k τ, ePolyV k hσ hτ hστ ⟨0, by simp⟩)
    (by ext <;> simp [smul_eq_mul, bGen_sq])

/-- Surjection `kV₄ × E_t → E_{t,2}` sending `(w₀, w₁) ↦ w₀•u₀ + w₁•u₁`. -/
noncomputable def ePolyXTwoProj :
    (RegMod k G × EMod k hσ hτ hστ Polynomial.X) →ₗ[k[G]] EPolyMod k hσ hτ hστ Polynomial.X 2 :=
  (homFromReg k (ePolyU k hσ hτ hστ ⟨0, by simp⟩)).coprod (homFromEt k hσ hτ hστ
    (ePolyU k hσ hτ hστ ⟨1, by simp⟩) (eMod_X_bGen_u_2_one k hσ hτ hστ (by simp)))

theorem ePolyXTwo_shortExact :
    Function.Injective (ePolyXTwoIncl k hσ hτ hστ) ∧
    Function.Exact (ePolyXTwoIncl k hσ hτ hστ) (ePolyXTwoProj k hσ hτ hστ) ∧
    Function.Surjective (ePolyXTwoProj k hσ hτ hστ) := by
  let _ := fd_reg k G; let _ := fd_ePoly k hσ hτ hστ Polynomial.monic_X 1
  let _ := fd_ePoly k hσ hτ hστ Polynomial.monic_X 2
  have hinj : Function.Injective (ePolyXTwoIncl k hσ hτ hστ) :=
    (injective_iff_map_eq_zero _).mpr fun p hp ↦ by
      obtain ⟨c₀, c₁, rfl⟩ := eMod_degOne_decomp Polynomial.monic_X Polynomial.natDegree_X p
      obtain ⟨_, hc0, hc1⟩ := (klein_smul_eq_zero_iff hσ hτ hστ (c₁ := (0 : k))).mp (by
        simpa [ePolyXTwoIncl, smul_algebra_smul_comm, smul_eq_mul] using congrArg Prod.fst hp)
      simp [hc0, hc1]
  have hsurj : Function.Surjective (ePolyXTwoProj k hσ hτ hστ) :=
    surjective_of_basis_mem_range _ (ePolyBasis k hσ hτ hστ Polynomial.monic_X 2) fun x ↦ by
      have hdeg : ((Polynomial.X : k[X]) ^ 2).natDegree = 2 := by simp
      rcases x with ⟨idx, hi⟩ | ⟨idx, hi⟩ <;> rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl
      · exact ⟨(1, 0), by simp [ePolyXTwoProj]⟩
      · exact ⟨(0, ePolyU k hσ hτ hστ ⟨0, by simp⟩), by simp [ePolyXTwoProj]⟩
      · exact ⟨(aGen k σ, 0), by simp [ePolyXTwoProj]⟩
      · exact ⟨(bGen k τ, 0), by simp [ePolyXTwoProj, eMod_X_bGen_u_2_zero k hσ hτ hστ]⟩
  refine ⟨hinj, exact_of_inj_comp_finrank hinj hsurj ?_ ?_, hsurj⟩
  · apply homFromEt_ext
    simpa [ePolyXTwoProj, ePolyXTwoIncl, eMod_X_bGen_u_2_zero k hσ hτ hστ] using
      charTwo_add_self_smul k (ePolyV k hσ hτ hστ ⟨1, by simp⟩)
  · rw [Module.finrank_prod, ePolyMod_finrank _ _ _ _ Polynomial.monic_X,
      ePolyMod_finrank _ _ _ _ Polynomial.monic_X, regMod_finrank]; simp

/-- `ppdim(E_{t,2}) = 1` (Theorem 3.1(vi)). -/
theorem ppdim_ePolyMod_X_two : ppdim k G (EPolyMod k hσ hτ hστ Polynomial.X 2) = 1 :=
  let _ := IsKleinFour.instFinite (G := G)
  ppdim_one_of_ses (ePolyXTwo_shortExact k hσ hτ hστ) (isPermModule_eMod_X k hσ hτ hστ)
    (isPermModule_regular.prod (isPermModule_eMod_X k hσ hτ hστ))
    (not_isPermModule_ePolyMod_two k hσ hτ hστ Polynomial.monic_X Polynomial.irreducible_X)

/-! ### (vii) `E_{(t+1),2}`: `0 → E_{t+1} → kV₄ ⊕ E_{t+1} → E_{(t+1),2} → 0` -/

/-- Inclusion `E_{t+1} → kV₄ × E_{t+1}` sending `w ↦ (x₀ + y₀, x₁)`. -/
noncomputable def ePolyXAddOneTwoIncl :
    EMod k hσ hτ hστ (Polynomial.X + 1) →ₗ[k[G]]
      (RegMod k G × EMod k hσ hτ hστ (Polynomial.X + 1)) :=
  homFromEt1 k hσ hτ hστ (aGen k σ + bGen k τ, ePolyV k hσ hτ hστ ⟨0, by
    rw [pow_one, ← Polynomial.C_1, Polynomial.natDegree_X_add_C]; exact zero_lt_one⟩) (Prod.ext
    (by change (aGen k σ + bGen k τ) * (aGen k σ + bGen k τ) = 0; rw [aGen_add_bGen_sq])
    (by simp [add_smul]))

/-- Surjection `kV₄ × E_{t+1} → E_{(t+1),2}` sending `(w₀, w₁) ↦ w₀•u₀ + w₁•(u₀+u₁)`. -/
noncomputable def ePolyXAddOneTwoProj :
    (RegMod k G × EMod k hσ hτ hστ (Polynomial.X + 1)) →ₗ[k[G]]
      EPolyMod k hσ hτ hστ (Polynomial.X + 1) 2 :=
  let hdeg2 : ((Polynomial.X + 1 : k[X]) ^ 2).natDegree = 2 := by
    rw [← Polynomial.C_1, (Polynomial.monic_X_add_C (1 : k)).natDegree_pow,
      Polynomial.natDegree_X_add_C]
  let h0 : 0 < ((Polynomial.X + 1 : k[X]) ^ 2).natDegree := by rw [hdeg2]; exact zero_lt_two
  let h1 : 1 < ((Polynomial.X + 1 : k[X]) ^ 2).natDegree := by rw [hdeg2]; exact one_lt_two
  (homFromReg k (ePolyU k hσ hτ hστ ⟨0, h0⟩)).coprod (homFromEt1 k hσ hτ hστ
    (ePolyU k hσ hτ hστ ⟨0, h0⟩ + ePolyU k hσ hτ hστ ⟨1, h1⟩) (by
      rw [add_smul, smul_add, smul_add, ePolyMod_aGen_u, ePolyMod_aGen_u,
        eMod_X_add_one_bGen_u_2_zero k hσ hτ hστ h0 h1,
        eMod_X_add_one_bGen_u_2_one k hσ hτ hστ h0 h1,
        add_comm (ePolyV k hσ hτ hστ ⟨1, h1⟩) (ePolyV k hσ hτ hστ ⟨0, h0⟩)]
      exact charTwo_add_self_smul k _))

theorem ePolyXAddOneTwo_shortExact :
    Function.Injective (ePolyXAddOneTwoIncl k hσ hτ hστ) ∧
    Function.Exact (ePolyXAddOneTwoIncl k hσ hτ hστ) (ePolyXAddOneTwoProj k hσ hτ hστ) ∧
    Function.Surjective (ePolyXAddOneTwoProj k hσ hτ hστ) := by
  let _ := fd_reg k G; let _ := fd_ePoly k hσ hτ hστ (poly_X_add_one_monic k) 1
  let _ := fd_ePoly k hσ hτ hστ (poly_X_add_one_monic k) 2
  have hdeg : ((Polynomial.X + 1 : k[X]) ^ 2).natDegree = 2 := poly_X_add_one_sq_natDegree k
  have h0 : 0 < ((Polynomial.X + 1 : k[X]) ^ 2).natDegree := by rw [hdeg]; exact zero_lt_two
  have h1 : 1 < ((Polynomial.X + 1 : k[X]) ^ 2).natDegree := by rw [hdeg]; exact one_lt_two
  have hinj : Function.Injective (ePolyXAddOneTwoIncl k hσ hτ hστ) :=
    (injective_iff_map_eq_zero _).mpr fun p hp ↦ by
      obtain ⟨c₀, c₁, rfl⟩ :=
        eMod_degOne_decomp (poly_X_add_one_monic k) (poly_X_add_one_natDegree k) p
      obtain ⟨hc0, _, hc1⟩ := (klein_smul_eq_zero_iff hσ hτ hστ).mp (by
        simpa [ePolyXAddOneTwoIncl, smul_algebra_smul_comm, smul_eq_mul, aGen_mul_abSum,
          add_assoc] using congrArg Prod.fst hp)
      simp [hc0, hc1]
  have hsurj : Function.Surjective (ePolyXAddOneTwoProj k hσ hτ hστ) :=
    surjective_of_basis_mem_range _ (ePolyBasis k hσ hτ hστ (poly_X_add_one_monic k) 2) fun x ↦ by
      rcases x with ⟨idx, hi⟩ | ⟨idx, hi⟩ <;> rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl
      · exact ⟨(1, 0), by simp [ePolyXAddOneTwoProj]⟩
      · refine ⟨(1, ePolyU k hσ hτ hστ ⟨0, by rw [pow_one, poly_X_add_one_natDegree]; omega⟩), ?_⟩
        simp only [ePolyXAddOneTwoProj, LinearMap.coprod_apply, homFromReg_apply, one_smul,
          homFromEt1_apply_u, ePolyBasis_inl]
        rw [← add_assoc, charTwo_add_self_smul k, zero_add]
      · exact ⟨(aGen k σ, 0), by simp [ePolyXAddOneTwoProj]⟩
      · exact ⟨(bGen k τ, 0), by
          simp [ePolyXAddOneTwoProj, eMod_X_add_one_bGen_u_2_zero k hσ hτ hστ h0 h1]⟩
  refine ⟨hinj, exact_of_inj_comp_finrank hinj hsurj ?_ ?_, hsurj⟩
  · apply homFromEt1_ext
    simp only [LinearMap.comp_apply, ePolyXAddOneTwoIncl, homFromEt1_apply_u, ePolyXAddOneTwoProj,
      LinearMap.coprod_apply, homFromReg_apply, homFromEt1_apply_v, LinearMap.zero_apply]
    rw [add_smul, ePolyMod_aGen_u, eMod_X_add_one_bGen_u_2_zero k hσ hτ hστ h0 h1, smul_add,
      ePolyMod_aGen_u, ePolyMod_aGen_u]; exact charTwo_add_self_smul k _
  · rw [Module.finrank_prod, ePolyMod_finrank _ _ _ _ (poly_X_add_one_monic k),
      ePolyMod_finrank _ _ _ _ (poly_X_add_one_monic k), regMod_finrank, poly_X_add_one_natDegree]

/-- `ppdim(E_{(t+1),2}) = 1` (Theorem 3.1(vii)). -/
theorem ppdim_ePolyMod_X_add_one_two :
    ppdim k G (EPolyMod k hσ hτ hστ (Polynomial.X + 1) 2) = 1 :=
  let _ := IsKleinFour.instFinite (G := G)
  ppdim_one_of_ses (ePolyXAddOneTwo_shortExact k hσ hτ hστ)
    (isPermModule_eMod_X_add_one k hσ hτ hστ)
    (isPermModule_regular.prod (isPermModule_eMod_X_add_one k hσ hτ hστ))
    (not_isPermModule_ePolyMod_two k hσ hτ hστ (poly_X_add_one_monic k)
      (poly_X_add_one_irreducible k))

/-! ### (viii) `E_{∞,2}`: `0 → E_∞ → E_∞ ⊕ kV₄ → E_{∞,2} → 0` -/

/-- Inclusion `E_∞ → E_∞ × kV₄` sending `w ↦ (y₀, x₁)`. -/
noncomputable def eInfTwoIncl :
    EInfMod k hσ hτ hστ 1 →ₗ[k[G]] (EInfMod k hσ hτ hστ 1 × RegMod k G) :=
  homFromEInf k hσ hτ hστ (eInfV k hσ hτ hστ 0, aGen k σ) (by ext <;> simp [smul_eq_mul, aGen_sq])

/-- Surjection `E_∞ × kV₄ → E_{∞,2}` sending `(w₀, w₁) ↦ w₀•u₀ + w₁•u₁`. -/
noncomputable def eInfTwoProj :
    (EInfMod k hσ hτ hστ 1 × RegMod k G) →ₗ[k[G]] EInfMod k hσ hτ hστ 2 :=
  (homFromEInf k hσ hτ hστ (eInfU k hσ hτ hστ 0)
    (eInfMod_aGen_u_zero k hσ hτ hστ zero_lt_two)).coprod (homFromReg k (eInfU k hσ hτ hστ 1))

theorem eInfTwo_shortExact :
    Function.Injective (eInfTwoIncl k hσ hτ hστ) ∧
    Function.Exact (eInfTwoIncl k hσ hτ hστ) (eInfTwoProj k hσ hτ hστ) ∧
    Function.Surjective (eInfTwoProj k hσ hτ hστ) := by
  let _ := fd_eInf k hσ hτ hστ 1; let _ := fd_reg k G; let _ := fd_eInf k hσ hτ hστ 2
  have ha1 : aGen k σ • eInfU k hσ hτ hστ (1 : Fin 2) = eInfV k hσ hτ hστ 0 :=
    eInfMod_aGen_u_succ k hσ hτ hστ (i := 0) (by omega)
  have hinj : Function.Injective (eInfTwoIncl k hσ hτ hστ) :=
    (injective_iff_map_eq_zero _).mpr fun p hp ↦ by
      obtain ⟨c₀, c₁, rfl⟩ := eInfMod_one_decomp p
      obtain ⟨hc0, _, hc1⟩ := (klein_smul_eq_zero_iff hσ hτ hστ (c₂ := (0 : k))).mp (by
        simpa [eInfTwoIncl, smul_algebra_smul_comm, smul_eq_mul, aGen_mul_bGen_comm] using
          congrArg Prod.snd hp)
      simp [hc0, hc1]
  have hsurj : Function.Surjective (eInfTwoProj k hσ hτ hστ) :=
    surjective_of_basis_mem_range _ (eInfBasis k hσ hτ hστ 2) fun
      | Sum.inl 0 => ⟨(eInfU k hσ hτ hστ 0, 0), by simp [eInfTwoProj]⟩
      | Sum.inl 1 => ⟨(0, 1), by simp [eInfTwoProj]⟩
      | Sum.inr 0 => ⟨(0, aGen k σ), by simp [eInfTwoProj, ha1]⟩
      | Sum.inr 1 => ⟨(0, bGen k τ), by simp [eInfTwoProj]⟩
  refine ⟨hinj, exact_of_inj_comp_finrank hinj hsurj ?_ ?_, hsurj⟩
  · apply homFromEInf_ext
    simp only [LinearMap.comp_apply, eInfTwoIncl, homFromEInf_apply_u, eInfTwoProj,
      LinearMap.coprod_apply, homFromEInf_apply_v, homFromReg_apply, LinearMap.zero_apply]
    rw [eInfMod_bGen_u, ha1]; exact charTwo_add_self_smul k _
  · rw [Module.finrank_prod, eInfMod_finrank, eInfMod_finrank, regMod_finrank]

/-- `ppdim(E_{∞,2}) = 1` (Theorem 3.1(viii)). -/
theorem ppdim_eInfMod_two : ppdim k G (EInfMod k hσ hτ hστ 2) = 1 :=
  let _ := IsKleinFour.instFinite (G := G)
  ppdim_one_of_ses (eInfTwo_shortExact k hσ hτ hστ) (isPermModule_eInfMod_one k hσ hτ hστ)
    ((isPermModule_eInfMod_one k hσ hτ hστ).prod isPermModule_regular)
    (not_isPermModule_eInfMod_two k hσ hτ hστ)

/-! ### `IsDimOneIndec` predicate and forward direction of Theorem 3.1 -/

/-- Predicate characterizing the eight isomorphism classes `{M₃, M₅, M₇, W₃, W₅, E_{t,2},
E_{(t+1),2}, E_{∞,2}}` of indecomposable `k[V₄]`-modules of permutation dimension `1`
(Theorem 3.1 `thm:dim1`). -/
def IsDimOneIndec (M : Type*) [AddCommGroup M] [Module k[G] M] : Prop :=
  Nonempty (M ≃ₗ[k[G]] MMod k hσ hτ hστ 1) ∨ Nonempty (M ≃ₗ[k[G]] MMod k hσ hτ hστ 2) ∨
  Nonempty (M ≃ₗ[k[G]] MMod k hσ hτ hστ 3) ∨ Nonempty (M ≃ₗ[k[G]] WMod k hσ hτ hστ 1) ∨
  Nonempty (M ≃ₗ[k[G]] WMod k hσ hτ hστ 2) ∨
  Nonempty (M ≃ₗ[k[G]] EPolyMod k hσ hτ hστ Polynomial.X 2) ∨
  Nonempty (M ≃ₗ[k[G]] EPolyMod k hσ hτ hστ (Polynomial.X + 1) 2) ∨
  Nonempty (M ≃ₗ[k[G]] EInfMod k hσ hτ hστ 2)

lemma IsDimOneIndec.of_linearEquiv {M N : Type*} [AddCommGroup M] [Module k[G] M]
    [AddCommGroup N] [Module k[G] N] (hM : IsDimOneIndec k hσ hτ hστ M) (e : M ≃ₗ[k[G]] N) :
    IsDimOneIndec k hσ hτ hστ N := by
  rcases hM with h | h | h | h | h | h | h | h <;> obtain ⟨e'⟩ := h
  exacts [Or.inl ⟨e.symm.trans e'⟩, Or.inr (Or.inl ⟨e.symm.trans e'⟩),
    Or.inr (Or.inr (Or.inl ⟨e.symm.trans e'⟩)),
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e.symm.trans e'⟩))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.symm.trans e'⟩)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.symm.trans e'⟩))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.symm.trans e'⟩)))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.symm.trans e'⟩))))))]

theorem IsDimOneIndec.isIndecomposableModule {M : Type*} [AddCommGroup M] [Module k[G] M]
    (hM : IsDimOneIndec k hσ hτ hστ M) : TauCeti.IsIndecomposableModule k[G] M := by
  rcases hM with h | h | h | h | h | h | h | h <;> obtain ⟨e⟩ := h
  exacts [(mMod_indecomposable k hσ hτ hστ le_rfl).of_linearEquiv e.symm,
    (mMod_indecomposable k hσ hτ hστ (by omega)).of_linearEquiv e.symm,
    (mMod_indecomposable k hσ hτ hστ (by omega)).of_linearEquiv e.symm,
    (wMod_indecomposable k hσ hτ hστ le_rfl).of_linearEquiv e.symm,
    (wMod_indecomposable k hσ hτ hστ (by omega)).of_linearEquiv e.symm,
    (ePolyMod_indecomposable k hσ hτ hστ Polynomial.irreducible_X (by omega)).of_linearEquiv e.symm,
    (ePolyMod_indecomposable k hσ hτ hστ (poly_X_add_one_irreducible k)
      (by omega)).of_linearEquiv e.symm,
    (eInfMod_indecomposable k hσ hτ hστ (by omega)).of_linearEquiv e.symm]

/-- Forward direction of **Theorem 3.1 (`thm:dim1`)**: every module satisfying `IsDimOneIndec`
has permutation dimension equal to `1`. -/
theorem IsDimOneIndec.ppdim_eq_one {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] (hM : IsDimOneIndec k hσ hτ hστ M) : ppdim k G M = 1 := by
  rcases hM with h | h | h | h | h | h | h | h <;> obtain ⟨e⟩ := h <;>
    rw [ppdim_eq_of_linearEquiv e]
  exacts [ppdim_mMod_one k hσ hτ hστ, ppdim_mMod_two k hσ hτ hστ,
    ppdim_mMod_three k hσ hτ hστ, ppdim_wMod_one k hσ hτ hστ, ppdim_wMod_two k hσ hτ hστ,
    ppdim_ePolyMod_X_two k hσ hτ hστ, ppdim_ePolyMod_X_add_one_two k hσ hτ hστ,
    ppdim_eInfMod_two k hσ hτ hστ]

end DimensionOneResolutions

end Papers.arxiv_2507_11469
