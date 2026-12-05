module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Graf, "Constructing Hall-Littlewood
   Functions via a Deformation of the Bernstein Operator", arXiv:2511.01114 (v1),
   https://arxiv.org/abs/2511.01114v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.Combinatorics.SymmetricFunction.StablePieri
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2511_01114.Defs

import Mathlib.Tactic.Ring

/-!
# Plethystic Scaling, Deformed Inner Product, Adjoints, Skew Functions, and Alphabet Shifts
Formalizes Sections 2.4 and 2.5 of `main.tex`
(`arXiv:2511.01114v1`):
- Graded plethystic scaling `plethysticMap`, `plethysticMapInv`, `plethysticEquiv`, `omega`
  commutation, and generator identities `h_n ↦ q_n`, `e_n ↦ b_n`, `h_μ ↦ q_μ`, `e_μ ↦ b_μ`.
- Deformed Hall inner product `deformedInner`: symmetry, nondegeneracy, `t = 0` specialization,
  `ω`-isometry, and biorthogonality `(q_μ, m_λ)_t = δ_{μ,λ}`, `(b_μ, f_λ)_t = δ_{μ,λ}`.
- Adjoints `symAdjoint`, `deformedAdjoint`, Pieri support vanishing, skew functions `hlSkewQ` and
  `hlSkewB` (correcting the `c_μ(t)` placement in `main.tex` L297–298), and shifts `[X ± z]`.
-/
public section
namespace Papers.arxiv_2511_01114
open TauCeti TauCeti.SymmetricFunction Finset DirectSum MvPolynomial
open YoungDiagram (ofPartition card_ofPartition)

section RatFuncParam
/-- Rational function coefficient field `ℚ(t)` for Hall-Littlewood symmetric functions. -/
abbrev HlRatFunc : Type := RatFunc ℚ
/-- Indeterminate parameter `t ∈ ℚ(t)`. -/
noncomputable def tVar : HlRatFunc := RatFunc.X
theorem tVar_def : tVar = (RatFunc.X : HlRatFunc) := (rfl)
/-- For every `k ≥ 1`, `1 - tVar^k ≠ 0` in `ℚ(t)`. -/
theorem one_sub_tVar_pow_ne_zero {k : ℕ} (hk : 1 ≤ k) : 1 - tVar ^ k ≠ 0 := by
  rw [tVar_def, ← RatFunc.algebraMap_X]; intro h
  have hpoly : (1 - Polynomial.X ^ k : Polynomial ℚ) = 0 :=
    (RatFunc.algebraMap_injective ℚ) (by simpa [map_sub, map_pow] using h)
  have heval := congrArg (Polynomial.eval (0 : ℚ)) hpoly; simp [Nat.ne_of_gt hk] at heval
theorem tVar_pow_cond : ∀ k : ℕ, 1 ≤ k → 1 - tVar ^ k ≠ 0 := fun _ ↦ one_sub_tVar_pow_ne_zero
theorem tVar_Icc_cond (n : ℕ) : ∀ k ∈ Finset.Icc 1 n, 1 - tVar ^ k ≠ 0 :=
  fun _ hk ↦ one_sub_tVar_pow_ne_zero (Finset.mem_Icc.mp hk).1
/-- `c_μ(t) ≠ 0` over an integral domain whenever `1 - t^k ≠ 0` for `1 ≤ k ≤ n`. -/
theorem hlC_ne_zero_of_Icc {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {t : R}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) (μ : n.Partition) : hlC t μ ≠ 0 := by
  rw [hlC_def, TauCeti.hlB_eq_prod_Icc]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
  have hcol : (ofPartition μ).colLen (i - 1) ≤ n :=
    ((ofPartition μ).colLen_anti 0 _ (Nat.zero_le _)).trans
      ((YoungDiagram.colLen_zero_ofPartition μ).le.trans μ.card_parts_le)
  exact ht k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
    (Finset.mem_Icc.mp hk).2.trans ((Nat.sub_le _ _).trans hcol)⟩)
theorem hlC_ne_zero {R : Type*} [CommRing R] [IsDomain R] {t : R}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) {n : ℕ} (μ : n.Partition) : hlC t μ ≠ 0 :=
  hlC_ne_zero_of_Icc (fun k hk ↦ ht k (Finset.mem_Icc.mp hk).1) μ
@[simp] theorem hlC_tVar_ne_zero {n : ℕ} (μ : n.Partition) : hlC tVar μ ≠ 0 :=
  hlC_ne_zero tVar_pow_cond μ
end RatFuncParam

section PlethysticScaling
/-- Graded `R`-algebra endomorphism scaling homogeneous degree `n` by `t^n`. -/
noncomputable def degreeScaleAlgHom (R : Type*) [CommRing R] (t : R) :
    SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  DirectSum.toAlgebra R _
    (fun n ↦ t ^ n • DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n)
    (by change t ^ 0 • (DirectSum.of _ 0 (stableSymmetricOne R) : SymmetricFunction R) = 1
        rw [pow_zero, one_smul, of_stableSymmetricOne])
    (fun {i j} f g ↦ by
      change t ^ (i + j) • (DirectSum.of _ (i + j)
        (GradedMonoid.GMul.mul (A := fun m ↦ stableSymmetricSubmodule R m) f g) :
          SymmetricFunction R) = (t ^ i • (DirectSum.of _ i f : SymmetricFunction R)) *
        (t ^ j • (DirectSum.of _ j g : SymmetricFunction R))
      rw [pow_add, ← DirectSum.of_mul_of, smul_mul_smul_comm])
@[simp] theorem degreeScaleAlgHom_of {R : Type*} [CommRing R] (t : R) (n : ℕ)
    (f : stableSymmetricSubmodule R n) : degreeScaleAlgHom R t (DirectSum.of _ n f) =
      t ^ n • (DirectSum.of _ n f : SymmetricFunction R) := by
  rw [degreeScaleAlgHom, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of (fun i ↦
    (t ^ i • DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) i).toAddMonoidHom) _ _ n f
/-- Graded plethystic scaling `f ↦ f[(1 - t)X]`, sending `p_m ↦ (1 - t^m) p_m` (`m ≥ 1`). -/
noncomputable def plethysticMap (R : Type*) [CommRing R] (t : R) :
    SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  SymmetricFunction.plethysmSub (AlgHom.id R (SymmetricFunction R)) (degreeScaleAlgHom R t)
theorem plethysticMap_def (R : Type*) [CommRing R] (t : R) : plethysticMap R t =
    SymmetricFunction.plethysmSub (AlgHom.id R (SymmetricFunction R))
      (degreeScaleAlgHom R t) := (rfl)
section CommRingScaling
variable {R : Type*} [CommRing R]
@[simp, grind =] theorem plethysticMap_of_stablePsum (t : R) {m : ℕ} (hm : m ≠ 0) :
    plethysticMap R t (DirectSum.of _ m (stablePsum R hm)) =
      (1 - t ^ m) • DirectSum.of _ m (stablePsum R hm) := by
  rw [plethysticMap_def, plethysmSub_of_stablePsum, AlgHom.id_apply, degreeScaleAlgHom_of,
    sub_smul, one_smul]
/-- Key identity: plethystic scaling `(1 - t)` maps `h_n` to `q_n(X; t)`. -/
@[simp, grind =] theorem plethysticMap_of_stableHsymm (t : R) (n : ℕ) :
    plethysticMap R t (DirectSum.of _ n (stableHsymm R n)) = qGen R t n := by
  rw [plethysticMap_def, plethysmSub_of_stableHsymm, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, qGen_natCast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [Prod.swap]
  rw [AlgHom.id_apply, degreeScaleAlgHom_of, mul_smul_comm, smul_smul, ← mul_pow, neg_one_mul]
/-- Dual generator identity: plethystic scaling `(1 - t)` maps `e_n` to `b_n(X; t)`. -/
@[simp, grind =] theorem plethysticMap_of_stableEsymm (t : R) (n : ℕ) :
    plethysticMap R t (DirectSum.of _ n (stableEsymm R n)) = bGen R t n := by
  rw [plethysticMap_def, plethysmSub_of_stableEsymm, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, bGen_natCast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [Prod.swap]
  rw [AlgHom.id_apply, degreeScaleAlgHom_of, mul_smul_comm, smul_smul, ← mul_pow, neg_one_mul]
variable (R) in
@[simp] theorem plethysticMap_zero : plethysticMap R 0 = AlgHom.id R (SymmetricFunction R) :=
  SymmetricFunction.algHom_ext fun r ↦ by
    rw [plethysticMap_of_stableEsymm, bGen_eval_zero_nat]; rfl
/-- `plethysticMap` commutes with `SymmetricFunction.omega`. -/
theorem plethysticMap_omega (t : R) (x : SymmetricFunction R) :
    plethysticMap R t (SymmetricFunction.omega R x) =
      SymmetricFunction.omega R (plethysticMap R t x) :=
  DFunLike.congr_fun (SymmetricFunction.algHom_ext
    (f := (plethysticMap R t).comp (SymmetricFunction.omega R).toAlgHom)
    (g := (SymmetricFunction.omega R).toAlgHom.comp (plethysticMap R t)) fun _ ↦ by simp) x
/-- Plethystic scaling maps `h_μ` to `q_μ(X; t)`. -/
@[simp, grind =] theorem plethysticMap_of_stableHsymmPart (t : R) {n : ℕ} (μ : n.Partition) :
    plethysticMap R t (DirectSum.of _ n (stableHsymmPart R μ)) = qPart R t μ := by
  rw [SymmetricFunction.of_stableHsymmPart, map_multiset_prod, Multiset.map_map, qPart_def,
    qComp_def, partitionToIntList_def, List.map_map]
  have hmap := List.map_congr_left (l := μ.parts.sort (· ≥ ·)) (f := qGen R t ∘ Int.ofNat)
    (g := fun k : ℕ ↦ plethysticMap R t (DirectSum.of _ k (stableHsymm R k)))
    fun k _ ↦ (plethysticMap_of_stableHsymm t k).symm
  rw [hmap, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq]; rfl
/-- Plethystic scaling maps `e_μ` to `b_μ(X; t)`. -/
@[simp, grind =] theorem plethysticMap_of_stableEsymmPart (t : R) {n : ℕ} (μ : n.Partition) :
    plethysticMap R t (DirectSum.of _ n (stableEsymmPart R μ)) = bPart R t μ := by
  rw [← SymmetricFunction.omega_of_stableHsymmPart, plethysticMap_omega,
    plethysticMap_of_stableHsymmPart, omega_qPart]
private theorem multiset_pmap_smul_prod {A : Type*} [CommRing A] [Algebra R A] (s : Multiset ℕ)
    {P : ℕ → Prop} (c : ℕ → R) (g : (k : ℕ) → P k → A) (hs : ∀ k ∈ s, P k) :
    (Multiset.pmap (fun k hk ↦ c k • g k hk) s hs).prod =
      (s.map c).prod • (Multiset.pmap g s hs).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.pmap_cons, Multiset.prod_cons, Multiset.map_cons]
    rw [ih (fun k hk ↦ hs k (Multiset.mem_cons_of_mem hk)), smul_mul_smul_comm]
@[simp, grind =] theorem plethysticMap_of_stablePsumPart (t : R) {n : ℕ} (ρ : n.Partition) :
    plethysticMap R t (DirectSum.of _ n (stablePsumPartBases R ρ)) =
      zPartDeformedFactor ρ t • DirectSum.of _ n (stablePsumPartBases R ρ) := by
  rw [SymmetricFunction.of_stablePsumPart_bases, map_multiset_prod, Multiset.map_pmap]
  have hcongr : Multiset.pmap
      (fun k hk ↦ plethysticMap R t (DirectSum.of _ k (stablePsum R (Nat.pos_iff_ne_zero.mp hk))))
      ρ.parts (fun _ hk ↦ ρ.parts_pos hk) = Multiset.pmap (fun k hk ↦ (1 - t ^ k) •
        (DirectSum.of _ k (stablePsum R (Nat.pos_iff_ne_zero.mp hk)) : SymmetricFunction R))
        ρ.parts (fun _ hk ↦ ρ.parts_pos hk) :=
    Multiset.pmap_congr ρ.parts fun k _ hk _ ↦
      plethysticMap_of_stablePsum t (Nat.pos_iff_ne_zero.mp hk)
  rw [hcongr, multiset_pmap_smul_prod, ← zPartDeformedFactor_def]
end CommRingScaling
/-- `plethysticMap F t` agrees with `TauCeti.plethysticScale` in every homogeneous degree `n`. -/
theorem plethysticMap_of (F : Type*) [Field F] [CharZero F] (t : F) (n : ℕ)
    (f : stableSymmetricSubmodule F n) : plethysticMap F t (DirectSum.of _ n f) =
      DirectSum.of _ n (TauCeti.plethysticScale F n t f) := by
  conv_lhs => rw [← (stablePsumBasis F n).sum_repr f]
  conv_rhs => rw [← (stablePsumBasis F n).sum_repr f]
  rw [map_sum, map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [stablePsumBasis_apply, DirectSum.of_smul, map_smul, plethysticMap_of_stablePsumPart,
    map_smul, plethysticScale_stablePsumPart, DirectSum.of_smul, DirectSum.of_smul]
@[simp, grind =] theorem plethysticMap_apply_degree {F : Type*} [Field F] [CharZero F] (t : F)
    (x : SymmetricFunction F) (n : ℕ) :
    plethysticMap F t x n = TauCeti.plethysticScale F n t (x n) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m f =>
    rw [plethysticMap_of]; obtain rfl | hmn := eq_or_ne m n
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hmn.symm, DirectSum.of_eq_of_ne _ _ _ hmn.symm, map_zero]
  | add _ _ hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]
theorem plethysticMap_bijective {F : Type*} [Field F] [CharZero F] {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) : Function.Bijective (plethysticMap F t) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ DirectSum.ext fun n ↦ ?_, fun y ↦ ?_⟩
  · rw [DirectSum.zero_apply]
    refine (nondegenerate_stableHallInner (R := F) (n := n)).1 (x n) fun g ↦ ?_
    rw [← TauCeti.stableHallInnerDeformed_plethysticScale_left
      (fun k hk ↦ ht k (Finset.mem_Icc.mp hk).1), ← plethysticMap_apply_degree, hx,
      DirectSum.zero_apply, map_zero, LinearMap.zero_apply]
  · induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ hy₁ hy₂ =>
      rcases hy₁ with ⟨x₁, rfl⟩; rcases hy₂ with ⟨x₂, rfl⟩; exact ⟨x₁ + x₂, map_add _ x₁ x₂⟩
    | of n f =>
      refine ⟨DirectSum.of _ n (∑ ρ : n.Partition,
        ((stablePsumBasis F n).repr f ρ * (zPartDeformedFactor ρ t)⁻¹) •
          stablePsumPartBases F ρ), ?_⟩
      rw [plethysticMap_of]; congr 1; conv_rhs => rw [← (stablePsumBasis F n).sum_repr f]
      rw [map_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [map_smul, plethysticScale_stablePsumPart, stablePsumBasis_apply, smul_smul, mul_assoc,
        inv_mul_cancel₀ (zPartDeformedFactor_ne_zero ρ fun k hk ↦ ht k (ρ.parts_pos hk)), mul_one]
/-- Graded plethystic scaling as an `F`-algebra equivalence when `∀ k ≥ 1, 1 - t^k ≠ 0`. -/
noncomputable def plethysticEquiv (F : Type*) [Field F] [CharZero F] (t : F)
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) : SymmetricFunction F ≃ₐ[F] SymmetricFunction F :=
  AlgEquiv.ofBijective (plethysticMap F t) (plethysticMap_bijective ht)
/-- Inverse graded plethystic scaling sending `p_m ↦ (1 - t^m)⁻¹ p_m`. -/
noncomputable def plethysticMapInv (F : Type*) [Field F] [CharZero F] {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) : SymmetricFunction F →ₐ[F] SymmetricFunction F :=
  (plethysticEquiv F t ht).symm.toAlgHom
theorem plethysticMapInv_def (F : Type*) [Field F] [CharZero F] {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) :
    plethysticMapInv F ht = (plethysticEquiv F t ht).symm.toAlgHom := (rfl)
@[simp] theorem plethysticEquiv_apply {F : Type*} [Field F] [CharZero F] (t : F)
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (x : SymmetricFunction F) :
    plethysticEquiv F t ht x = plethysticMap F t x := (rfl)
section FieldScalingInv
variable {F : Type*} [Field F] [CharZero F] {t : F} (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0)
@[simp, grind =] theorem plethysticMap_plethysticMapInv (x : SymmetricFunction F) :
    plethysticMap F t (plethysticMapInv F ht x) = x := (plethysticEquiv F t ht).apply_symm_apply x
@[simp, grind =] theorem plethysticMapInv_plethysticMap (x : SymmetricFunction F) :
    plethysticMapInv F ht (plethysticMap F t x) = x := (plethysticEquiv F t ht).symm_apply_apply x
@[simp, grind =] theorem plethysticMapInv_of_stablePsum {m : ℕ} (hm : m ≠ 0) :
    plethysticMapInv F ht (DirectSum.of _ m (stablePsum F hm)) =
      (1 - t ^ m)⁻¹ • DirectSum.of _ m (stablePsum F hm) := by
  apply (plethysticEquiv F t ht).injective
  rw [plethysticEquiv_apply, plethysticEquiv_apply, plethysticMap_plethysticMapInv, map_smul,
    plethysticMap_of_stablePsum, smul_smul, inv_mul_cancel₀ (ht m (Nat.pos_of_ne_zero hm)),
    one_smul]
theorem plethysticMapInv_omega (x : SymmetricFunction F) :
    plethysticMapInv F ht (SymmetricFunction.omega F x) =
      SymmetricFunction.omega F (plethysticMapInv F ht x) := by
  apply (plethysticEquiv F t ht).injective; simp [plethysticMap_omega]
@[simp, grind =] theorem plethysticMapInv_qGen (n : ℕ) :
    plethysticMapInv F ht (qGen F t n) = DirectSum.of _ n (stableHsymm F n) := by
  rw [← plethysticMap_of_stableHsymm, plethysticMapInv_plethysticMap]
@[simp, grind =] theorem plethysticMapInv_bGen (n : ℕ) :
    plethysticMapInv F ht (bGen F t n) = DirectSum.of _ n (stableEsymm F n) := by
  rw [← plethysticMap_of_stableEsymm, plethysticMapInv_plethysticMap]
end FieldScalingInv
end PlethysticScaling

section DeformedInner
variable (F : Type*) [Field F] [CharZero F]
/-- Graded `t`-deformed Hall inner product on `SymmetricFunction F`, extending
`TauCeti.stableHallInnerDeformed` orthogonally across homogeneous degrees. -/
noncomputable def deformedInner (t : F) : LinearMap.BilinForm F (SymmetricFunction F) :=
  DirectSum.toModule F ℕ _ fun n ↦ LinearMap.compl₂ (TauCeti.stableHallInnerDeformed F n t)
    (DirectSum.component F ℕ (fun m ↦ stableSymmetricSubmodule F m) n)
theorem deformedInner_def (t : F) : deformedInner F t = DirectSum.toModule F ℕ _ fun n ↦
    LinearMap.compl₂ (TauCeti.stableHallInnerDeformed F n t)
      (DirectSum.component F ℕ (fun m ↦ stableSymmetricSubmodule F m) n) := (rfl)
variable {F}
@[simp, grind =] theorem deformedInner_of_left (t : F) (n : ℕ)
    (f : stableSymmetricSubmodule F n) (y : SymmetricFunction F) :
    deformedInner F t (DirectSum.of _ n f) y = TauCeti.stableHallInnerDeformed F n t f (y n) := by
  change (deformedInner F t (DirectSum.lof F ℕ (fun m ↦ stableSymmetricSubmodule F m) n f)) y = _
  rw [deformedInner_def, DirectSum.toModule_lof, LinearMap.compl₂_apply,
    ← DirectSum.apply_eq_component]
theorem deformedInner_comm (t : F) (x y : SymmetricFunction F) :
    deformedInner F t x y = deformedInner F t y x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | of n f =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add _ _ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
    | of m g =>
      obtain rfl | h := eq_or_ne n m
      · simp [TauCeti.stableHallInnerDeformed_comm]
      · simp [DirectSum.of_eq_of_ne, h, h.symm]
@[simp, grind =] theorem deformedInner_of_right (t : F) (x : SymmetricFunction F) (n : ℕ)
    (g : stableSymmetricSubmodule F n) :
    deformedInner F t x (DirectSum.of _ n g) = TauCeti.stableHallInnerDeformed F n t (x n) g := by
  rw [deformedInner_comm, deformedInner_of_left, TauCeti.stableHallInnerDeformed_comm]
theorem deformedInner_of_same (t : F) (n : ℕ) (f g : stableSymmetricSubmodule F n) :
    deformedInner F t (DirectSum.of _ n f) (DirectSum.of _ n g) =
      TauCeti.stableHallInnerDeformed F n t f g := by
  rw [deformedInner_of_left, DirectSum.of_eq_same]
theorem deformedInner_of_ne (t : F) {n m : ℕ} (hnm : n ≠ m) (f : stableSymmetricSubmodule F n)
    (g : stableSymmetricSubmodule F m) :
    deformedInner F t (DirectSum.of _ n f) (DirectSum.of _ m g) = 0 := by
  rw [deformedInner_of_left, DirectSum.of_eq_of_ne _ _ _ hnm, map_zero]
variable (F) in
theorem isSymm_deformedInner (t : F) : (deformedInner F t).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr (deformedInner_comm t)
variable (F) in
@[simp] theorem deformedInner_zero : deformedInner F 0 = SymmetricFunction.hallInner F := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n f => rw [deformedInner_of_left, SymmetricFunction.hallInner_of_left,
      TauCeti.stableHallInnerDeformed_zero_eq_stableHallInner]
  | add _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
theorem deformedInner_plethysticMap_of_left {n : ℕ} {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 n, 1 - t ^ k ≠ 0) (f : stableSymmetricSubmodule F n)
    (y : SymmetricFunction F) : deformedInner F t (plethysticMap F t (DirectSum.of _ n f)) y =
      SymmetricFunction.hallInner F (DirectSum.of _ n f) y := by
  rw [plethysticMap_of, deformedInner_of_left, SymmetricFunction.hallInner_of_left,
    TauCeti.stableHallInnerDeformed_plethysticScale_left ht]
theorem deformedInner_plethysticMap_left {t : F} (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0)
    (x y : SymmetricFunction F) :
    deformedInner F t (plethysticMap F t x) y = SymmetricFunction.hallInner F x y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n f =>
    exact deformedInner_plethysticMap_of_left (fun k hk ↦ ht k (Finset.mem_Icc.mp hk).1) f y
  | add _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
theorem deformedInner_eq_hallInner_plethysticMapInv_left {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (x y : SymmetricFunction F) :
    deformedInner F t x y = SymmetricFunction.hallInner F (plethysticMapInv F ht x) y := by
  conv_lhs => rw [← plethysticMap_plethysticMapInv ht x]
  exact deformedInner_plethysticMap_left ht _ y
theorem deformedInner_eq_hallInner_plethysticMapInv_right {t : F}
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (x y : SymmetricFunction F) :
    deformedInner F t x y = SymmetricFunction.hallInner F x (plethysticMapInv F ht y) := by
  rw [deformedInner_comm, deformedInner_eq_hallInner_plethysticMapInv_left ht,
    SymmetricFunction.hallInner_comm]
/-- Nondegeneracy of `deformedInner F t` when `∀ k ≥ 1, 1 - t^k ≠ 0`. -/
theorem deformedInner_nondegenerate {t : F} (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) :
    (deformedInner F t).Nondegenerate := by
  have hl : LinearMap.SeparatingLeft (deformedInner F t) := fun x hx ↦ by
    have hinv : plethysticMapInv F ht x = 0 :=
      (SymmetricFunction.nondegenerate_hallInner (R := F)).1 _ fun y ↦ by
        rw [← deformedInner_eq_hallInner_plethysticMapInv_left ht, hx y]
    rw [← plethysticMap_plethysticMapInv ht x, hinv, map_zero]
  exact ⟨hl, fun y hy ↦ hl y fun x ↦ (deformedInner_comm t y x).trans (hy x)⟩
private theorem stableHallInnerDeformed_stableOmega {n : ℕ} (t : F)
    (f g : stableSymmetricSubmodule F n) :
    TauCeti.stableHallInnerDeformed F n t (stableOmega F n f) (stableOmega F n g) =
      TauCeti.stableHallInnerDeformed F n t f g := by
  have heq : (TauCeti.stableHallInnerDeformed F n t).compl₁₂ (stableOmega F n).toLinearMap
      (stableOmega F n).toLinearMap = TauCeti.stableHallInnerDeformed F n t :=
    LinearMap.BilinForm.ext_basis (stablePsumBasis F n) fun ρ ρ' ↦ by
      simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, stablePsumBasis_apply,
        stableOmega_stablePsumPart, map_smul, LinearMap.smul_apply,
        stableHallInnerDeformed_stablePsumPart, smul_eq_mul]
      by_cases h : ρ = ρ' <;> simp [h, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  exact congrFun (congrArg DFunLike.coe (LinearMap.congr_fun heq f)) g
/-- Isometry of `SymmetricFunction.omega` with respect to `deformedInner F t`. -/
@[simp, grind =] theorem deformedInner_omega (t : F) (x y : SymmetricFunction F) :
    deformedInner F t (SymmetricFunction.omega F x) (SymmetricFunction.omega F y) =
      deformedInner F t x y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n f => rw [SymmetricFunction.omega_of, deformedInner_of_left,
      SymmetricFunction.omega_apply_degree, stableHallInnerDeformed_stableOmega,
      deformedInner_of_left]
  | add _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
/-- Biorthogonality `(q_μ(X; t), m_λ(X))_t = δ_{μ,λ}` (`main.tex` L285). -/
theorem deformedInner_qPart_stableMsymm {m : ℕ} {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 m, 1 - t ^ k ≠ 0) (μ lam : m.Partition) :
    deformedInner F t (qPart F t μ) (DirectSum.of _ m (stableMsymm F lam)) =
      if μ = lam then 1 else 0 := by
  rw [← plethysticMap_of_stableHsymmPart, deformedInner_plethysticMap_of_left ht,
    SymmetricFunction.hallInner_of_same, stableHallInner_stableHsymmPart_stableMsymm]
theorem deformedInner_qPart_stableMsymm_of_ne {n m : ℕ} (hnm : n ≠ m) (t : F) (μ : n.Partition)
    (lam : m.Partition) :
    deformedInner F t (qPart F t μ) (DirectSum.of _ m (stableMsymm F lam)) = 0 := by
  rw [← plethysticMap_of_stableHsymmPart, plethysticMap_of, deformedInner_of_ne t hnm]
/-- Dual biorthogonality `(b_μ(X; t), f_λ(X))_t = δ_{μ,λ}` (`main.tex` L287). -/
theorem deformedInner_bPart_stableForgotten {m : ℕ} {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 m, 1 - t ^ k ≠ 0) (μ lam : m.Partition) :
    deformedInner F t (bPart F t μ) (DirectSum.of _ m (stableForgotten F lam)) =
      if μ = lam then 1 else 0 := by
  rw [← omega_qPart, ← SymmetricFunction.omega_of_stableMsymm, deformedInner_omega,
    deformedInner_qPart_stableMsymm ht]
theorem deformedInner_bPart_stableForgotten_of_ne {n m : ℕ} (hnm : n ≠ m) (t : F)
    (μ : n.Partition) (lam : m.Partition) :
    deformedInner F t (bPart F t μ) (DirectSum.of _ m (stableForgotten F lam)) = 0 := by
  rw [← omega_qPart, ← SymmetricFunction.omega_of_stableMsymm, deformedInner_omega,
    deformedInner_qPart_stableMsymm_of_ne hnm]
end DeformedInner

section AdjointOperators
/-- Degree-`N` restriction of the Hall adjoint `f^{⊥_0}`. -/
noncomputable def symAdjointDeg (R : Type*) [CommRing R] (f : SymmetricFunction R) (N : ℕ) :
    stableSymmetricSubmodule R N →ₗ[R] SymmetricFunction R where
  toFun g₀ := ∑ m ∈ Finset.range (N + 1), ∑ ν : m.Partition,
    SymmetricFunction.hallInner R (DirectSum.lof R ℕ (fun n ↦ stableSymmetricSubmodule R n) N g₀)
      (f * DirectSum.of (fun n ↦ stableSymmetricSubmodule R n) m (stableSchur R ν)) •
      DirectSum.of (fun n ↦ stableSymmetricSubmodule R n) m (stableSchur R ν)
  map_add' _ _ := by simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_assoc, Finset.smul_sum]
/-- Undeformed Hall adjoint `f^{⊥_0}`, characterized by `⟨f^{⊥_0} g, h⟩_0 = ⟨g, f * h⟩_0`. -/
noncomputable def symAdjoint (R : Type*) [CommRing R] :
    SymmetricFunction R →ₗ[R] SymmetricFunction R →ₗ[R] SymmetricFunction R where
  toFun f := DirectSum.toModule R ℕ _ (symAdjointDeg R f)
  map_add' _ _ := DirectSum.linearMap_ext R fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.add_apply, symAdjointDeg,
      LinearMap.coe_mk, AddHom.coe_mk, add_mul, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := DirectSum.linearMap_ext R fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.smul_apply,
      RingHom.id_apply, symAdjointDeg, LinearMap.coe_mk, AddHom.coe_mk, smul_mul_assoc,
      map_smul, smul_assoc, Finset.smul_sum]
theorem symAdjoint_def (R : Type*) [CommRing R] (f : SymmetricFunction R) :
    symAdjoint R f = DirectSum.toModule R ℕ _ (symAdjointDeg R f) := (rfl)
section CommRingAdjoint
variable {R : Type*} [CommRing R]
@[simp] theorem symAdjoint_of (f : SymmetricFunction R) (N : ℕ)
    (g₀ : stableSymmetricSubmodule R N) :
    symAdjoint R f (DirectSum.of _ N g₀) = symAdjointDeg R f N g₀ := by
  change symAdjoint R f (DirectSum.lof R ℕ (fun n ↦ stableSymmetricSubmodule R n) N g₀) = _
  rw [symAdjoint_def, DirectSum.toModule_lof]
private theorem hallInner_of_mul_of_gt {N k : ℕ} (hNk : N < k) (g₀ : stableSymmetricSubmodule R N)
    (f : SymmetricFunction R) (h₀ : stableSymmetricSubmodule R k) :
    SymmetricFunction.hallInner R (DirectSum.of _ N g₀) (f * DirectSum.of _ k h₀) = 0 := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | of d _ => rw [DirectSum.of_mul_of, SymmetricFunction.hallInner_of_ne (by omega)]
  | add _ _ hf₁ hf₂ => rw [add_mul, map_add, hf₁, hf₂, add_zero]
/-- Defining Hall adjointness of `symAdjoint`: `⟨f^{⊥_0} g, h⟩_0 = ⟨g, f * h⟩_0`. -/
theorem hallInner_symAdjoint (f g h : SymmetricFunction R) :
    SymmetricFunction.hallInner R (symAdjoint R f g) h =
      SymmetricFunction.hallInner R g (f * h) := by
  induction g using DirectSum.induction_on with
  | zero => simp
  | add _ _ hg₁ hg₂ => simp only [map_add, LinearMap.add_apply, hg₁, hg₂]
  | of N g₀ =>
    rw [symAdjoint_of]; induction h using DirectSum.induction_on with
    | zero => simp
    | add _ _ hh₁ hh₂ => rw [map_add, mul_add, map_add, hh₁, hh₂]
    | of k h₀ =>
      rw [← (stableSchurBasis R k).sum_repr h₀, map_sum, map_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [stableSchurBasis_apply, DirectSum.of_smul, map_smul, mul_smul_comm, map_smul]
      refine congrArg (_ • ·) ?_
      simp only [symAdjointDeg, LinearMap.coe_mk, AddHom.coe_mk, DirectSum.lof_eq_of,
        map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      by_cases hk : k ≤ N
      · rw [Finset.sum_eq_single k, Finset.sum_eq_single κ]
        · rw [SymmetricFunction.hallInner_of_same, stableHallInner_stableSchur]; simp
        · intro ν _ hνκ; rw [SymmetricFunction.hallInner_of_same, stableHallInner_stableSchur]
          simp [hνκ]
        · intro hmem; exact absurd (Finset.mem_univ κ) hmem
        · intro m _ hmk; exact Finset.sum_eq_zero fun _ _ ↦ by
            rw [SymmetricFunction.hallInner_of_ne hmk, mul_zero]
        · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem
      · rw [hallInner_of_mul_of_gt (Nat.lt_of_not_ge hk)]
        refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
        have hmk : m ≠ k := by have := Finset.mem_range.mp hm; omega
        rw [SymmetricFunction.hallInner_of_ne hmk, mul_zero]
theorem eq_symAdjoint_iff {f g y : SymmetricFunction R} : y = symAdjoint R f g ↔
    ∀ h : SymmetricFunction R,
      SymmetricFunction.hallInner R y h = SymmetricFunction.hallInner R g (f * h) :=
  ⟨fun hy h ↦ hy ▸ hallInner_symAdjoint f g h,
   fun hh ↦ sub_eq_zero.mp <| (SymmetricFunction.nondegenerate_hallInner (R := R)).1 _ fun h ↦ by
     rw [map_sub, LinearMap.sub_apply, hh h, hallInner_symAdjoint, sub_self]⟩
@[simp] theorem symAdjoint_one : symAdjoint R 1 = LinearMap.id :=
  LinearMap.ext fun _ ↦ (eq_symAdjoint_iff.mpr fun _ ↦ by rw [LinearMap.id_apply, one_mul]).symm
/-- Multiplicativity `(f₁ * f₂)^{⊥_0} = f₂^{⊥_0} ∘ f₁^{⊥_0}`. -/
theorem symAdjoint_mul (f₁ f₂ : SymmetricFunction R) :
    symAdjoint R (f₁ * f₂) = (symAdjoint R f₂).comp (symAdjoint R f₁) :=
  LinearMap.ext fun _ ↦ (eq_symAdjoint_iff.mpr fun _ ↦ by
    rw [LinearMap.comp_apply, hallInner_symAdjoint, hallInner_symAdjoint, mul_assoc]).symm
theorem symAdjoint_comm (f₁ f₂ : SymmetricFunction R) :
    (symAdjoint R f₁).comp (symAdjoint R f₂) = (symAdjoint R f₂).comp (symAdjoint R f₁) := by
  rw [← symAdjoint_mul, mul_comm, symAdjoint_mul]
/-- `ω`-conjugation `(ω f)^{⊥_0} (ω g) = ω (f^{⊥_0} g)`. -/
theorem symAdjoint_omega (f g : SymmetricFunction R) :
    symAdjoint R (SymmetricFunction.omega R f) (SymmetricFunction.omega R g) =
      SymmetricFunction.omega R (symAdjoint R f g) :=
  (eq_symAdjoint_iff.mpr fun h ↦ by
    conv_lhs => rw [← SymmetricFunction.omega_omega h, SymmetricFunction.hallInner_omega,
      hallInner_symAdjoint, ← SymmetricFunction.hallInner_omega, map_mul,
      SymmetricFunction.omega_omega]).symm
private theorem le_partitionFirstPart_of_interlacedBy {m s : ℕ} {μ : (m + s).Partition}
    {ν : m.Partition} (h : (ofPartition μ).InterlacedBy (ofPartition ν)) :
    s ≤ partitionFirstPart μ := by
  let K := max ((ofPartition μ).colLen 0) ((ofPartition ν).colLen 0)
  have hK1 : (ofPartition μ).colLen 0 ≤ K := le_max_left _ _
  have hK2 : (ofPartition ν).colLen 0 ≤ K := le_max_right _ _
  have hμ := (ofPartition μ).card_eq_sum_range_rowLen (hK1.trans (Nat.le_succ K))
  have hν := (ofPartition ν).card_eq_sum_range_rowLen hK2
  rw [card_ofPartition, Finset.sum_range_succ'] at hμ; rw [card_ofPartition] at hν
  have hle : ∑ i ∈ Finset.range K, (ofPartition μ).rowLen (i + 1) ≤
      ∑ i ∈ Finset.range K, (ofPartition ν).rowLen i :=
    Finset.sum_le_sum fun i _ ↦ h.rowLen_succ_le i
  rw [partitionFirstPart_def]; omega
/-- Pieri vanishing: `h_s^{⊥_0} s_λ = 0` whenever `s > λ₁`. -/
theorem symAdjoint_of_stableHsymm_gt_zero {n s : ℕ} {lam : n.Partition}
    (hs : s > partitionFirstPart lam) : symAdjoint R (DirectSum.of _ s (stableHsymm R s))
      (DirectSum.of _ n (stableSchur R lam)) = 0 := by
  symm; refine eq_symAdjoint_iff.mpr fun h ↦ ?_; rw [map_zero, LinearMap.zero_apply]
  induction h using DirectSum.induction_on with
  | zero => simp
  | add _ _ hh₁ hh₂ => rw [mul_add, map_add, ← hh₁, ← hh₂, add_zero]
  | of m h₀ =>
    have hschur (ν : m.Partition) :
        SymmetricFunction.hallInner R (DirectSum.of _ n (stableSchur R lam))
          (DirectSum.of _ s (stableHsymm R s) * DirectSum.of _ m (stableSchur R ν)) = 0 := by
      rw [SymmetricFunction.of_stableHsymm_mul_of_stableSchur, map_sum]
      refine Finset.sum_eq_zero fun μ hμ ↦ ?_; obtain rfl | hne := eq_or_ne n (m + s)
      · rw [SymmetricFunction.hallInner_of_same, stableHallInner_stableSchur]
        have hne_part : lam ≠ μ := fun heq ↦ absurd
          (heq ▸ le_partitionFirstPart_of_interlacedBy (Finset.mem_filter.mp hμ).2)
          (not_le_of_gt hs)
        simp [hne_part]
      · exact SymmetricFunction.hallInner_of_ne hne _ _
    rw [← (stableSchurBasis R m).sum_repr h₀, map_sum, Finset.mul_sum, map_sum]
    refine (Finset.sum_eq_zero fun ν _ ↦ ?_).symm
    rw [stableSchurBasis_apply, DirectSum.of_smul, mul_smul_comm, map_smul, hschur ν, smul_zero]
private theorem partitionFirstPart_le_of_dominates {n : ℕ} {lam ν : n.Partition}
    (hdom : lam.Dominates ν) : partitionFirstPart ν ≤ partitionFirstPart lam := by
  have h1 := Nat.Partition.dominates_iff.mp hdom 1
  have htake : ∀ l : List ℕ, (l.take 1).sum = l.getD 0 0 := fun l ↦ by cases l <;> simp
  rw [htake, htake, ← partitionFirstPart_eq_getD, ← partitionFirstPart_eq_getD] at h1; exact h1
private theorem stableSchurBasis_repr_stableHallLittlewoodP_eq_zero {n : ℕ} (lam ν : n.Partition)
    (t : R) (hnd : ¬ lam.Dominates ν) :
    (stableSchurBasis R n).repr (TauCeti.stableHallLittlewoodP R lam t) ν = 0 := by
  rw [stableSchurBasis_repr_apply (le_rfl : n ≤ n)]
  have hproj : stableSymmetricProj R n n (TauCeti.stableHallLittlewoodP R lam t) =
      ⟨hallLittlewoodP R n (ofPartition lam) t,
        hallLittlewoodP_mem_symmetricHomogeneousSubmodule lam t⟩ :=
    Subtype.ext (coe_stableSymmetricProj_stableHallLittlewoodP lam t)
  rw [hproj]; exact schurPolyBasis_repr_hallLittlewoodP_eq_zero_of_not_dominates
    ⟨lam, by simpa using lam.card_parts_le⟩
    (partitionEquivSchurIndex (Fin n) n (by simp) ν) t (by simpa using hnd)
theorem symAdjoint_of_stableHsymm_stableHallLittlewoodP_eq_zero_of_gt (t : R) {n s : ℕ}
    {lam : n.Partition} (hs : s > partitionFirstPart lam) :
    symAdjoint R (DirectSum.of _ s (stableHsymm R s))
      (DirectSum.of _ n (TauCeti.stableHallLittlewoodP R lam t)) = 0 := by
  rw [← (stableSchurBasis R n).sum_repr (TauCeti.stableHallLittlewoodP R lam t), map_sum, map_sum]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_; rw [stableSchurBasis_apply, DirectSum.of_smul, map_smul]
  by_cases hdom : lam.Dominates ν
  · rw [symAdjoint_of_stableHsymm_gt_zero
      (lt_of_le_of_lt (partitionFirstPart_le_of_dominates hdom) hs), smul_zero]
  · rw [stableSchurBasis_repr_stableHallLittlewoodP_eq_zero lam ν t hdom, zero_smul]
end CommRingAdjoint
/-- `t`-deformed adjoint `f^{⊥_t} := (φ_t⁻¹ f)^{⊥_0}` on `SymmetricFunction F`. -/
noncomputable def deformedAdjoint (F : Type*) [Field F] [CharZero F] (t : F)
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) :
    SymmetricFunction F →ₗ[F] SymmetricFunction F →ₗ[F] SymmetricFunction F :=
  (symAdjoint F).comp (plethysticMapInv F ht).toLinearMap
theorem deformedAdjoint_def (F : Type*) [Field F] [CharZero F] (t : F)
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) :
    deformedAdjoint F t ht = (symAdjoint F).comp (plethysticMapInv F ht).toLinearMap := (rfl)
theorem deformedAdjoint_apply {F : Type*} [Field F] [CharZero F] (t : F)
    (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) (f : SymmetricFunction F) :
    deformedAdjoint F t ht f = symAdjoint F (plethysticMapInv F ht f) := (rfl)
section FieldDeformedAdjoint
variable {F : Type*} [Field F] [CharZero F] {t : F} (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0)
/-- Defining deformed adjointness: `(f^{⊥_t} g, h)_t = (g, f * h)_t` (`main.tex` L306). -/
theorem deformedInner_deformedAdjoint (f g h : SymmetricFunction F) :
    deformedInner F t (deformedAdjoint F t ht f g) h = deformedInner F t g (f * h) := by
  rw [deformedAdjoint_apply, deformedInner_eq_hallInner_plethysticMapInv_right ht,
    hallInner_symAdjoint, ← map_mul, ← deformedInner_eq_hallInner_plethysticMapInv_right ht]
@[simp] theorem deformedAdjoint_one : deformedAdjoint F t ht 1 = LinearMap.id := by
  rw [deformedAdjoint_apply, map_one, symAdjoint_one]
/-- Multiplicativity `(f₁ * f₂)^{⊥_t} = f₂^{⊥_t} ∘ f₁^{⊥_t}`. -/
theorem deformedAdjoint_mul (f₁ f₂ : SymmetricFunction F) : deformedAdjoint F t ht (f₁ * f₂) =
    (deformedAdjoint F t ht f₂).comp (deformedAdjoint F t ht f₁) := by
  rw [deformedAdjoint_apply, map_mul, symAdjoint_mul]; rfl
theorem deformedAdjoint_comm (f₁ f₂ : SymmetricFunction F) :
    (deformedAdjoint F t ht f₁).comp (deformedAdjoint F t ht f₂) =
      (deformedAdjoint F t ht f₂).comp (deformedAdjoint F t ht f₁) := by
  rw [← deformedAdjoint_mul, mul_comm, deformedAdjoint_mul]
/-- `ω`-conjugation `(ω f)^{⊥_t} (ω g) = ω (f^{⊥_t} g)`. -/
theorem deformedAdjoint_omega (f g : SymmetricFunction F) :
    deformedAdjoint F t ht (SymmetricFunction.omega F f) (SymmetricFunction.omega F g) =
      SymmetricFunction.omega F (deformedAdjoint F t ht f g) := by
  rw [deformedAdjoint_apply, plethysticMapInv_omega, symAdjoint_omega]; rfl
/-- Single-row reduction `q_n^{⊥_t} = h_n^{⊥_0}`. -/
@[simp, grind =] theorem deformedAdjoint_qGen (n : ℕ) :
    deformedAdjoint F t ht (qGen F t n) = symAdjoint F (DirectSum.of _ n (stableHsymm F n)) := by
  rw [deformedAdjoint_apply, plethysticMapInv_qGen]
/-- Single-row dual reduction `b_n^{⊥_t} = e_n^{⊥_0}`. -/
@[simp, grind =] theorem deformedAdjoint_bGen (n : ℕ) :
    deformedAdjoint F t ht (bGen F t n) = symAdjoint F (DirectSum.of _ n (stableEsymm F n)) := by
  rw [deformedAdjoint_apply, plethysticMapInv_bGen]
/-- Support bound: `q_s^{⊥_t} Q_λ = 0` whenever `s > λ₁`. -/
theorem qGen_adjoint_stableHallLittlewoodQ_eq_zero_of_gt {n s : ℕ} {lam : n.Partition}
    (hs : s > partitionFirstPart lam) : deformedAdjoint F t ht (qGen F t s)
      (DirectSum.of _ n (TauCeti.stableHallLittlewoodQ F lam t)) = 0 := by
  rw [deformedAdjoint_qGen, TauCeti.stableHallLittlewoodQ_def, DirectSum.of_smul, map_smul,
    symAdjoint_of_stableHsymm_stableHallLittlewoodP_eq_zero_of_gt t hs, smul_zero]
end FieldDeformedAdjoint
end AdjointOperators

section SkewFunctions
variable (F : Type*) [Field F] [CharZero F] (t : F)
/-- Skew Hall-Littlewood function `Q_{λ/μ}(X; t)` defined by `c_μ(t) Q_{λ/μ} = Q_μ^{⊥_t} Q_λ`. -/
noncomputable def hlSkewQ (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) {n m : ℕ}
    (lam : n.Partition) (μ : m.Partition) : SymmetricFunction F :=
  (hlC t μ)⁻¹ • deformedAdjoint F t ht (hlQ F t μ) (hlQ F t lam)
theorem hlSkewQ_def (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) {n m : ℕ}
    (lam : n.Partition) (μ : m.Partition) : hlSkewQ F t ht lam μ =
      (hlC t μ)⁻¹ • deformedAdjoint F t ht (hlQ F t μ) (hlQ F t lam) := (rfl)
/-- Dual skew function `B_{λ/μ}(X; t)` defined by `c_μ(t) B_{λ/μ} = B_μ^{⊥_t} B_λ`. -/
noncomputable def hlSkewB (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) {n m : ℕ}
    (lam : n.Partition) (μ : m.Partition) : SymmetricFunction F :=
  (hlC t μ)⁻¹ • deformedAdjoint F t ht (hlB F t μ) (hlB F t lam)
theorem hlSkewB_def (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0) {n m : ℕ}
    (lam : n.Partition) (μ : m.Partition) : hlSkewB F t ht lam μ =
      (hlC t μ)⁻¹ • deformedAdjoint F t ht (hlB F t μ) (hlB F t lam) := (rfl)
variable {F t} (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0)
theorem hlC_smul_hlSkewQ {n m : ℕ} (lam : n.Partition) (μ : m.Partition) :
    hlC t μ • hlSkewQ F t ht lam μ = deformedAdjoint F t ht (hlQ F t μ) (hlQ F t lam) := by
  rw [hlSkewQ_def, smul_smul, mul_inv_cancel₀ (hlC_ne_zero ht μ), one_smul]
theorem hlC_smul_hlSkewB {n m : ℕ} (lam : n.Partition) (μ : m.Partition) :
    hlC t μ • hlSkewB F t ht lam μ = deformedAdjoint F t ht (hlB F t μ) (hlB F t lam) := by
  rw [hlSkewB_def, smul_smul, mul_inv_cancel₀ (hlC_ne_zero ht μ), one_smul]
/-- Corrected skew inner product `c_μ(t) (Q_{λ/μ}, Q_ν)_t = (Q_λ, Q_μ Q_ν)_t`. -/
theorem hlC_mul_deformedInner_hlSkewQ {n m k : ℕ} (lam : n.Partition) (μ : m.Partition)
    (ν : k.Partition) : hlC t μ * deformedInner F t (hlSkewQ F t ht lam μ) (hlQ F t ν) =
      deformedInner F t (hlQ F t lam) (hlQ F t μ * hlQ F t ν) := by
  rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, hlC_smul_hlSkewQ,
    deformedInner_deformedAdjoint]
theorem deformedInner_hlSkewQ {n m k : ℕ} (lam : n.Partition) (μ : m.Partition)
    (ν : k.Partition) : deformedInner F t (hlSkewQ F t ht lam μ) (hlQ F t ν) =
      (hlC t μ)⁻¹ * deformedInner F t (hlQ F t lam) (hlQ F t μ * hlQ F t ν) := by
  rw [← hlC_mul_deformedInner_hlSkewQ ht, inv_mul_cancel_left₀ (hlC_ne_zero ht μ)]
/-- Corrected dual skew inner product `c_μ(t) (B_{λ/μ}, B_ν)_t = (B_λ, B_μ B_ν)_t`. -/
theorem hlC_mul_deformedInner_hlSkewB {n m k : ℕ} (lam : n.Partition) (μ : m.Partition)
    (ν : k.Partition) : hlC t μ * deformedInner F t (hlSkewB F t ht lam μ) (hlB F t ν) =
      deformedInner F t (hlB F t lam) (hlB F t μ * hlB F t ν) := by
  rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, hlC_smul_hlSkewB,
    deformedInner_deformedAdjoint]
theorem deformedInner_hlSkewB {n m k : ℕ} (lam : n.Partition) (μ : m.Partition)
    (ν : k.Partition) : deformedInner F t (hlSkewB F t ht lam μ) (hlB F t ν) =
      (hlC t μ)⁻¹ * deformedInner F t (hlB F t lam) (hlB F t μ * hlB F t ν) := by
  rw [← hlC_mul_deformedInner_hlSkewB ht, inv_mul_cancel_left₀ (hlC_ne_zero ht μ)]
/-- `ω(Q_{λ/μ}) = B_{λ/μ}` (`main.tex` L300). -/
@[simp, grind =] theorem omega_hlSkewQ {n m : ℕ} (lam : n.Partition) (μ : m.Partition) :
    SymmetricFunction.omega F (hlSkewQ F t ht lam μ) = hlSkewB F t ht lam μ := by
  rw [hlSkewQ_def, hlSkewB_def, map_smul, ← deformedAdjoint_omega, omega_hlQ, omega_hlQ]
@[simp, grind =] theorem omega_hlSkewB {n m : ℕ} (lam : n.Partition) (μ : m.Partition) :
    SymmetricFunction.omega F (hlSkewB F t ht lam μ) = hlSkewQ F t ht lam μ := by
  rw [← omega_hlSkewQ, SymmetricFunction.omega_omega]
/-- Single-row skewing `q_s^{⊥_t} Q_λ = (1 - t) Q_{λ/(s)}` for `s > 0` (`main.tex` eq. (8)). -/
theorem qGen_adjoint_hlQ_pos {n s : ℕ} (hs : 0 < s) (lam : n.Partition) :
    deformedAdjoint F t ht (qGen F t s) (hlQ F t lam) =
      (1 - t) • hlSkewQ F t ht lam (Nat.Partition.indiscrete s) := by
  rw [← hlQ_indiscrete t hs.ne', ← hlC_smul_hlSkewQ ht, hlC_indiscrete t hs]
theorem qGen_zero_adjoint_hlQ {n : ℕ} (lam : n.Partition) :
    deformedAdjoint F t ht (qGen F t 0) (hlQ F t lam) = hlQ F t lam := by
  rw [qGen_zero, deformedAdjoint_one, LinearMap.id_apply]
end SkewFunctions

section PlethysticShifts
/-- Constant inclusion `SymmetricFunction R →ₐ[R] LaurentPolynomial (SymmetricFunction R)`. -/
noncomputable def laurentCAlgHom (R : Type*) [CommRing R] :
    SymmetricFunction R →ₐ[R] LaurentPolynomial (SymmetricFunction R) :=
  { LaurentPolynomial.C with commutes' := fun _ ↦ rfl }
/-- Single-variable evaluation `f ↦ f[z]` sending `z` to `LaurentPolynomial.T 1`. -/
noncomputable def evalZAlgHom (R : Type*) [CommRing R] :
    SymmetricFunction R →ₐ[R] LaurentPolynomial (SymmetricFunction R) :=
  (MvPolynomial.aeval fun _ : Fin 1 ↦
    (LaurentPolynomial.T 1 : LaurentPolynomial (SymmetricFunction R))).comp
    (SymmetricFunction.specialization R 1)
theorem evalZAlgHom_def (R : Type*) [CommRing R] : evalZAlgHom R =
    (MvPolynomial.aeval fun _ : Fin 1 ↦
      (LaurentPolynomial.T 1 : LaurentPolynomial (SymmetricFunction R))).comp
      (SymmetricFunction.specialization R 1) := (rfl)
/-- Single-variable plethystic addition `F ↦ F[X + z]` sending `p_m ↦ p_m + z^m` (`m ≥ 1`). -/
noncomputable def plethysticAddZ (R : Type*) [CommRing R] :
    SymmetricFunction R →ₐ[R] LaurentPolynomial (SymmetricFunction R) :=
  SymmetricFunction.plethysmAdd (laurentCAlgHom R) (evalZAlgHom R)
theorem plethysticAddZ_def (R : Type*) [CommRing R] :
    plethysticAddZ R = SymmetricFunction.plethysmAdd (laurentCAlgHom R) (evalZAlgHom R) := (rfl)
/-- Single-variable plethystic subtraction `F ↦ F[X - z]` sending `p_m ↦ p_m - z^m` (`m ≥ 1`). -/
noncomputable def plethysticSubZ (R : Type*) [CommRing R] :
    SymmetricFunction R →ₐ[R] LaurentPolynomial (SymmetricFunction R) :=
  SymmetricFunction.plethysmSub (laurentCAlgHom R) (evalZAlgHom R)
theorem plethysticSubZ_def (R : Type*) [CommRing R] :
    plethysticSubZ R = SymmetricFunction.plethysmSub (laurentCAlgHom R) (evalZAlgHom R) := (rfl)
/-- Unit `-T 1` in `LaurentPolynomial (SymmetricFunction R)`. -/
noncomputable def laurentNegTUnit (R : Type*) [CommRing R] :
    (LaurentPolynomial (SymmetricFunction R))ˣ :=
  ⟨-LaurentPolynomial.T 1, -LaurentPolynomial.T (-1),
    by rw [neg_mul_neg, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [neg_mul_neg, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩
/-- Involution on `LaurentPolynomial (SymmetricFunction R)` applying `SymmetricFunction.omega`
to coefficients while negating `z = T 1 ↦ -T 1`. -/
noncomputable def laurentOmegaNegZ (R : Type*) [CommRing R] :
    LaurentPolynomial (SymmetricFunction R) →ₐ[R] LaurentPolynomial (SymmetricFunction R) :=
  { LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (SymmetricFunction.omega R).toRingHom)
      (laurentNegTUnit R) with
    commutes' r := by
      change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.C (algebraMap R _ r)) = _
      rw [LaurentPolynomial.eval₂_C, RingHom.comp_apply]
      exact congrArg LaurentPolynomial.C ((SymmetricFunction.omega R).commutes r) }
section CommRingShifts
variable {R : Type*} [CommRing R]
@[simp, grind =] theorem evalZAlgHom_of_stablePsum {m : ℕ} (hm : m ≠ 0) :
    evalZAlgHom R (DirectSum.of _ m (stablePsum R hm)) = LaurentPolynomial.T m := by
  rw [evalZAlgHom_def, AlgHom.comp_apply, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stablePsum, psum, map_sum, Fin.sum_univ_one, map_pow,
    MvPolynomial.aeval_X, LaurentPolynomial.T_pow, mul_one]
@[simp, grind =] theorem evalZAlgHom_of_stableHsymm (n : ℕ) :
    evalZAlgHom R (DirectSum.of _ n (stableHsymm R n)) = LaurentPolynomial.T n := by
  rw [evalZAlgHom_def, AlgHom.comp_apply, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stableHsymm]
  have h := congrArg (PowerSeries.coeff n) (mk_aeval_hsymm_eq_prod_mk_pow (R := R)
    (fun _ : Fin 1 ↦ (LaurentPolynomial.T 1 : LaurentPolynomial (SymmetricFunction R))))
  simpa only [PowerSeries.coeff_mk, Fin.prod_univ_one, LaurentPolynomial.T_pow, mul_one] using h
@[simp, grind =] theorem plethysticAddZ_of_stablePsum {m : ℕ} (hm : m ≠ 0) :
    plethysticAddZ R (DirectSum.of _ m (stablePsum R hm)) =
      LaurentPolynomial.C (DirectSum.of _ m (stablePsum R hm)) + LaurentPolynomial.T m := by
  rw [plethysticAddZ_def, plethysmAdd_of_stablePsum, evalZAlgHom_of_stablePsum]; rfl
@[simp, grind =] theorem plethysticSubZ_of_stablePsum {m : ℕ} (hm : m ≠ 0) :
    plethysticSubZ R (DirectSum.of _ m (stablePsum R hm)) =
      LaurentPolynomial.C (DirectSum.of _ m (stablePsum R hm)) - LaurentPolynomial.T m := by
  rw [plethysticSubZ_def, plethysmSub_of_stablePsum, evalZAlgHom_of_stablePsum]; rfl
theorem plethysticAddZ_of_stableHsymm (n : ℕ) :
    plethysticAddZ R (DirectSum.of _ n (stableHsymm R n)) =
      ∑ k ∈ Finset.range (n + 1), LaurentPolynomial.C (DirectSum.of _ k (stableHsymm R k)) *
        LaurentPolynomial.T ((n - k : ℕ) : ℤ) := by
  rw [plethysticAddZ_def, plethysmAdd_of_stableHsymm_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [evalZAlgHom_of_stableHsymm]; rfl
theorem plethysticSubZ_of_stableEsymm (n : ℕ) :
    plethysticSubZ R (DirectSum.of _ n (stableEsymm R n)) =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) •
        (LaurentPolynomial.C (DirectSum.of _ k (stableEsymm R k)) *
          LaurentPolynomial.T ((n - k : ℕ) : ℤ)) := by
  rw [plethysticSubZ_def, plethysmSub_of_stableEsymm,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [evalZAlgHom_of_stableHsymm]; rfl
@[simp] theorem laurentOmegaNegZ_C (g : SymmetricFunction R) :
    laurentOmegaNegZ R (LaurentPolynomial.C g) =
      LaurentPolynomial.C (SymmetricFunction.omega R g) := LaurentPolynomial.eval₂_C _ _ g
@[simp] theorem laurentOmegaNegZ_T (k : ℤ) :
    laurentOmegaNegZ R (LaurentPolynomial.T k) = (-1 : R) ^ k.natAbs • LaurentPolynomial.T k := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T (n : ℤ)) = _
    rw [LaurentPolynomial.eval₂_T_n, Int.natAbs_natCast]; change (-LaurentPolynomial.T 1) ^ n = _
    rw [neg_eq_neg_one_mul, mul_pow, LaurentPolynomial.T_pow, mul_one, Algebra.smul_def,
      LaurentPolynomial.algebraMap_apply, map_pow, map_neg, map_one, map_pow, map_neg, map_one]
  · change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T (-(n : ℤ))) = _
    rw [LaurentPolynomial.eval₂_T_neg_n, Int.natAbs_neg, Int.natAbs_natCast]
    change (-LaurentPolynomial.T (-1)) ^ n = _
    rw [neg_eq_neg_one_mul, mul_pow, LaurentPolynomial.T_pow, mul_neg_one, Algebra.smul_def,
      LaurentPolynomial.algebraMap_apply, map_pow, map_neg, map_one, map_pow, map_neg, map_one]
@[simp] theorem laurentOmegaNegZ_laurentOmegaNegZ (p : LaurentPolynomial (SymmetricFunction R)) :
    laurentOmegaNegZ R (laurentOmegaNegZ R p) = p := by
  induction p using LaurentPolynomial.induction_on' with
  | add _ _ hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T k g =>
    rw [map_mul, laurentOmegaNegZ_C, laurentOmegaNegZ_T, mul_smul_comm, map_smul, map_mul,
      laurentOmegaNegZ_C, SymmetricFunction.omega_omega, laurentOmegaNegZ_T, mul_smul_comm,
      smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
/-- `ω`-duality for `[X + z]`: `(ω x)[X + z]` equals `laurentOmegaNegZ (x[X - z])`. -/
theorem plethysticAddZ_omega (x : SymmetricFunction R) :
    plethysticAddZ R (SymmetricFunction.omega R x) = laurentOmegaNegZ R (plethysticSubZ R x) :=
  DFunLike.congr_fun (SymmetricFunction.algHom_ext
    (f := (plethysticAddZ R).comp (SymmetricFunction.omega R).toAlgHom)
    (g := (laurentOmegaNegZ R).comp (plethysticSubZ R)) fun _ ↦ by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_of_stableEsymm,
        plethysticAddZ_of_stableHsymm, plethysticSubZ_of_stableEsymm, map_sum, map_smul,
        map_mul, laurentOmegaNegZ_C, laurentOmegaNegZ_T, Int.natAbs_natCast, mul_smul_comm,
        smul_smul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]) x
/-- `ω`-duality for `[X - z]`: `(ω x)[X - z]` equals `laurentOmegaNegZ (x[X + z])`. -/
theorem plethysticSubZ_omega (x : SymmetricFunction R) :
    plethysticSubZ R (SymmetricFunction.omega R x) = laurentOmegaNegZ R (plethysticAddZ R x) := by
  have h := congrArg (laurentOmegaNegZ R) (plethysticAddZ_omega (SymmetricFunction.omega R x))
  rw [SymmetricFunction.omega_omega, laurentOmegaNegZ_laurentOmegaNegZ] at h; exact h.symm
end CommRingShifts
end PlethysticShifts

section HlRatFuncSpec
/-- Graded plethystic equivalence on `Λ(t)` at `t = tVar`. -/
noncomputable abbrev hlPlethysticEquiv :
    SymmetricFunction HlRatFunc ≃ₐ[HlRatFunc] SymmetricFunction HlRatFunc :=
  plethysticEquiv HlRatFunc tVar tVar_pow_cond
/-- Deformed Hall inner product on `Λ(t)` at `t = tVar`. -/
noncomputable abbrev hlDeformedInner :
    LinearMap.BilinForm HlRatFunc (SymmetricFunction HlRatFunc) := deformedInner HlRatFunc tVar
/-- Deformed multiplication adjoint `F^{⊥_t}` on `Λ(t)` at `t = tVar`. -/
noncomputable abbrev hlDeformedAdjoint : SymmetricFunction HlRatFunc →ₗ[HlRatFunc]
    SymmetricFunction HlRatFunc →ₗ[HlRatFunc] SymmetricFunction HlRatFunc :=
  deformedAdjoint HlRatFunc tVar tVar_pow_cond
/-- Skew Hall-Littlewood function `Q_{λ/μ}(X; t)` in `Λ(t)`. -/
noncomputable abbrev hlRatSkewQ {n m : ℕ} (lam : n.Partition) (μ : m.Partition) :
    SymmetricFunction HlRatFunc := hlSkewQ HlRatFunc tVar tVar_pow_cond lam μ
/-- Dual skew function `B_{λ/μ}(X; t)` in `Λ(t)`. -/
noncomputable abbrev hlRatSkewB {n m : ℕ} (lam : n.Partition) (μ : m.Partition) :
    SymmetricFunction HlRatFunc := hlSkewB HlRatFunc tVar tVar_pow_cond lam μ
end HlRatFuncSpec
end Papers.arxiv_2511_01114
