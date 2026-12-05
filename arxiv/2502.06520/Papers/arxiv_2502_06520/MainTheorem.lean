module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Sajal Mukherjee, Pritam
   Chandra Pramanik, "Cancellation of a critical pair in discrete Morse theory and its effect on
   (co)boundary operators", arXiv:2502.06520, https://arxiv.org/abs/2502.06520, DOI:
   https://doi.org/10.1016/j.aam.2026.103094. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06520.SplicingBijection
public import PaperLib.AlgebraicTopology.DiscreteMorse.MorseComplex
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Cancellation of a Critical Pair and Modified (Co)boundary Operators

Formalization of Proposition 3.1, Theorem 1.1 (all four parts plus invertible elementary row-shear
matrices), Remark 3.5 (row scaling and elimination), Section 3.1 transpose duality, and
Theorem 3.3 (all four parts for the co-Morse complex) over arbitrary unital rings `R`, from
`boundary.tex` (`arXiv:2502.06520`), Sections 1 and 3, together
with a joint non-vacuity witness on the 3-simplex `⊤ : AbstractSimplicialComplex (Fin 4)`. All
proofs use standard Lean axioms only.
-/

public section
noncomputable section
namespace Papers.arxiv_2502_06520
open TauCeti.SetLike (Face)
open AbstractSimplicialComplex
open Finsupp (single)
open Matrix
universe u v

private theorem lmap_ext {X Y : Type*} {R : Type v} [Semiring R]
    {f g : (X →₀ R) →ₗ[R] (Y →₀ R)} (h : ∀ x y, f (single x 1) y = g (single x 1) y) : f = g :=
  Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <| Finsupp.ext (h x)

/-! ### 1. Canonical chain/cochain equivalences, projections, inclusions, and bases -/

section ChainMaps
variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair} {m : ℕ}
  {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}
  (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R]

/-- Linear isomorphism between `W`- and `V`-Morse chains in degrees `q ≠ m, m + 1`. -/
def critChainEquivOfNe {q : ℕ} (hq₁ : q ≠ m) (hq₂ : q ≠ m + 1) :
    K.DiscreteMorseChain (K.cancelPair V hpair) R q ≃ₗ[R] K.DiscreteMorseChain V R q :=
  Finsupp.lcongr (hpair.criticalCellEquivOfNe hq₁ hq₂) (LinearEquiv.refl R R)
theorem critChainEquivOfNe_def {q : ℕ} (hq₁ : q ≠ m) (hq₂ : q ≠ m + 1) :
    critChainEquivOfNe hpair R hq₁ hq₂ =
      Finsupp.lcongr (hpair.criticalCellEquivOfNe hq₁ hq₂) (LinearEquiv.refl R R) := by rfl
@[simp] theorem critChainEquivOfNe_single {q : ℕ} (hq₁ : q ≠ m) (hq₂ : q ≠ m + 1)
    (c : K.FieldCriticalCell (K.cancelPair V hpair) q) (r : R) :
    critChainEquivOfNe hpair R hq₁ hq₂ (single c r) =
      single (hpair.criticalCellEquivOfNe hq₁ hq₂ c) r := by simp [critChainEquivOfNe_def]
@[simp] theorem critChainEquivOfNe_symm_single {q : ℕ} (hq₁ : q ≠ m) (hq₂ : q ≠ m + 1)
    (c : K.FieldCriticalCell V q) (r : R) :
    (critChainEquivOfNe hpair R hq₁ hq₂).symm (single c r) =
      single ((hpair.criticalCellEquivOfNe hq₁ hq₂).symm c) r := by simp [critChainEquivOfNe_def]
@[simp] theorem critChainEquivOfNe_apply {q : ℕ} (hq₁ : q ≠ m) (hq₂ : q ≠ m + 1)
    (x : K.DiscreteMorseChain (K.cancelPair V hpair) R q) (c : K.FieldCriticalCell V q) :
    critChainEquivOfNe hpair R hq₁ hq₂ x c =
      x ((hpair.criticalCellEquivOfNe hq₁ hq₂).symm c) := by rfl
@[simp] theorem critChainEquivOfNe_symm_apply {q : ℕ} (hq₁ : q ≠ m) (hq₂ : q ≠ m + 1)
    (x : K.DiscreteMorseChain V R q) (c : K.FieldCriticalCell (K.cancelPair V hpair) q) :
    (critChainEquivOfNe hpair R hq₁ hq₂).symm x c =
      x (hpair.criticalCellEquivOfNe hq₁ hq₂ c) := by rfl

/-- Linear isomorphism between `W`- and `V`-previous-degree Morse chains in degrees
`q ≠ m + 1, m + 2`. -/
def prevChainEquivOfNe : {q : ℕ} → q ≠ m + 1 → q ≠ m + 2 →
    K.MorsePrevChain (K.cancelPair V hpair) R q ≃ₗ[R] K.MorsePrevChain V R q
  | 0, _, _ => LinearEquiv.refl R _
  | _ + 1, hq₁, hq₂ => critChainEquivOfNe hpair R (fun h ↦ hq₁ (congrArg (· + 1) h))
      (fun h ↦ hq₂ (congrArg (· + 1) h))
@[simp] theorem prevChainEquivOfNe_zero (hq₁ : 0 ≠ m + 1) (hq₂ : 0 ≠ m + 2) :
    prevChainEquivOfNe hpair R hq₁ hq₂ = LinearEquiv.refl R _ := by rfl
@[simp] theorem prevChainEquivOfNe_succ {r : ℕ} (hq₁ : r + 1 ≠ m + 1) (hq₂ : r + 1 ≠ m + 2) :
    prevChainEquivOfNe hpair R hq₁ hq₂ = critChainEquivOfNe hpair R
      (fun h ↦ hq₁ (congrArg (· + 1) h)) (fun h ↦ hq₂ (congrArg (· + 1) h)) := by rfl

/-- Canonical embedding of `W`-critical `(m + 1)`-cells into `V`-critical `(m + 1)`-cells. -/
def critUpperIncl (c : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1)) :
    K.FieldCriticalCell V (m + 1) := (hpair.criticalCellUpperEquiv c).1
theorem critUpperIncl_def (c : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1)) :
    critUpperIncl hpair c = (hpair.criticalCellUpperEquiv c).1 := by rfl
@[simp] theorem critUpperIncl_val (c : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1)) :
    (critUpperIncl hpair c).1 = c.1 := by rfl
theorem critUpperIncl_injective : Function.Injective (critUpperIncl hpair) :=
  fun _ _ h ↦ hpair.criticalCellUpperEquiv.injective (Subtype.ext h)
theorem critUpperIncl_ne_sigma0 (c : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1)) :
    (critUpperIncl hpair c).1 ≠ σ₀ := (hpair.criticalCellUpperEquiv c).2

/-- Canonical embedding of `W`-critical `m`-cells into `V`-critical `m`-cells. -/
def critLowerIncl (c : K.FieldCriticalCell (K.cancelPair V hpair) m) : K.FieldCriticalCell V m :=
  (hpair.criticalCellLowerEquiv c).1
theorem critLowerIncl_def (c : K.FieldCriticalCell (K.cancelPair V hpair) m) :
    critLowerIncl hpair c = (hpair.criticalCellLowerEquiv c).1 := by rfl
@[simp] theorem critLowerIncl_val (c : K.FieldCriticalCell (K.cancelPair V hpair) m) :
    (critLowerIncl hpair c).1 = c.1 := by rfl
theorem critLowerIncl_injective : Function.Injective (critLowerIncl hpair) :=
  fun _ _ h ↦ hpair.criticalCellLowerEquiv.injective (Subtype.ext h)
theorem critLowerIncl_ne_tau0 (c : K.FieldCriticalCell (K.cancelPair V hpair) m) :
    (critLowerIncl hpair c).1 ≠ τ₀ := (hpair.criticalCellLowerEquiv c).2

/-- Restriction projection `C_{m+1}^V(K; R) →ₗ[R] C_{m+1}^W(K; R)` dropping the `σ₀`-component. -/
def upperChainProj :
    K.DiscreteMorseChain V R (m + 1) →ₗ[R] K.DiscreteMorseChain (K.cancelPair V hpair) R (m +
      1) where
  toFun c := c.comapDomain (critUpperIncl hpair) (critUpperIncl_injective hpair).injOn
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
theorem upperChainProj_def (c : K.DiscreteMorseChain V R (m + 1)) :
    upperChainProj hpair R c =
      c.comapDomain (critUpperIncl hpair) (critUpperIncl_injective hpair).injOn := by rfl
@[simp] theorem upperChainProj_apply (c : K.DiscreteMorseChain V R (m + 1))
    (σ : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1)) :
    upperChainProj hpair R c σ = c (critUpperIncl hpair σ) := by rfl
@[simp] theorem upperChainProj_single_critUpperIncl
    (σ : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1)) (r : R) :
    upperChainProj hpair R (single (critUpperIncl hpair σ) r) = single σ r := by
  classical
  ext σ'; rw [upperChainProj_apply, Finsupp.single_apply, Finsupp.single_apply,
    if_congr (critUpperIncl_injective hpair).eq_iff rfl rfl]
@[simp] theorem upperChainProj_single_sigma0 (r : R) :
    upperChainProj hpair R (single ⟨σ₀, hpair.isCritical_upper⟩ r) = 0 := by
  ext σ; have hne : (⟨σ₀, hpair.isCritical_upper⟩ : K.FieldCriticalCell V (m + 1)) ≠
      critUpperIncl hpair σ :=
    fun h ↦ critUpperIncl_ne_sigma0 hpair σ (congrArg Subtype.val h.symm)
  simp [hne]

/-- Inclusion `C_{m+1}^W(K; R) →ₗ[R] C_{m+1}^V(K; R)` extending by `0` at `σ₀`. -/
def upperChainIncl :
    K.DiscreteMorseChain (K.cancelPair V hpair) R (m + 1) →ₗ[R] K.DiscreteMorseChain V R (m + 1) :=
  Finsupp.lmapDomain R R (critUpperIncl hpair)
theorem upperChainIncl_def :
    upperChainIncl hpair R = Finsupp.lmapDomain R R (critUpperIncl hpair) := by rfl
@[simp] theorem upperChainIncl_single
    (σ : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1)) (r : R) :
    upperChainIncl hpair R (single σ r) = single (critUpperIncl hpair σ) r := by
  simp [upperChainIncl_def]
@[simp] theorem upperChainIncl_apply_critUpperIncl
    (c : K.DiscreteMorseChain (K.cancelPair V hpair) R (m + 1))
    (σ : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1)) :
    upperChainIncl hpair R c (critUpperIncl hpair σ) = c σ := by
  rw [upperChainIncl_def, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply' Set.univ c (Set.subset_univ _)
    (critUpperIncl_injective hpair).injOn trivial
@[simp] theorem upperChainIncl_apply_sigma0
    (c : K.DiscreteMorseChain (K.cancelPair V hpair) R (m + 1)) :
    upperChainIncl hpair R c ⟨σ₀, hpair.isCritical_upper⟩ = 0 := by
  rw [upperChainIncl_def]; exact Finsupp.mapDomain_of_notMem_range c _ fun ⟨σ, h⟩ ↦
    critUpperIncl_ne_sigma0 hpair σ (congrArg Subtype.val h)

/-- Restriction projection `C_m^V(K; R) →ₗ[R] C_m^W(K; R)` dropping the `τ₀`-component. -/
def lowerChainProj :
    K.DiscreteMorseChain V R m →ₗ[R] K.DiscreteMorseChain (K.cancelPair V hpair) R m where
  toFun c := c.comapDomain (critLowerIncl hpair) (critLowerIncl_injective hpair).injOn
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
theorem lowerChainProj_def (c : K.DiscreteMorseChain V R m) :
    lowerChainProj hpair R c =
      c.comapDomain (critLowerIncl hpair) (critLowerIncl_injective hpair).injOn := by rfl
@[simp] theorem lowerChainProj_apply (c : K.DiscreteMorseChain V R m)
    (τ : K.FieldCriticalCell (K.cancelPair V hpair) m) :
    lowerChainProj hpair R c τ = c (critLowerIncl hpair τ) := by rfl
@[simp] theorem lowerChainProj_single_critLowerIncl
    (τ : K.FieldCriticalCell (K.cancelPair V hpair) m) (r : R) :
    lowerChainProj hpair R (single (critLowerIncl hpair τ) r) = single τ r := by
  classical
  ext τ'; rw [lowerChainProj_apply, Finsupp.single_apply, Finsupp.single_apply,
    if_congr (critLowerIncl_injective hpair).eq_iff rfl rfl]
@[simp] theorem lowerChainProj_single_tau0 (r : R) :
    lowerChainProj hpair R (single ⟨τ₀, hpair.isCritical_lower⟩ r) = 0 := by
  ext τ; have hne : (⟨τ₀, hpair.isCritical_lower⟩ : K.FieldCriticalCell V m) ≠
    critLowerIncl hpair τ :=
    fun h ↦ critLowerIncl_ne_tau0 hpair τ (congrArg Subtype.val h.symm)
  simp [hne]

/-- Inclusion `C_m^W(K; R) →ₗ[R] C_m^V(K; R)` extending by `0` at `τ₀`. -/
def lowerChainIncl : K.DiscreteMorseChain (K.cancelPair V hpair) R m →ₗ[R] K.DiscreteMorseChain V
    R m :=
  Finsupp.lmapDomain R R (critLowerIncl hpair)
theorem lowerChainIncl_def :
    lowerChainIncl hpair R = Finsupp.lmapDomain R R (critLowerIncl hpair) := by rfl
@[simp] theorem lowerChainIncl_single (τ : K.FieldCriticalCell (K.cancelPair V hpair) m) (r : R) :
    lowerChainIncl hpair R (single τ r) = single (critLowerIncl hpair τ) r := by
  simp [lowerChainIncl_def]
@[simp] theorem lowerChainIncl_apply_critLowerIncl
    (c : K.DiscreteMorseChain (K.cancelPair V hpair) R m)
      (τ : K.FieldCriticalCell (K.cancelPair V hpair) m) :
    lowerChainIncl hpair R c (critLowerIncl hpair τ) = c τ := by
  rw [lowerChainIncl_def, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply' Set.univ c (Set.subset_univ _)
    (critLowerIncl_injective hpair).injOn trivial
@[simp] theorem lowerChainIncl_apply_tau0 (c : K.DiscreteMorseChain (K.cancelPair V hpair) R m) :
    lowerChainIncl hpair R c ⟨τ₀, hpair.isCritical_lower⟩ = 0 := by
  rw [lowerChainIncl_def]; exact Finsupp.mapDomain_of_notMem_range c _ fun ⟨τ, h⟩ ↦
    critLowerIncl_ne_tau0 hpair τ (congrArg Subtype.val h)

private def equivExcludeZero {α : Type*} {x₀ : α} {n : ℕ} (e : Fin (n + 1) ≃ α) (he : e 0 = x₀) :
    Fin n ≃ {x : α // x ≠ x₀} where
  toFun j := ⟨e j.succ, fun h ↦ Fin.succ_ne_zero j (e.injective (h.trans he.symm))⟩
  invFun x := Fin.pred (e.symm x.1) fun hk ↦
    x.2 (by have h := (e.apply_symm_apply x.1).symm; rwa [hk, he] at h)
  left_inv j := by simp
  right_inv x := Subtype.ext (by simp)

/-- Canonical enumeration of `W`-critical `(m + 1)`-cells induced by an enumeration of
`V`-critical `(m + 1)`-cells sending `0` to `σ₀`. -/
def cancelUpperEquiv {n : ℕ} (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1))
    (heσ : eσ 0 = ⟨σ₀, hpair.isCritical_upper⟩) :
    Fin n ≃ K.FieldCriticalCell (K.cancelPair V hpair) (m + 1) :=
  ((equivExcludeZero eσ heσ).trans
    (Equiv.subtypeEquivRight fun _ ↦ not_congr Subtype.ext_iff)).trans
    hpair.criticalCellUpperEquiv.symm
@[simp] theorem critUpperIncl_cancelUpperEquiv {n : ℕ}
    (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1)) (heσ : eσ 0 = ⟨σ₀, hpair.isCritical_upper⟩)
    (j : Fin n) : critUpperIncl hpair (cancelUpperEquiv hpair eσ heσ j) = eσ j.succ := by
  simp [cancelUpperEquiv, critUpperIncl_def, equivExcludeZero]

/-- Canonical enumeration of `W`-critical `m`-cells induced by an enumeration of `V`-critical
`m`-cells sending `0` to `τ₀`. -/
def cancelLowerEquiv {m' : ℕ} (eτ : Fin (m' + 1) ≃ K.FieldCriticalCell V m)
    (heτ : eτ 0 = ⟨τ₀, hpair.isCritical_lower⟩) :
    Fin m' ≃ K.FieldCriticalCell (K.cancelPair V hpair) m :=
  ((equivExcludeZero eτ heτ).trans
    (Equiv.subtypeEquivRight fun _ ↦ not_congr Subtype.ext_iff)).trans
    hpair.criticalCellLowerEquiv.symm
@[simp] theorem critLowerIncl_cancelLowerEquiv {m' : ℕ} (eτ : Fin (m' +
  1) ≃ K.FieldCriticalCell V m)
    (heτ : eτ 0 = ⟨τ₀, hpair.isCritical_lower⟩) (i : Fin m') :
    critLowerIncl hpair (cancelLowerEquiv hpair eτ heτ i) = eτ i.succ := by
  simp [cancelLowerEquiv, critLowerIncl_def, equivExcludeZero]

end ChainMaps

section MatrixInfrastructure

/-- Canonical `R`-basis of `K.DiscreteMorseChain V R q` induced by an index equivalence `e`. -/
def critBasis {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair} {q : ℕ}
    (R : Type v) [Ring R] {I : Type*} (e : I ≃ K.FieldCriticalCell V q) :
    Module.Basis I R (K.DiscreteMorseChain V R q) := Finsupp.basisSingleOne.reindex e.symm
theorem critBasis_def {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair} {q : ℕ}
    (R : Type v) [Ring R] {I : Type*} (e : I ≃ K.FieldCriticalCell V q) :
    critBasis R e = Finsupp.basisSingleOne.reindex e.symm := by rfl
@[simp] theorem critBasis_apply {ι : Type u} {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} {q : ℕ} (R : Type v) [Ring R] {I : Type*}
    (e : I ≃ K.FieldCriticalCell V q) (i : I) : critBasis R e i = single (e i) 1 := by
  simp [critBasis_def, Module.Basis.reindex_apply]
@[simp] theorem critBasis_repr_apply {ι : Type u} {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} {q : ℕ} (R : Type v) [Ring R] {I : Type*} (e : I ≃ K.FieldCriticalCell V q)
    (c : K.DiscreteMorseChain V R q) (i : I) : (critBasis R e).repr c i = c (e i) := by
  simp [critBasis_def]

variable {R : Type v} [Ring R]

/-- Matrix representation of an `R`-linear map `f : M₁ →ₗ[R] M₂` relative to bases `v₁` and `v₂`
over an arbitrary unital ring `R`: its `(i, j)`-entry is the `i`-th `v₂`-coordinate of `f (v₁ j)`.
-/
def basisToMatrix {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [Module R M₁] [Module R M₂]
    {n' m' : Type*} (v₁ : Module.Basis n' R M₁) (v₂ : Module.Basis m' R M₂) (f : M₁ →ₗ[R] M₂) :
    Matrix m' n' R := Matrix.of fun i j ↦ v₂.repr (f (v₁ j)) i
theorem basisToMatrix_def {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [Module R M₁]
    [Module R M₂] {n' m' : Type*} (v₁ : Module.Basis n' R M₁) (v₂ : Module.Basis m' R M₂)
    (f : M₁ →ₗ[R] M₂) : basisToMatrix v₁ v₂ f = Matrix.of fun i j ↦ v₂.repr (f (v₁ j)) i := by rfl
@[simp] theorem basisToMatrix_apply {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Module R M₁] [Module R M₂] {n' m' : Type*} (v₁ : Module.Basis n' R M₁)
    (v₂ : Module.Basis m' R M₂) (f : M₁ →ₗ[R] M₂) (i : m') (j : n') :
    basisToMatrix v₁ v₂ f i j = v₂.repr (f (v₁ j)) i := by rfl

/-- Compatibility of `basisToMatrix` with Mathlib's `LinearMap.toMatrixRight'` over an arbitrary
unital ring `R`. -/
theorem basisToMatrix_eq_toMatrixRight'_transpose {M₁ M₂ : Type*} [AddCommGroup M₁]
    [AddCommGroup M₂] [Module R M₁] [Module R M₂] {n' m' : Type*} [Fintype n'] [Finite m']
    [DecidableEq n'] (v₁ : Module.Basis n' R M₁) (v₂ : Module.Basis m' R M₂) (f : M₁ →ₗ[R] M₂) :
    basisToMatrix v₁ v₂ f = (LinearMap.toMatrixRight'
      ((v₂.equivFun.toLinearMap.comp f).comp v₁.equivFun.symm.toLinearMap))ᵀ := by
  ext i j
  have hsingle : LinearMap.single R (fun _ ↦ R) j 1 = Pi.single j (1 : R) := by
    ext k; simp [Pi.single_apply, eq_comm]
  have h1 : v₁.equivFun.symm (Pi.single j (1 : R)) = v₁ j := by
    apply v₁.repr.injective; ext k
    rw [← v₁.equivFun_apply, v₁.equivFun.apply_symm_apply, Module.Basis.repr_self]
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [basisToMatrix_apply, Matrix.transpose_apply]
  change (v₂.repr (f (v₁ j))) i =
    (v₂.equivFun (f (v₁.equivFun.symm ((LinearMap.single R (fun _ ↦ R) j) 1)))) i
  rw [hsingle, h1, v₂.equivFun_apply]

/-- Elementary lower-unitriangular column-`0` row-shear matrix over an arbitrary unital ring `R`,
implementing `R_{i.succ} ↦ R_{i.succ} + v i * R_0`. -/
def elemRowShear {m' : ℕ} (v : Fin m' → R) : Matrix (Fin (m' + 1)) (Fin (m' + 1)) R :=
  1 + Matrix.of fun i j ↦ if j = 0 then Fin.cases 0 v i else 0
theorem elemRowShear_def {m' : ℕ} (v : Fin m' → R) :
    elemRowShear v = 1 + Matrix.of fun i j ↦ if j = 0 then Fin.cases 0 v i else 0 := by rfl
@[simp] theorem elemRowShear_zero {m' : ℕ} : elemRowShear (0 : Fin m' → R) = 1 := by
  ext i j; cases i using Fin.cases <;> simp [elemRowShear_def]
theorem elemRowShear_mul {m' : ℕ} (v w : Fin m' → R) :
    elemRowShear v * elemRowShear w = elemRowShear (v + w) := by
  let N (u : Fin m' → R) : Matrix (Fin (m' + 1)) (Fin (m' + 1)) R :=
    Matrix.of fun i j ↦ if j = 0 then Fin.cases 0 u i else 0
  have hNN : N v * N w = 0 := by
    ext i j; simp only [N, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k using Fin.cases with | zero => simp | succ k' => simp [Fin.succ_ne_zero k']
  have hadd : N v + N w = N (v + w) := by
    ext i j; cases i using Fin.cases <;> by_cases hj : j = 0 <;> simp [N, hj]
  change (1 + N v) * (1 + N w) = 1 + N (v + w)
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hNN, add_zero, add_assoc,
    add_comm (N w), hadd]
theorem isUnit_elemRowShear {m' : ℕ} (v : Fin m' → R) : IsUnit (elemRowShear v) :=
  ⟨⟨elemRowShear v, elemRowShear (-v), (elemRowShear_mul v (-v)).trans (by simp),
    (elemRowShear_mul (-v) v).trans (by simp)⟩, rfl⟩
@[simp] theorem elemRowShear_mul_row_zero {m' : ℕ} {n' : Type*} (v : Fin m' → R)
    (M : Matrix (Fin (m' + 1)) n' R) (j : n') : (elemRowShear v * M) 0 j = M 0 j := by
  rw [elemRowShear_def, Matrix.add_mul, Matrix.one_mul]; simp [Matrix.mul_apply]
@[simp] theorem elemRowShear_mul_row_succ {m' : ℕ} {n' : Type*} (v : Fin m' → R)
    (M : Matrix (Fin (m' + 1)) n' R) (i : Fin m') (j : n') :
    (elemRowShear v * M) i.succ j = M i.succ j + v i * M 0 j := by
  rw [elemRowShear_def, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  congr 1; rw [Finset.sum_eq_single 0] <;> simp +contextual

end MatrixInfrastructure

/-! ### 2. Proposition 3.1: boundary coefficient and basis-sum formulas -/

section Proposition31
variable {ι : Type u} [LinearOrder ι] [Finite ι] {K : AbstractSimplicialComplex ι}
  {V : Set K.FacePair} {m : ℕ} {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}

private theorem finsum_split_pred {α : Type*} [Finite α] {R : Type v} [AddCommMonoid R]
    (p : α → Prop) (f : α → R) :
    (∑ᶠ x : α, f x) = (∑ᶠ x : {x : α // ¬ p x}, f x.1) + ∑ᶠ x : {x : α // p x}, f x.1 := by
  classical
  let _ := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, add_comm]
  exact (Fintype.sum_subtype_add_sum_subtype p f).symm

/-- Proposition 3.1 (coordinate form over an arbitrary unital ring `R`). -/
theorem proposition_3_1_coeff (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R]
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1))
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m) :
    K.discreteMorseBoundaryCoeff (K.cancelPair V hpair) R σ_j τ_i =
      K.discreteMorseBoundaryCoeff V R (critUpperIncl hpair σ_j) (critLowerIncl hpair τ_i) -
        K.discreteMorseBoundaryCoeff V R ⟨σ₀, hpair.isCritical_upper⟩ ⟨τ₀, hpair.isCritical_lower⟩ *
          K.discreteMorseBoundaryCoeff V R (critUpperIncl hpair σ_j) ⟨τ₀, hpair.isCritical_lower⟩ *
          K.discreteMorseBoundaryCoeff V R ⟨σ₀,
            hpair.isCritical_upper⟩ (critLowerIncl hpair τ_i) := by
  have hW := hpair.isGradientVectorField_cancelPair hV
  have := hW.finite_stepTrajectory σ_j.1 τ_i.1; have := hV.finite_stepTrajectory σ_j.1 τ_i.1
  let P₀ := hpair.uniqueTrajectory
  have ha00 : (∑ᶠ P : K.StepTrajectory V σ₀ τ₀, P.weight R) = P₀.weight R := by
    let _ : Unique (K.StepTrajectory V σ₀ τ₀) := ⟨⟨P₀⟩, hpair.eq_uniqueTrajectory⟩
    exact finsum_unique (fun P : K.StepTrajectory V σ₀ τ₀ ↦ P.weight R)
  have hdisj : (∑ᶠ Q : {Q : K.StepTrajectory (K.cancelPair V hpair) σ_j.1 τ_i.1 //
      ¬ StepMeetsP0 P₀ Q}, Q.1.weight R) =
      ∑ᶠ P : {P : K.StepTrajectory V σ_j.1 τ_i.1 // ¬ StepMeetsP0 P₀ P}, P.1.weight R := by
    rw [← finsum_comp_equiv (observation_3_2_part1 hpair σ_j.1 τ_i.1).symm]
    refine finsum_congr fun P ↦ ?_
    have hw := weight_observation_3_2_part1 R hpair σ_j.1 τ_i.1
      ((observation_3_2_part1 hpair σ_j.1 τ_i.1).symm P)
    simpa only [Equiv.apply_symm_apply] using hw.symm
  have hmeet := lemma_3_4_repaired R hV hpair σ_j τ_i
  rw [K.discreteMorseBoundaryCoeff_def, K.discreteMorseBoundaryCoeff_def,
    K.discreteMorseBoundaryCoeff_def,
    K.discreteMorseBoundaryCoeff_def, K.discreteMorseBoundaryCoeff_def]
  change (∑ᶠ Q : K.StepTrajectory (K.cancelPair V hpair) σ_j.1 τ_i.1, Q.weight R) =
    (∑ᶠ P : K.StepTrajectory V σ_j.1 τ_i.1, P.weight R) -
      (∑ᶠ P : K.StepTrajectory V σ₀ τ₀, P.weight R) *
        (∑ᶠ P : K.StepTrajectory V σ_j.1 τ₀, P.weight R) *
        (∑ᶠ P : K.StepTrajectory V σ₀ τ_i.1, P.weight R)
  rw [ha00, finsum_split_pred (StepMeetsP0 P₀) (fun Q ↦ Q.weight R),
    finsum_split_pred (StepMeetsP0 P₀) (fun P ↦ P.weight R), hdisj, hmeet, add_sub_assoc]

private theorem morseBoundary_single_one_sum {V' : Set K.FacePair} (R : Type v) [Ring R]
    {q d : ℕ} (eτ : Fin d ≃ K.FieldCriticalCell V' q) (σ : K.FieldCriticalCell V' (q + 1)) :
    K.morseBoundary V' R q (single σ 1) =
      ∑ i : Fin d, K.discreteMorseBoundaryCoeff V' R σ (eτ i) • single (eτ i) 1 := by
  rw [K.morseBoundary_single_one]
  change (∑ᶠ τ : K.FieldCriticalCell V' q,
    K.discreteMorseBoundaryCoeff V' R σ τ • Finsupp.single τ 1) = _
  let _ := Fintype.ofFinite (K.FieldCriticalCell V' q); rw [finsum_eq_sum_of_fintype]
  exact (Fintype.sum_equiv eτ
    (fun i ↦ K.discreteMorseBoundaryCoeff V' R σ (eτ i) • Finsupp.single (eτ i) 1)
    (fun τ ↦ K.discreteMorseBoundaryCoeff V' R σ τ • Finsupp.single τ 1) fun _ ↦ rfl).symm

/-- Proposition 3.1 (indexed basis-sum form over an arbitrary unital ring `R`). -/
theorem proposition_3_1 (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (R : Type v) [Ring R] {n m' : ℕ} (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1))
    (heσ : eσ 0 = ⟨σ₀, hpair.isCritical_upper⟩) (eτ : Fin (m' + 1) ≃ K.FieldCriticalCell V m)
    (heτ : eτ 0 = ⟨τ₀, hpair.isCritical_lower⟩) :
    let a : Fin (m' + 1) → Fin (n + 1) → R :=
      fun i j ↦ K.discreteMorseBoundaryCoeff V R (eσ j) (eτ i)
    (∀ j : Fin (n + 1),
      K.morseBoundary V R m (single (eσ j) 1) = ∑ i : Fin (m' + 1), a i j • single (eτ i) 1) ∧
    (∀ j : Fin n, K.morseBoundary (K.cancelPair V hpair) R m
        (single (cancelUpperEquiv hpair eσ heσ j) 1) =
      ∑ i : Fin m', (a i.succ j.succ - a 0 0 * a 0 j.succ * a i.succ 0) •
        single (cancelLowerEquiv hpair eτ heτ i) 1) := by
  refine ⟨fun j ↦ morseBoundary_single_one_sum R eτ (eσ j), fun j ↦ ?_⟩
  rw [morseBoundary_single_one_sum R (cancelLowerEquiv hpair eτ heτ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [proposition_3_1_coeff hV hpair R, critUpperIncl_cancelUpperEquiv,
    critLowerIncl_cancelLowerEquiv, ← heσ, ← heτ]

end Proposition31

/-! ### 3. Theorem 1.1 and matrix elementary row operations -/

section Theorem11
variable {ι : Type u} [LinearOrder ι] [Finite ι] {K : AbstractSimplicialComplex ι}
  {V : Set K.FacePair}

omit [Finite ι] in
private theorem discreteMorseBoundaryCoeff_cancelPair_of_ne {m : ℕ}
    {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}
    (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R] {r : ℕ} (hr : r ≠ m)
    (σ : K.FieldCriticalCell (K.cancelPair V hpair) (r + 1))
    (τ : K.FieldCriticalCell (K.cancelPair V hpair) r)
    (σ' : K.FieldCriticalCell V (r + 1)) (τ' : K.FieldCriticalCell V r)
    (hσ : σ'.1 = σ.1) (hτ : τ'.1 = τ.1) :
    K.discreteMorseBoundaryCoeff (K.cancelPair V hpair) R σ τ =
      K.discreteMorseBoundaryCoeff V R σ' τ' := by
  rw [K.discreteMorseBoundaryCoeff_def, K.discreteMorseBoundaryCoeff_def, hσ, hτ,
    ← finsum_comp_equiv (hpair.stepTrajectoryEquivOfNe hr σ.1 τ.1).symm]
  refine finsum_congr fun S ↦ ?_
  have hw := hpair.weight_stepTrajectoryEquivOfNe R hr σ.1 τ.1
    ((hpair.stepTrajectoryEquivOfNe hr σ.1 τ.1).symm S)
  simpa only [Equiv.apply_symm_apply] using hw.symm

/-- Theorem 1.1(3) in degree `m' + 1 ≥ 1` (`k = m' + 2 ≥ 2`) for `morseBoundary`. -/
theorem theorem_1_1_part3_succ {m' : ℕ} {σ₀ : K.RealizationCell (m' + 2)}
    {τ₀ : K.RealizationCell (m' + 1)} (hpair : K.IsCancellablePair V σ₀ τ₀)
    (R : Type v) [Ring R] :
    (critChainEquivOfNe hpair R (by omega) (by omega)).toLinearMap.comp
        (K.morseBoundary (K.cancelPair V hpair) R m') =
      (K.morseBoundary V R m').comp (lowerChainIncl hpair R) := by
  refine lmap_ext fun τ γ' ↦ ?_
  let γ := (hpair.criticalCellEquivOfNe (by omega : m' ≠ m' + 1)
    (by omega : m' ≠ m' + 1 + 1)).symm γ'
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    lowerChainIncl_single, K.morseBoundary_single_one, K.morseBoundaryCell_apply,
    critChainEquivOfNe_apply]
  exact discreteMorseBoundaryCoeff_cancelPair_of_ne hpair R (by omega) τ γ (critLowerIncl hpair
      τ) γ' rfl
    (congrArg Subtype.val
      ((hpair.criticalCellEquivOfNe (by omega) (by omega)).apply_symm_apply γ'))

section Theorem11Fixed
variable {m : ℕ} {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}

/-- Theorem 1.1(1) in degree `r + 1`: `∂_{r+1}^W` commutes with the canonical critical-chain
identifications whenever `r + 1 > m + 2 ∨ r + 1 < m`. -/
theorem theorem_1_1_part1_succ (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R]
    {r : ℕ} (hr : r + 1 > m + 2 ∨ r + 1 < m) :
    (critChainEquivOfNe hpair R (by omega) (by omega)).toLinearMap.comp
        (K.morseBoundary (K.cancelPair V hpair) R r) =
      (K.morseBoundary V R r).comp
        (critChainEquivOfNe hpair R (by omega) (by omega)).toLinearMap := by
  refine lmap_ext fun σ τ' ↦ ?_
  let τ := (hpair.criticalCellEquivOfNe (by omega : r ≠ m) (by omega : r ≠ m + 1)).symm τ'
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    critChainEquivOfNe_single, K.morseBoundary_single_one, K.morseBoundaryCell_apply,
    critChainEquivOfNe_apply]
  exact discreteMorseBoundaryCoeff_cancelPair_of_ne hpair R (by omega) σ τ _ τ' rfl (congrArg
      Subtype.val
    ((hpair.criticalCellEquivOfNe (by omega) (by omega)).apply_symm_apply τ'))

/-- Theorem 1.1(1) for `morseOutBoundary`: for all `q > m + 2 ∨ q < m`, `∂_q^W = ∂_q^V` under the
canonical critical-chain isomorphisms. -/
theorem theorem_1_1_part1 (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R]
    {q : ℕ} (hq : q > m + 2 ∨ q < m) :
    (prevChainEquivOfNe hpair R (by omega) (by omega)).toLinearMap.comp
        (K.morseOutBoundary (K.cancelPair V hpair) R q) =
      (K.morseOutBoundary V R q).comp
        (critChainEquivOfNe hpair R (by omega) (by omega)).toLinearMap := by
  cases q with
  | zero => simp only [K.morseOutBoundary_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | succ r => exact theorem_1_1_part1_succ hpair R hq

/-- Theorem 1.1(2) (linear-map form): `∂_{m+2}^W` equals `∂_{m+2}^V` composed with the projection
dropping the `σ₀`-coordinate. -/
theorem theorem_1_1_part2 (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R] :
    K.morseBoundary (K.cancelPair V hpair) R (m + 1) =
      (upperChainProj hpair R).comp ((K.morseBoundary V R (m + 1)).comp
        (critChainEquivOfNe hpair R (by omega) (by omega)).toLinearMap) := by
  refine lmap_ext fun β σ ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    critChainEquivOfNe_single, upperChainProj_apply, K.morseBoundary_single_one,
    K.morseBoundaryCell_apply]
  exact discreteMorseBoundaryCoeff_cancelPair_of_ne hpair R (by omega) β σ _ _ rfl rfl

/-- Theorem 1.1(2) (indexed basis-sum form matching `\label{T1.1}(2)`). -/
theorem theorem_1_1_part2_sum (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R]
    {n : ℕ} (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1))
    (heσ : eσ 0 = ⟨σ₀, hpair.isCritical_upper⟩)
    (β : K.FieldCriticalCell (K.cancelPair V hpair) (m + 2)) (b : Fin (n + 1) → R)
    (hb : K.morseBoundary V R (m + 1)
        (single (hpair.criticalCellEquivOfNe (by omega) (by omega) β) 1) =
      ∑ j : Fin (n + 1), b j • single (eσ j) 1) :
    K.morseBoundary (K.cancelPair V hpair) R (m + 1) (single β 1) =
      ∑ j : Fin n, b j.succ • single (cancelUpperEquiv hpair eσ heσ j) 1 := by
  have h1 := LinearMap.congr_fun (theorem_1_1_part2 hpair R) (single β 1)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, critChainEquivOfNe_single] at h1
  rw [h1, hb, map_sum, Fin.sum_univ_succ]; simp_rw [map_smul]
  rw [heσ, upperChainProj_single_sigma0, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← critUpperIncl_cancelUpperEquiv hpair eσ heσ j, upperChainProj_single_critUpperIncl]

/-- Theorem 1.1(3) (unified outgoing boundary covering `m = 0` i.e. `k = 1` and `m ≥ 1`): `∂_m^W`
is the restriction of `∂_m^V` to `C_m^W(K; R)`. -/
theorem theorem_1_1_part3 (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R] :
    (prevChainEquivOfNe hpair R (by omega) (by omega)).toLinearMap.comp
        (K.morseOutBoundary (K.cancelPair V hpair) R m) =
      (K.morseOutBoundary V R m).comp (lowerChainIncl hpair R) := by
  cases m with
  | zero => simp only [K.morseOutBoundary_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | succ m' => exact theorem_1_1_part3_succ hpair R

/-- Theorem 1.1(4) (indexed basis-sum form matching `\label{T1.1}(4)`). -/
theorem theorem_1_1_part4 (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (R : Type v) [Ring R] {n m' : ℕ} (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1))
    (heσ : eσ 0 = ⟨σ₀, hpair.isCritical_upper⟩) (eτ : Fin (m' + 1) ≃ K.FieldCriticalCell V m)
    (heτ : eτ 0 = ⟨τ₀, hpair.isCritical_lower⟩) :
    let a : Fin (m' + 1) → Fin (n + 1) → R :=
      fun i j ↦ K.discreteMorseBoundaryCoeff V R (eσ j) (eτ i)
    (∀ j : Fin (n + 1),
      K.morseBoundary V R m (single (eσ j) 1) = ∑ i : Fin (m' + 1), a i j • single (eτ i) 1) ∧
    (∀ j : Fin n, K.morseBoundary (K.cancelPair V hpair) R m
        (single (cancelUpperEquiv hpair eσ heσ j) 1) =
      ∑ i : Fin m', (a i.succ j.succ - a 0 0 * a 0 j.succ * a i.succ 0) •
        single (cancelLowerEquiv hpair eτ heτ i) 1) := proposition_3_1 hV hpair R eσ heσ eτ heτ

/-- Matrix entries of `K.morseBoundary V R m` in critical bases `eσ`, `eτ` over any unital
ring `R`. -/
theorem morseBoundary_basisToMatrix_apply (R : Type v) [Ring R] {n m' : ℕ}
    (eσ : Fin n ≃ K.FieldCriticalCell V (m + 1)) (eτ : Fin m' ≃ K.FieldCriticalCell V m)
    (i : Fin m') (j : Fin n) :
    basisToMatrix (critBasis R eσ) (critBasis R eτ) (K.morseBoundary V R m) i j =
      K.discreteMorseBoundaryCoeff V R (eσ j) (eτ i) := by simp [basisToMatrix_apply]

/-- Elementary lower-unitriangular row-shear matrix `E_rows` implementing
`R_i ↦ R_i - B i 0 * B 0 0 * R_0` for `i ≥ 1` over an arbitrary unital ring `R`. -/
def cancelRowShear (_hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R] {n m' : ℕ}
    (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1)) (eτ : Fin (m' +
      1) ≃ K.FieldCriticalCell V m) :
    Matrix (Fin (m' + 1)) (Fin (m' + 1)) R :=
  let B := basisToMatrix (critBasis R eσ) (critBasis R eτ) (K.morseBoundary V R m)
  elemRowShear (fun i ↦ -(B i.succ 0 * B 0 0))
omit [Finite ι] in
theorem cancelRowShear_def (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R] {n m' : ℕ}
    (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1)) (eτ : Fin (m' +
      1) ≃ K.FieldCriticalCell V m) :
    cancelRowShear hpair R eσ eτ =
      let B := basisToMatrix (critBasis R eσ) (critBasis R eτ) (K.morseBoundary V R m)
      elemRowShear (fun i ↦ -(B i.succ 0 * B 0 0)) := by rfl
omit [Finite ι] in
theorem isUnit_cancelRowShear (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R]
    {n m' : ℕ} (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1))
    (eτ : Fin (m' + 1) ≃ K.FieldCriticalCell V m) :
    IsUnit (cancelRowShear hpair R eσ eτ) := isUnit_elemRowShear _

private theorem b00_mul_self (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R] {n m' : ℕ}
    (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1)) (heσ : eσ 0 = ⟨σ₀, hpair.isCritical_upper⟩)
    (eτ : Fin (m' + 1) ≃ K.FieldCriticalCell V m) (heτ : eτ 0 = ⟨τ₀, hpair.isCritical_lower⟩) :
    let B := basisToMatrix (critBasis R eσ) (critBasis R eτ) (K.morseBoundary V R m)
    B 0 0 * B 0 0 = 1 := by
  intro B
  have hP0 : B 0 0 = hpair.uniqueTrajectory.weight R := by
    simp only [B, morseBoundary_basisToMatrix_apply, heσ, heτ, K.discreteMorseBoundaryCoeff_def]
    let _ : Unique (K.StepTrajectory V σ₀ τ₀) :=
      ⟨⟨hpair.uniqueTrajectory⟩, hpair.eq_uniqueTrajectory⟩
    exact finsum_unique (fun P : K.StepTrajectory V σ₀ τ₀ ↦ P.weight R)
  rw [hP0]; exact StepTrajectory.weight_mul_self R hV.1 hpair.uniqueTrajectory

/-- Theorem 1.1(4) (matrix elimination form over an arbitrary unital ring `R`): `E_rows` is
invertible (`IsUnit E_rows`), eliminates column `0` below row `0`, and `(E_rows * B).submatrix
Fin.succ Fin.succ = B_W`. -/
theorem theorem_1_1_part4_matrix (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R] {n m' : ℕ}
    (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1)) (heσ : eσ 0 = ⟨σ₀, hpair.isCritical_upper⟩)
    (eτ : Fin (m' + 1) ≃ K.FieldCriticalCell V m) (heτ : eτ 0 = ⟨τ₀, hpair.isCritical_lower⟩) :
    let B := basisToMatrix (critBasis R eσ) (critBasis R eτ) (K.morseBoundary V R m)
    let B_W := basisToMatrix (critBasis R (cancelUpperEquiv hpair eσ heσ))
      (critBasis R (cancelLowerEquiv hpair eτ heτ)) (K.morseBoundary (K.cancelPair V hpair) R m)
    let E_rows := cancelRowShear hpair R eσ eτ
    IsUnit E_rows ∧ (∀ i : Fin m', (E_rows * B) i.succ 0 = 0) ∧
      (E_rows * B).submatrix Fin.succ Fin.succ = B_W := by
  intro B B_W E_rows; have hB00 := b00_mul_self hV hpair R eσ heσ eτ heτ
  refine ⟨isUnit_cancelRowShear hpair R eσ eτ, fun i ↦ ?_, ?_⟩
  · dsimp only [E_rows]
    rw [cancelRowShear_def, elemRowShear_mul_row_succ, neg_mul, ← sub_eq_add_neg, mul_assoc, hB00,
      mul_one, sub_self]
  · ext i j
    simp only [Matrix.submatrix_apply, B_W, morseBoundary_basisToMatrix_apply]
    dsimp only [E_rows]
    rw [cancelRowShear_def, elemRowShear_mul_row_succ, neg_mul, ← sub_eq_add_neg,
      proposition_3_1_coeff hV hpair R, critUpperIncl_cancelUpperEquiv,
      critLowerIncl_cancelLowerEquiv, ← heσ, ← heτ]
    simp only [B, morseBoundary_basisToMatrix_apply]
    rw [mul_assoc, (K.commute_morseBoundaryCoeff hV R (eσ 0) (eτ i.succ) _).eq]

/-! ### 4. Remark 3.5: row scaling and row elimination -/

/-- Invertible row-scaling matrix `S₀` implementing `R₀ ↦ a_{00} * R₀` from Remark 3.5 over any
unital ring `R`. -/
def remarkRowScale (_hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R] {n m' : ℕ}
    (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1)) (eτ : Fin (m' +
      1) ≃ K.FieldCriticalCell V m) :
    Matrix (Fin (m' + 1)) (Fin (m' + 1)) R :=
  let B := basisToMatrix (critBasis R eσ) (critBasis R eτ) (K.morseBoundary V R m)
  Matrix.diagonal (Fin.cases (B 0 0) (fun _ ↦ (1 : R)))
omit [Finite ι] in
theorem remarkRowScale_def (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R] {n m' : ℕ}
    (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1)) (eτ : Fin (m' +
      1) ≃ K.FieldCriticalCell V m) :
    remarkRowScale hpair R eσ eτ =
      let B := basisToMatrix (critBasis R eσ) (critBasis R eτ) (K.morseBoundary V R m)
      Matrix.diagonal (Fin.cases (B 0 0) (fun _ ↦ (1 : R))) := by rfl

/-- Invertible row-elimination matrix `T_rows` implementing `R_i ↦ R_i - a_{i0} * R₀` for `i ≥ 1`
from Remark 3.5 over any unital ring `R`. -/
def remarkRowElim (_hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R] {n m' : ℕ}
    (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1)) (eτ : Fin (m' +
      1) ≃ K.FieldCriticalCell V m) :
    Matrix (Fin (m' + 1)) (Fin (m' + 1)) R :=
  let B := basisToMatrix (critBasis R eσ) (critBasis R eτ) (K.morseBoundary V R m)
  elemRowShear (fun i ↦ -(B i.succ 0))
omit [Finite ι] in
theorem remarkRowElim_def (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R] {n m' : ℕ}
    (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1)) (eτ : Fin (m' +
      1) ≃ K.FieldCriticalCell V m) :
    remarkRowElim hpair R eσ eτ =
      let B := basisToMatrix (critBasis R eσ) (critBasis R eτ) (K.morseBoundary V R m)
      elemRowShear (fun i ↦ -(B i.succ 0)) := by rfl

/-- Remark 3.5: scaling `R_0` by `a_{00}` (`S₀ * S₀ = 1`) and eliminating `R_i`
via `R_i - a_{i0} * R_0` (`T_rows`) reduces `B` so its `0`-th column is `e_0` and its
bottom-right `m' × n` submatrix is `B_W`, over any unital ring `R`. -/
theorem remark_3_5 (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (R : Type v) [Ring R] {n m' : ℕ} (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1))
    (heσ : eσ 0 = ⟨σ₀, hpair.isCritical_upper⟩) (eτ : Fin (m' + 1) ≃ K.FieldCriticalCell V m)
    (heτ : eτ 0 = ⟨τ₀, hpair.isCritical_lower⟩) :
    let B := basisToMatrix (critBasis R eσ) (critBasis R eτ) (K.morseBoundary V R m)
    let B_W := basisToMatrix (critBasis R (cancelUpperEquiv hpair eσ heσ))
      (critBasis R (cancelLowerEquiv hpair eτ heτ)) (K.morseBoundary (K.cancelPair V hpair) R m)
    let S₀ := remarkRowScale hpair R eσ eτ
    let T_rows := remarkRowElim hpair R eσ eτ
    S₀ * S₀ = 1 ∧ IsUnit S₀ ∧ IsUnit T_rows ∧ (S₀ * B) 0 0 = 1 ∧
      (∀ j : Fin n, (S₀ * B) 0 j.succ = B 0 0 * B 0 j.succ) ∧ (T_rows * (S₀ * B)) 0 0 = 1 ∧
      (∀ j : Fin n, (T_rows * (S₀ * B)) 0 j.succ = B 0 0 * B 0 j.succ) ∧
      (∀ i : Fin m', (T_rows * (S₀ * B)) i.succ 0 = 0) ∧
      (T_rows * (S₀ * B)).submatrix Fin.succ Fin.succ = B_W := by
  intro B B_W S₀ T_rows; have hB00 := b00_mul_self hV hpair R eσ heσ eτ heτ
  have hS0sq : S₀ * S₀ = 1 := by
    dsimp only [S₀]; rw [remarkRowScale_def, Matrix.diagonal_mul_diagonal]; ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Matrix.diagonal_apply, Matrix.one_apply, Fin.cases_zero, Fin.cases_succ]
    · simpa only [reduceIte] using hB00
    · simp [(Fin.succ_ne_zero _).symm]
    · simp [Fin.succ_ne_zero]
    · simp
  have hS0j (j : Fin (n + 1)) : (S₀ * B) 0 j = B 0 0 * B 0 j := by
    dsimp only [S₀]; rw [remarkRowScale_def, Matrix.diagonal_mul]
    change Fin.cases (B 0 0) (fun _ ↦ (1 : R)) 0 * B 0 j = B 0 0 * B 0 j; rw [Fin.cases_zero]
  have hS00 : (S₀ * B) 0 0 = 1 := (hS0j 0).trans hB00
  have hSij (i : Fin m') (j : Fin (n + 1)) : (S₀ * B) i.succ j = B i.succ j := by
    dsimp only [S₀]; rw [remarkRowScale_def, Matrix.diagonal_mul]
    change Fin.cases (B 0 0) (fun _ ↦ (1 : R)) i.succ * B i.succ j = B i.succ j
    rw [Fin.cases_succ, one_mul]
  refine ⟨hS0sq, ⟨⟨S₀, S₀, hS0sq, hS0sq⟩, rfl⟩, ?_, hS00, fun j ↦ hS0j j.succ, ?_,
    fun j ↦ ?_, fun i ↦ ?_, ?_⟩
  · dsimp only [T_rows]; rw [remarkRowElim_def]; exact isUnit_elemRowShear _
  · dsimp only [T_rows]; rw [remarkRowElim_def, elemRowShear_mul_row_zero, hS00]
  · dsimp only [T_rows]; rw [remarkRowElim_def, elemRowShear_mul_row_zero, hS0j j.succ]
  · dsimp only [T_rows]
    rw [remarkRowElim_def, elemRowShear_mul_row_succ, hS00, hSij i 0, neg_mul, mul_one,
      add_neg_cancel]
  · ext i j
    simp only [Matrix.submatrix_apply, B_W, morseBoundary_basisToMatrix_apply]
    dsimp only [T_rows]
    rw [remarkRowElim_def, elemRowShear_mul_row_succ, hSij i j.succ, hS0j j.succ, neg_mul,
      ← sub_eq_add_neg, proposition_3_1_coeff hV hpair R, critUpperIncl_cancelUpperEquiv,
      critLowerIncl_cancelLowerEquiv, ← heσ, ← heτ]
    simp only [B, morseBoundary_basisToMatrix_apply]
    rw [(K.commute_morseBoundaryCoeff hV R (eσ 0) (eτ i.succ) _).eq]

end Theorem11Fixed

/-! ### 5. Section 3.1 transpose duality and Theorem 3.3 (co-Morse complex) -/

theorem morseCoboundary_basisToMatrix_apply (R : Type v) [Ring R] {q n m' : ℕ}
    (eσ : Fin n ≃ K.FieldCriticalCell V (q + 1)) (eτ : Fin m' ≃ K.FieldCriticalCell V q)
    (j : Fin n) (i : Fin m') :
    basisToMatrix (critBasis R eτ) (critBasis R eσ) (K.morseCoboundary V R q) j i =
      K.discreteMorseBoundaryCoeff V R (eσ j) (eτ i) := by simp [basisToMatrix_apply]

/-- Section 3.1 transpose duality over any unital ring `R`: the matrix of `δ_{q+1}^V` in the
dual critical bases is the transpose of the matrix of `∂_{q+1}^V`. -/
theorem morseCoboundary_toMatrix_eq_transpose (R : Type v) [Ring R] {q n m' : ℕ}
    (eσ : Fin n ≃ K.FieldCriticalCell V (q + 1)) (eτ : Fin m' ≃ K.FieldCriticalCell V q) :
    basisToMatrix (critBasis R eτ) (critBasis R eσ) (K.morseCoboundary V R q) =
      (basisToMatrix (critBasis R eσ) (critBasis R eτ) (K.morseBoundary V R q))ᵀ := by
  ext j i; simp [basisToMatrix_apply]

/-- Theorem 3.3(2) in degree `m' + 1 ≥ 1` (`k = m' + 2 ≥ 2`) for `morseCoboundary`. -/
theorem theorem_3_3_part2_succ {m' : ℕ} {σ₀ : K.RealizationCell (m' + 2)}
    {τ₀ : K.RealizationCell (m' + 1)} (hpair : K.IsCancellablePair V σ₀ τ₀)
    (R : Type v) [Ring R] :
    K.morseCoboundary (K.cancelPair V hpair) R m' =
      (lowerChainProj hpair R).comp ((K.morseCoboundary V R m').comp
        (critChainEquivOfNe hpair R (by omega) (by omega)).toLinearMap) := by
  refine lmap_ext fun β τ ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    critChainEquivOfNe_single, lowerChainProj_apply, K.morseCoboundary_single_one,
    K.morseCoboundaryCell_apply]
  exact discreteMorseBoundaryCoeff_cancelPair_of_ne hpair R (by omega) τ β
    (critLowerIncl hpair τ) (hpair.criticalCellEquivOfNe (by omega) (by omega) β) rfl rfl

/-- Theorem 3.3(2) (indexed basis-sum form matching `\label{T3.3}(2)`). -/
theorem theorem_3_3_part2_sum {m' m'' : ℕ} {σ₀ : K.RealizationCell (m' + 2)}
    {τ₀ : K.RealizationCell (m' + 1)} (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R]
    (eτ : Fin (m'' + 1) ≃ K.FieldCriticalCell V (m' + 1)) (heτ : eτ 0 =
      ⟨τ₀, hpair.isCritical_lower⟩)
    (β : K.FieldCriticalCell (K.cancelPair V hpair) m') (b : Fin (m'' + 1) → R)
    (hb : K.morseCoboundary V R m'
        (single (hpair.criticalCellEquivOfNe (by omega) (by omega) β) 1) =
      ∑ i : Fin (m'' + 1), b i • single (eτ i) 1) :
    K.morseCoboundary (K.cancelPair V hpair) R m' (single β 1) =
      ∑ i : Fin m'', b i.succ • single (cancelLowerEquiv hpair eτ heτ i) 1 := by
  have h1 := LinearMap.congr_fun (theorem_3_3_part2_succ hpair R) (single β 1)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, critChainEquivOfNe_single] at h1
  rw [h1, hb, map_sum, Fin.sum_univ_succ]; simp_rw [map_smul]
  rw [heτ, lowerChainProj_single_tau0, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← critLowerIncl_cancelLowerEquiv hpair eτ heτ i, lowerChainProj_single_critLowerIncl]

section Theorem33Fixed
variable {m : ℕ} {σ₀ : K.RealizationCell (m + 1)} {τ₀ : K.RealizationCell m}

/-- Theorem 3.3(1) in degree `r + 1`: `δ_{r+1}^W` commutes with the critical-chain
identifications when `r + 1 > m + 2 ∨ r + 1 < m`. -/
theorem theorem_3_3_part1_succ (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R]
    {r : ℕ} (hr : r + 1 > m + 2 ∨ r + 1 < m) :
    (critChainEquivOfNe hpair R (by omega) (by omega)).toLinearMap.comp
        (K.morseCoboundary (K.cancelPair V hpair) R r) =
      (K.morseCoboundary V R r).comp
        (critChainEquivOfNe hpair R (by omega) (by omega)).toLinearMap := by
  refine lmap_ext fun τ σ' ↦ ?_
  let σ := (hpair.criticalCellEquivOfNe (by omega : r + 1 ≠ m)
    (by omega : r + 1 ≠ m + 1)).symm σ'
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    critChainEquivOfNe_single, K.morseCoboundary_single_one, K.morseCoboundaryCell_apply,
    critChainEquivOfNe_apply]
  exact discreteMorseBoundaryCoeff_cancelPair_of_ne hpair R (by omega) σ τ σ' _ (congrArg
      Subtype.val
    ((hpair.criticalCellEquivOfNe (by omega) (by omega)).apply_symm_apply σ')) rfl

/-- Theorem 3.3(1) for `morseInCoboundary`: for all `q > m + 2 ∨ q < m`, `δ_q^W = δ_q^V`. -/
theorem theorem_3_3_part1 (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R]
    {q : ℕ} (hq : q > m + 2 ∨ q < m) :
    (critChainEquivOfNe hpair R (by omega) (by omega)).toLinearMap.comp
        (K.morseInCoboundary (K.cancelPair V hpair) R q) =
      (K.morseInCoboundary V R q).comp
        (prevChainEquivOfNe hpair R (by omega) (by omega)).toLinearMap := by
  cases q with
  | zero => simp only [K.morseInCoboundary_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | succ r => exact theorem_3_3_part1_succ hpair R hq

/-- Theorem 3.3(2) (unified incoming coboundary covering `m = 0` i.e. `k = 1` and `m ≥ 1`):
`δ_m^W` equals `δ_m^V` composed with the projection dropping `τ₀`. -/
theorem theorem_3_3_part2 (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R] :
    K.morseInCoboundary (K.cancelPair V hpair) R m =
      (lowerChainProj hpair R).comp ((K.morseInCoboundary V R m).comp
        (prevChainEquivOfNe hpair R (by omega) (by omega)).toLinearMap) := by
  cases m with
  | zero => simp only [K.morseInCoboundary_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | succ m' => exact theorem_3_3_part2_succ hpair R

/-- Theorem 3.3(3): `δ_{m+2}^W` is the restriction of `δ_{m+2}^V` to `C_{m+1}^W(K; R)`. -/
theorem theorem_3_3_part3 (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R] :
    (critChainEquivOfNe hpair R (by omega) (by omega)).toLinearMap.comp
        (K.morseCoboundary (K.cancelPair V hpair) R (m + 1)) =
      (K.morseCoboundary V R (m + 1)).comp (upperChainIncl hpair R) := by
  refine lmap_ext fun σ β' ↦ ?_
  let β := (hpair.criticalCellEquivOfNe (by omega : m + 2 ≠ m)
    (by omega : m + 2 ≠ m + 1)).symm β'
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    upperChainIncl_single, K.morseCoboundary_single_one, K.morseCoboundaryCell_apply,
    critChainEquivOfNe_apply]
  exact discreteMorseBoundaryCoeff_cancelPair_of_ne hpair R (by omega) β σ β' _ (congrArg
      Subtype.val
    ((hpair.criticalCellEquivOfNe (by omega) (by omega)).apply_symm_apply β')) rfl

/-- Theorem 3.3(4) (coordinate form in the paper's `a_{ji}` transpose index convention over any
unital ring `R`). -/
theorem theorem_3_3_part4_coeff (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R]
    (τ_i : K.FieldCriticalCell (K.cancelPair V hpair) m)
    (σ_j : K.FieldCriticalCell (K.cancelPair V hpair) (m + 1)) :
    K.morseCoboundaryCoeff (K.cancelPair V hpair) R τ_i σ_j =
      K.morseCoboundaryCoeff V R (critLowerIncl hpair τ_i) (critUpperIncl hpair σ_j) -
        K.morseCoboundaryCoeff V R ⟨τ₀, hpair.isCritical_lower⟩ ⟨σ₀, hpair.isCritical_upper⟩ *
          K.morseCoboundaryCoeff V R (critLowerIncl hpair τ_i) ⟨σ₀, hpair.isCritical_upper⟩ *
          K.morseCoboundaryCoeff V R ⟨τ₀, hpair.isCritical_lower⟩ (critUpperIncl hpair σ_j) := by
  simp only [K.morseCoboundaryCoeff_eq_morseBoundaryCoeff]
  rw [proposition_3_1_coeff hV hpair R σ_j τ_i]; congr 1
  rw [mul_assoc, (K.commute_morseBoundaryCoeff hV R (critUpperIncl hpair σ_j)
    ⟨τ₀, hpair.isCritical_lower⟩ _).eq, ← mul_assoc]

private theorem morseCoboundary_single_one_sum {V' : Set K.FacePair} (R : Type v) [Ring R]
    {q d : ℕ} (eσ : Fin d ≃ K.FieldCriticalCell V' (q + 1)) (τ : K.FieldCriticalCell V' q) :
    K.morseCoboundary V' R q (single τ 1) =
      ∑ j : Fin d, K.morseCoboundaryCoeff V' R τ (eσ j) • single (eσ j) 1 := by
  rw [K.morseCoboundary_single_one]
  change (∑ᶠ σ : K.FieldCriticalCell V' (q + 1),
    K.morseCoboundaryCoeff V' R τ σ • Finsupp.single σ 1) = _
  let _ := Fintype.ofFinite (K.FieldCriticalCell V' (q + 1)); rw [finsum_eq_sum_of_fintype]
  exact (Fintype.sum_equiv eσ
    (fun j ↦ K.morseCoboundaryCoeff V' R τ (eσ j) • Finsupp.single (eσ j) 1)
    (fun σ ↦ K.morseCoboundaryCoeff V' R τ σ • Finsupp.single σ 1) fun _ ↦ rfl).symm

/-- Theorem 3.3(4) (indexed basis-sum form matching `\label{T3.3}(4)`): writing `a j i` for the
`σ_j`-coefficient of `δ_k^V(τ_i)` (i.e., `a_{ji}` in Section 3.1), for every `i : Fin m'`,
`δ_k^W(τ_i) = ∑ j : Fin n, (a j.succ i.succ - a 0 0 * a 0 i.succ * a j.succ 0) • σ_j`. -/
theorem theorem_3_3_part4 (hV : K.IsGradientVectorField V) (hpair : K.IsCancellablePair V σ₀ τ₀)
    (R : Type v) [Ring R] {n m' : ℕ} (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1))
    (heσ : eσ 0 = ⟨σ₀, hpair.isCritical_upper⟩) (eτ : Fin (m' + 1) ≃ K.FieldCriticalCell V m)
    (heτ : eτ 0 = ⟨τ₀, hpair.isCritical_lower⟩) :
    let a : Fin (n + 1) → Fin (m' + 1) → R := fun j i ↦ K.morseCoboundaryCoeff V R (eτ i) (eσ j)
    (∀ i : Fin (m' + 1),
      K.morseCoboundary V R m (single (eτ i) 1) = ∑ j : Fin (n + 1), a j i • single (eσ j) 1) ∧
    (∀ i : Fin m', K.morseCoboundary (K.cancelPair V hpair) R m
        (single (cancelLowerEquiv hpair eτ heτ i) 1) =
      ∑ j : Fin n, (a j.succ i.succ - a 0 0 * a 0 i.succ * a j.succ 0) •
        single (cancelUpperEquiv hpair eσ heσ j) 1) := by
  refine ⟨fun i ↦ morseCoboundary_single_one_sum R eσ (eτ i), fun i ↦ ?_⟩
  rw [morseCoboundary_single_one_sum R (cancelUpperEquiv hpair eσ heσ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [theorem_3_3_part4_coeff hV hpair R, critLowerIncl_cancelLowerEquiv,
    critUpperIncl_cancelUpperEquiv, ← heσ, ← heτ]

/-- Theorem 3.3(4) (transpose matrix column-operation form over any unital ring `R`). -/
theorem theorem_3_3_part4_matrix (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) (R : Type v) [Ring R] {n m' : ℕ}
    (eσ : Fin (n + 1) ≃ K.FieldCriticalCell V (m + 1)) (heσ : eσ 0 = ⟨σ₀, hpair.isCritical_upper⟩)
    (eτ : Fin (m' + 1) ≃ K.FieldCriticalCell V m) (heτ : eτ 0 = ⟨τ₀, hpair.isCritical_lower⟩) :
    let D := basisToMatrix (critBasis R eτ) (critBasis R eσ) (K.morseCoboundary V R m)
    let D_W := basisToMatrix (critBasis R (cancelLowerEquiv hpair eτ heτ))
      (critBasis R (cancelUpperEquiv hpair eσ heσ))
      (K.morseCoboundary (K.cancelPair V hpair) R m)
    let E_rows := cancelRowShear hpair R eσ eτ
    (D * E_rowsᵀ).submatrix Fin.succ Fin.succ = D_W := by
  intro D D_W E_rows
  have h1 := (theorem_1_1_part4_matrix hV hpair R eσ heσ eτ heτ).2.2
  have hD : D = (basisToMatrix (critBasis R eσ) (critBasis R eτ) (K.morseBoundary V R m))ᵀ :=
    morseCoboundary_toMatrix_eq_transpose R eσ eτ
  have hDW : D_W = (basisToMatrix (critBasis R (cancelUpperEquiv hpair eσ heσ))
      (critBasis R (cancelLowerEquiv hpair eτ heτ))
      (K.morseBoundary (K.cancelPair V hpair) R m))ᵀ :=
    morseCoboundary_toMatrix_eq_transpose R _ _
  have hmul : (basisToMatrix (critBasis R eσ) (critBasis R eτ) (K.morseBoundary V R m))ᵀ *
      E_rowsᵀ = (E_rows *
        basisToMatrix (critBasis R eσ) (critBasis R eτ) (K.morseBoundary V R m))ᵀ := by
    ext j i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, morseBoundary_basisToMatrix_apply]
    exact Finset.sum_congr rfl fun k _ ↦
      (K.commute_morseBoundaryCoeff hV R (eσ j) (eτ k) (E_rows i k)).eq
  have hsub : (E_rows * basisToMatrix (critBasis R eσ) (critBasis R eτ)
      (K.morseBoundary V R m))ᵀ.submatrix Fin.succ Fin.succ =
    ((E_rows * basisToMatrix (critBasis R eσ) (critBasis R eτ)
      (K.morseBoundary V R m)).submatrix Fin.succ Fin.succ)ᵀ := by ext i j; rfl
  rw [hD, hDW, hmul, hsub, h1]

end Theorem33Fixed
end Theorem11

/-! ### 6. Joint non-vacuity witness on the 3-simplex `⊤ : AbstractSimplicialComplex (Fin 4)` -/

section NonVacuity
private abbrev K4 : AbstractSimplicialComplex (Fin 4) := ⊤
private def f4 (s : Finset (Fin 4)) (hs : s.Nonempty := by decide) : Face K4 :=
  ⟨s, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hs⟩
private def c4 (q : ℕ) (s : Finset (Fin 4)) (hs : s.Nonempty := by decide)
    (hc : s.card = q + 1 := by decide) : K4.RealizationCell q := ⟨f4 s hs, hc⟩
private def V4 : Set K4.FacePair := {(f4 {0}, f4 {0, 3}), (f4 {0, 2}, f4 {0, 2, 3})}

private theorem K4_not_mem {a b : Face K4} (ha : a.1 ≠ {0} ∧ a.1 ≠ {0, 2}) : (a, b) ∉ V4 := by
  rintro (h | h)
  · exact ha.1 (congrArg (·.1) (Prod.mk.inj h).1)
  · exact ha.2 (congrArg (·.1) (Prod.mk.inj h).1)

private theorem K4_not_mem_right {a b : Face K4} (hb : b.1 ≠ {0, 3} ∧ b.1 ≠ {0, 2, 3}) :
    (a, b) ∉ V4 := by
  rintro (h | h)
  · exact hb.1 (congrArg (·.1) (Prod.mk.inj h).2)
  · exact hb.2 (congrArg (·.1) (Prod.mk.inj h).2)

private theorem K4_traj_len_le_one :
    ∀ {q : ℕ} {b₀ b₁ : K4.RealizationCell q} (P : K4.Trajectory V4 b₀ b₁), P.length ≤ 1 := by
  intro q b₀ b₁ P
  rcases P with _ | ⟨α, _, _, _, hp, r⟩
  · simp
  · rcases r with _ | ⟨α₂, _, _, hu₂, hp₂, _⟩
    · simp
    · exfalso; rcases hp with h | h <;> rcases hp₂ with h₂ | h₂
      · exact hu₂ (by rw [(Prod.mk.inj h₂).1, (Prod.mk.inj h).2]; simp [V4])
      · have h1 : α.1.card = 1 := by rw [(Prod.mk.inj h).1]; decide
        have h2 : α₂.1.card = 2 := by rw [(Prod.mk.inj h₂).1]; decide
        omega
      · have h1 : α.1.card = 2 := by rw [(Prod.mk.inj h).1]; decide
        have h2 : α₂.1.card = 1 := by rw [(Prod.mk.inj h₂).1]; decide
        omega
      · exact hu₂ (by rw [(Prod.mk.inj h₂).1, (Prod.mk.inj h).2]; simp [V4])

private theorem K4_step_unique {σ : K4.RealizationCell 2} {τ : K4.RealizationCell 1}
    (hσ : σ.1.1 = {0, 1, 2} ∨ σ.1.1 = {0, 1, 3}) (hτ : τ.1.1 = {0, 1} ∨ τ.1.1 = {1, 2})
    (hs : τ.1.1 ⊆ σ.1.1) (hu : (τ.1, σ.1) ∉ V4)
    (P : K4.StepTrajectory V4 σ τ) : P = .single σ τ hs hu := by
  rcases P with ⟨lastU, init, hsP, huP⟩
  cases init with
  | nil => rfl
  | @cons _ β₁ _ α hs₀ hc₀ hu₀ hp₀ r =>
    exfalso; have hlen := K4_traj_len_le_one (.cons α hs₀ hc₀ hu₀ hp₀ r)
    cases r with
    | cons => simp at hlen
    | nil =>
      rcases hp₀ with h | h
      · have hcard : α.1.card = 1 := by rw [(Prod.mk.inj h).1]; decide
        have hσc := σ.2; omega
      · obtain ⟨hα, hβ⟩ := Prod.mk.inj h
        rcases hσ with hσ' | hσ'
        · have hU : lastU.1.1 = {0, 2, 3} := congrArg (·.1) hβ
          have hsub : τ.1.1 ⊆ ({0, 2, 3} : Finset (Fin 4)) := hU ▸ hsP
          rcases hτ with hτ' | hτ' <;> rw [hτ'] at hsub <;> revert hsub <;> decide
        · have hα' : α.1 = {0, 2} := congrArg (·.1) hα
          have hsub : ({0, 2} : Finset (Fin 4)) ⊆ {0, 1, 3} := by rw [← hσ', ← hα']; exact hs₀
          revert hsub; decide

/-- Joint non-vacuity of the standing hypotheses for Proposition 3.1, Theorem 1.1, Remark 3.5,
and Theorem 3.3 on `⊤ : AbstractSimplicialComplex (Fin 4)` with `m = 1` (`k = 2`), a nonempty
gradient vector field `V`, a cancellable critical pair `({0, 1, 2}, {0, 1})`, nonempty
`W`-critical cells in all degrees `0, 1, 2, 3`, and a newly created nonzero `W`-boundary entry
between `{0, 1, 3}` and `{1, 2}`. -/
theorem main_theorems_nonvacuous :
    ∃ (V : Set (⊤ : AbstractSimplicialComplex (Fin 4)).FacePair)
      (_ : (⊤ : AbstractSimplicialComplex (Fin 4)).IsGradientVectorField V)
      (σ₀ : (⊤ : AbstractSimplicialComplex (Fin 4)).RealizationCell 2)
      (τ₀ : (⊤ : AbstractSimplicialComplex (Fin 4)).RealizationCell 1)
      (hpair : (⊤ : AbstractSimplicialComplex (Fin 4)).IsCancellablePair V σ₀ τ₀),
      V.Nonempty ∧ σ₀.1.1 = {0, 1, 2} ∧ τ₀.1.1 = {0, 1} ∧
      (∀ q : Fin 4, Nonempty ((⊤ : AbstractSimplicialComplex (Fin 4)).FieldCriticalCell
        ((⊤ : AbstractSimplicialComplex (Fin 4)).cancelPair V hpair) q.1)) ∧
      ∃ (σ₁ : (⊤ : AbstractSimplicialComplex (Fin 4)).FieldCriticalCell
          ((⊤ : AbstractSimplicialComplex (Fin 4)).cancelPair V hpair) 2)
        (τ₁ : (⊤ : AbstractSimplicialComplex (Fin 4)).FieldCriticalCell
          ((⊤ : AbstractSimplicialComplex (Fin 4)).cancelPair V hpair) 1),
        (⊤ : AbstractSimplicialComplex (Fin 4)).discreteMorseBoundaryCoeff
          ((⊤ : AbstractSimplicialComplex (Fin 4)).cancelPair V hpair) ℤ σ₁ τ₁ ≠ 0 := by
  have hdvd : K4.IsDiscreteVectorField V4 := by
    refine ⟨by rintro _ (rfl | rfl) <;> decide, fun γ p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    rcases hp₁ with ⟨rfl | rfl, h₁ | h₁⟩ <;> rcases hp₂ with ⟨rfl | rfl, h₂ | h₂⟩ <;>
      first | rfl | (have hv := congrArg (·.1) (h₁.trans h₂.symm); exfalso; revert hv; decide)
  have hV : K4.IsGradientVectorField V4 := by
    refine ⟨hdvd, fun β P ↦ ?_⟩
    rcases P with _ | ⟨α, hs, hc, hu, hp, r⟩
    · rfl
    · exfalso; have hlen := K4_traj_len_le_one (.cons α hs hc hu hp r)
      cases r with | nil => exact absurd hp hu | cons => simp at hlen
  let σ₀ : K4.RealizationCell 2 := c4 2 {0, 1, 2}
  let τ₀ : K4.RealizationCell 1 := c4 1 {0, 1}
  have hσ₀ : K4.IsFieldCritical V4 σ₀.1 := ⟨fun _ ↦ K4_not_mem (by decide),
    fun _ ↦ K4_not_mem_right (by decide)⟩
  have hτ₀ : K4.IsFieldCritical V4 τ₀.1 := ⟨fun _ ↦ K4_not_mem (by decide),
    fun _ ↦ K4_not_mem_right (by decide)⟩
  have hpair : K4.IsCancellablePair V4 σ₀ τ₀ :=
    ⟨hσ₀, hτ₀, .single σ₀ τ₀ (by decide) (K4_not_mem (by decide)),
      K4_step_unique (.inl rfl) (.inl rfl) (by decide) _⟩
  let W := K4.cancelPair V4 hpair
  have hcrit (s : Finset (Fin 4)) (hs : s.Nonempty) (hc0 : s ≠ {0} ∧ s ≠ {0, 2})
      (hc1 : s ≠ {0, 3} ∧ s ≠ {0, 2, 3}) (hneσ : s ≠ {0, 1, 2}) (hneτ : s ≠ {0, 1}) :
      K4.IsFieldCritical W (f4 s hs) :=
    (hpair.isCritical_cancelPair_iff (f4 s hs)).mpr
      ⟨⟨fun _ ↦ K4_not_mem hc0, fun _ ↦ K4_not_mem_right hc1⟩,
        fun h ↦ hneσ (congrArg (·.1) h), fun h ↦ hneτ (congrArg (·.1) h)⟩
  let cW0 : K4.FieldCriticalCell W 0 := ⟨c4 0 {1}, hcrit _ (by decide) (by decide) (by decide)
    (by decide) (by decide)⟩
  let cW1 : K4.FieldCriticalCell W 1 := ⟨c4 1 {1, 2}, hcrit _ (by decide) (by decide) (by decide)
    (by decide) (by decide)⟩
  let cW2 : K4.FieldCriticalCell W 2 := ⟨c4 2 {0, 1, 3}, hcrit _ (by decide) (by decide) (by decide)
    (by decide) (by decide)⟩
  let cW3 : K4.FieldCriticalCell W 3 :=
    ⟨c4 3 {0, 1, 2, 3}, hcrit _ (by decide) (by decide) (by decide)
    (by decide) (by decide)⟩
  refine ⟨V4, hV, σ₀, τ₀, hpair, ⟨(f4 {0}, f4 {0, 3}), by simp [V4]⟩, rfl, rfl,
    fun q ↦ by fin_cases q <;> exact ⟨‹_›⟩, cW2, cW1, ?_⟩
  rw [proposition_3_1_coeff hV hpair ℤ cW2 cW1]
  have hV_no_edge : IsEmpty (K4.StepTrajectory V4 (critUpperIncl hpair cW2).1
      (critLowerIncl hpair cW1).1) := by
    refine ⟨fun S ↦ ?_⟩
    change K4.StepTrajectory V4 (c4 2 {0, 1, 3}) (c4 1 {1, 2}) at S
    rcases S with ⟨_, init, hs, _⟩
    cases init with
    | nil => have hsub : ({1, 2} : Finset (Fin 4)) ⊆ {0, 1, 3} := hs; revert hsub; decide
    | cons α hs₀ hc₀ _ hp₀ _ =>
      rcases hp₀ with h | h
      · have hc1 : α.1.card = 1 := by rw [(Prod.mk.inj h).1]; decide
        have hc3 : ({0, 1, 3} : Finset (Fin 4)).card = 3 := by decide
        change ({0, 1, 3} : Finset (Fin 4)).card = α.1.card + 1 at hc₀; omega
      · have hsub : ({0, 2} : Finset (Fin 4)) ⊆ {0, 1, 3} := by
          change α.1 ⊆ ({0, 1, 3} : Finset (Fin 4)) at hs₀; rwa [(Prod.mk.inj h).1] at hs₀
        revert hsub; decide
  have h1 :
      K4.discreteMorseBoundaryCoeff V4 ℤ (critUpperIncl hpair cW2) (critLowerIncl hpair cW1) =
        0 := by
    rw [K4.discreteMorseBoundaryCoeff_def]; exact @finsum_of_isEmpty _ _ _ hV_no_edge _
  have coeff_ne_zero {σ : K4.FieldCriticalCell V4 2} {τ : K4.FieldCriticalCell V4 1}
    {s t : Finset (Fin 4)}
      (hs_mem : s = {0, 1, 2} ∨ s = {0, 1, 3}) (ht_mem : t = {0, 1} ∨ t = {1, 2})
      (hσ : σ.1.1.1 = s) (hτ : τ.1.1.1 = t) (hsub : t ⊆ s) (ht_ne : t ≠ {0} ∧ t ≠ {0, 2}) :
      K4.discreteMorseBoundaryCoeff V4 ℤ σ τ ≠ 0 := by
    have hs' : τ.1.1.1 ⊆ σ.1.1.1 := by rwa [hσ, hτ]
    have hu' : (τ.1.1, σ.1.1) ∉ V4 := K4_not_mem (by simpa [hτ] using ht_ne)
    rw [K4.discreteMorseBoundaryCoeff_def]
    let _ : Unique (K4.StepTrajectory V4 σ.1 τ.1) :=
      ⟨⟨.single σ.1 τ.1 hs' hu'⟩, K4_step_unique (hσ ▸ hs_mem) (hτ ▸ ht_mem) hs' hu'⟩
    rw [finsum_unique]
    change (StepTrajectory.single σ.1 τ.1 hs' hu').weight ℤ ≠ 0
    rw [StepTrajectory.weight_single]
    rcases σ.1.intIncidence_eq_one_or_neg_one_of_subset hs' with h | h <;>
      change σ.1.incidence ℤ τ.1 = _ at h <;> rw [h] <;> decide
  have ha00 := coeff_ne_zero (σ := ⟨σ₀, hσ₀⟩) (τ := ⟨τ₀, hτ₀⟩)
    (.inl rfl) (.inl rfl) rfl rfl (by decide) (by decide)
  have ha01 := coeff_ne_zero (σ := critUpperIncl hpair cW2) (τ := ⟨τ₀, hτ₀⟩)
    (.inr rfl) (.inl rfl) (congrArg (·.1.1) (critUpperIncl_val hpair cW2)) rfl
    (by decide) (by decide)
  have ha10 := coeff_ne_zero (σ := ⟨σ₀, hσ₀⟩) (τ := critLowerIncl hpair cW1)
    (.inl rfl) (.inr rfl) rfl (congrArg (·.1.1) (critLowerIncl_val hpair cW1))
    (by decide) (by decide)
  rw [h1, zero_sub, neg_ne_zero]; exact mul_ne_zero (mul_ne_zero ha00 ha01) ha10

end NonVacuity
end Papers.arxiv_2502_06520
