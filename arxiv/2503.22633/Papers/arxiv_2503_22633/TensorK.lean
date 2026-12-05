module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22633.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_22633.PolytopeProps
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Order-`k` Tensors, Moment Maps, and `k = 3` Correspondence

This module defines order-`k` complex tensors `TensorK dims`, flattenings, moment marginals,
spectra `specMomentK`, `GLK`-orbits, moment polytopes `momentPolytopeK`, Kronecker polytopes
`kroneckerPolytopeK`, restriction `RestrictsToK`, degeneration `DegeneratesToK`, unit tensors
`unitTensorK`, iterated matrix multiplication tensors `iterMatmulTensorK`, `tensorWithVecK`,
and establishes the exact correspondence between `k = 3` and `Tensor3`.
-/

public section

namespace Papers.arxiv_2503_22633

open scoped Matrix ComplexOrder
open Filter Topology

/-! ### Order-`k` Tensors, Moment Maps, and Polytopes -/

/-- Order-`k` complex tensor in `⨂_{ℓ : Fin k} ℂ^{dims ℓ}` in the standard basis. -/
abbrev TensorK {k : ℕ} (dims : Fin k → ℕ) :=
  (∀ ℓ : Fin k, Fin (dims ℓ)) → ℂ

/-- Squared Euclidean (Frobenius) norm of an order-`k` tensor. -/
@[expose] noncomputable def normSqK {k : ℕ} {dims : Fin k → ℕ} (T : TensorK dims) : ℝ :=
  ∑ x : (∀ ℓ : Fin k, Fin (dims ℓ)), ‖T x‖ ^ 2

theorem normSqK_eq {k : ℕ} {dims : Fin k → ℕ} (T : TensorK dims) :
    normSqK T = ∑ x : (∀ ℓ : Fin k, Fin (dims ℓ)), ‖T x‖ ^ 2 := by rfl

theorem normSqK_nonneg {k : ℕ} {dims : Fin k → ℕ} (T : TensorK dims) : 0 ≤ normSqK T :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normSqK_eq_zero_iff {k : ℕ} {dims : Fin k → ℕ} {T : TensorK dims} :
    normSqK T = 0 ↔ T = 0 := by
  constructor
  · intro h
    ext x
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg ‖T y‖)).mp h x
      (Finset.mem_univ x)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · rintro rfl
    simp [normSqK]

theorem normSqK_pos_iff {k : ℕ} {dims : Fin k → ℕ} {T : TensorK dims} :
    0 < normSqK T ↔ T ≠ 0 := by
  constructor
  · intro h h0
    rw [h0, normSqK_eq_zero_iff.mpr rfl] at h
    exact lt_irrefl 0 h
  · intro h
    exact lt_of_le_of_ne (normSqK_nonneg T) (Ne.symm (mt normSqK_eq_zero_iff.mp h))

theorem normSqK_smul {k : ℕ} {dims : Fin k → ℕ} (z : ℂ) (T : TensorK dims) :
    normSqK (z • T) = ‖z‖ ^ 2 * normSqK T := by
  simp only [normSqK, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem continuous_normSqK {k : ℕ} (dims : Fin k → ℕ) : Continuous (normSqK (dims := dims)) := by
  unfold normSqK
  fun_prop

/-- `m`-th flattening `T_m : ℂ^{dims m} → ⨂_{ℓ ≠ m} ℂ^{dims ℓ}` of an order-`k` tensor. -/
@[expose] def flatteningK {k : ℕ} {dims : Fin k → ℕ} (T : TensorK dims) (m : Fin k) :
    Matrix (∀ ℓ : {ℓ : Fin k // ℓ ≠ m}, Fin (dims ℓ.1)) (Fin (dims m)) ℂ :=
  fun rest i => T (fun ℓ => if h : ℓ = m then h ▸ i else rest ⟨ℓ, h⟩)

theorem flatteningK_apply {k : ℕ} {dims : Fin k → ℕ} (T : TensorK dims) (m : Fin k)
    (rest : ∀ ℓ : {ℓ : Fin k // ℓ ≠ m}, Fin (dims ℓ.1)) (i : Fin (dims m)) :
    flatteningK T m rest i = T (fun ℓ => if h : ℓ = m then h ▸ i else rest ⟨ℓ, h⟩) := by rfl

/-- Equivalence inserting a coordinate at `m : Fin k` into `(∀ ℓ ≠ m, Fin (dims ℓ))`. -/
def insertCoordEquiv {k : ℕ} {dims : Fin k → ℕ} (m : Fin k) :
    (∀ ℓ : Fin k, Fin (dims ℓ)) ≃
      ((∀ ℓ : {ℓ : Fin k // ℓ ≠ m}, Fin (dims ℓ.1)) × Fin (dims m)) where
  toFun x := (fun ℓ => x ℓ.1, x m)
  invFun p ℓ := if h : ℓ = m then h ▸ p.2 else p.1 ⟨ℓ, h⟩
  left_inv x := funext fun ℓ => by
    by_cases h : ℓ = m
    · subst h; simp
    · simp [h]
  right_inv p := Prod.ext
    (funext fun ℓ => by simp [ℓ.2])
    (by simp)

/-- `m`-th moment marginal `μ_m(T) = (T_m^* T_m) / ‖T‖²` of an order-`k` tensor. -/
@[expose] noncomputable def momentMarginalK {k : ℕ} {dims : Fin k → ℕ}
    (T : TensorK dims) (m : Fin k) : Matrix (Fin (dims m)) (Fin (dims m)) ℂ :=
  ((normSqK T)⁻¹ : ℝ) • ((flatteningK T m)ᴴ * flatteningK T m)

theorem momentMarginalK_eq {k : ℕ} {dims : Fin k → ℕ}
    (T : TensorK dims) (m : Fin k) :
    momentMarginalK T m = ((normSqK T)⁻¹ : ℝ) • ((flatteningK T m)ᴴ * flatteningK T m) := by rfl

theorem momentMarginalK_posSemidef {k : ℕ} {dims : Fin k → ℕ}
    (T : TensorK dims) (m : Fin k) : (momentMarginalK T m).PosSemidef := by
  unfold momentMarginalK
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (inv_nonneg.mpr (normSqK_nonneg T))

theorem momentMarginalK_isHermitian {k : ℕ} {dims : Fin k → ℕ}
    (T : TensorK dims) (m : Fin k) : (momentMarginalK T m).IsHermitian :=
  (momentMarginalK_posSemidef T m).isHermitian

theorem momentMarginalK_smul {k : ℕ} {dims : Fin k → ℕ} {z : ℂ} (hz : z ≠ 0)
    (T : TensorK dims) (m : Fin k) : momentMarginalK (z • T) m = momentMarginalK T m := by
  have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  ext i i'
  simp only [momentMarginalK, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    flatteningK, Pi.smul_apply, smul_eq_mul, Complex.real_smul, normSqK_smul, mul_inv]
  have hprod : ∀ rest : (ℓ : {ℓ : Fin k // ℓ ≠ m}) → Fin (dims ℓ.1),
      star (z * T fun ℓ => if h : ℓ = m then h ▸ i else rest ⟨ℓ, h⟩) *
        (z * T fun ℓ => if h : ℓ = m then h ▸ i' else rest ⟨ℓ, h⟩) =
      ((‖z‖ ^ 2 : ℝ) : ℂ) *
        (star (T fun ℓ => if h : ℓ = m then h ▸ i else rest ⟨ℓ, h⟩) *
          T fun ℓ => if h : ℓ = m then h ▸ i' else rest ⟨ℓ, h⟩) := by
    intro rest
    let a := T fun ℓ => if h : ℓ = m then h ▸ i else rest ⟨ℓ, h⟩
    let b := T fun ℓ => if h : ℓ = m then h ▸ i' else rest ⟨ℓ, h⟩
    change star (z * a) * (z * b) = ((‖z‖ ^ 2 : ℝ) : ℂ) * (star a * b)
    rw [star_mul, Complex.star_def]
    calc
      (starRingEnd ℂ) a * (starRingEnd ℂ) z * (z * b)
          = ((starRingEnd ℂ) z * z) * ((starRingEnd ℂ) a * b) := by ring
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * (star a * b) := by
          rw [Complex.conj_mul', Complex.ofReal_pow, Complex.star_def]
  simp_rw [hprod, ← Finset.mul_sum]
  push_cast
  have hz2c : ((‖z‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hz2
  field_simp [hz2c]

/-- Tuple of non-increasingly ordered marginal spectra `spec(μ(T))` of an order-`k` tensor. -/
@[expose] noncomputable def specMomentK {k : ℕ} {dims : Fin k → ℕ} (T : TensorK dims) :
    ∀ m : Fin k, Fin (dims m) → ℝ :=
  fun m => specHerm (momentMarginalK_isHermitian T m)

theorem specMomentK_apply {k : ℕ} {dims : Fin k → ℕ} (T : TensorK dims) (m : Fin k) :
    specMomentK T m = specHerm (momentMarginalK_isHermitian T m) := by rfl

theorem specMomentK_eq {k : ℕ} {dims : Fin k → ℕ} (T : TensorK dims) :
    specMomentK T = fun m => specHerm (momentMarginalK_isHermitian T m) := by rfl

theorem specMomentK_smul {k : ℕ} {dims : Fin k → ℕ} {z : ℂ} (hz : z ≠ 0) (T : TensorK dims) :
    specMomentK (z • T) = specMomentK T := by
  ext m i
  have h := specHerm_congr (momentMarginalK_isHermitian (z • T) m)
    (momentMarginalK_isHermitian T m) (momentMarginalK_smul hz T m)
  exact congr_fun h i

theorem continuousAt_specMomentK {k : ℕ} {dims : Fin k → ℕ} {T : TensorK dims} (hT : T ≠ 0) :
    ContinuousAt (specMomentK (dims := dims)) T := by
  have hnorm_pos : normSqK T ≠ 0 := ne_of_gt (normSqK_pos_iff.mpr hT)
  have h_inv : ContinuousAt (fun S : TensorK dims => (normSqK S)⁻¹) T :=
    (continuous_normSqK dims).continuousAt.inv₀ hnorm_pos
  rw [continuousAt_pi]
  intro m
  rw [continuousAt_pi]
  intro i
  rw [Metric.continuousAt_iff]
  intro ε hε
  by_cases hn : dims m = 0
  · exact absurd i.isLt (by omega)
  have hn_pos : (0 : ℝ) < dims m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hδ_pos : 0 < ε / (2 * dims m) := div_pos hε (by positivity)
  have hm_entry : ∀ p q : Fin (dims m), ContinuousAt (fun S : TensorK dims =>
      momentMarginalK S m p q) T := fun p q => by
    have hsum : ContinuousAt (fun S : TensorK dims =>
        ((flatteningK S m)ᴴ * flatteningK S m) p q) T := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flatteningK]
      fun_prop
    simp only [momentMarginalK, Matrix.smul_apply]
    exact h_inv.smul hsum
  have hopen : ∀ᶠ S in 𝓝 T, ∀ p q : Fin (dims m),
      ‖momentMarginalK S m p q - momentMarginalK T m p q‖ < ε / (2 * dims m) := by
    rw [Filter.eventually_all]
    intro p
    rw [Filter.eventually_all]
    intro q
    have h := (Metric.continuousAt_iff.mp (hm_entry p q)) (ε / (2 * dims m)) hδ_pos
    rcases h with ⟨δ, hδ, hball⟩
    exact Filter.mem_of_superset (Metric.ball_mem_nhds T hδ) fun S hS => by
      simpa [dist_eq_norm] using hball hS
  rcases Metric.eventually_nhds_iff.mp hopen with ⟨δ, hδ, hbound⟩
  refine ⟨δ, hδ, fun S hS => ?_⟩
  have hspec_le := (momentMarginalK_isHermitian S m).abs_eigenvalues₀_sub_le_of_entry_le
    (momentMarginalK_isHermitian T m) (ε := ε / (2 * dims m))
    (fun p q => le_of_lt (hbound hS p q)) (Fin.cast (Fintype.card_fin (dims m)).symm i)
  rw [Real.dist_eq]
  calc
    |specMomentK S m i - specMomentK T m i|
        ≤ (Fintype.card (Fin (dims m)) : ℝ) * (ε / (2 * dims m)) := hspec_le
    _ = ε / 2 := by
        rw [Fintype.card_fin]
        field_simp [ne_of_gt hn_pos]
    _ < ε := half_lt_self hε

/-- Multilinear action `(⨂_m A_m) · T` of matrices on an order-`k` tensor. -/
@[expose] def mapK {k : ℕ} {dims dims' : Fin k → ℕ}
    (As : ∀ m : Fin k, Matrix (Fin (dims' m)) (Fin (dims m)) ℂ) (T : TensorK dims) :
    TensorK dims' :=
  fun x' => ∑ x : (∀ m : Fin k, Fin (dims m)), (∏ m : Fin k, As m (x' m) (x m)) * T x

theorem mapK_apply {k : ℕ} {dims dims' : Fin k → ℕ}
    (As : ∀ m : Fin k, Matrix (Fin (dims' m)) (Fin (dims m)) ℂ) (T : TensorK dims)
    (x' : ∀ m : Fin k, Fin (dims' m)) :
    mapK As T x' =
      ∑ x : (∀ m : Fin k, Fin (dims m)), (∏ m : Fin k, As m (x' m) (x m)) * T x := by rfl

theorem mapK_one {k : ℕ} {dims : Fin k → ℕ} (T : TensorK dims) :
    mapK (fun m => (1 : Matrix (Fin (dims m)) (Fin (dims m)) ℂ)) T = T := by
  ext x'
  unfold mapK
  rw [Finset.sum_eq_single x']
  · simp
  · intro x _ hx
    have hex : ∃ m : Fin k, x' m ≠ x m := by
      by_contra h
      push Not at h
      exact hx (funext fun m => (h m).symm)
    rcases hex with ⟨m, hm⟩
    have hprod0 : (∏ m' : Fin k, (1 : Matrix (Fin (dims m')) (Fin (dims m')) ℂ) (x' m') (x m')) =
        0 :=
      Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
    rw [hprod0, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem mapK_comp {k : ℕ} {dims dims' dims'' : Fin k → ℕ}
    (As : ∀ m : Fin k, Matrix (Fin (dims'' m)) (Fin (dims' m)) ℂ)
    (Bs : ∀ m : Fin k, Matrix (Fin (dims' m)) (Fin (dims m)) ℂ)
    (T : TensorK dims) :
    mapK As (mapK Bs T) = mapK (fun m => As m * Bs m) T := by
  ext x''
  unfold mapK
  have hL :
      (∑ x' : (∀ m : Fin k, Fin (dims' m)),
        (∏ m : Fin k, As m (x'' m) (x' m)) *
          ∑ x : (∀ m : Fin k, Fin (dims m)), (∏ m : Fin k, Bs m (x' m) (x m)) * T x) =
      ∑ x : (∀ m : Fin k, Fin (dims m)),
        (∑ x' : (∀ m : Fin k, Fin (dims' m)),
          ∏ m : Fin k, As m (x'' m) (x' m) * Bs m (x' m) (x m)) * T x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
  rw [hL]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  simp only [Matrix.mul_apply]
  exact (Fintype.prod_sum fun m i => As m (x'' m) i * Bs m i (x m)).symm

theorem continuous_mapK_tensor {k : ℕ} {dims dims' : Fin k → ℕ}
    (As : ∀ m : Fin k, Matrix (Fin (dims' m)) (Fin (dims m)) ℂ) :
    Continuous (mapK As (T := ·)) := by
  unfold mapK
  fun_prop

/-- Evaluating `mapK` when only the last mode matrix `A` is non-identity on constant dims. -/
theorem mapK_if_last_const {k d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (T : TensorK (fun _ : Fin (k + 1) => d)) (x : Fin (k + 1) → Fin d) :
    mapK (fun m : Fin (k + 1) => if m = Fin.last k then A else 1) T x =
      ∑ a : Fin d, A (x (Fin.last k)) a * T (Fin.snoc (fun ℓ : Fin k => x ℓ.castSucc) a) := by
  unfold mapK
  let x' : Fin (k + 1) → Fin d := x
  let splitX : (Fin (k + 1) → Fin d) ≃ ((Fin k → Fin d) × Fin d) :=
    { toFun := fun z => (fun ℓ => z ℓ.castSucc, z (Fin.last k))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun z => funext fun ℓ => Fin.lastCases (by simp) (fun j => by simp) ℓ
      right_inv := fun p => Prod.ext (funext fun ℓ => by simp) (by simp) }
  have hsum :
      (∑ z : (Fin (k + 1) → Fin d),
        (∏ m : Fin (k + 1), (if m = Fin.last k then A else 1) (x' m) (z m)) * T z) =
      ∑ p : (Fin k → Fin d) × Fin d,
        (∏ m : Fin (k + 1), (if m = Fin.last k then A else 1) (x' m) (splitX.symm p m)) *
          T (splitX.symm p) := by
    refine Fintype.sum_equiv splitX
      (fun z : Fin (k + 1) → Fin d =>
        (∏ m : Fin (k + 1), (if m = Fin.last k then A else 1) (x' m) (z m)) * T z)
      (fun p : (Fin k → Fin d) × Fin d =>
        (∏ m : Fin (k + 1), (if m = Fin.last k then A else 1) (x' m) (splitX.symm p m)) *
          T (splitX.symm p))
      fun z => ?_
    exact congrArg (fun u : Fin (k + 1) → Fin d =>
      (∏ m : Fin (k + 1), (if m = Fin.last k then A else 1) (x' m) (u m)) * T u)
      (splitX.left_inv z).symm
  change (∑ z : (Fin (k + 1) → Fin d),
    (∏ m : Fin (k + 1), (if m = Fin.last k then A else 1) (x' m) (z m)) * T z) = _
  rw [hsum, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun ℓ : Fin k => x' ℓ.castSucc)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last k))]
    have hrest : (∏ m ∈ Finset.univ.erase (Fin.last k),
        (if m = Fin.last k then A else 1) (x' m)
          (splitX.symm (fun ℓ => x' ℓ.castSucc, a) m)) = 1 := by
      refine Finset.prod_eq_one fun m hm => ?_
      have hne : m ≠ Fin.last k := Finset.ne_of_mem_erase hm
      obtain ⟨m', rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      simp [hne, splitX, Matrix.one_apply]
    have hlast : splitX.symm (fun ℓ => x' ℓ.castSucc, a) (Fin.last k) = a := by
      simp [splitX]
    simp only [↓reduceIte, hrest, mul_one, hlast]
    rfl
  · intro y _ hy
    have hex : ∃ m : Fin k, x' m.castSucc ≠ y m := by
      by_contra h
      push Not at h
      exact hy (funext fun m => (h m).symm)
    rcases hex with ⟨m, hm⟩
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : m.castSucc ≠ Fin.last k := Fin.castSucc_lt_last m |>.ne
    have hzero : (if m.castSucc = Fin.last k then A else 1) (x' m.castSucc)
        (splitX.symm (y, a) m.castSucc) = 0 := by
      simp [hne, splitX, hm]
    have hprod0 : (∏ ℓ : Fin (k + 1),
        (if ℓ = Fin.last k then A else 1) (x' ℓ) (splitX.symm (y, a) ℓ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m.castSucc) hzero
    rw [hprod0, zero_mul]
  · simp

/-- The product general linear group `∏_{m : Fin k} GL_{dims m}(ℂ)`. -/
abbrev GLK {k : ℕ} (dims : Fin k → ℕ) :=
  ∀ m : Fin k, Matrix.GeneralLinearGroup (Fin (dims m)) ℂ

/-- Action of `GLK dims` on `TensorK dims`. -/
@[expose] def glActionK {k : ℕ} {dims : Fin k → ℕ} (g : GLK dims) (T : TensorK dims) :
    TensorK dims :=
  mapK (fun m => (g m).1) T

theorem glActionK_eq {k : ℕ} {dims : Fin k → ℕ} (g : GLK dims) (T : TensorK dims) :
    glActionK g T = mapK (fun m => (g m).1) T := by rfl

/-- The `GLK`-orbit `GL · T`. -/
@[expose] def glOrbitK {k : ℕ} {dims : Fin k → ℕ} (T : TensorK dims) : Set (TensorK dims) :=
  Set.range fun g : GLK dims => glActionK g T

theorem glActionK_mul {k : ℕ} {dims : Fin k → ℕ} (g₁ g₂ : GLK dims) (T : TensorK dims) :
    glActionK (g₁ * g₂) T = glActionK g₁ (glActionK g₂ T) := by
  unfold glActionK
  rw [mapK_comp]
  rfl

/-- The moment polytope `Δ(W)` of a set `W` of order-`k` tensors. -/
@[expose] noncomputable def momentPolytopeOfSetK {k : ℕ} {dims : Fin k → ℕ}
    (W : Set (TensorK dims)) : Set (∀ m : Fin k, Fin (dims m) → ℝ) :=
  {p | ∃ S ∈ W, S ≠ 0 ∧ specMomentK S = p}

/-- The moment polytope `Δ(T) = Δ(closure (GL · T))` of an order-`k` tensor `T`. -/
@[expose] noncomputable def momentPolytopeK {k : ℕ} {dims : Fin k → ℕ} (T : TensorK dims) :
    Set (∀ m : Fin k, Fin (dims m) → ℝ) :=
  momentPolytopeOfSetK (closure (glOrbitK T))

/-- The Kronecker polytope `Δ(⨂_m ℂ^{dims m})` of order-`k` tensors. -/
@[expose] noncomputable def kroneckerPolytopeK {k : ℕ} (dims : Fin k → ℕ) :
    Set (∀ m : Fin k, Fin (dims m) → ℝ) :=
  momentPolytopeOfSetK (Set.univ : Set (TensorK dims))

theorem momentPolytopeK_subset_kroneckerPolytopeK {k : ℕ} {dims : Fin k → ℕ} (T : TensorK dims) :
    momentPolytopeK T ⊆ kroneckerPolytopeK dims :=
  fun _ ⟨S, _, hSne, hsp⟩ => ⟨S, Set.mem_univ S, hSne, hsp⟩

/-- Restriction of order-`k` tensors: `S ≤ T`. -/
@[expose] def RestrictsToK {k : ℕ} {dims dims' : Fin k → ℕ}
    (T : TensorK dims) (S : TensorK dims') : Prop :=
  ∃ As : ∀ m : Fin k, Matrix (Fin (dims' m)) (Fin (dims m)) ℂ, mapK As T = S

/-- Degeneration of order-`k` tensors: `S ◁eq T`. -/
@[expose] def DegeneratesToK {k : ℕ} {dims dims' : Fin k → ℕ}
    (T : TensorK dims) (S : TensorK dims') : Prop :=
  S ∈ closure {R : TensorK dims' | RestrictsToK T R}

/-- Order-`k` unit tensor `U_r^k = ∑_{j=1}^r e_j^{\otimes k} ∈ (ℂ^r)^{\otimes k}`. -/
@[expose] def unitTensorK (k r : ℕ) : TensorK (fun _ : Fin k => r) :=
  fun x => if ∀ m₁ m₂ : Fin k, x m₁ = x m₂ then 1 else 0

theorem unitTensorK_apply (k r : ℕ) (x : Fin k → Fin r) :
    unitTensorK k r x = if ∀ m₁ m₂ : Fin k, x m₁ = x m₂ then 1 else 0 := by rfl

/-- Order-`k` iterated matrix multiplication tensor `M_n^k ∈ (ℂ^{n²})^{\otimes k}`. -/
@[expose] def iterMatmulTensorK (k n : ℕ) : TensorK (fun _ : Fin k => n * n) :=
  fun x =>
    if ∀ (ℓ : Fin k) (hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k →
      (finProdFinEquiv.symm (x ℓ)).2 = (finProdFinEquiv.symm (x hnext)).1
    then 1 else 0

theorem iterMatmulTensorK_apply (k n : ℕ) (x : Fin k → Fin (n * n)) :
    iterMatmulTensorK k n x =
      if ∀ (ℓ : Fin k) (hnext : Fin k), hnext.1 = (ℓ.1 + 1) % k →
        (finProdFinEquiv.symm (x ℓ)).2 = (finProdFinEquiv.symm (x hnext)).1
      then 1 else 0 := by rfl

/-- Tensor product `S ⊗ w` adjoining a vector `w` on the last mode. -/
@[expose] def tensorWithVecK {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (S : TensorK (fun ℓ : Fin k => dims ℓ.castSucc))
    (w : Fin (dims (Fin.last k)) → ℂ) : TensorK dims :=
  fun x => S (fun ℓ => x ℓ.castSucc) * w (x (Fin.last k))

theorem tensorWithVecK_apply {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (S : TensorK (fun ℓ : Fin k => dims ℓ.castSucc))
    (w : Fin (dims (Fin.last k)) → ℂ) (x : ∀ ℓ : Fin (k + 1), Fin (dims ℓ)) :
    tensorWithVecK S w x = S (fun ℓ => x ℓ.castSucc) * w (x (Fin.last k)) := by rfl

theorem tensorWithVecK_eq {k : ℕ} {dims : Fin (k + 1) → ℕ}
    (S : TensorK (fun ℓ : Fin k => dims ℓ.castSucc))
    (w : Fin (dims (Fin.last k)) → ℂ) :
    tensorWithVecK S w = fun x => S (fun ℓ => x ℓ.castSucc) * w (x (Fin.last k)) := by rfl

theorem isCompact_momentPolytopeOfSetK {k : ℕ} {dims : Fin k → ℕ} {W : Set (TensorK dims)}
    (hclosed : IsClosed W) (hcone : ∀ z : ℂ, z ≠ 0 → ∀ T ∈ W, z • T ∈ W) :
    IsCompact (momentPolytopeOfSetK W) := by
  let S : Set (TensorK dims) := W ∩ {T | normSqK T = 1}
  have hS_closed : IsClosed S :=
    hclosed.inter (isClosed_eq (continuous_normSqK dims) continuous_const)
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun T hT => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro x
    have hsq : ‖T x‖ ^ 2 ≤ 1 := by
      have hle := Finset.single_le_sum (f := fun y => ‖T y‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ x)
      change ‖T x‖ ^ 2 ≤ normSqK T at hle
      rw [hT.2] at hle
      exact hle
    nlinarith [norm_nonneg (T x)]
  have hS_compact : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
  have hcontOn : ContinuousOn (specMomentK (dims := dims)) S := fun T hT =>
    (continuousAt_specMomentK (normSqK_pos_iff.mp (by rw [hT.2]; norm_num))).continuousWithinAt
  have himg : specMomentK '' S = momentPolytopeOfSetK W := by
    ext p
    constructor
    · rintro ⟨T, hT, rfl⟩
      exact ⟨T, hT.1, normSqK_pos_iff.mp (by rw [hT.2]; norm_num), rfl⟩
    · rintro ⟨T, hTW, hne, rfl⟩
      have hpos : 0 < normSqK T := normSqK_pos_iff.mpr hne
      let r : ℝ := (Real.sqrt (normSqK T))⁻¹
      have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
      have hzr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      refine ⟨(r : ℂ) • T, ⟨hcone (r : ℂ) hzr T hTW, ?_⟩, specMomentK_smul hzr T⟩
      change normSqK ((r : ℂ) • T) = 1
      rw [normSqK_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
      dsimp only [r]
      rw [inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
  rw [← himg]
  exact hS_compact.image_of_continuousOn hcontOn

theorem isCompact_momentPolytopeK {k : ℕ} {dims : Fin k → ℕ} (T : TensorK dims) :
    IsCompact (momentPolytopeK T) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hsub : Subsingleton (∀ m : Fin 0, Fin (dims m) → ℝ) :=
      ⟨fun a b => funext fun m => Fin.elim0 m⟩
    exact (Set.Subsingleton.finite (Set.subsingleton_of_subsingleton)).isCompact
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    refine isCompact_momentPolytopeOfSetK isClosed_closure fun z hz S hS => ?_
    have hcont : Continuous (fun R : TensorK dims => z • R) := continuous_const_smul z
    have himg := image_closure_subset_closure_image hcont ⟨S, hS, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    let m₀ : Fin k := ⟨0, hk1⟩
    let Z : Matrix.GeneralLinearGroup (Fin (dims m₀)) ℂ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero
        (z • (1 : Matrix (Fin (dims m₀)) (Fin (dims m₀)) ℂ)) (by
          rw [Matrix.det_smul, Matrix.det_one, mul_one]
          exact pow_ne_zero _ hz)
    refine ⟨fun m => if h : m = m₀ then h ▸ (Z * g m₀) else g m, ?_⟩
    ext x
    unfold glActionK mapK
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun m => _) (Finset.mem_univ m₀),
      ← Finset.mul_prod_erase Finset.univ (fun m => _) (Finset.mem_univ m₀)]
    have hrest : (∏ m ∈ Finset.univ.erase m₀,
        (if h : m = m₀ then h ▸ (Z * g m₀) else g m).1 (x m) (y m)) =
        ∏ m ∈ Finset.univ.erase m₀, (g m).1 (x m) (y m) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have hne : m ≠ m₀ := Finset.ne_of_mem_erase hm
      simp [hne]
    rw [hrest, ← mul_assoc]
    congr 1
    simp only [↓reduceDIte, Matrix.GeneralLinearGroup.coe_mul, Z, Matrix.mul_apply]
    rw [Finset.sum_eq_single (x m₀)]
    · simp
    · intro t _ ht; simp [Ne.symm ht]
    · simp

theorem restrictsToK_subset_closure_glOrbitK {k : ℕ} {dims : Fin k → ℕ}
    {T S : TensorK dims} (h : RestrictsToK T S) : S ∈ closure (glOrbitK T) := by
  rcases h with ⟨As, rfl⟩
  let GLSet : Set (∀ m : Fin k, Matrix (Fin (dims m)) (Fin (dims m)) ℂ) :=
    Set.pi Set.univ fun m => {M : Matrix (Fin (dims m)) (Fin (dims m)) ℂ | IsUnit M.det}
  have hAs_mem : As ∈ closure GLSet := by
    rw [closure_pi_set]
    intro m _
    exact dense_generalLinearGroup (dims m) (As m)
  let f : (∀ m : Fin k, Matrix (Fin (dims m)) (Fin (dims m)) ℂ) → TensorK dims :=
    fun Xs => mapK Xs T
  have hf : Continuous f := by
    change Continuous fun Xs => mapK Xs T
    unfold mapK
    fun_prop
  have himg := image_closure_subset_closure_image hf ⟨As, hAs_mem, rfl⟩
  refine closure_mono ?_ himg
  rintro _ ⟨Xs, hXs, rfl⟩
  exact ⟨fun m => Matrix.GeneralLinearGroup.mkOfDetNeZero (Xs m)
    (isUnit_iff_ne_zero.mp (hXs m (Set.mem_univ m))), rfl⟩

theorem closure_glOrbitK_mono_of_mem {k : ℕ} {dims : Fin k → ℕ} {T S : TensorK dims}
    (hS : S ∈ closure (glOrbitK T)) : closure (glOrbitK S) ⊆ closure (glOrbitK T) := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨g, rfl⟩
  have hcont : Continuous (fun R : TensorK dims => glActionK g R) := by
    unfold glActionK; exact continuous_mapK_tensor _
  have himg := image_closure_subset_closure_image hcont ⟨S, hS, rfl⟩
  refine closure_minimal (fun R hR => ?_) isClosed_closure himg
  rcases hR with ⟨_, ⟨h, rfl⟩, rfl⟩
  exact subset_closure ⟨g * h, glActionK_mul g h T⟩

theorem momentPolytopeK_mono_of_restrictsToK {k : ℕ} {dims : Fin k → ℕ}
    {T S : TensorK dims} (h : RestrictsToK T S) :
    momentPolytopeK S ⊆ momentPolytopeK T := by
  have hcl := closure_glOrbitK_mono_of_mem (restrictsToK_subset_closure_glOrbitK h)
  exact fun _ ⟨R, hR, hRne, hp⟩ => ⟨R, hcl hR, hRne, hp⟩

/-! ### Correspondence with `Tensor3` for `k = 3` -/

/-- Embedding a `d × d × d` 3-tensor as an order-3 `TensorK`. -/
@[expose] def toTensorK3 {d : ℕ} (T : Tensor3 d d d) : TensorK (fun _ : Fin 3 => d) :=
  fun x => T (x 0) (x 1) (x 2)

/-- Extracting a `d × d × d` 3-tensor from an order-3 `TensorK`. -/
@[expose] def fromTensorK3 {d : ℕ} (T : TensorK (fun _ : Fin 3 => d)) : Tensor3 d d d :=
  fun i j k => T (fun | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k)

/-- Converting a point `(p₁, p₂, p₃) ∈ ℝ^d × ℝ^d × ℝ^d` into an order-3 point tuple. -/
@[expose] def toPointK3 {d : ℕ} (p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) :
    ∀ _ : Fin 3, Fin d → ℝ
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2.1
  | ⟨2, _⟩ => p.2.2

theorem fromTensorK3_toTensorK3 {d : ℕ} (T : Tensor3 d d d) :
    fromTensorK3 (toTensorK3 T) = T := by
  ext i j k; rfl

theorem toTensorK3_fromTensorK3 {d : ℕ} (T : TensorK (fun _ : Fin 3 => d)) :
    toTensorK3 (fromTensorK3 T) = T := by
  ext x
  unfold toTensorK3 fromTensorK3
  congr 1
  ext ⟨ℓ, hℓ⟩
  match ℓ, hℓ with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

private def fin3FunEquiv {d : ℕ} : (∀ _ : Fin 3, Fin d) ≃ Fin d × Fin d × Fin d where
  toFun x := (x 0, x 1, x 2)
  invFun p := fun | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
  left_inv _ := funext fun ⟨ℓ, hℓ⟩ => match ℓ, hℓ with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
  right_inv _ := rfl

private theorem normSqK_toTensorK3 {d : ℕ} (T : Tensor3 d d d) :
    normSqK (toTensorK3 T) = normSq3 T := by
  unfold normSqK toTensorK3
  rw [normSq3_eq]
  trans ∑ p : Fin d × Fin d × Fin d, ‖T p.1 p.2.1 p.2.2‖ ^ 2
  · exact Fintype.sum_equiv fin3FunEquiv _ (fun p => ‖T p.1 p.2.1 p.2.2‖ ^ 2) (fun _ => rfl)
  · simp [Fintype.sum_prod_type]

private theorem momentMarginalK_toTensorK3_0 {d : ℕ} (T : Tensor3 d d d) :
    momentMarginalK (toTensorK3 T) 0 = momentMarginal1 T := by
  ext i i'
  simp only [momentMarginalK, momentMarginal1_eq, normSqK_toTensorK3, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, flatteningK, flattening1_apply, toTensorK3]
  congr 1
  let e : ({ℓ : Fin 3 // ℓ ≠ 0} → Fin d) ≃ Fin d × Fin d :=
    { toFun := fun rest => (rest ⟨1, by decide⟩, rest ⟨2, by decide⟩)
      invFun := fun jk ⟨ℓ, hℓ⟩ => match ℓ, hℓ with
        | 1, _ => jk.1
        | 2, _ => jk.2
        | 0, _ => jk.1
      left_inv := fun rest => funext fun ⟨⟨ℓ, hℓ⟩, hne⟩ =>
        match ℓ, hℓ with
        | 0, _ => absurd rfl hne
        | 1, _ => rfl
        | 2, _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  refine Fintype.sum_equiv e _ (fun jk : Fin d × Fin d => star (T i jk.1 jk.2) * T i' jk.1 jk.2)
    fun rest => ?_
  simp [e]

private theorem momentMarginalK_toTensorK3_1 {d : ℕ} (T : Tensor3 d d d) :
    momentMarginalK (toTensorK3 T) 1 = momentMarginal2 T := by
  ext j j'
  simp only [momentMarginalK, momentMarginal2_eq, normSqK_toTensorK3, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, flatteningK, flattening2_apply, toTensorK3]
  congr 1
  let e : ({ℓ : Fin 3 // ℓ ≠ 1} → Fin d) ≃ Fin d × Fin d :=
    { toFun := fun rest => (rest ⟨0, by decide⟩, rest ⟨2, by decide⟩)
      invFun := fun ik ⟨ℓ, hℓ⟩ => match ℓ, hℓ with
        | 0, _ => ik.1
        | 2, _ => ik.2
        | 1, _ => ik.1
      left_inv := fun rest => funext fun ⟨⟨ℓ, hℓ⟩, hne⟩ =>
        match ℓ, hℓ with
        | 0, _ => rfl
        | 1, _ => absurd rfl hne
        | 2, _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  refine Fintype.sum_equiv e _ (fun ik : Fin d × Fin d => star (T ik.1 j ik.2) * T ik.1 j' ik.2)
    fun rest => ?_
  simp [e]

private theorem momentMarginalK_toTensorK3_2 {d : ℕ} (T : Tensor3 d d d) :
    momentMarginalK (toTensorK3 T) 2 = momentMarginal3 T := by
  ext k k'
  simp only [momentMarginalK, momentMarginal3_eq, normSqK_toTensorK3, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, flatteningK, flattening3_apply, toTensorK3]
  congr 1
  let e : ({ℓ : Fin 3 // ℓ ≠ 2} → Fin d) ≃ Fin d × Fin d :=
    { toFun := fun rest => (rest ⟨0, by decide⟩, rest ⟨1, by decide⟩)
      invFun := fun ij ⟨ℓ, hℓ⟩ => match ℓ, hℓ with
        | 0, _ => ij.1
        | 1, _ => ij.2
        | 2, _ => ij.1
      left_inv := fun rest => funext fun ⟨⟨ℓ, hℓ⟩, hne⟩ =>
        match ℓ, hℓ with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => absurd rfl hne
      right_inv := fun ⟨_, _⟩ => rfl }
  refine Fintype.sum_equiv e _ (fun ij : Fin d × Fin d => star (T ij.1 ij.2 k) * T ij.1 ij.2 k')
    fun rest => ?_
  simp [e]

theorem specMomentK_toTensorK3 {d : ℕ} (T : Tensor3 d d d) :
    specMomentK (toTensorK3 T) = toPointK3 (specMoment3 T) := by
  ext ⟨m, hm⟩ t
  match m, hm with
  | 0, _ =>
    exact congr_fun (specHerm_congr (momentMarginalK_isHermitian _ 0)
      (momentMarginal1_isHermitian T) (momentMarginalK_toTensorK3_0 T)) t
  | 1, _ =>
    exact congr_fun (specHerm_congr (momentMarginalK_isHermitian _ 1)
      (momentMarginal2_isHermitian T) (momentMarginalK_toTensorK3_1 T)) t
  | 2, _ =>
    exact congr_fun (specHerm_congr (momentMarginalK_isHermitian _ 2)
      (momentMarginal3_isHermitian T) (momentMarginalK_toTensorK3_2 T)) t

private theorem mapK_toTensorK3 {d : ℕ} (As : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (T : Tensor3 d d d) :
    mapK As (toTensorK3 T) = toTensorK3 (map3 (As 0) (As 1) (As 2) T) := by
  ext x
  unfold mapK toTensorK3
  rw [map3_apply]
  let x' : Fin 3 → Fin d := x
  trans ∑ p : Fin d × Fin d × Fin d,
      (As 0 (x' 0) p.1 * As 1 (x' 1) p.2.1 * As 2 (x' 2) p.2.2) * T p.1 p.2.1 p.2.2
  · exact Fintype.sum_equiv fin3FunEquiv _ (fun p =>
      (As 0 (x' 0) p.1 * As 1 (x' 1) p.2.1 * As 2 (x' 2) p.2.2) * T p.1 p.2.1 p.2.2)
      (fun y => by simp [fin3FunEquiv, Fin.prod_univ_three, mul_assoc]; rfl)
  · simp [Fintype.sum_prod_type, x']

theorem toPointK3_mem_momentPolytopeK_iff {d : ℕ} (T : Tensor3 d d d)
    (p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) :
    toPointK3 p ∈ momentPolytopeK (toTensorK3 T) ↔ p ∈ momentPolytope3 T := by
  have hcont_to : Continuous (toTensorK3 (d := d)) := by unfold toTensorK3; fun_prop
  have hcont_from : Continuous (fromTensorK3 (d := d)) := by unfold fromTensorK3; fun_prop
  have hcl : closure (glOrbitK (toTensorK3 T)) =
      toTensorK3 '' closure (glOrbit3 T) := by
    refine Set.Subset.antisymm ?_ ?_
    · refine closure_minimal ?_ (by
        have heq : (toTensorK3 '' closure (glOrbit3 T) : Set (TensorK (fun _ : Fin 3 => d))) =
            fromTensorK3 ⁻¹' closure (glOrbit3 T) := by
          ext S
          constructor
          · rintro ⟨R, hR, rfl⟩; rw [Set.mem_preimage, fromTensorK3_toTensorK3]; exact hR
          · intro hS; exact ⟨fromTensorK3 S, hS, toTensorK3_fromTensorK3 S⟩
        rw [heq]
        exact isClosed_closure.preimage hcont_from)
      rintro _ ⟨g, rfl⟩
      exact ⟨glAction3 (g 0, g 1, g 2) T, subset_closure ⟨(g 0, g 1, g 2), rfl⟩,
        (mapK_toTensorK3 (fun m => (g m).1) T).symm⟩
    · rintro _ ⟨S, hS, rfl⟩
      have himg := image_closure_subset_closure_image hcont_to ⟨S, hS, rfl⟩
      refine closure_mono ?_ himg
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      let g' : GLK (fun _ : Fin 3 => d) := fun | ⟨0, _⟩ => g.1 | ⟨1, _⟩ => g.2.1 | ⟨2, _⟩ => g.2.2
      refine ⟨g', ?_⟩
      dsimp only
      unfold glActionK
      rw [mapK_toTensorK3]
      rfl
  constructor
  · rintro ⟨S, hS_mem, hS_ne, hsp⟩
    rw [hcl] at hS_mem
    rcases hS_mem with ⟨R, hR_mem, rfl⟩
    have hR_ne : R ≠ 0 := fun h0 => hS_ne (by subst h0; ext x; rfl)
    refine ⟨R, hR_mem, hR_ne, ?_⟩
    rw [specMomentK_toTensorK3] at hsp
    ext i
    · exact congr_fun (congrArg (fun f => f 0) hsp) i
    · exact congr_fun (congrArg (fun f => f 1) hsp) i
    · exact congr_fun (congrArg (fun f => f 2) hsp) i
  · rintro ⟨R, hR_mem, hR_ne, rfl⟩
    refine ⟨toTensorK3 R, hcl ▸ ⟨R, hR_mem, rfl⟩, ?_, specMomentK_toTensorK3 R⟩
    intro h0
    apply hR_ne
    rw [← fromTensorK3_toTensorK3 R, h0]
    ext i j k; rfl

theorem toTensorK3_unitTensor3 (c : ℕ) :
    toTensorK3 (unitTensor3 c) = unitTensorK 3 c := by
  ext x
  simp only [toTensorK3, unitTensor3_apply, unitTensorK]
  congr 1
  exact propext
    ⟨fun ⟨h1, h2⟩ m₁ m₂ => by
      fin_cases m₁ <;> fin_cases m₂ <;> simp_all,
     fun h => ⟨h 0 1, h 1 2⟩⟩

theorem toTensorK3_matmulTensorSq (n : ℕ) :
    toTensorK3 (matmulTensorSq n) = iterMatmulTensorK 3 n := by
  ext x
  simp only [toTensorK3, matmulTensorSq_eq, matmulTensor3_apply, iterMatmulTensorK]
  congr 1
  exact propext
    ⟨fun ⟨h0, h1, h2⟩ ℓ hnext hn => by
      fin_cases ℓ <;> fin_cases hnext <;> simp at hn <;> simp_all,
     fun h => ⟨h 0 1 rfl, h 1 2 rfl, h 2 0 rfl⟩⟩

end Papers.arxiv_2503_22633
