module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Daniela Cojocaru, Renaud
   Vilmart, "The decohered ZX-calculus", arXiv:2508.04296, https://arxiv.org/abs/2508.04296.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04296.MixedStates

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Purification of Completely Positive Maps

Formalization of Proposition 1 (`prop:cpmstruct`, `main.tex:104-109`) of Titouan Carette,
Daniela Cojocaru, and Renaud Vilmart, *"The decohered ZX-calculus"* (`arXiv:2508.04296`).

## Main definitions

- `choiMatrix`: The Choi matrix `J(f) = (f ⊗ id_n)(∑_{x,y} E_{x,y} ⊗ E_{x,y})` of a linear map.

## Main results

- `cpMap_exists_purification` (`prop:cpmstruct`, `main.tex:104-105`): Every CP map `f : n → m`
  equals `(d_k ⊗ id_m) ∘ pureMap A` for some `k` and `A ∈ M_{2^{k+m} × 2^n}(ℂ)`.
- `purification_eq_iff_exists_isometry` (`prop:cpmstruct`, `main.tex:105-107`): For `k ≤ l`,
  purifications are unique up to an isometry `V ∈ M_{2^l × 2^k}(ℂ)` (`Vᴴ * V = 1`).
- `cpMap_isCPTP_iff_purification_isometry` (`main.tex:109`): A CP map is CPTP iff its
  purification is an isometry.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix ComplexOrder NNReal

/-! ### Choi matrix -/

/-- The unnormalized maximally entangled (Choi) matrix `∑_{x,y} E_{x,y} ⊗ E_{x,y}`. -/
private def choiBasisMat (n : ℕ) : Matrix (QubitBasis (n + n)) (QubitBasis (n + n)) ℂ :=
  Matrix.of fun u v ↦
    if (splitBasis n n u).1 = (splitBasis n n u).2 ∧
       (splitBasis n n v).1 = (splitBasis n n v).2 then 1 else 0

private theorem choiBasisMat_posSemidef (n : ℕ) : (choiBasisMat n).PosSemidef := by
  let ψ : Matrix (QubitBasis (n + n)) (Fin 1) ℂ :=
    Matrix.of fun u _ ↦ if (splitBasis n n u).1 = (splitBasis n n u).2 then 1 else 0
  have hEq : choiBasisMat n = ψ * ψᴴ := by
    ext u v
    simp only [choiBasisMat, ψ, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_unique]
    split_ifs <;> simp_all
  rw [hEq]
  exact Matrix.posSemidef_self_mul_conjTranspose ψ

/-- The Choi matrix `J(f) = (f ⊗ id_n)(choiBasisMat n)` of a linear map `f : n → m`. -/
def choiMatrix {n m : ℕ} (f : QubitLinMap n m) :
    Matrix (QubitBasis (m + n)) (QubitBasis (m + n)) ℂ :=
  tensorLinMap f (LinearMap.id : QubitLinMap n n) (choiBasisMat n)

theorem choiMatrix_apply {n m : ℕ} (f : QubitLinMap n m)
    (y₁ y₂ : QubitBasis m) (x₁ x₂ : QubitBasis n) :
    choiMatrix f ((splitBasis m n).symm (y₁, x₁)) ((splitBasis m n).symm (y₂, x₂)) =
      f (Matrix.single x₁ x₂ 1) y₁ y₂ := by
  unfold choiMatrix
  rw [tensorLinMap_id_right_apply]
  have hmat :
      (Matrix.of fun a b ↦
        choiBasisMat n ((splitBasis n n).symm (a, x₁)) ((splitBasis n n).symm (b, x₂))) =
      Matrix.single x₁ x₂ (1 : ℂ) := by
    ext a b
    simp [choiBasisMat, Matrix.single_apply, eq_comm]
  rw [hmat]

theorem choiMatrix_posSemidef {n m : ℕ} (f : CPMap n m) :
    (choiMatrix f.toLinearMap).PosSemidef :=
  ((isPositiveMap_iff _).mp ((isCompletelyPositive_iff _).mp f.isCP n))
    (choiBasisMat n) (choiBasisMat_posSemidef n)

/-- Two linear maps are equal iff they have the same Choi matrix. -/
theorem choiMatrix_injective {n m : ℕ} {f g : QubitLinMap n m}
    (h : choiMatrix f = choiMatrix g) : f = g := by
  ext ρ y₁ y₂
  rw [matrix_eq_sum_single ρ]
  simp only [map_sum, LinearMap.map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
  have hxy := congr_arg
    (fun M : Matrix (QubitBasis (m + n)) (QubitBasis (m + n)) ℂ ↦
      M ((splitBasis m n).symm (y₁, x₁)) ((splitBasis m n).symm (y₂, x₂))) h
  rw [choiMatrix_apply, choiMatrix_apply] at hxy
  rw [hxy]

/-! ### Conjugated reshaping and Gram-matrix isometry extension -/

/-- Reshape a purification matrix `A ∈ M_{2^{k+m} × 2^n}(ℂ)` into `M_{2^k × 2^{m+n}}(ℂ)`
(entrywise conjugated) so that `(reshapePurif A)ᴴ * reshapePurif A` equals the Choi matrix. -/
private def reshapePurif {k m n : ℕ} (A : Matrix (QubitBasis (k + m)) (QubitBasis n) ℂ) :
    Matrix (QubitBasis k) (QubitBasis (m + n)) ℂ :=
  Matrix.of fun a p ↦
    star (A ((splitBasis k m).symm (a, (splitBasis m n p).1)) (splitBasis m n p).2)

private theorem choiMatrix_partialTrace_pureMap {k m n : ℕ}
    (A : Matrix (QubitBasis (k + m)) (QubitBasis n) ℂ) :
    choiMatrix ((partialTraceCP k m).comp (pureMap A)).toLinearMap =
      (reshapePurif A)ᴴ * (reshapePurif A) := by
  ext u v
  have hu : u = (splitBasis m n).symm ((splitBasis m n u).1, (splitBasis m n u).2) := by simp
  have hv : v = (splitBasis m n).symm ((splitBasis m n v).1, (splitBasis m n v).2) := by simp
  conv_lhs => rw [hu, hv]
  rw [choiMatrix_apply]
  simp only [CPMap.comp_apply, partialTraceCP_apply, pureMap_apply,
    Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, reshapePurif,
    Matrix.of_apply, star_star]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (splitBasis m n v).2]
  · rw [Finset.sum_eq_single (splitBasis m n u).2]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · intro x _ hx
    rw [Finset.sum_eq_zero]
    · simp
    · intro y _; simp [Ne.symm hx]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- Proposition 1 (existence of purification, `prop:cpmstruct`, `main.tex:104-105`):
Every CP map `f : n → m` is of the form `(d_k ⊗ id_m) ∘ pureMap A`. -/
theorem cpMap_exists_purification {n m : ℕ} (f : CPMap n m) :
    ∃ (k : ℕ) (A : Matrix (QubitBasis (k + m)) (QubitBasis n) ℂ),
      f = (partialTraceCP k m).comp (pureMap A) := by
  have hchoi := choiMatrix_posSemidef f
  obtain ⟨M, hM⟩ := (posSemidef_iff_exists_mul_conjTranspose (choiMatrix f.toLinearMap)).mp hchoi
  let A : Matrix (QubitBasis ((m + n) + m)) (QubitBasis n) ℂ :=
    Matrix.of fun u x ↦
      M ((splitBasis m n).symm ((splitBasis (m + n) m u).2, x)) (splitBasis (m + n) m u).1
  refine ⟨m + n, A, ?_⟩
  apply CPMap.ext
  apply choiMatrix_injective
  rw [choiMatrix_partialTrace_pureMap]
  have hresh : reshapePurif A = Mᴴ := by
    ext a p
    simp [reshapePurif, A, Matrix.conjTranspose_apply]
  rw [hresh, Matrix.conjTranspose_conjTranspose, hM]

/-- Gram-matrix uniqueness lemma: for complex matrices `X : p × q` and `Y : p' × q` with
`card p ≤ card p'` and `Xᴴ * X = Yᴴ * Y`, there exists an isometry `V : p' × p` (`Vᴴ * V = 1`)
such that `V * X = Y`. -/
private theorem exists_isometry_mul_eq_of_gram_eq
    {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Finite κ] [DecidableEq ι₁]
    (hcard : Fintype.card ι₁ ≤ Fintype.card ι₂)
    (X : Matrix ι₁ κ ℂ) (Y : Matrix ι₂ κ ℂ) (hgram : Xᴴ * X = Yᴴ * Y) :
    ∃ V : Matrix ι₂ ι₁ ℂ, Vᴴ * V = 1 ∧ V * X = Y := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  let E₁ := EuclideanSpace ℂ ι₁
  let E₂ := EuclideanSpace ℂ ι₂
  let L₁ : (κ → ℂ) →ₗ[ℂ] E₁ :=
    { toFun := fun v ↦ WithLp.toLp 2 (X *ᵥ v)
      map_add' := fun u v ↦ by
        ext i
        change (X *ᵥ (u + v)) i = (X *ᵥ u) i + (X *ᵥ v) i
        simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by
        ext i
        change (X *ᵥ (c • v)) i = c * (X *ᵥ v) i
        simp [Matrix.mulVec_smul] }
  let L₂ : (κ → ℂ) →ₗ[ℂ] E₂ :=
    { toFun := fun v ↦ WithLp.toLp 2 (Y *ᵥ v)
      map_add' := fun u v ↦ by
        ext i
        change (Y *ᵥ (u + v)) i = (Y *ᵥ u) i + (Y *ᵥ v) i
        simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by
        ext i
        change (Y *ᵥ (c • v)) i = c * (Y *ᵥ v) i
        simp [Matrix.mulVec_smul] }
  have hinner : ∀ u v : κ → ℂ, @inner ℂ E₁ _ (L₁ u) (L₁ v) = @inner ℂ E₂ _ (L₂ u) (L₂ v) := by
    intro u v
    have h1 : @inner ℂ E₁ _ (L₁ u) (L₁ v) = star u ⬝ᵥ ((Xᴴ * X) *ᵥ v) := by
      rw [PiLp.inner_apply]
      simp only [L₁, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, RCLike.inner_apply,
        dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def, map_sum, map_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ b : κ, ∑ a : κ, ∑ i : ι₁,
          X i b * v b * ((starRingEnd ℂ) (X i a) * (starRingEnd ℂ) (u a))
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    have h2 : @inner ℂ E₂ _ (L₂ u) (L₂ v) = star u ⬝ᵥ ((Yᴴ * Y) *ᵥ v) := by
      rw [PiLp.inner_apply]
      simp only [L₂, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, RCLike.inner_apply,
        dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def, map_sum, map_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ b : κ, ∑ a : κ, ∑ i : ι₂,
          Y i b * v b * ((starRingEnd ℂ) (Y i a) * (starRingEnd ℂ) (u a))
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    rw [h1, h2, hgram]
  have hker : ∀ u v : κ → ℂ, L₁ u = L₁ v → L₂ u = L₂ v := by
    intro u v huv
    have hzero : L₁ (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h0 : @inner ℂ E₂ _ (L₂ (u - v)) (L₂ (u - v)) = 0 := by
      rw [← hinner, hzero, inner_zero_left]
    have hsub : L₂ (u - v) = 0 := inner_self_eq_zero.mp h0
    exact sub_eq_zero.mp (by rwa [← map_sub])
  let W₁ : Submodule ℂ E₁ := LinearMap.range L₁
  let W₂ : Submodule ℂ E₂ := LinearMap.range L₂
  let φ_fun : W₁ → E₂ := fun w ↦ L₂ (Classical.choose w.prop)
  have hφ_spec : ∀ u : κ → ℂ, φ_fun ⟨L₁ u, ⟨u, rfl⟩⟩ = L₂ u := by
    intro u
    exact hker _ u (Classical.choose_spec (⟨u, rfl⟩ : L₁ u ∈ W₁))
  let φ_lin : W₁ →ₗ[ℂ] E₂ :=
    { toFun := φ_fun
      map_add' := fun w₁ w₂ ↦ by
        rcases w₁ with ⟨x₁, u, rfl⟩
        rcases w₂ with ⟨x₂, v, rfl⟩
        have hsum : (⟨L₁ u, ⟨u, rfl⟩⟩ : W₁) + ⟨L₁ v, ⟨v, rfl⟩⟩ = ⟨L₁ (u + v), ⟨u + v, rfl⟩⟩ := by
          ext i; simp [map_add]
        rw [hsum, hφ_spec, hφ_spec, hφ_spec, map_add]
      map_smul' := fun c w ↦ by
        rcases w with ⟨x, u, rfl⟩
        have hsm : c • (⟨L₁ u, ⟨u, rfl⟩⟩ : W₁) = ⟨L₁ (c • u), ⟨c • u, rfl⟩⟩ := by
          ext i; simp [map_smul]
        rw [hsm, hφ_spec, hφ_spec, map_smul, RingHom.id_apply] }
  let φ : W₁ →ₗᵢ[ℂ] E₂ :=
    { toLinearMap := φ_lin
      norm_map' := fun w ↦ by
        rcases w with ⟨x, u, rfl⟩
        change ‖φ_fun ⟨L₁ u, ⟨u, rfl⟩⟩‖ = ‖L₁ u‖
        rw [hφ_spec]
        have hsq : ‖L₂ u‖ ^ 2 = ‖L₁ u‖ ^ 2 := by
          have hi := congr_arg RCLike.re (hinner u u)
          simpa only [inner_self_eq_norm_sq] using hi.symm
        nlinarith [norm_nonneg (L₁ u), norm_nonneg (L₂ u)] }
  have hrange : LinearMap.range φ.toLinearMap = W₂ := by
    ext z
    constructor
    · rintro ⟨⟨_, u, rfl⟩, rfl⟩
      exact ⟨u, (hφ_spec u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨⟨L₁ u, ⟨u, rfl⟩⟩, hφ_spec u⟩
  have hdim_W : Module.finrank ℂ W₁ = Module.finrank ℂ W₂ := by
    rw [← hrange, LinearMap.finrank_range_of_inj φ.injective]
  have hdim_orth : Module.finrank ℂ (W₁ᗮ : Submodule ℂ E₁) ≤
      Module.finrank ℂ (W₂ᗮ : Submodule ℂ E₂) := by
    have h1 := Submodule.finrank_add_finrank_orthogonal W₁
    have h2 := Submodule.finrank_add_finrank_orthogonal W₂
    rw [finrank_euclideanSpace] at h1 h2
    omega
  let b₁ := stdOrthonormalBasis ℂ (W₁ᗮ : Submodule ℂ E₁)
  let b₂ := stdOrthonormalBasis ℂ (W₂ᗮ : Submodule ℂ E₂)
  let emb : Fin (Module.finrank ℂ (W₁ᗮ : Submodule ℂ E₁)) →
      Fin (Module.finrank ℂ (W₂ᗮ : Submodule ℂ E₂)) :=
    Fin.castLE hdim_orth
  let ψ_orth : (W₁ᗮ : Submodule ℂ E₁) →ₗ[ℂ] E₂ :=
    b₁.toBasis.constr ℂ fun i ↦ (b₂ (emb i) : E₂)
  have hψ_basis : ∀ i, ψ_orth (b₁ i) = (b₂ (emb i) : E₂) := fun i ↦ by
    change (b₁.toBasis.constr ℂ fun k ↦ (b₂ (emb k) : E₂)) (b₁.toBasis i) = _
    exact b₁.toBasis.constr_basis ℂ (fun k ↦ (b₂ (emb k) : E₂)) i
  let T : E₁ →ₗ[ℂ] E₂ :=
    φ.toLinearMap.comp (W₁.orthogonalProjectionOnto : E₁ →ₗ[ℂ] W₁) +
    ψ_orth.comp (W₁ᗮ.orthogonalProjectionOnto : E₁ →ₗ[ℂ] W₁ᗮ)
  have hψ_inner : ∀ x y : W₁ᗮ, @inner ℂ E₂ _ (ψ_orth x) (ψ_orth y) = @inner ℂ W₁ᗮ _ x y := by
    intro x y
    have hx : x = ∑ i, (@inner ℂ _ _ (b₁ i) x) • b₁ i := (b₁.sum_repr' x).symm
    have hy : y = ∑ j, (@inner ℂ _ _ (b₁ j) y) • b₁ j := (b₁.sum_repr' y).symm
    conv_lhs => rw [hx, hy]
    simp only [map_sum, map_smul, hψ_basis, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    have horth : ∀ i j, @inner ℂ E₂ _ (b₂ (emb i) : E₂) (b₂ (emb j) : E₂) =
        if i = j then 1 else 0 := by
      intro i j
      have hb2 := orthonormal_iff_ite.mp b₂.orthonormal (emb i) (emb j)
      simpa [Submodule.coe_inner, emb, Fin.castLE_inj] using hb2
    simp_rw [horth]
    conv_rhs => rw [hx, hy]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    have horth1 : ∀ i j, @inner ℂ W₁ᗮ _ (b₁ i) (b₁ j) = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp b₁.orthonormal
    simp_rw [horth1]
  have hψ_mem : ∀ x : W₁ᗮ, ψ_orth x ∈ W₂ᗮ := by
    intro x
    rw [← b₁.sum_repr' x]
    simp only [map_sum, map_smul, hψ_basis]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₂ (emb i)).prop
  have hφ_mem : ∀ w : W₁, φ w ∈ W₂ := by
    intro w
    rw [← hrange]
    exact ⟨w, rfl⟩
  have hT_isom : ∀ x : E₁, ‖T x‖ = ‖x‖ := by
    intro x
    let w : W₁ := W₁.orthogonalProjectionOnto x
    let z : W₁ᗮ := W₁ᗮ.orthogonalProjectionOnto x
    have hx : (w : E₁) + (z : E₁) = x := Submodule.starProjection_add_starProjection_orthogonal x
    have horth_out : @inner ℂ E₂ _ (φ w) (ψ_orth z) = 0 :=
      (Submodule.mem_orthogonal W₂ (ψ_orth z)).mp (hψ_mem z) (φ w) (hφ_mem w)
    have horth_in : @inner ℂ E₁ _ (w : E₁) (z : E₁) = 0 :=
      (Submodule.mem_orthogonal W₁ (z : E₁)).mp z.prop (w : E₁) w.prop
    have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : ‖T x‖ ^ 2 = ‖φ w‖ ^ 2 + ‖ψ_orth z‖ ^ 2 := by
        have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (φ w) (ψ_orth z) horth_out
        simpa [T, w, z, sq] using hpy
      have h2 : ‖x‖ ^ 2 = ‖(w : E₁)‖ ^ 2 + ‖(z : E₁)‖ ^ 2 := by
        have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (w : E₁) (z : E₁) horth_in
        rw [hx] at hpy
        simpa [sq] using hpy
      have hψ_norm : ‖ψ_orth z‖ ^ 2 = ‖(z : E₁)‖ ^ 2 := by
        have hre := congr_arg RCLike.re (hψ_inner z z)
        have hL : RCLike.re (@inner ℂ E₂ _ (ψ_orth z) (ψ_orth z)) = ‖ψ_orth z‖ ^ 2 :=
          inner_self_eq_norm_sq (ψ_orth z)
        have hR : RCLike.re (@inner ℂ W₁ᗮ _ z z) = ‖(z : E₁)‖ ^ 2 := by
          rw [inner_self_eq_norm_sq]
          rfl
        rw [← hL, ← hR, hre]
      rw [h1, h2, φ.norm_map, hψ_norm]
      rfl
    nlinarith [norm_nonneg (T x), norm_nonneg x]
  let Tli : E₁ →ₗᵢ[ℂ] E₂ :=
    { toLinearMap := T
      norm_map' := hT_isom }
  let V : Matrix ι₂ ι₁ ℂ := Matrix.toEuclideanLin.symm Tli.toLinearMap
  refine ⟨V, Cslib.Quantum.matrix_isometry Tli, ?_⟩
  ext i j
  have hL : T (L₁ (Pi.single j 1)) = L₂ (Pi.single j 1) := by
    have hmem : L₁ (Pi.single j 1) ∈ W₁ := ⟨Pi.single j 1, rfl⟩
    have hp1 : W₁.orthogonalProjectionOnto (L₁ (Pi.single j 1)) = ⟨L₁ (Pi.single j 1), hmem⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨L₁ (Pi.single j 1), hmem⟩
    have hp2 : W₁ᗮ.orthogonalProjectionOnto (L₁ (Pi.single j 1)) = 0 :=
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hmem
    change φ (W₁.orthogonalProjectionOnto (L₁ (Pi.single j 1))) +
        ψ_orth (W₁ᗮ.orthogonalProjectionOnto (L₁ (Pi.single j 1))) = L₂ (Pi.single j 1)
    rw [hp1, hp2, map_zero, add_zero]
    exact hφ_spec (Pi.single j 1)
  have hTV : Matrix.toEuclideanLin V (L₁ (Pi.single j 1)) = L₂ (Pi.single j 1) := by
    have hV : Matrix.toEuclideanLin V = T := by simp [V, Tli]
    rw [hV, hL]
  have hi := congr_arg (fun v : E₂ ↦ v.ofLp i) hTV
  simpa [L₁, L₂, Matrix.mulVec_single, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.col_apply] using hi

/-- Proposition 1 (uniqueness of purifications up to isometries, `prop:cpmstruct`,
`main.tex:105-107`): For `k ≤ l`, two purifications `A ∈ M_{2^{k+m} × 2^n}(ℂ)` and
`B ∈ M_{2^{l+m} × 2^n}(ℂ)` define the same CP map iff `B = (V ⊗ I_m) * A` for an isometry
`V ∈ M_{2^l × 2^k}(ℂ)` (`Vᴴ * V = 1`). -/
theorem purification_eq_iff_exists_isometry {k l n m : ℕ} (hkl : k ≤ l)
    (A : Matrix (QubitBasis (k + m)) (QubitBasis n) ℂ)
    (B : Matrix (QubitBasis (l + m)) (QubitBasis n) ℂ) :
    (partialTraceCP k m).comp (pureMap A) = (partialTraceCP l m).comp (pureMap B) ↔
      ∃ V : Matrix (QubitBasis l) (QubitBasis k) ℂ,
        Vᴴ * V = 1 ∧ tensorMat V (1 : Matrix (QubitBasis m) (QubitBasis m) ℂ) * A = B := by
  constructor
  · intro h
    have hchoi : (reshapePurif A)ᴴ * reshapePurif A = (reshapePurif B)ᴴ * reshapePurif B := by
      rw [← choiMatrix_partialTrace_pureMap, ← choiMatrix_partialTrace_pureMap]
      exact congr_arg (fun f : CPMap n m ↦ choiMatrix f.toLinearMap) h
    have hcard : Fintype.card (QubitBasis k) ≤ Fintype.card (QubitBasis l) := by
      simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) hkl
    obtain ⟨W, hW, hWA⟩ :=
      exists_isometry_mul_eq_of_gram_eq hcard (reshapePurif A) (reshapePurif B) hchoi
    let V : Matrix (QubitBasis l) (QubitBasis k) ℂ := W.map star
    have hV : Vᴴ * V = 1 := by
      ext a b
      have hWab := congr_arg (fun M : Matrix (QubitBasis k) (QubitBasis k) ℂ ↦ star (M a b)) hW
      simpa only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_sum,
        star_mul', star_star, Matrix.one_apply, apply_ite star, star_one, star_zero, mul_comm] using
        hWab
    refine ⟨V, hV, ?_⟩
    ext u x
    have hu : u = (splitBasis l m).symm ((splitBasis l m u).1, (splitBasis l m u).2) := by simp
    conv_lhs => rw [hu]
    conv_rhs => rw [hu]
    rw [Matrix.mul_apply]
    rw [← (splitBasis k m).symm.sum_comp (fun w ↦
      tensorMat V (1 : Matrix (QubitBasis m) (QubitBasis m) ℂ)
        ((splitBasis l m).symm ((splitBasis l m u).1, (splitBasis l m u).2)) w * A w x)]
    rw [Fintype.sum_prod_type]
    have hcol : ∀ a : QubitBasis k,
        ∑ y : QubitBasis m,
          tensorMat V (1 : Matrix (QubitBasis m) (QubitBasis m) ℂ)
            ((splitBasis l m).symm ((splitBasis l m u).1, (splitBasis l m u).2))
            ((splitBasis k m).symm (a, y)) *
          A ((splitBasis k m).symm (a, y)) x =
        V (splitBasis l m u).1 a *
          A ((splitBasis k m).symm (a, (splitBasis l m u).2)) x := by
      intro a
      rw [Finset.sum_eq_single (splitBasis l m u).2]
      · rw [tensorMat_apply_symm, Matrix.one_apply_eq, mul_one]
      · intro y _ hy
        rw [tensorMat_apply_symm, Matrix.one_apply_ne (Ne.symm hy), mul_zero, zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    simp_rw [hcol]
    have hEntry := congr_arg (fun M : Matrix (QubitBasis l) (QubitBasis (m + n)) ℂ ↦
      star (M (splitBasis l m u).1 ((splitBasis m n).symm ((splitBasis l m u).2, x)))) hWA
    simpa only [V, Matrix.mul_apply, Matrix.map_apply, reshapePurif, Matrix.of_apply,
      Equiv.apply_symm_apply, star_sum, star_mul, star_star, mul_comm] using hEntry
  · rintro ⟨V, hV, rfl⟩
    apply CPMap.ext
    apply choiMatrix_injective
    rw [choiMatrix_partialTrace_pureMap, choiMatrix_partialTrace_pureMap]
    let W : Matrix (QubitBasis l) (QubitBasis k) ℂ := V.map star
    have hW : Wᴴ * W = 1 := by
      ext a b
      have hVab := congr_arg (fun M : Matrix (QubitBasis k) (QubitBasis k) ℂ ↦ star (M a b)) hV
      simpa only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_sum,
        star_mul', star_star, Matrix.one_apply, apply_ite star, star_one, star_zero, mul_comm] using
        hVab
    have hresh : reshapePurif (tensorMat V (1 : Matrix (QubitBasis m) (QubitBasis m) ℂ) * A) =
        W * reshapePurif A := by
      ext b p
      simp only [reshapePurif, W, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, star_sum,
        star_mul]
      have hsum := Equiv.sum_comp (M := ℂ) (splitBasis k m).symm (fun w ↦
        star (A w (splitBasis m n p).2) *
          star (tensorMat V (1 : Matrix (QubitBasis m) (QubitBasis m) ℂ)
            ((splitBasis l m).symm (b, (splitBasis m n p).1)) w))
      rw [← hsum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single (splitBasis m n p).1]
      · rw [tensorMat_apply_symm, Matrix.one_apply_eq, mul_one, mul_comm]
      · intro y _ hy
        rw [tensorMat_apply_symm, Matrix.one_apply_ne (Ne.symm hy), mul_zero, star_zero, mul_zero]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [hresh, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW,
      Matrix.one_mul]

/-- A purified CP map is CPTP iff its purification matrix is an isometry (`main.tex:109`). -/
theorem cpMap_isCPTP_iff_purification_isometry {k n m : ℕ}
    (A : Matrix (QubitBasis (k + m)) (QubitBasis n) ℂ) :
    IsCPTP ((partialTraceCP k m).comp (pureMap A)).toLinearMap ↔ Aᴴ * A = 1 := by
  have htr : ∀ ρ, ((partialTraceCP k m).comp (pureMap A) ρ).trace = (pureMap A ρ).trace := by
    intro ρ
    simp only [CPMap.comp_apply, Matrix.trace, Matrix.diag_apply, partialTraceCP_apply]
    rw [Finset.sum_comm]
    rw [← Fintype.sum_prod_type (fun p : QubitBasis k × QubitBasis m ↦
      (pureMap A ρ) ((splitBasis k m).symm p) ((splitBasis k m).symm p))]
    exact (splitBasis k m).symm.sum_comp (fun u ↦ (pureMap A ρ) u u)
  rw [isCPTP_iff, isTracePreserving_iff]
  constructor
  · intro ⟨_, htp⟩
    exact (pureMap_isCPTP_iff_isometry A).mp
      ((isCPTP_iff _).mpr ⟨(pureMap A).isCP, (isTracePreserving_iff _).mpr fun ρ ↦ by
        rw [← htr, htp]⟩)
  · intro hA
    refine ⟨((partialTraceCP k m).comp (pureMap A)).isCP, fun ρ ↦ ?_⟩
    rw [htr]
    exact (isTracePreserving_iff _).mp
      ((isCPTP_iff _).mp ((pureMap_isCPTP_iff_isometry A).mpr hA)).2 ρ

end Papers.arxiv_2508_04296
