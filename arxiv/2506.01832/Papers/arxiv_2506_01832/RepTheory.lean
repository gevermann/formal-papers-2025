module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.RepresentationTheory.Compact.DegreeSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Representation theory, Fourier analysis on finite groups, and unitary averaging bounds

This module formalizes Section 3 and the representation-theoretic foundation of Section 4 of
Chin Ho Lee and Emanuele Viola, *Pseudorandom bits for non-commutative programs*
(`arXiv:2506.01832`):

* `frobeniusNormSq`, `frobeniusNormSq_le_card_mul_opNorm_sq` (`fact:operator-norm-bounds-frobenius`,
  via `TauCeti.Analysis.Matrix.L2OpNorm`), and `counterexample_frobenius_ne_sum_eigenvalues`
  (noting that `‖M‖_F² = ∑ |λᵢ|²` holds for normal matrices but fails for non-normal matrices).
* `sum_irrep_dim_sq_eq_card` (`eq:sum-d-square`, via `TauCeti.sum_sq_dim_irrepClass_eq_natCard`),
  `groupFourierTransform`, `parseval_group`, and `claim_closeness` (`claim:closeness`).
* `counterexample_claim_avg_norm`: for every `θ ∈ (0, π]`, the unitary `1 × 1` matrix
  `M = diag(e^{i θ})` satisfies `‖(1/2) • (I + M)‖ = cos(θ / 2) > 1 - θ² / 8`, disproving the
  literal constant `1 / 8` in Claim `claim:avg-norm` for `e^{i θ_j}`.
* `opNorm_one_add_unitary_div_two_le_cos` and `opNorm_one_add_unitary_div_two_le_repaired`:
  the sharp bound `‖(1/2) • (I + M)‖ ≤ cos(θ / 2) ≤ 1 - θ² / 16` for eigenvalues `e^{i θ_j}`.
* `opNorm_convex_unitarySeparated_le` and `opNorm_one_add_unitarySeparated_div_two_le`:
  for `M ∈ 𝒰_θ(d)` (eigenvalues `e^{2πi φ_j}` with `|φ_j| ≥ θ`), `‖(1/2) • (I + M)‖ ≤ 1 - 2 θ²
  ≤ 1 - θ² / 8`, confirming Claim `claim:bounded-bias` verbatim.
* `IsMixing.isThetaMixing_inv_card` and `claim_irreps_mixing` (`claim:irreps-mixing`).
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace Cslib.Probability.PMF

/-! ### Frobenius norm, operator norm, and unitary matrices -/

/-- Squared Frobenius norm `‖A‖_F² = ∑_{i, j} ‖A i j‖²` of a complex matrix. -/
@[expose] noncomputable def frobeniusNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2

/-- Fact `fact:operator-norm-bounds-frobenius`: for every `d × d` matrix `A`,
`‖A‖_F² ≤ d · ‖A‖_op²`. -/
theorem frobeniusNormSq_le_card_mul_opNorm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobeniusNormSq A ≤ (d : ℝ) * ‖A‖ ^ 2 := by
  simpa [frobeniusNormSq] using Matrix.sum_sum_norm_sq_le_card_mul_l2_opNorm_sq A

/-- Counterexample showing that the intermediate identity `‖M‖_F² = ∑ |λᵢ|²` printed in the proof
of Fact `fact:operator-norm-bounds-frobenius` fails for non-normal matrices: `M = [[0, 1], [0, 0]]`
has `‖M‖_F² = 1`, while its only eigenvalue is `0`. -/
theorem counterexample_frobenius_ne_sum_eigenvalues :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      frobeniusNormSq M = 1 ∧
        ∀ (lam : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → M *ᵥ v = lam • v → lam = 0 := by
  refine ⟨!![0, (1 : ℂ); 0, 0], ?_, ?_⟩
  · simp [frobeniusNormSq, Fin.sum_univ_two]
  · intro lam v hv hmul
    by_contra hlam
    have h1 : (!![0, (1 : ℂ); 0, 0] *ᵥ v) 1 = (lam • v) 1 := congrFun hmul 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    have hv1 : v 1 = 0 := h1.resolve_left hlam
    have h0 : (!![0, (1 : ℂ); 0, 0] *ᵥ v) 0 = (lam • v) 0 := congrFun hmul 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1] at h0
    have hv0 : v 0 = 0 := h0.resolve_left hlam
    apply hv
    funext i
    fin_cases i
    · exact hv0
    · exact hv1

/-- Any unitary matrix has Euclidean operator norm at most `1`. -/
theorem opNorm_unitary_le_one {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ ^ 2 ≤ 1 := by
    have hmul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
    have h1 : ‖Uᴴ * U‖ = ‖U‖ * ‖U‖ := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [hmul, ← sq] at h1
    rw [← h1]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

/-- The matrix of a unitary `TauCeti.IrrepModel` at any `g : G` is unitary. -/
theorem irrepMatrix_mem_unitaryGroup {G : Type*} [Group G] [TopologicalSpace G]
    (m : TauCeti.IrrepModel ℂ G) (g : G) :
    irrepMatrix m g ∈ Matrix.unitaryGroup (Fin m.dim) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, irrepMatrix_apply,
    RCLike.star_def]
  have hentry : ∀ k l : Fin m.dim,
      LinearMap.toMatrix m.basis.toBasis m.basis.toBasis (m.rep g).toLinearMap k l =
        ⟪m.basis k, m.rep g (m.basis l)⟫_ℂ := by
    intro k l
    rw [LinearMap.toMatrix_apply, m.basis.coe_toBasis, m.basis.coe_toBasis_repr_apply,
      m.basis.repr_apply_apply]
    rfl
  simp_rw [hentry]
  have hinner := m.isUnitary.inner_map_map g (m.basis i) (m.basis j)
  have hparseval :
      ∑ k : Fin m.dim,
        (starRingEnd ℂ) ⟪m.basis k, m.rep g (m.basis i)⟫_ℂ * ⟪m.basis k, m.rep g (m.basis j)⟫_ℂ =
      ⟪m.rep g (m.basis i), m.rep g (m.basis j)⟫_ℂ := by
    have hp := m.basis.sum_inner_mul_inner (m.rep g (m.basis i)) (m.rep g (m.basis j))
    rw [← hp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_conj_symm]
  rw [hparseval, hinner]
  exact orthonormal_iff_ite.mp m.basis.orthonormal i j

/-- Every matrix `irrepMatrix m g` has Euclidean operator norm at most `1`. -/
theorem opNorm_irrepMatrix_le_one {G : Type*} [Group G] [TopologicalSpace G]
    (m : TauCeti.IrrepModel ℂ G) (g : G) :
    ‖irrepMatrix m g‖ ≤ 1 :=
  opNorm_unitary_le_one (irrepMatrix_mem_unitaryGroup m g)

/-! ### Finite-group Fourier analysis and Claim `claim:closeness` -/

/-- A finite group equipped with the discrete topology has finitely many unitary irreducible
representation classes. -/
theorem finite_irrepClass_discrete (G : Type*) [Group G] [Finite G] :
    let _ : TopologicalSpace G := ⊥
    Finite (TauCeti.IrrepClass ℂ G) := by
  let _ : TopologicalSpace G := ⊥
  let _ : MeasurableSpace G := borel G
  have _ : DiscreteTopology G := ⟨rfl⟩
  have _ : BorelSpace G := ⟨rfl⟩
  exact TauCeti.finite_irrepClass ℂ G

/-- Equation `eq:sum-d-square`: the squares of the dimensions of the irreducible unitary
representations of a finite group `G` sum to `|G|`. -/
theorem sum_irrep_dim_sq_eq_card (G : Type*) [Group G] [Fintype G] :
    let _ : TopologicalSpace G := ⊥
    have _ : Finite (TauCeti.IrrepClass ℂ G) := finite_irrepClass_discrete G
    let _ : Fintype (TauCeti.IrrepClass ℂ G) := Fintype.ofFinite _
    ∑ c : TauCeti.IrrepClass ℂ G, c.model.dim ^ 2 = Fintype.card G := by
  let _ : TopologicalSpace G := ⊥
  let _ : MeasurableSpace G := borel G
  have _ : DiscreteTopology G := ⟨rfl⟩
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : Finite (TauCeti.IrrepClass ℂ G) := finite_irrepClass_discrete G
  let _ : Fintype (TauCeti.IrrepClass ℂ G) := Fintype.ofFinite _
  simpa [Nat.card_eq_fintype_card] using TauCeti.sum_sq_dim_irrepClass_eq_natCard ℂ G

/-- The non-abelian Fourier transform `f̂(ρ) = ∑_{g ∈ G} f(g) · ρ(g)` of `f : G → ℂ` at an
irreducible representation class `c`. -/
@[expose] noncomputable def groupFourierTransform {G : Type*} [Group G] [Fintype G]
    [TopologicalSpace G] (f : G → ℂ) (c : TauCeti.IrrepClass ℂ G) :
    Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ :=
  ∑ g : G, f g • irrepMatrix c.model g

/-- **Parseval's identity** for a finite group `G` (Section 3, eq. L522):
`∑_{g ∈ G} ‖f(g)‖² = |G|⁻¹ ∑_{ρ ∈ Ĝ} d_ρ · ‖f̂(ρ)‖_F²`. -/
theorem parseval_group {G : Type*} [Group G] [Fintype G] (f : G → ℂ) :
    let _ : TopologicalSpace G := ⊥
    have _ : Finite (TauCeti.IrrepClass ℂ G) := finite_irrepClass_discrete G
    let _ : Fintype (TauCeti.IrrepClass ℂ G) := Fintype.ofFinite _
    ∑ g : G, ‖f g‖ ^ 2 =
      (Fintype.card G : ℝ)⁻¹ *
        ∑ c : TauCeti.IrrepClass ℂ G,
          (c.model.dim : ℝ) * frobeniusNormSq (groupFourierTransform f c) := by
  let _ : TopologicalSpace G := ⊥
  let _ : MeasurableSpace G := borel G
  have _ : DiscreteTopology G := ⟨rfl⟩
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : Finite (TauCeti.IrrepClass ℂ G) := finite_irrepClass_discrete G
  let _ : Fintype (TauCeti.IrrepClass ℂ G) := Fintype.ofFinite _
  let flp : MeasureTheory.Lp ℂ 2 (TauCeti.haarProb G) :=
    (TauCeti.lpHaarProbEquivFun G ℂ 2).symm f
  have hflp_apply : ∀ g : G, (flp : G → ℂ) g = f g := fun g =>
    congrFun (TauCeti.coeFn_lpHaarProbEquivFun_symm G f) g
  have hnorm_sq : ‖flp‖ ^ 2 = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖f g‖ ^ 2 := by
    have hinner := TauCeti.inner_Lp_haarProb_eq_inv_mul_sum G flp flp
    rw [inner_self_eq_norm_sq_to_K, Nat.card_eq_fintype_card] at hinner
    have hsum_eq :
        ∑ g : G, (starRingEnd ℂ) ((flp : G → ℂ) g) * (flp : G → ℂ) g =
          ((∑ g : G, ‖f g‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hflp_apply g, Complex.conj_mul']
    rw [hsum_eq] at hinner
    have hcast :
        ((‖flp‖ ^ 2 : ℝ) : ℂ) = (((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖f g‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
      exact hinner
    exact Complex.ofReal_injective hcast
  have hparseval := TauCeti.tsum_norm_sq_peterWeylCoeff (TauCeti.isIrrepSkeleton_model ℂ G) flp
  rw [tsum_fintype, Fintype.sum_sigma] at hparseval
  have hcoeff : ∀ (c : TauCeti.IrrepClass ℂ G) (a b : Fin c.model.dim),
      ‖TauCeti.peterWeylCoeff (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)) flp ⟨c, (a, b)⟩‖ ^ 2 =
        (c.model.dim : ℝ) / (Fintype.card G : ℝ) ^ 2 *
          ‖groupFourierTransform f c b a‖ ^ 2 := by
    intro c a b
    have hc := TauCeti.inner_Lp_haarProb_eq_inv_mul_sum G
      (TauCeti.peterWeylFamily (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)) ⟨c, (a, b)⟩) flp
    have hpw : TauCeti.peterWeylCoeff (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)) flp ⟨c, (a, b)⟩ =
        (Fintype.card G : ℂ)⁻¹ *
          ∑ g : G,
            (starRingEnd ℂ)
              (((Real.sqrt (c.model.dim : ℝ) : ℝ) : ℂ) *
                ⟪c.model.rep g (c.model.basis a), c.model.basis b⟫_ℂ) * f g := by
      rw [TauCeti.peterWeylCoeff_eq_inner, hc, Nat.card_eq_fintype_card]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      have hfg := TauCeti.eq_of_ae_eq_haarProb G
        (TauCeti.coeFn_peterWeylFamily (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)) ⟨c, (a, b)⟩)
      rw [congrFun hfg g, hflp_apply g]
      rfl
    rw [hpw]
    have hsum :
        ∑ g : G,
          (starRingEnd ℂ)
            (((Real.sqrt (c.model.dim : ℝ) : ℝ) : ℂ) *
              ⟪c.model.rep g (c.model.basis a), c.model.basis b⟫_ℂ) * f g =
        ((Real.sqrt (c.model.dim : ℝ) : ℝ) : ℂ) * groupFourierTransform f c b a := by
      simp only [map_mul, Complex.conj_ofReal, inner_conj_symm, groupFourierTransform,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hentry :
          irrepMatrix c.model g b a = ⟪c.model.basis b, c.model.rep g (c.model.basis a)⟫_ℂ := by
        simp only [irrepMatrix_apply, LinearMap.toMatrix_apply,
          c.model.basis.coe_toBasis, c.model.basis.coe_toBasis_repr_apply,
          c.model.basis.repr_apply_apply]
        rfl
      rw [hentry]
      ring
    rw [hsum, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum_eq :
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖f g‖ ^ 2 =
        ∑ c : TauCeti.IrrepClass ℂ G,
          (c.model.dim : ℝ) / (Fintype.card G : ℝ) ^ 2 *
            frobeniusNormSq (groupFourierTransform f c) := by
    rw [← hnorm_sq, ← hparseval]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [hcoeff c, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  calc ∑ g : G, ‖f g‖ ^ 2
      = (Fintype.card G : ℝ) * ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖f g‖ ^ 2) := by
        field_simp
    _ = (Fintype.card G : ℝ) *
          ∑ c : TauCeti.IrrepClass ℂ G,
            (c.model.dim : ℝ) / (Fintype.card G : ℝ) ^ 2 *
              frobeniusNormSq (groupFourierTransform f c) := by
        rw [hsum_eq]
    _ = (Fintype.card G : ℝ)⁻¹ *
          ∑ c : TauCeti.IrrepClass ℂ G,
            (c.model.dim : ℝ) * frobeniusNormSq (groupFourierTransform f c) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        field_simp

/-- Claim `claim:closeness` (Section 3): if two distributions `X, Y` over a finite group `G`
have `‖𝔼[ρ(X)] - 𝔼[ρ(Y)]‖_op ≤ ε` for every irreducible unitary representation `ρ` of `G`, then
`dist X Y ≤ √|G| · ε / 2` (and hence `≤ √|G| · ε`). -/
theorem claim_closeness {G : Type*} [Group G] [Fintype G]
    (X Y : PMF G) {ε : ℝ} (hε : 0 ≤ ε)
    (hrep : ∀ c : @TauCeti.IrrepClass ℂ G _ _ ⊥,
      ‖(∑ g : G, (X g).toReal • @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) g) -
        (∑ g : G, (Y g).toReal •
          @irrepMatrix G _ ⊥ (@TauCeti.IrrepClass.model ℂ G _ _ ⊥ c) g)‖ ≤ ε) :
    dist X Y ≤ Real.sqrt (Fintype.card G) * ε / 2 := by
  let _ : TopologicalSpace G := ⊥
  have _ : Finite (TauCeti.IrrepClass ℂ G) := finite_irrepClass_discrete G
  let _ : Fintype (TauCeti.IrrepClass ℂ G) := Fintype.ofFinite _
  let diff : G → ℂ := fun g => ((X g).toReal - (Y g).toReal : ℝ)
  have hft : ∀ c : TauCeti.IrrepClass ℂ G,
      groupFourierTransform diff c =
        (∑ g : G, (X g).toReal • irrepMatrix c.model g) -
          (∑ g : G, (Y g).toReal • irrepMatrix c.model g) := by
    intro c
    simp only [groupFourierTransform, diff, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul]
    ring
  have hparseval := parseval_group diff
  have hL2 : ∑ g : G, ((X g).toReal - (Y g).toReal) ^ 2 ≤ ε ^ 2 := by
    have hnorm : ∑ g : G, ‖diff g‖ ^ 2 = ∑ g : G, ((X g).toReal - (Y g).toReal) ^ 2 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [show diff g = ((X g).toReal - (Y g).toReal : ℝ) from rfl, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    rw [← hnorm, hparseval]
    have hbound :
        ∑ c : TauCeti.IrrepClass ℂ G,
          (c.model.dim : ℝ) * frobeniusNormSq (groupFourierTransform diff c) ≤
        ∑ c : TauCeti.IrrepClass ℂ G, (c.model.dim : ℝ) ^ 2 * ε ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hfr := frobeniusNormSq_le_card_mul_opNorm_sq (groupFourierTransform diff c)
      have hop : ‖groupFourierTransform diff c‖ ≤ ε := by
        rw [hft c]
        exact hrep c
      have hop2 : ‖groupFourierTransform diff c‖ ^ 2 ≤ ε ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hop 2
      have hdim0 : (0 : ℝ) ≤ (c.model.dim : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum_dim : ∑ c : TauCeti.IrrepClass ℂ G, (c.model.dim : ℝ) ^ 2 = (Fintype.card G : ℝ) := by
      exact_mod_cast sum_irrep_dim_sq_eq_card G
    have hcard_pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    calc (Fintype.card G : ℝ)⁻¹ *
          ∑ c : TauCeti.IrrepClass ℂ G,
            (c.model.dim : ℝ) * frobeniusNormSq (groupFourierTransform diff c)
        ≤ (Fintype.card G : ℝ)⁻¹ *
            ∑ c : TauCeti.IrrepClass ℂ G, (c.model.dim : ℝ) ^ 2 * ε ^ 2 :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hcard_pos.le)
      _ = (Fintype.card G : ℝ)⁻¹ *
            ((∑ c : TauCeti.IrrepClass ℂ G, (c.model.dim : ℝ) ^ 2) * ε ^ 2) := by
          rw [← Finset.sum_mul]
      _ = ε ^ 2 := by
          rw [hsum_dim]
          field_simp
  have hcs :
      (∑ g : G, |(X g).toReal - (Y g).toReal|) ^ 2 ≤
        (Fintype.card G : ℝ) * ∑ g : G, ((X g).toReal - (Y g).toReal) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
      (fun _ => (1 : ℝ)) (fun g => |(X g).toReal - (Y g).toReal|)
    simpa [sq_abs] using h
  have hsum_abs_sq : (∑ g : G, |(X g).toReal - (Y g).toReal|) ^ 2 ≤
      (Real.sqrt (Fintype.card G) * ε) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hcs.trans (mul_le_mul_of_nonneg_left hL2 (Nat.cast_nonneg _))
  have hsum_abs : ∑ g : G, |(X g).toReal - (Y g).toReal| ≤ Real.sqrt (Fintype.card G) * ε := by
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset G))
      (fun g _ => abs_nonneg ((X g).toReal - (Y g).toReal)),
      mul_nonneg (Real.sqrt_nonneg (Fintype.card G : ℝ)) hε]
  rw [Cslib.Probability.PMF.dist_eq]
  linarith

/-! ### Unitary averaging bounds (`claim:avg-norm`) -/

/-- Counterexample to the literal bound `‖(I + M) / 2‖_op ≤ 1 - θ² / 8` in Claim `claim:avg-norm`
for unitary matrices with eigenvalues `e^{i θ_j}` (`|θ_j| ≥ θ`): for every `θ ∈ (0, π]`, the
`1 × 1` unitary matrix `M = diag(e^{i θ})` has eigenvalue `e^{i θ}` and satisfies
`‖(I + M) / 2‖_op = cos(θ / 2) > 1 - θ² / 8`. -/
theorem counterexample_claim_avg_norm (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ ≤ Real.pi) :
    ∃ M : Matrix (Fin 1) (Fin 1) ℂ,
      M ∈ Matrix.unitaryGroup (Fin 1) ℂ ∧
      (∀ (lam : ℂ) (v : Fin 1 → ℂ), v ≠ 0 → M *ᵥ v = lam • v →
        lam = Complex.exp (Complex.I * θ)) ∧
      1 - θ ^ 2 / 8 < ‖(2 : ℂ)⁻¹ • ((1 : Matrix (Fin 1) (Fin 1) ℂ) + M)‖ := by
  let z : ℂ := Complex.exp (Complex.I * θ)
  let M : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal (fun _ => z)
  refine ⟨M, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i; fin_cases j
    simp only [Fin.zero_eta, M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_one, ↓reduceIte, Matrix.one_apply, RCLike.star_def, z]
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    simp
  · intro lam v hv hmul
    have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      funext i; fin_cases i; exact h0
    have h0 := congrFun hmul 0
    simp only [M, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h0
    exact mul_right_cancel₀ hv0 h0.symm
  · have hdiag : (2 : ℂ)⁻¹ • ((1 : Matrix (Fin 1) (Fin 1) ℂ) + M) =
        Matrix.diagonal (fun _ => (1 + z) / 2) := by
      ext i j; fin_cases i; fin_cases j
      simp [M, div_eq_inv_mul]
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    have hnorm : ‖(fun _ : Fin 1 => (1 + z) / 2)‖ = ‖(1 + z) / 2‖ := by
      simp [Pi.norm_def]
    rw [hnorm]
    have hcos_eq : ‖(1 + z) / 2‖ = Real.cos (θ / 2) := by
      have hz : (1 + z) / 2 =
          Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (Real.cos (θ / 2) : ℂ) := by
        simp only [z, Complex.ofReal_cos, Complex.cos]
        have h1 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * θ) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have h2 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) = 1 := by
          rw [← Complex.exp_add]; simp
        have h3 : ((θ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ / 2 : ℝ) : ℂ) := by ring
        have h5 : -((θ / 2 : ℝ) : ℂ) * Complex.I = -(Complex.I * ((θ / 2 : ℝ) : ℂ)) := by ring
        rw [h3, h5]
        calc (1 + Complex.exp (Complex.I * θ)) / 2
            = (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
                Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) +
                Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) / 2 := by
              rw [h1, h2]
          _ = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
                ((Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
                  Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) / 2) := by
              ring
      rw [hz, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
    rw [hcos_eq]
    have hlt := Real.one_sub_sq_div_two_lt_cos (x := θ / 2) (by linarith)
    linarith

/-- Helper: for any unitary matrix `M` and `p ∈ [0, 1]`, every eigenvalue `μ` of the Hermitian
matrix `H = ((1 - p) I + p M)ᴴ ((1 - p) I + p M)` equals `‖(1 - p) + p λ‖²` for some eigenvalue
`λ` of `M`. -/
private theorem exists_eigenvalue_unitary_convex {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin d) ℂ) (p : ℝ)
    {μ : ℝ} {v : Fin d → ℂ} (hv : v ≠ 0)
    (hH : let A : Matrix (Fin d) (Fin d) ℂ := ((1 - p : ℝ) : ℂ) • 1 + (p : ℂ) • M
          (Aᴴ * A) *ᵥ v = (μ : ℂ) • v) :
    ∃ (lam : ℂ) (w : Fin d → ℂ),
      w ≠ 0 ∧ M *ᵥ w = lam • w ∧ μ = ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * lam‖ ^ 2 := by
  let A : Matrix (Fin d) (Fin d) ℂ := ((1 - p : ℝ) : ℂ) • 1 + (p : ℂ) • M
  let H : Matrix (Fin d) (Fin d) ℂ := Aᴴ * A
  have hMu : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  have hMu' : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM
  have hcomm : M * H = H * M := by
    have hA : Aᴴ = ((1 - p : ℝ) : ℂ) • 1 + (p : ℂ) • Mᴴ := by
      simp only [A, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        RCLike.star_def, Complex.conj_ofReal]
    have hHexpr : H =
        ((((1 - p) ^ 2 + p ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) +
          (((p * (1 - p) : ℝ) : ℂ) • (M + Mᴴ)) := by
      simp only [H, hA, A, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hMu, smul_smul, smul_add]
      push_cast
      abel_nf
      ext i j
      simp [Matrix.add_apply, Matrix.smul_apply]
      ring
    rw [hHexpr, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hMu, hMu']
  let E : Submodule ℂ (Fin d → ℂ) :=
    LinearMap.ker ((H - (μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).mulVecLin)
  have hvE : v ∈ E := by
    simp only [E, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    exact sub_eq_zero.mpr hH
  have hE_nontriv : Nontrivial E := ⟨⟨⟨v, hvE⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  have hM_inv : ∀ u ∈ E, M.mulVecLin u ∈ E := by
    intro u hu
    simp only [E, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hu ⊢
    rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul]
  let f : Module.End ℂ E := M.mulVecLin.restrict hM_inv
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue f
  obtain ⟨⟨w, hwE⟩, hw_eig⟩ := hlam.exists_hasEigenvector
  have hw0 : w ≠ 0 := fun h => hw_eig.2 (Subtype.ext h)
  have hMw : M *ᵥ w = lam • w := by
    have := congrArg Subtype.val hw_eig.apply_eq_smul
    simpa [f] using this
  have hlam_norm : ‖lam‖ = 1 := by
    have hw_eucl : (EuclideanSpace.equiv (Fin d) ℂ).symm w ≠ 0 := by
      intro h; apply hw0; exact (EuclideanSpace.equiv (Fin d) ℂ).symm.injective (by simpa using h)
    have hnorm_w : ‖(EuclideanSpace.equiv (Fin d) ℂ).symm (M *ᵥ w)‖ =
        ‖(EuclideanSpace.equiv (Fin d) ℂ).symm w‖ := by
      have hsq : ‖(EuclideanSpace.equiv (Fin d) ℂ).symm (M *ᵥ w)‖ ^ 2 =
          ‖(EuclideanSpace.equiv (Fin d) ℂ).symm w‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        change ∑ i : Fin d, ‖(M *ᵥ w) i‖ ^ 2 = ∑ i : Fin d, ‖w i‖ ^ 2
        have h1 : (∑ i : Fin d, ‖(M *ᵥ w) i‖ ^ 2 : ℂ) = dotProduct (star (M *ᵥ w)) (M *ᵥ w) := by
          simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
        have h2 : (∑ i : Fin d, ‖w i‖ ^ 2 : ℂ) = dotProduct (star w) w := by
          simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
        have h3 : dotProduct (star (M *ᵥ w)) (M *ᵥ w) = dotProduct (star w) w := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
          change (star w ᵥ* (Mᴴ * M)) ⬝ᵥ w = star w ⬝ᵥ w
          rw [hMu, Matrix.vecMul_one]
        exact_mod_cast (h1.trans h3).trans h2.symm
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin d) ℂ).symm (M *ᵥ w)),
        norm_nonneg ((EuclideanSpace.equiv (Fin d) ℂ).symm w)]
    rw [hMw, map_smul, norm_smul] at hnorm_w
    have hpos : 0 < ‖(EuclideanSpace.equiv (Fin d) ℂ).symm w‖ := norm_pos_iff.mpr hw_eucl
    exact mul_right_cancel₀ hpos.ne' (by simpa using hnorm_w)
  have hMhw : Mᴴ *ᵥ w = (starRingEnd ℂ lam) • w := by
    have h1 : Mᴴ *ᵥ (M *ᵥ w) = lam • (Mᴴ *ᵥ w) := by rw [hMw, Matrix.mulVec_smul]
    rw [Matrix.mulVec_mulVec, hMu, Matrix.one_mulVec] at h1
    have hlam_ne : lam ≠ 0 := fun h => by simp [h] at hlam_norm
    have hinv : starRingEnd ℂ lam * lam = 1 := by
      rw [Complex.conj_mul', hlam_norm]; simp
    calc Mᴴ *ᵥ w = (starRingEnd ℂ lam * lam) • (Mᴴ *ᵥ w) := by rw [hinv, one_smul]
      _ = (starRingEnd ℂ lam) • (lam • (Mᴴ *ᵥ w)) := by rw [smul_smul]
      _ = (starRingEnd ℂ lam) • w := by rw [← h1]
  have hAw : A *ᵥ w = (((1 - p : ℝ) : ℂ) + (p : ℂ) * lam) • w := by
    simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMw, smul_smul,
      add_smul]
  have hAhw : Aᴴ *ᵥ w = (starRingEnd ℂ (((1 - p : ℝ) : ℂ) + (p : ℂ) * lam)) • w := by
    have hA : Aᴴ = ((1 - p : ℝ) : ℂ) • 1 + (p : ℂ) • Mᴴ := by
      simp only [A, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        RCLike.star_def, Complex.conj_ofReal]
    simp only [hA, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMhw, map_add,
      map_mul, Complex.conj_ofReal, smul_smul, add_smul]
  have hHw : H *ᵥ w = ((‖((1 - p : ℝ) : ℂ) + (p : ℂ) * lam‖ ^ 2 : ℝ) : ℂ) • w := by
    simp only [H, ← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_smul, hAhw, smul_smul,
      Complex.mul_conj', Complex.ofReal_pow]
  have hHw_mu : H *ᵥ w = (μ : ℂ) • w := by
    simp only [E, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hwE
    exact hwE
  have hce : (μ : ℂ) = ((‖((1 - p : ℝ) : ℂ) + (p : ℂ) * lam‖ ^ 2 : ℝ) : ℂ) := by
    have hsub : ((μ : ℂ) - ((‖((1 - p : ℝ) : ℂ) + (p : ℂ) * lam‖ ^ 2 : ℝ) : ℂ)) • w = 0 := by
      rw [sub_smul, ← hHw_mu, ← hHw, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw0)
  exact ⟨lam, w, hw0, hMw, Complex.ofReal_injective hce⟩

/-- General operator-norm bound for convex combinations `(1 - p) I + p M` of a unitary matrix `M`
in terms of its eigenvalues. -/
private theorem opNorm_convex_unitary_le_of_eig {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin d) ℂ) (p r : ℝ) (hr : 0 ≤ r)
    (heig : ∀ (lam : ℂ) (w : Fin d → ℂ), w ≠ 0 → M *ᵥ w = lam • w →
      ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * lam‖ ≤ r) :
    ‖((1 - p : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (p : ℂ) • M‖ ≤ r := by
  let A : Matrix (Fin d) (Fin d) ℂ := ((1 - p : ℝ) : ℂ) • 1 + (p : ℂ) • M
  let H : Matrix (Fin d) (Fin d) ℂ := Aᴴ * A
  have hHerm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hH_norm : ‖H‖ ≤ r ^ 2 := by
    have hspec := hHerm.spectral_theorem
    rw [hspec]
    have hU_mem := hHerm.eigenvectorUnitary.2
    have hU_norm : ‖(hHerm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 :=
      opNorm_unitary_le_one hU_mem
    have hUs_norm : ‖(star (hHerm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ))‖ ≤ 1 := by
      rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
      exact hU_norm
    rw [Unitary.conjStarAlgAut_apply]
    have hdiag_norm :
        ‖Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues : Fin d → ℂ)‖ ≤ r ^ 2 := by
      rw [Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (sq_nonneg r)).mpr fun i => ?_
      simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real,
        Real.norm_eq_abs]
      have hv_ne : (hHerm.eigenvectorBasis i : Fin d → ℂ) ≠ 0 :=
        (WithLp.ofLp_eq_zero 2).ne.2 (hHerm.eigenvectorBasis.orthonormal.ne_zero i)
      have hv_eig : H *ᵥ (hHerm.eigenvectorBasis i : Fin d → ℂ) =
          (hHerm.eigenvalues i : ℂ) • (hHerm.eigenvectorBasis i : Fin d → ℂ) := by
        simpa [RCLike.real_smul_eq_coe_smul] using hHerm.mulVec_eigenvectorBasis i
      obtain ⟨lam, w, hw0, hMw, hμ⟩ := exists_eigenvalue_unitary_convex hM p hv_ne hv_eig
      rw [hμ, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (heig lam w hw0 hMw) 2
    calc ‖(hHerm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues : Fin d → ℂ) *
            star (hHerm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)‖
        ≤ ‖(hHerm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues : Fin d → ℂ)‖ *
          ‖star (hHerm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)‖ := norm_mul_le _ _
      _ ≤ (‖(hHerm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)‖ *
            ‖Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues : Fin d → ℂ)‖) *
          ‖star (hHerm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * r ^ 2) * 1 := by
          gcongr
      _ = r ^ 2 := by ring
  have hsq : ‖A‖ ^ 2 ≤ r ^ 2 := by
    have h1 : ‖Aᴴ * A‖ = ‖A‖ * ‖A‖ := Matrix.l2_opNorm_conjTranspose_mul_self A
    rw [← sq] at h1
    rw [← h1]
    exact hH_norm
  nlinarith [norm_nonneg A]

/-- Sharp cosine bound for Claim `claim:avg-norm`: if `M` is unitary and every eigenvalue is
`e^{i φ}` with `θ ≤ |φ| ≤ π` (`0 ≤ θ ≤ π`), then `‖(I + M) / 2‖_op ≤ cos(θ / 2)`. -/
theorem opNorm_one_add_unitary_div_two_le_cos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin d) ℂ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (heig : ∀ (lam : ℂ) (v : Fin d → ℂ), v ≠ 0 → M *ᵥ v = lam • v →
      ∃ φ : ℝ, |φ| ≤ Real.pi ∧ θ ≤ |φ| ∧ lam = Complex.exp (Complex.I * φ)) :
    ‖(2 : ℂ)⁻¹ • ((1 : Matrix (Fin d) (Fin d) ℂ) + M)‖ ≤ Real.cos (θ / 2) := by
  have hcos_nonneg : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hrew : (2 : ℂ)⁻¹ • ((1 : Matrix (Fin d) (Fin d) ℂ) + M) =
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + ((1 / 2 : ℝ) : ℂ) • M := by
    ext i j
    simp [Matrix.smul_apply, Matrix.add_apply]
    ring
  rw [hrew]
  refine opNorm_convex_unitary_le_of_eig hM (1 / 2) (Real.cos (θ / 2)) hcos_nonneg ?_
  intro lam w hw0 hMw
  obtain ⟨φ, hφπ, hθφ, rfl⟩ := heig lam w hw0 hMw
  have hnorm : ‖((1 - (1 / 2 : ℝ) : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * φ)‖ =
      Real.cos (|φ| / 2) := by
    have hval : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * φ) =
        Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) * (Real.cos (φ / 2) : ℂ) := by
      simp only [Complex.ofReal_cos, Complex.cos]
      have h1 : Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * φ) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) = 1 := by
        rw [← Complex.exp_add]; simp
      have h3 : ((φ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((φ / 2 : ℝ) : ℂ) := by ring
      have h4 : -((φ / 2 : ℝ) : ℂ) * Complex.I = -(Complex.I * ((φ / 2 : ℝ) : ℂ)) := by ring
      rw [h3, h4]
      calc ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * φ)
          = (1 + Complex.exp (Complex.I * φ)) / 2 := by push_cast; ring
        _ = (Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) +
              Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))) / 2 := by
            rw [h1, h2]
        _ = Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
              ((Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) +
                Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ)))) / 2) := by
            ring
    rw [hval, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
      ← Real.cos_abs (φ / 2), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.norm_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg φ], by linarith⟩)]
  rw [hnorm]
  exact Real.antitoneOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith [abs_nonneg φ], by linarith⟩
    (by linarith)

/-- Repaired quadratic bound for Claim `claim:avg-norm`: for unitary `M` with eigenvalues `e^{i φ}`
satisfying `θ ≤ |φ| ≤ π` (`0 ≤ θ ≤ π`), `‖(I + M) / 2‖_op ≤ 1 - θ² / 16`. -/
theorem opNorm_one_add_unitary_div_two_le_repaired {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin d) ℂ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (heig : ∀ (lam : ℂ) (v : Fin d → ℂ), v ≠ 0 → M *ᵥ v = lam • v →
      ∃ φ : ℝ, |φ| ≤ Real.pi ∧ θ ≤ |φ| ∧ lam = Complex.exp (Complex.I * φ)) :
    ‖(2 : ℂ)⁻¹ • ((1 : Matrix (Fin d) (Fin d) ℂ) + M)‖ ≤ 1 - θ ^ 2 / 16 := by
  refine (opNorm_one_add_unitary_div_two_le_cos hM hθ0 hθπ heig).trans ?_
  have hcos : Real.cos (θ / 2) = 1 - 2 * Real.sin (θ / 4) ^ 2 := by
    have h := Real.cos_two_mul (θ / 4)
    have h2 : 2 * (θ / 4) = θ / 2 := by ring
    rw [h2] at h
    nlinarith [Real.sin_sq_add_cos_sq (θ / 4)]
  rw [hcos]
  have hsin_lb : 5 / 6 * (θ / 4) ≤ Real.sin (θ / 4) := by
    rcases hθ0.eq_or_lt with rfl | hθpos
    · simp
    · have hlt1 : θ / 4 ≤ 1 := by linarith [Real.pi_le_four]
      have hgt := Real.sin_gt_sub_cube (by positivity : 0 < θ / 4)
      have hsq : (θ / 4) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (θ / 4)]
  have hsq : (5 / 6 * (θ / 4)) ^ 2 ≤ Real.sin (θ / 4) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin_lb 2
  nlinarith

/-- For `M ∈ 𝒰_θ(d)` (eigenvalues `e^{2πi φ}` with `θ ≤ |φ| ≤ 1/2`) and `p ∈ [0, 1]`,
`‖(1 - p) I + p M‖_op ≤ √(1 - 16 p (1 - p) θ²) ≤ 1 - 8 p (1 - p) θ²`. -/
theorem opNorm_convex_unitarySeparated_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ 1 / 2) (hM : UnitarySeparated θ d M)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖((1 - p : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (p : ℂ) • M‖ ≤
      1 - 8 * p * (1 - p) * θ ^ 2 := by
  have h4p : 4 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  have h4t : 4 * θ ^ 2 ≤ 1 := by nlinarith
  have hr_nonneg : 0 ≤ 1 - 8 * p * (1 - p) * θ ^ 2 := by nlinarith
  refine opNorm_convex_unitary_le_of_eig hM.1 p (1 - 8 * p * (1 - p) * θ ^ 2) hr_nonneg ?_
  intro lam w hw0 hMw
  obtain ⟨φ, hφhalf, hθφ, rfl⟩ := hM.2 lam w hw0 hMw
  have hnorm_sq : ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ)‖ ^ 2 =
      1 - 4 * p * (1 - p) * Real.sin (Real.pi * φ) ^ 2 := by
    have hexp : Complex.exp (2 * Real.pi * Complex.I * φ) =
        (Real.cos (2 * Real.pi * φ) : ℂ) + (Real.sin (2 * Real.pi * φ) : ℂ) * Complex.I := by
      have harg : 2 * Real.pi * Complex.I * φ = ((2 * Real.pi * φ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.add_im,
      Complex.mul_im, mul_one]
    have hcos2 : Real.cos (2 * Real.pi * φ) = 1 - 2 * Real.sin (Real.pi * φ) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * φ)
      have h2 : 2 * (Real.pi * φ) = 2 * Real.pi * φ := by ring
      rw [h2] at h
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * φ)]
    have hsin2 := Real.sin_sq_add_cos_sq (2 * Real.pi * φ)
    nlinarith
  have hsin_lb : 2 * θ ≤ |Real.sin (Real.pi * φ)| := by
    have h1 := Real.mul_abs_le_abs_sin (x := Real.pi * φ) (by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
    rw [abs_mul, abs_of_pos Real.pi_pos] at h1
    have h2 : 2 / Real.pi * (Real.pi * |φ|) = 2 * |φ| := by
      field_simp [Real.pi_ne_zero]
    rw [h2] at h1
    linarith
  have hsin_sq : 4 * θ ^ 2 ≤ Real.sin (Real.pi * φ) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hsin_lb 2
    rw [sq_abs] at h
    nlinarith
  have hle_sq : ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ)‖ ^ 2 ≤
      (1 - 8 * p * (1 - p) * θ ^ 2) ^ 2 := by
    rw [hnorm_sq]
    have hprod : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
    nlinarith [sq_nonneg (8 * p * (1 - p) * θ ^ 2)]
  nlinarith [norm_nonneg (((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ))]

/-- For `M ∈ 𝒰_θ(d)` (`0 ≤ θ ≤ 1/2`), `‖(I + M) / 2‖_op ≤ 1 - 2 θ² ≤ 1 - θ² / 8`. -/
theorem opNorm_one_add_unitarySeparated_div_two_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ 1 / 2) (hM : UnitarySeparated θ d M) :
    ‖(2 : ℂ)⁻¹ • ((1 : Matrix (Fin d) (Fin d) ℂ) + M)‖ ≤ 1 - θ ^ 2 / 8 := by
  have hrew : (2 : ℂ)⁻¹ • ((1 : Matrix (Fin d) (Fin d) ℂ) + M) =
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + ((1 / 2 : ℝ) : ℂ) • M := by
    ext i j; simp [Matrix.smul_apply, Matrix.add_apply]; ring
  rw [hrew]
  have h := opNorm_convex_unitarySeparated_le hθ0 hθhalf hM (p := 1 / 2) (by norm_num) (by norm_num)
  nlinarith [sq_nonneg θ]

/-! ### Mixing implies `(1 / |G|)`-mixing and Claim `claim:irreps-mixing` -/

/-- Every finite mixing group `G` is `(1 / |G|)`-mixing. -/
theorem IsMixing.isThetaMixing_inv_card {G : Type*} [Group G] [Fintype G]
    (hG : IsMixing G) :
    IsThetaMixing (1 / (Fintype.card G : ℝ)) G := by
  let _ : TopologicalSpace G := ⊥
  intro c g hne
  refine ⟨irrepMatrix_mem_unitaryGroup c.model g, ?_⟩
  intro lam v hv hmul
  have hpow : lam ^ Fintype.card G = 1 := by
    have hgpow : g ^ Fintype.card G = 1 := pow_card_eq_one
    have hMpow : (irrepMatrix c.model g) ^ Fintype.card G = 1 := by
      rw [← map_pow, hgpow, map_one]
    have hmv : ∀ k : ℕ, (irrepMatrix c.model g) ^ k *ᵥ v = (lam ^ k) • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hmul, smul_smul,
          mul_comm, ← pow_succ']
    have h1 := hmv (Fintype.card G)
    rw [hMpow, Matrix.one_mulVec] at h1
    have hsub : (lam ^ Fintype.card G - 1) • v = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
  have hlam_ne_one : lam ≠ 1 := by
    intro h1
    rw [h1, one_smul] at hmul
    exact hv (hG c g hne v hmul)
  have hcard_pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hnorm : ‖lam‖ = 1 := by
    have h1 : ‖lam‖ ^ Fintype.card G = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have h2 : ‖lam‖ ^ Fintype.card G = 1 ^ Fintype.card G := by simpa using h1
    exact (pow_left_inj₀ (norm_nonneg lam) zero_le_one Fintype.card_ne_zero).mp h2
  let θ : ℝ := Complex.arg lam
  have hθ_range : -Real.pi < θ ∧ θ ≤ Real.pi := ⟨Complex.neg_pi_lt_arg lam, Complex.arg_le_pi lam⟩
  have hlam_exp : lam = Complex.exp (θ * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I lam
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hexp_one : Complex.exp (((Fintype.card G : ℝ) * θ : ℝ) * Complex.I) = 1 := by
    have h1 : Complex.exp (((Fintype.card G : ℝ) * θ : ℝ) * Complex.I) = lam ^ Fintype.card G := by
      rw [hlam_exp, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [h1, hpow]
  rw [Complex.exp_eq_one_iff] at hexp_one
  obtain ⟨k, hk⟩ := hexp_one
  have hk_real : (Fintype.card G : ℝ) * θ = k * (2 * Real.pi) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hceq : (((Fintype.card G : ℝ) * θ : ℝ) : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hI
      simpa [mul_assoc, mul_comm, mul_left_comm] using hk
    exact Complex.ofReal_injective hceq
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, Int.cast_zero, zero_mul] at hk_real
    have hθ0 : θ = 0 := (mul_eq_zero.mp hk_real).resolve_left hcard_pos.ne'
    apply hlam_ne_one
    rw [hlam_exp, hθ0, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  refine ⟨(k : ℝ) / (Fintype.card G : ℝ), ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hcard_pos, div_le_iff₀ hcard_pos]
    have habs_θ : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ_range.1.le, hθ_range.2⟩
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hkeq : |(k : ℝ)| * (2 * Real.pi) = (Fintype.card G : ℝ) * |θ| := by
      have := congrArg abs hk_real
      simpa [abs_mul, abs_of_pos hcard_pos, abs_of_pos h2pi] using this.symm
    nlinarith
  · rw [abs_div, abs_of_pos hcard_pos]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
      exact_mod_cast this
    exact div_le_div_of_nonneg_right hk1 hcard_pos.le
  · rw [hlam_exp]
    congr 1
    have hθeq : θ = (k : ℝ) / (Fintype.card G : ℝ) * (2 * Real.pi) := by
      field_simp [hcard_pos.ne']
      linarith
    rw [hθeq]
    push_cast
    ring

/-- Claim `claim:irreps-mixing` (exact exponential decay form): for a `θ`-mixing group `G`
(`0 ≤ θ ≤ 1 / 2`), any irreducible representation `c`, any length-`n` group program `P`, and any
ordering `σ`, if at least `t` indices have `ρ(gᵢ) ≠ 1`, then
`‖𝔼_U[∏ᵢ ρ(g_{σ(i)})^{U_{σ(i)}}]‖_op ≤ (1 - θ² / 8)^t`. -/
theorem claim_irreps_mixing_pow {G : Type*} [Group G]
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ 1 / 2) (hG : IsThetaMixing θ G)
    {n : ℕ} (P : GroupProgram n G) (σ : Equiv.Perm (Fin n)) :
    let _ : TopologicalSpace G := ⊥
    ∀ c : TauCeti.IrrepClass ℂ G,
      let t := (Finset.univ.filter fun i : Fin n => irrepMatrix c.model (P.elems i) ≠ 1).card
      ‖matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (P.evalOrder σ x))‖ ≤
        (1 - θ ^ 2 / 8) ^ t := by
  intro _ c
  -- Express the expectation over uniform bits as the product of per-coordinate averages
  have hfactor :
      matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (P.evalOrder σ x)) =
        ((List.finRange n).map fun j =>
          (2 : ℂ)⁻¹ • ((1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ) +
            irrepMatrix c.model (P.elems (σ j)))).prod := by
    have hlist : ∀ (L : List (Fin n)), L.Nodup →
        (∑ x : BitString n,
          ((uniformBits n x).toReal : ℝ) •
            (L.map fun j => if x (σ j) then irrepMatrix c.model (P.elems (σ j)) else 1).prod) =
        (L.map fun j =>
          (2 : ℂ)⁻¹ • ((1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ) +
            irrepMatrix c.model (P.elems (σ j)))).prod := by
      intro L hnodup
      induction L with
      | nil =>
        simp only [List.map_nil, List.prod_nil, ← Finset.sum_smul]
        have hsum : ∑ x : BitString n, (uniformBits n x).toReal = 1 :=
          Cslib.Probability.PMF.sum_toReal (uniformBits n)
        rw [hsum, one_smul]
      | cons a tail ih =>
        rw [List.nodup_cons] at hnodup
        obtain ⟨ha_not, htail_nodup⟩ := hnodup
        let F : BitString n → Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ :=
          fun x =>
            (tail.map fun j => if x (σ j) then irrepMatrix c.model (P.elems (σ j)) else 1).prod
        let flip : BitString n ≃ BitString n :=
          { toFun := fun x i => if i = σ a then !x i else x i
            invFun := fun x i => if i = σ a then !x i else x i
            left_inv := fun x => by funext i; by_cases h : i = σ a <;> simp [h]
            right_inv := fun x => by funext i; by_cases h : i = σ a <;> simp [h] }
        have hF_flip : ∀ x : BitString n, F (flip x) = F x := by
          intro x
          simp only [F]
          congr 1
          refine List.map_congr_left fun j hj => ?_
          have hne : σ j ≠ σ a := fun h => ha_not (σ.injective h ▸ hj)
          simp [flip, hne]
        have hsplit :
            ∑ x : BitString n, (uniformBits n x).toReal •
              ((if x (σ a) then irrepMatrix c.model (P.elems (σ a)) else 1) * F x) =
            ((2 : ℂ)⁻¹ • ((1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ) +
              irrepMatrix c.model (P.elems (σ a)))) *
              (∑ x : BitString n, (uniformBits n x).toReal • F x) := by
          have hpair :
              (2 : ℝ) • ∑ x : BitString n, (uniformBits n x).toReal •
                ((if x (σ a) then irrepMatrix c.model (P.elems (σ a)) else 1) * F x) =
              ∑ x : BitString n, (uniformBits n x).toReal •
                (((1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ) +
                  irrepMatrix c.model (P.elems (σ a))) * F x) := by
            rw [two_smul]
            conv_lhs =>
              arg 2
              rw [← Equiv.sum_comp flip]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hu : (uniformBits n (flip x)).toReal = (uniformBits n x).toReal := by
              simp [uniformBits_eq_uniformOfFintype]
            rw [hu, hF_flip x, ← smul_add, ← add_mul]
            congr 1
            cases hxa : x (σ a) <;> simp [flip, hxa, add_comm]
          rw [Finset.mul_sum]
          have hmul_sum :
              ∑ x : BitString n,
                ((2 : ℂ)⁻¹ • ((1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ) +
                  irrepMatrix c.model (P.elems (σ a)))) * ((uniformBits n x).toReal • F x) =
              ((2 : ℝ)⁻¹) • ∑ x : BitString n, (uniformBits n x).toReal •
                (((1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ) +
                  irrepMatrix c.model (P.elems (σ a))) * F x) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            ext i j
            simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply, Complex.real_smul,
              Finset.mul_sum, smul_eq_mul]
            exact Finset.sum_congr rfl fun k _ => by push_cast; ring
          rw [hmul_sum, ← hpair, smul_smul]
          norm_num
        simp only [List.map_cons, List.prod_cons]
        rw [hsplit, ih htail_nodup]
    have hval := hlist (List.finRange n) (List.nodup_finRange n)
    rw [← hval]
    simp only [matrixExpect_eq_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    simp only [GroupProgram.evalOrder_eq_prod, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    cases hx : x (σ j) <;> simp [hx]
  rw [hfactor]
  -- Bound the operator norm of the product factor by factor
  have hprod_bound : ∀ (L : List (Fin n)),
      ‖(L.map fun j =>
          (2 : ℂ)⁻¹ • ((1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ) +
            irrepMatrix c.model (P.elems (σ j)))).prod‖ ≤
        (1 - θ ^ 2 / 8) ^ (L.countP fun j => decide (irrepMatrix c.model (P.elems (σ j)) ≠ 1)) := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.countP_nil, pow_zero]
      exact Matrix.l2_opNorm_one_le
    | cons a tail ih =>
      simp only [List.map_cons, List.prod_cons, List.countP_cons]
      have hsub := norm_mul_le
        ((2 : ℂ)⁻¹ • ((1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ) +
          irrepMatrix c.model (P.elems (σ a))))
        ((tail.map fun j =>
          (2 : ℂ)⁻¹ • ((1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ) +
            irrepMatrix c.model (P.elems (σ j)))).prod)
      by_cases hne : irrepMatrix c.model (P.elems (σ a)) ≠ 1
      · have hfac : ‖(2 : ℂ)⁻¹ • ((1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ) +
            irrepMatrix c.model (P.elems (σ a)))‖ ≤ 1 - θ ^ 2 / 8 :=
          opNorm_one_add_unitarySeparated_div_two_le hθ0 hθhalf (hG c (P.elems (σ a)) hne)
        have hpos : 0 ≤ 1 - θ ^ 2 / 8 := by nlinarith
        simp only [decide_eq_true hne, ↓reduceIte]
        rw [pow_succ']
        exact hsub.trans (mul_le_mul hfac ih (norm_nonneg _) hpos)
      · push Not at hne
        have hfac : ‖(2 : ℂ)⁻¹ • ((1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ) +
            irrepMatrix c.model (P.elems (σ a)))‖ ≤ 1 := by
          rw [hne]
          have h1 : (2 : ℂ)⁻¹ • ((1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ) + 1) = 1 := by
            ext i j; simp [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]
            split_ifs <;> ring
          rw [h1]
          exact Matrix.l2_opNorm_one_le
        have hd : decide (irrepMatrix c.model (P.elems (σ a)) ≠ 1) = false :=
          decide_eq_false (not_not.mpr hne)
        rw [hd]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        refine hsub.trans ?_
        calc _ ≤ 1 * (1 - θ ^ 2 / 8) ^
              (List.countP (fun j => decide (irrepMatrix c.model (P.elems (σ j)) ≠ 1)) tail) :=
              mul_le_mul hfac ih (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
  have hcount :
      ((List.finRange n).countP fun j => decide (irrepMatrix c.model (P.elems (σ j)) ≠ 1)) =
        (Finset.univ.filter fun i : Fin n => irrepMatrix c.model (P.elems i) ≠ 1).card := by
    rw [List.countP_eq_length_filter]
    have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
    have hfin : (Finset.univ.filter fun j : Fin n => irrepMatrix c.model (P.elems (σ j)) ≠ 1).card =
        ((List.finRange n).filter
          fun j => decide (irrepMatrix c.model (P.elems (σ j)) ≠ 1)).length := by
      rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
      congr 1
      ext j
      simp
    rw [← hfin]
    refine Finset.card_bij (fun j _ => σ j) (fun j hj => ?_) (fun j₁ _ j₂ _ h => σ.injective h)
      (fun i hi => ⟨σ.symm i, by simpa using hi, by simp⟩)
    simpa using hj
  rw [← hcount]
  exact hprod_bound (List.finRange n)

/-- Claim `claim:irreps-mixing` (explicit `ε`-threshold form): if `G` is a finite mixing group and
at least `t ≥ 8 |G|² log(1 / ε)` coordinates have `ρ(gᵢ) ≠ 1`, then
`‖𝔼_U[f_ρ(U)]‖_op ≤ ε`. -/
theorem claim_irreps_mixing {G : Type*} [Group G] [Fintype G]
    (hG : IsMixing G) {n : ℕ} (P : GroupProgram n G) (σ : Equiv.Perm (Fin n))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let _ : TopologicalSpace G := ⊥
    ∀ c : TauCeti.IrrepClass ℂ G,
      8 * (Fintype.card G : ℝ) ^ 2 * Real.log (1 / ε) ≤
        ((Finset.univ.filter fun i : Fin n => irrepMatrix c.model (P.elems i) ≠ 1).card : ℝ) →
      ‖matrixExpect (uniformBits n) (fun x => irrepMatrix c.model (P.evalOrder σ x))‖ ≤ ε := by
  intro _ c ht
  by_cases hcard1 : Fintype.card G = 1
  · have hlog0 : Real.log (1 / ε) ≤ 0 := by
      have ht0 :
          (Finset.univ.filter fun i : Fin n => irrepMatrix c.model (P.elems i) ≠ 1).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have hg : P.elems i = 1 :=
          Fintype.card_le_one_iff.mp hcard1.le (P.elems i) 1
        simp [hg]
      rw [ht0, Nat.cast_zero] at ht
      have hpos : (0 : ℝ) < 8 * (Fintype.card G : ℝ) ^ 2 := by
        rw [hcard1]; norm_num
      nlinarith
    have hεeq : ε = 1 := by
      have h1 : 1 / ε ≤ 1 := by
        by_contra hlt
        push Not at hlt
        linarith [Real.log_pos hlt]
      have : 1 ≤ ε := (div_le_one hε0).mp h1
      linarith
    rw [hεeq]
    have h1 := claim_irreps_mixing_pow (θ := 0) le_rfl (by norm_num)
      (fun c g hne => ⟨irrepMatrix_mem_unitaryGroup c.model g, fun lam v hv hmul => by
        exfalso
        have hg : g = 1 := Fintype.card_le_one_iff.mp hcard1.le g 1
        exact hne (by simp [hg])⟩) P σ c
    simpa using h1
  · have hcard2 : 2 ≤ Fintype.card G := by
      have := Fintype.card_pos (α := G); omega
    have hθ0 : (0 : ℝ) ≤ 1 / (Fintype.card G : ℝ) := by positivity
    have hθhalf : 1 / (Fintype.card G : ℝ) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hcard2
      exact one_div_le_one_div_of_le (by norm_num) h2
    have hpow := claim_irreps_mixing_pow hθ0 hθhalf (hG.isThetaMixing_inv_card) P σ c
    refine hpow.trans ?_
    set t := (Finset.univ.filter fun i : Fin n => irrepMatrix c.model (P.elems i) ≠ 1).card
    have hbase_pos : 0 ≤ 1 - (1 / (Fintype.card G : ℝ)) ^ 2 / 8 := by nlinarith
    have hle_exp : 1 - (1 / (Fintype.card G : ℝ)) ^ 2 / 8 ≤
        Real.exp (-((1 / (Fintype.card G : ℝ)) ^ 2 / 8)) := by
      linarith [Real.add_one_le_exp (-((1 / (Fintype.card G : ℝ)) ^ 2 / 8))]
    calc (1 - (1 / (Fintype.card G : ℝ)) ^ 2 / 8) ^ t
        ≤ (Real.exp (-((1 / (Fintype.card G : ℝ)) ^ 2 / 8))) ^ t :=
          pow_le_pow_left₀ hbase_pos hle_exp t
      _ = Real.exp (-(t : ℝ) * ((1 / (Fintype.card G : ℝ)) ^ 2 / 8)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (1 / ε)) := by
          apply Real.exp_le_exp.mpr
          have hpos8 : (0 : ℝ) < 8 * (Fintype.card G : ℝ) ^ 2 := by positivity
          have hstep : Real.log (1 / ε) ≤ (t : ℝ) * ((1 / (Fintype.card G : ℝ)) ^ 2 / 8) := by
            have hmul : (t : ℝ) * ((1 / (Fintype.card G : ℝ)) ^ 2 / 8) =
                (t : ℝ) / (8 * (Fintype.card G : ℝ) ^ 2) := by
              field_simp [hpos8.ne']
            rw [hmul, le_div_iff₀ hpos8]
            linarith
          linarith
      _ = ε := by
          rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε0]

end Papers.arxiv_2506_01832
