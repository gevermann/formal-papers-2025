module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zheng, Fengxia Liu, Kun Tian,
   "Codes over Finite Ring $\mathbb{Z}_k$, MacWilliams Identity and Theta Function",
   arXiv:2504.12604 (v1), https://arxiv.org/abs/2504.12604v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Data.Matrix.Block
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
public import Papers.arxiv_2504_12604.Defs
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.SumFourSquares
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.Determinant
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.NumberTheory.ModularForms.ThetaSeries.LevelOne

/-!
# Construction A Lattices, Type II Codes, and Theta Series

Formalization of the lattice-theoretic properties, Type II code construction, and theta-series
modularity results for $k$-ary linear codes $C \subseteq \mathbb{Z}_k^n$ and their Construction A
lattices $\Gamma_C = \frac{1}{\sqrt{k}}\rho^{-1}(C) \subseteq \mathbb{R}^n$.

## Main declarations

- `Papers.arxiv_2504_12604.instDiscreteTopologyCodeLift`,
  `Papers.arxiv_2504_12604.instIsZLatticeCodeLift`,
  `Papers.arxiv_2504_12604.instDiscreteTopologyConstructionALattice`,
  `Papers.arxiv_2504_12604.instIsZLatticeConstructionALattice`: Full $\mathbb{Z}$-lattice
  instances for $\rho^{-1}(C)$ and $\Gamma_C$.
- `Papers.arxiv_2504_12604.lemma2_covolume_codeLift`,
  `Papers.arxiv_2504_12604.covolume_constructionALattice`: Covolume identities
  $\mathrm{vol}(\mathbb{R}^n / \rho^{-1}(C)) \cdot |C| = k^n$ and
  $\mathrm{vol}(\mathbb{R}^n / \Gamma_C) \cdot |C| = (\sqrt{k})^n$.
- `Papers.arxiv_2504_12604.prop1_selfOrthogonal_iff_isIntegral`,
  `Papers.arxiv_2504_12604.prop1_doublyEven_iff_isEven`,
  `Papers.arxiv_2504_12604.prop1_selfDual_iff_isUnimodular`: Equivalence between code
  self-orthogonality, doubly-evenness, and self-duality and lattice integrality, evenness, and
  unimodularity.
- `Papers.arxiv_2504_12604.example1Block`, `Papers.arxiv_2504_12604.example1BlockDiag`,
  `Papers.arxiv_2504_12604.example1GenMatrix`, `Papers.arxiv_2504_12604.example1Code`,
  `Papers.arxiv_2504_12604.example1_typeII_code`: Explicit family of Type II codes of length
  $8n$ over $\mathbb{Z}_k$ for every even $k > 0$.
- `Papers.arxiv_2504_12604.prop3_thetaSeries_neg_inv`: Poisson summation inversion formula for
  $\vartheta_{\Gamma_C}(-1/z)$ in arbitrary dimension $n$.
- `Papers.arxiv_2504_12604.modularForm_levelOne_iff_def6`,
  `Papers.arxiv_2504_12604.prop2_eight_dvd_length`,
  `Papers.arxiv_2504_12604.prop2_modularForm`: Divisibility $8 \mid n$ and level-one modular
  form structure for the theta series of a Type II code.

## Source correspondence

- `arXiv:2504.12604v1`, Section II, Proposition 1 (`main.tex:224-259`):
  `prop1_selfOrthogonal_iff_isIntegral`, `prop1_doublyEven_iff_isEven`,
  `prop1_selfDual_iff_isUnimodular`.
- `arXiv:2504.12604v1`, Section III, Lemma 2 (`main.tex:450-468`):
  `lemma2_covolume_codeLift`, `covolume_constructionALattice`.
- `arXiv:2504.12604v1`, Section II, Example 1 (`main.tex:263-288`):
  `example1Block`, `example1BlockDiag`, `example1GenMatrix`, `example1Code`,
  `example1Code_card`, `example1Code_isTypeII`, `example1_typeII_code`.
- `arXiv:2504.12604v1`, Section II, Definition 6 (`main.tex:309-316`):
  `modularForm_levelOne_iff_def6`.
- `arXiv:2504.12604v1`, Section II, Proposition 3 (`main.tex:324-337`):
  `prop3_thetaSeries_neg_inv`.
- `arXiv:2504.12604v1`, Section II, Proposition 2 (`main.tex:320-365`):
  `prop2_eight_dvd_length`, `prop2_modularForm`, `coe_prop2_modularForm`,
  `prop2_thetaSeries_holomorphic`, `prop2_thetaSeries_slash_action`,
  `prop2_thetaSeries_isBoundedAtImInfty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_12604

open Module Submodule
open scoped BigOperators FourierTransform Manifold MatrixGroups ModularForm Pointwise Real
open scoped RealInnerProductSpace UpperHalfPlane

section LatticeStructure

private noncomputable abbrev stdLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))

private theorem intToEuclidean_mem_stdLattice {n : ℕ} (v : Fin n → ℤ) :
    intToEuclidean n v ∈ stdLattice n := by
  have heq : intToEuclidean n v =
      ∑ i : Fin n, v i • EuclideanSpace.basisFun (Fin n) ℝ i := by
    ext j
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem mem_stdLattice_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ stdLattice n ↔ ∃ v : Fin n → ℤ, intToEuclidean n v = x := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ⟨0, map_zero _⟩ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
    · rintro _ _ _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u + v, map_add _ _ _⟩
    · rintro c _ _ ⟨v, rfl⟩
      exact ⟨c • v, map_zsmul _ _ _⟩
  · rintro ⟨v, rfl⟩
    exact intToEuclidean_mem_stdLattice v

/-- The Construction A lattice `Γ_C` equals `(1 / √k) • ρ⁻¹(C)`. -/
theorem constructionALattice_eq_smul_codeLift {k n : ℕ}
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    constructionALattice C = (Real.sqrt (k : ℝ))⁻¹ • codeLift C := by
  ext x
  rw [mem_constructionALattice_iff, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨intToEuclidean n v, mem_codeLift_iff.mpr ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := mem_codeLift_iff.mp hy
    exact ⟨v, hv, rfl⟩

/-- The Construction A lattice is the pullback of `TauCeti.ConstructionA.realLattice` along the
coordinate map `EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ)`. -/
theorem constructionALattice_eq_comap_realLattice {k n : ℕ}
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    constructionALattice C =
      ZLattice.comap ℝ (TauCeti.ConstructionA.realLattice k C.toAddSubgroup)
        (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap := by
  ext x
  rw [mem_constructionALattice_iff_ofLp_mem_realLattice, ZLattice.mem_comap]
  rfl

private theorem codeLift_le_stdLattice {k n : ℕ} (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    codeLift C ≤ stdLattice n := by
  intro x hx
  obtain ⟨v, _, rfl⟩ := mem_codeLift_iff.mp hx
  exact intToEuclidean_mem_stdLattice v

private theorem smul_stdLattice_le_codeLift {k n : ℕ}
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    (k : ℝ) • stdLattice n ≤ codeLift C := by
  intro x hx
  rw [Submodule.mem_smul_pointwise_iff_exists] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := mem_stdLattice_iff.mp hy
  refine mem_codeLift_iff.mpr ⟨fun i ↦ (k : ℤ) * v i, ?_, ?_⟩
  · have hzero : modKHom k n (fun i ↦ (k : ℤ) * v i) = 0 := by
      ext i
      rw [modKHom_apply, Pi.zero_apply, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
        zero_mul]
    rw [hzero]
    exact C.zero_mem
  · ext i
    rw [intToEuclidean_apply, PiLp.smul_apply, smul_eq_mul, intToEuclidean_apply,
      Int.cast_mul, Int.cast_natCast]

/-- The integer preimage lattice `codeLift C` carries the discrete topology. -/
instance instDiscreteTopologyCodeLift {k n : ℕ}
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) : DiscreteTopology (codeLift C) :=
  DiscreteTopology.of_continuous_injective
    (f := fun y : codeLift C ↦ (⟨y.1, codeLift_le_stdLattice C y.2⟩ : stdLattice n))
    (continuous_subtype_val.subtype_mk _)
    fun _ _ hxy ↦
      Subtype.ext (congr_arg (Subtype.val : stdLattice n → EuclideanSpace ℝ (Fin n)) hxy)

/-- For `k ≠ 0`, `codeLift C` is a full `ℤ`-lattice in `EuclideanSpace ℝ (Fin n)`. -/
instance instIsZLatticeCodeLift {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) : IsZLattice ℝ (codeLift C) := by
  have hk0 : (k : ℝ) ≠ 0 := NeZero.ne (k : ℝ)
  have : NeZero (k : ℝ) := ⟨hk0⟩
  exact IsZLattice.of_le (smul_stdLattice_le_codeLift C)

/-- For `k ≠ 0`, the Construction A lattice `constructionALattice C` carries the discrete
topology. -/
instance instDiscreteTopologyConstructionALattice {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    DiscreteTopology (constructionALattice C) := by
  have hkpos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  have : NeZero (Real.sqrt (k : ℝ))⁻¹ := ⟨inv_ne_zero hkpos.ne'⟩
  rw [constructionALattice_eq_smul_codeLift]
  infer_instance

/-- For `k ≠ 0`, the Construction A lattice `constructionALattice C` is a full `ℤ`-lattice in
`EuclideanSpace ℝ (Fin n)`. -/
instance instIsZLatticeConstructionALattice {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    IsZLattice ℝ (constructionALattice C) := by
  have hkpos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  have : NeZero (Real.sqrt (k : ℝ))⁻¹ := ⟨inv_ne_zero hkpos.ne'⟩
  have htop : IsZLattice ℝ ((Real.sqrt (k : ℝ))⁻¹ • codeLift C) := inferInstance
  exact ⟨by rw [constructionALattice_eq_smul_codeLift]; exact htop.span_top⟩

end LatticeStructure

section Covolume

private theorem codeLift_toAddSubgroup {k n : ℕ}
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    (codeLift C).toAddSubgroup =
      (C.toAddSubgroup.comap (modKHom k n)).map (intToEuclidean n) := by
  ext x
  rw [Submodule.mem_toAddSubgroup, mem_codeLift_iff, AddSubgroup.mem_map]
  simp only [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup]

private theorem stdLattice_toAddSubgroup (n : ℕ) :
    (stdLattice n).toAddSubgroup = (⊤ : AddSubgroup (Fin n → ℤ)).map (intToEuclidean n) := by
  ext x
  rw [Submodule.mem_toAddSubgroup, mem_stdLattice_iff, AddSubgroup.mem_map]
  simp

private theorem modKHom_surjective (k n : ℕ) : Function.Surjective (modKHom k n) := by
  intro c
  choose v hv using fun i ↦ ZMod.intCast_surjective (c i)
  exact ⟨v, by ext i; simp [modKHom_apply, hv i]⟩

/-- Covolume formula for the integer preimage lattice: `covolume (codeLift C) * |C| = k^n`. -/
theorem lemma2_covolume_codeLift {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    ZLattice.covolume (codeLift C) * (Nat.card C : ℝ) = (k : ℝ) ^ n := by
  have hunim : ZLattice.IsUnimodular (stdLattice n) :=
    ZLattice.isUnimodular_span_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)
  have hcov0 : ZLattice.covolume (stdLattice n) = 1 := hunim.covolume_eq_one
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex' (codeLift C) (stdLattice n)
    (codeLift_le_stdLattice C)
  rw [hcov0, div_one] at hdiv
  have hrel : (codeLift C).toAddSubgroup.relIndex (stdLattice n).toAddSubgroup =
      C.toAddSubgroup.index := by
    rw [codeLift_toAddSubgroup, stdLattice_toAddSubgroup,
      AddSubgroup.relIndex_map_map_of_injective _ _ (intToEuclidean_injective n),
      AddSubgroup.relIndex_top_right,
      AddSubgroup.index_comap_of_surjective _ (modKHom_surjective k n)]
  have hcard : C.toAddSubgroup.index * Nat.card C = k ^ n := by
    simpa [Nat.card_fun, ZMod.card] using AddSubgroup.index_mul_card C.toAddSubgroup
  rw [hdiv, hrel]
  exact_mod_cast hcard

/-- Covolume formula for the Construction A lattice:
`covolume (constructionALattice C) * |C| = (√k)^n`. -/
theorem covolume_constructionALattice {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    ZLattice.covolume (constructionALattice C) * (Nat.card C : ℝ) =
      (Real.sqrt (k : ℝ)) ^ n := by
  have hkpos : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  have hcov : ZLattice.covolume (constructionALattice C) =
      (Real.sqrt (k : ℝ))⁻¹ ^ n * ZLattice.covolume (codeLift C) := by
    rw [constructionALattice_eq_smul_codeLift,
      ZLattice.covolume_smul (codeLift C) MeasureTheory.volume,
      finrank_euclideanSpace_fin, abs_inv, abs_of_nonneg hkpos]
  calc
    ZLattice.covolume (constructionALattice C) * (Nat.card C : ℝ)
      = (Real.sqrt (k : ℝ))⁻¹ ^ n * (ZLattice.covolume (codeLift C) * (Nat.card C : ℝ)) := by
        rw [hcov, mul_assoc]
    _ = (Real.sqrt (k : ℝ))⁻¹ ^ n * (k : ℝ) ^ n := by rw [lemma2_covolume_codeLift]
    _ = ((Real.sqrt (k : ℝ))⁻¹ * (k : ℝ)) ^ n := by rw [← mul_pow]
    _ = (Real.sqrt (k : ℝ)) ^ n := by
        congr 1
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg k)
        have hk0 : Real.sqrt (k : ℝ) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))).ne'
        conv_lhs => rhs; rw [← hsq]
        rw [inv_mul_cancel_left₀ hk0]

end Covolume

section Proposition1

private theorem inner_scaled_intToEuclidean {k n : ℕ} (u v : Fin n → ℤ) :
    ⟪(Real.sqrt (k : ℝ))⁻¹ • intToEuclidean n u,
      (Real.sqrt (k : ℝ))⁻¹ • intToEuclidean n v⟫ =
      ((u ⬝ᵥ v : ℤ) : ℝ) / (k : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg k)
  rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
  have hdot : (intToEuclidean n v).ofLp ⬝ᵥ star (intToEuclidean n u).ofLp =
      ((u ⬝ᵥ v : ℤ) : ℝ) := by
    simp only [dotProduct, star_trivial, intToEuclidean_apply, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdot, ← mul_assoc, ← mul_inv, hsq, div_eq_inv_mul]

private theorem norm_sq_scaled_intToEuclidean {k n : ℕ} (v : Fin n → ℤ) :
    ‖(Real.sqrt (k : ℝ))⁻¹ • intToEuclidean n v‖ ^ 2 =
      ((∑ i : Fin n, v i ^ 2 : ℤ) : ℝ) / (k : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_scaled_intToEuclidean]
  congr 2
  simp [dotProduct, pow_two]

/-- A `k`-ary linear code `C` is self-orthogonal if and only if its Construction A lattice `Γ_C`
is integral. -/
theorem prop1_selfOrthogonal_iff_isIntegral {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    IsSelfOrthogonal C ↔ ZLattice.IsIntegral (constructionALattice C) := by
  have hk0 : (k : ℝ) ≠ 0 := NeZero.ne (k : ℝ)
  rw [isSelfOrthogonal_iff, ZLattice.isIntegral_iff]
  constructor
  · intro h x hx y hy
    obtain ⟨u, hu, rfl⟩ := mem_constructionALattice_iff.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_constructionALattice_iff.mp hy
    have hinner : codeInner (modKHom k n u) (modKHom k n v) = 0 := h _ hu _ hv
    have hdvd : (k : ℤ) ∣ u ⬝ᵥ v := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [codeInner_def, dotProduct, modKHom_apply] using hinner
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m, ?_⟩
    rw [inner_scaled_intToEuclidean, hm]
    push_cast
    exact mul_div_cancel_left₀ _ hk0
  · intro h c₁ hc₁ c₂ hc₂
    obtain ⟨u, rfl⟩ := modKHom_surjective k n c₁
    obtain ⟨v, rfl⟩ := modKHom_surjective k n c₂
    have hx : (Real.sqrt (k : ℝ))⁻¹ • intToEuclidean n u ∈ constructionALattice C :=
      mem_constructionALattice_iff.mpr ⟨u, hc₁, rfl⟩
    have hy : (Real.sqrt (k : ℝ))⁻¹ • intToEuclidean n v ∈ constructionALattice C :=
      mem_constructionALattice_iff.mpr ⟨v, hc₂, rfl⟩
    obtain ⟨m, hm⟩ := h _ hx _ hy
    rw [inner_scaled_intToEuclidean, div_eq_iff hk0] at hm
    have hdvd : (k : ℤ) ∣ u ⬝ᵥ v :=
      ⟨m, by exact_mod_cast (by linarith : ((u ⬝ᵥ v : ℤ) : ℝ) = (k : ℝ) * m)⟩
    have hcast : ((u ⬝ᵥ v : ℤ) : ZMod k) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    simpa [codeInner_def, dotProduct, modKHom_apply] using hcast

/-- For even `k`, a `k`-ary linear code `C` is doubly even if and only if its Construction A lattice
`Γ_C` is even. -/
theorem prop1_doublyEven_iff_isEven {k n : ℕ} [NeZero k] (hk : Even k)
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    IsDoublyEven C ↔ ZLattice.IsEven (constructionALattice C) := by
  have hk0 : (k : ℝ) ≠ 0 := NeZero.ne (k : ℝ)
  rw [isDoublyEven_iff, ZLattice.isEven_iff]
  have hmod : ∀ v : Fin n → ℤ,
      ((∑ i : Fin n, ((modKHom k n v i).val : ℤ) ^ 2) : ℤ) ≡
        ∑ i : Fin n, v i ^ 2 [ZMOD (2 * k : ℤ)] := by
    intro v
    refine int_sum_sq_modEq_two_mul hk fun i ↦ ?_
    rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [modKHom_apply]
  constructor
  · intro ⟨_, h⟩ x hx
    obtain ⟨v, hv, rfl⟩ := mem_constructionALattice_iff.mp hx
    have hdv : 2 * k ∣ euclideanWeight (modKHom k n v) := h (modKHom k n v) hv
    rw [euclideanWeight_def] at hdv
    have hdvd : (2 * k : ℤ) ∣ ∑ i : Fin n, ((modKHom k n v i).val : ℤ) ^ 2 := by
      exact_mod_cast hdv
    obtain ⟨m, hm⟩ := (hmod v).dvd_iff.mp hdvd
    refine ⟨m, ?_⟩
    rw [norm_sq_scaled_intToEuclidean, hm]
    push_cast
    field_simp
  · intro h
    refine ⟨hk, fun c hc ↦ ?_⟩
    obtain ⟨v, rfl⟩ := modKHom_surjective k n c
    have hx : (Real.sqrt (k : ℝ))⁻¹ • intToEuclidean n v ∈ constructionALattice C :=
      mem_constructionALattice_iff.mpr ⟨v, hc, rfl⟩
    obtain ⟨m, hm⟩ := h _ hx
    rw [norm_sq_scaled_intToEuclidean, div_eq_iff hk0] at hm
    have hdvd : (2 * k : ℤ) ∣ ∑ i : Fin n, v i ^ 2 :=
      ⟨m, by exact_mod_cast (by linarith : ((∑ i : Fin n, v i ^ 2 : ℤ) : ℝ) = (2 * k : ℝ) * m)⟩
    have hdvd' : (2 * k : ℤ) ∣ ∑ i : Fin n, ((modKHom k n v i).val : ℤ) ^ 2 :=
      (hmod v).symm.dvd_iff.mp hdvd
    rw [euclideanWeight_def]
    exact_mod_cast hdvd'

/-- A `k`-ary linear code `C` is self-dual if and only if its Construction A lattice `Γ_C` is
unimodular. -/
theorem prop1_selfDual_iff_isUnimodular {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) :
    IsSelfDual C ↔ ZLattice.IsUnimodular (constructionALattice C) := by
  have hkpos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  have hcard_pos : 0 < (Nat.card C : ℝ) := by
    have : Nonempty C := ⟨⟨0, C.zero_mem⟩⟩
    exact_mod_cast Nat.card_pos (α := C)
  constructor
  · intro h
    have hInt : ZLattice.IsIntegral (constructionALattice C) :=
      (prop1_selfOrthogonal_iff_isIntegral C).mp h.isSelfOrthogonal
    have hsq : (Nat.card C : ℝ) ^ 2 = ((Real.sqrt (k : ℝ)) ^ n) ^ 2 := by
      calc
        (Nat.card C : ℝ) ^ 2 = (k : ℝ) ^ n := by exact_mod_cast h.card_sq
        _ = (Real.sqrt (k : ℝ) ^ 2) ^ n := by rw [Real.sq_sqrt (Nat.cast_nonneg k)]
        _ = ((Real.sqrt (k : ℝ)) ^ n) ^ 2 := by rw [← pow_mul, mul_comm 2 n, pow_mul]
    have hcard : (Nat.card C : ℝ) = (Real.sqrt (k : ℝ)) ^ n :=
      (sq_eq_sq₀ hcard_pos.le (by positivity)).mp hsq
    have hcov : ZLattice.covolume (constructionALattice C) = 1 := by
      have hmul := covolume_constructionALattice C
      rw [hcard] at hmul
      exact mul_right_cancel₀ (pow_ne_zero n hkpos.ne') (by simpa [one_mul] using hmul)
    exact hInt.isUnimodular_iff_covolume_eq_one.mpr hcov
  · intro hU
    have horth : IsSelfOrthogonal C :=
      (prop1_selfOrthogonal_iff_isIntegral C).mpr hU.isIntegral
    have hcov : ZLattice.covolume (constructionALattice C) = 1 := hU.covolume_eq_one
    have hcard : (Nat.card C : ℝ) = (Real.sqrt (k : ℝ)) ^ n := by
      simpa [hcov] using covolume_constructionALattice C
    have hsq : Nat.card C ^ 2 = k ^ n := by
      refine Nat.cast_injective (R := ℝ) ?_
      push_cast
      rw [hcard, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg k)]
    exact isSelfDual_of_isSelfOrthogonal_of_card_sq horth hsq

end Proposition1

section Example1

/-- The `4 × 4` block `M` built from four parameters `a, b, c, d` over a ring `R`. -/
def example1Block {R : Type*} [Ring R] (a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a | 0, 1 => b  | 0, 2 => c  | 0, 3 => d
    | 1, 0 => b | 1, 1 => -a | 1, 2 => -d | 1, 3 => c
    | 2, 0 => c | 2, 1 => d  | 2, 2 => -a | 2, 3 => -b
    | 3, 0 => d | 3, 1 => -c | 3, 2 => b  | 3, 3 => -a

theorem example1Block_dotProduct {R : Type*} [CommRing R] (a b c d : R) (i j : Fin 4) :
    example1Block a b c d i ⬝ᵥ example1Block a b c d j =
      if i = j then a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [dotProduct, Fin.sum_univ_four, example1Block] <;> ring

/-- The `4n × 4n` block-diagonal matrix `M_{4n}` with `n` copies of `example1Block a b c d`. -/
def example1BlockDiag {R : Type*} [Ring R] (n : ℕ) (a b c d : R) :
    Matrix (Fin (4 * n)) (Fin (4 * n)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.blockDiagonal fun _ : Fin n ↦ example1Block a b c d)

theorem example1BlockDiag_dotProduct {R : Type*} [CommRing R] (n : ℕ) (a b c d : R)
    (i j : Fin (4 * n)) :
    example1BlockDiag n a b c d i ⬝ᵥ example1BlockDiag n a b c d j =
      if i = j then a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 else 0 := by
  set p := finProdFinEquiv.symm i
  set q := finProdFinEquiv.symm j
  have hpq : p = q ↔ i = j := finProdFinEquiv.symm.injective.eq_iff
  rw [dotProduct, ← Equiv.sum_comp finProdFinEquiv]
  simp only [example1BlockDiag, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  change (∑ x : Fin 4, ∑ m : Fin n,
      (if p.2 = m then example1Block a b c d p.1 x else 0) *
        (if q.2 = m then example1Block a b c d q.1 x else 0)) =
    if i = j then a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 else 0
  by_cases hblock : p.2 = q.2
  · have hsum : ∑ x : Fin 4, ∑ m : Fin n,
        (if p.2 = m then example1Block a b c d p.1 x else 0) *
          (if q.2 = m then example1Block a b c d q.1 x else 0) =
        example1Block a b c d p.1 ⬝ᵥ example1Block a b c d q.1 := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single p.2]
      · simp [hblock]
      · intro m _ hm
        simp [hm.symm]
      · simp
    rw [hsum, example1Block_dotProduct]
    by_cases hrow : p.1 = q.1
    · have hij : i = j := hpq.mp (Prod.ext hrow hblock)
      simp [hrow, hij]
    · have hij : i ≠ j := fun h ↦ hrow (congrArg Prod.fst (hpq.mpr h))
      simp [hrow, hij]
  · have hij : i ≠ j := fun h ↦ hblock (congrArg Prod.snd (hpq.mpr h))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hp : p.2 = m
    · have hq : q.2 ≠ m := fun h ↦ hblock (hp.trans h.symm)
      simp [hq]
    · simp [hp]

private def halfColEquiv (n : ℕ) : Fin (4 * n) ⊕ Fin (4 * n) ≃ Fin (8 * n) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- The `4n × 8n` generator matrix `G = (I_{4n}, M_{4n})` over a ring `R`. -/
def example1GenMatrix {R : Type*} [Ring R] (n : ℕ) (a b c d : R) :
    Matrix (Fin (4 * n)) (Fin (8 * n)) R :=
  Matrix.of fun i j ↦
    Sum.elim ((1 : Matrix (Fin (4 * n)) (Fin (4 * n)) R) i)
      (example1BlockDiag n a b c d i) ((halfColEquiv n).symm j)

private theorem example1GenMatrix_apply_left {R : Type*} [Ring R] (n : ℕ) (a b c d : R)
    (i c₁ : Fin (4 * n)) :
    example1GenMatrix n a b c d i (halfColEquiv n (Sum.inl c₁)) =
      (1 : Matrix (Fin (4 * n)) (Fin (4 * n)) R) i c₁ := by
  simp [example1GenMatrix]

private theorem example1GenMatrix_apply_right {R : Type*} [Ring R] (n : ℕ) (a b c d : R)
    (i c₂ : Fin (4 * n)) :
    example1GenMatrix n a b c d i (halfColEquiv n (Sum.inr c₂)) =
      example1BlockDiag n a b c d i c₂ := by
  simp [example1GenMatrix]

theorem example1GenMatrix_dotProduct {R : Type*} [CommRing R] (n : ℕ) (a b c d : R)
    (i j : Fin (4 * n)) :
    example1GenMatrix n a b c d i ⬝ᵥ example1GenMatrix n a b c d j =
      if i = j then 1 + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 else 0 := by
  rw [dotProduct, ← Equiv.sum_comp (halfColEquiv n), Fintype.sum_sum_type]
  simp only [example1GenMatrix_apply_left, example1GenMatrix_apply_right]
  have h1 : ∑ c₁ : Fin (4 * n), (1 : Matrix (Fin (4 * n)) (Fin (4 * n)) R) i c₁ *
      (1 : Matrix (Fin (4 * n)) (Fin (4 * n)) R) j c₁ = if i = j then 1 else 0 := by
    simp only [Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      refine Finset.sum_eq_zero fun c₁ _ ↦ ?_
      by_cases hci : i = c₁
      · have hcj : j ≠ c₁ := fun h ↦ hij (hci.trans h.symm)
        simp [hci, hcj]
      · simp [hci]
  have h2 : ∑ c₂ : Fin (4 * n), example1BlockDiag n a b c d i c₂ *
      example1BlockDiag n a b c d j c₂ =
      if i = j then a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 else 0 :=
    example1BlockDiag_dotProduct n a b c d i j
  rw [h1, h2]
  by_cases hij : i = j <;> simp [hij]; ring

private theorem intCast_example1GenMatrix {k n : ℕ} (a b c d : ℤ) (i : Fin (4 * n))
    (j : Fin (8 * n)) :
    ((example1GenMatrix n a b c d i j : ℤ) : ZMod k) =
      example1GenMatrix n (a : ZMod k) (b : ZMod k) (c : ZMod k) (d : ZMod k) i j := by
  obtain ⟨s, rfl⟩ := (halfColEquiv n).surjective j
  cases s with
  | inl c₁ =>
      simp only [example1GenMatrix_apply_left, Matrix.one_apply]
      split_ifs <;> simp
  | inr c₂ =>
      simp only [example1GenMatrix_apply_right, example1BlockDiag, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
      split_ifs
      · generalize (finProdFinEquiv.symm i).1 = r
        generalize (finProdFinEquiv.symm c₂).1 = s
        fin_cases r <;> fin_cases s <;> simp [example1Block]
      · simp

private theorem sum_smul_dotProduct {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommRing R]
    (x : ι → R) (u : ι → κ → R) (y : κ → R) :
    (∑ i : ι, x i • u i) ⬝ᵥ y = ∑ i : ι, x i * (u i ⬝ᵥ y) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  simp_rw [mul_assoc]
  exact Finset.sum_comm

private theorem dotProduct_sum_smul {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommRing R]
    (x : κ → R) (y : ι → R) (v : ι → κ → R) :
    x ⬝ᵥ (∑ j : ι, y j • v j) = ∑ j : ι, y j * (x ⬝ᵥ v j) := by
  rw [dotProduct_comm, sum_smul_dotProduct]
  have hterm : ∀ j : ι, y j * (v j ⬝ᵥ x) = y j * (x ⬝ᵥ v j) :=
    fun j ↦ by rw [dotProduct_comm]
  exact Finset.sum_congr rfl fun j _ ↦ hterm j

/-- The `k`-ary linear code of length `8n` generated by the rows of `G = (I_{4n}, M_{4n})`. -/
def example1Code (k n : ℕ) (a b c d : ZMod k) :
    TauCeti.LinearCode (ZMod k) (Fin (8 * n)) :=
  Submodule.span (ZMod k) (Set.range (example1GenMatrix n a b c d))

/-- The code `example1Code k n a b c d` has cardinality `k ^ (4 * n)`. -/
theorem example1Code_card {k n : ℕ} (a b c d : ZMod k) :
    Nat.card (example1Code k n a b c d) = k ^ (4 * n) := by
  let G : Fin (4 * n) → Fin (8 * n) → ZMod k := fun i ↦ example1GenMatrix n a b c d i
  let L : (Fin (4 * n) → ZMod k) →ₗ[ZMod k] (Fin (8 * n) → ZMod k) :=
    Fintype.linearCombination (ZMod k) G
  have hL : ∀ x : Fin (4 * n) → ZMod k, L x = ∑ i, x i • G i :=
    fun x ↦ Fintype.linearCombination_apply (ZMod k) G x
  have hrange : LinearMap.range L = example1Code k n a b c d := by
    ext w
    rw [LinearMap.mem_range]
    change (∃ y, L y = w) ↔ w ∈ Submodule.span (ZMod k) (Set.range G)
    rw [Submodule.mem_span_range_iff_exists_fun]
    simp only [hL]
  have hinj : Function.Injective L := by
    intro x y hxy
    ext i
    have hi := congrFun hxy (halfColEquiv n (Sum.inl i))
    rw [hL, hL] at hi
    dsimp only [G] at hi
    simpa [example1GenMatrix_apply_left, Matrix.one_apply] using hi
  let e : (Fin (4 * n) → ZMod k) ≃ₗ[ZMod k] example1Code k n a b c d :=
    (LinearEquiv.ofInjective L hinj).trans (LinearEquiv.ofEq _ _ hrange)
  rw [← Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- If `k` is even and `1 + a^2 + b^2 + c^2 + d^2 = 2k` in `ℤ`, then `example1Code` is a Type II
code of length `8n` over `ZMod k`. -/
theorem example1Code_isTypeII {k n : ℕ} [NeZero k] (hk : Even k) {a b c d : ℤ}
    (habcd : 1 + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2 * (k : ℤ)) :
    IsTypeII (example1Code k n (a : ZMod k) (b : ZMod k) (c : ZMod k) (d : ZMod k)) := by
  let GInt : Fin (4 * n) → Fin (8 * n) → ℤ := fun i ↦ example1GenMatrix n a b c d i
  let G : Fin (4 * n) → Fin (8 * n) → ZMod k :=
    fun i ↦ example1GenMatrix n (a : ZMod k) (b : ZMod k) (c : ZMod k) (d : ZMod k) i
  let C := example1Code k n (a : ZMod k) (b : ZMod k) (c : ZMod k) (d : ZMod k)
  have hrow_dot_int : ∀ i j : Fin (4 * n),
      GInt i ⬝ᵥ GInt j = if i = j then 2 * (k : ℤ) else 0 := by
    intro i j
    simpa [GInt, habcd] using example1GenMatrix_dotProduct n a b c d i j
  have hrow_dot_zmod : ∀ i j : Fin (4 * n), G i ⬝ᵥ G j = 0 := by
    intro i j
    have hcast : G i ⬝ᵥ G j = ((GInt i ⬝ᵥ GInt j : ℤ) : ZMod k) := by
      dsimp only [G, GInt]
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, intCast_example1GenMatrix]
    rw [hcast, hrow_dot_int]
    split_ifs <;> simp
  have horth : IsSelfOrthogonal C := by
    rw [isSelfOrthogonal_iff]
    intro c₁ hc₁ c₂ hc₂
    obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod k)).mp hc₁
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod k)).mp hc₂
    rw [codeInner_def]
    change c₁ ⬝ᵥ c₂ = 0
    rw [← hx, ← hy]
    change (∑ i : Fin (4 * n), x i • G i) ⬝ᵥ (∑ j : Fin (4 * n), y j • G j) = 0
    rw [sum_smul_dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [dotProduct_sum_smul]
    have hzero : ∀ j : Fin (4 * n), y j * (G i ⬝ᵥ G j) = 0 :=
      fun j ↦ by rw [hrow_dot_zmod i j, mul_zero]
    rw [Finset.sum_eq_zero fun j _ ↦ hzero j, mul_zero]
  have hdual : IsSelfDual C := by
    refine isSelfDual_of_isSelfOrthogonal_of_card_sq horth ?_
    rw [example1Code_card, ← pow_mul]
    congr 1
    ring
  have heven : IsDoublyEven C := by
    rw [isDoublyEven_iff]
    refine ⟨hk, fun c hc ↦ ?_⟩
    obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod k)).mp hc
    let κ : Fin (4 * n) → ℤ := fun i ↦ ((x i).val : ℤ)
    let v : Fin (8 * n) → ℤ := ∑ i : Fin (4 * n), κ i • GInt i
    have hv_mod : modKHom k (8 * n) v = c := by
      ext col
      rw [← hx, modKHom_apply]
      dsimp only [v]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [κ, GInt]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, intCast_example1GenMatrix]
    have hcongr : (∑ col : Fin (8 * n), ((c col).val : ℤ) ^ 2) ≡
        ∑ col : Fin (8 * n), v col ^ 2 [ZMOD (2 * k : ℤ)] := by
      refine int_sum_sq_modEq_two_mul hk fun col ↦ ?_
      rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hcol := congrFun hv_mod col
      simp only [modKHom_apply] at hcol
      simp [hcol]
    have hsum_v : ∑ col : Fin (8 * n), v col ^ 2 =
        (2 * (k : ℤ)) * ∑ i : Fin (4 * n), κ i ^ 2 := by
      have hdot : ∑ col : Fin (8 * n), v col ^ 2 = v ⬝ᵥ v := by
        simp [dotProduct, pow_two]
      rw [hdot]
      change (∑ i : Fin (4 * n), κ i • GInt i) ⬝ᵥ (∑ j : Fin (4 * n), κ j • GInt j) = _
      rw [sum_smul_dotProduct]
      simp only [dotProduct_sum_smul, hrow_dot_int, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hdvd_v : (2 * (k : ℤ)) ∣ ∑ col : Fin (8 * n), v col ^ 2 := ⟨_, hsum_v⟩
    have hdvd_c : (2 * (k : ℤ)) ∣ ∑ col : Fin (8 * n), ((c col).val : ℤ) ^ 2 :=
      hcongr.dvd_iff.mpr hdvd_v
    rw [euclideanWeight_def]
    exact_mod_cast hdvd_c
  exact (isTypeII_iff C).mpr ⟨hdual, heven⟩

/-- For every even `k > 0` and every `n : ℕ`, Lagrange's four-square theorem yields integers
`a, b, c, d` with `1 + a^2 + b^2 + c^2 + d^2 = 2k` whose matrix `G = (I_{4n}, M_{4n})` generates a
Type II code of length `8n` and cardinality `k^(4n)` over `ZMod k`. -/
theorem example1_typeII_code {k : ℕ} (hk_pos : 0 < k) (hk : Even k) (n : ℕ) :
    ∃ a b c d : ℤ, 1 + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2 * (k : ℤ) ∧
      IsTypeII (example1Code k n (a : ZMod k) (b : ZMod k) (c : ZMod k) (d : ZMod k)) ∧
      Nat.card (example1Code k n (a : ZMod k) (b : ZMod k) (c : ZMod k) (d : ZMod k)) =
        k ^ (4 * n) := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares (2 * k - 1)
  have h1 : 1 ≤ 2 * k := by omega
  have hZ : 1 + (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = 2 * (k : ℤ) := by
    have hnat : 1 + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2 * k := by omega
    exact_mod_cast hnat
  have : NeZero k := ⟨hk_pos.ne'⟩
  exact ⟨a, b, c, d, hZ, example1Code_isTypeII hk hZ, example1Code_card _ _ _ _⟩

end Example1

section Proposition3

private theorem thetaSeries_S_smul_euclidean {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (z : ℍ) :
    ZLattice.thetaSeries L (ModularGroup.S • z) =
      (ZLattice.covolume L : ℂ)⁻¹ * ((z : ℂ) / Complex.I) ^ ((n : ℂ) / 2) *
        ZLattice.thetaSeries (ZLattice.dual L) z := by
  generalize hσ : ModularGroup.S • z = σ
  have hστ : (σ : ℂ) = -(z : ℂ)⁻¹ := by
    rw [← hσ, UpperHalfPlane.modular_S_smul]
    simp [inv_neg]
  have hb : 0 < (-(Real.pi * Complex.I * (σ : ℂ))).re := by
    simpa using mul_pos Real.pi_pos σ.im_pos
  have hg : (SchwartzMap.gaussian hb : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x ↦ Complex.exp (Real.pi * Complex.I * (‖x‖ ^ 2 : ℝ) * (σ : ℂ)) := by
    ext x
    rw [SchwartzMap.gaussian_apply]
    push_cast
    ring_nf
  have harg : ((z : ℂ) / Complex.I).arg ≠ Real.pi := by
    rw [Ne, Complex.arg_eq_pi_iff, not_and_or, not_lt]
    left
    simpa [Complex.div_I] using z.im_pos.le
  have hF (m : EuclideanSpace ℝ (Fin n)) :
      𝓕 (SchwartzMap.gaussian hb : EuclideanSpace ℝ (Fin n) → ℂ) m =
        ((z : ℂ) / Complex.I) ^ ((n : ℂ) / 2) *
          Complex.exp (Real.pi * Complex.I * (‖m‖ ^ 2 : ℝ) * (z : ℂ)) := by
    have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
    rw [hg, TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul σ.im_pos, finrank_euclideanSpace_fin,
      hστ]
    have hratio : -(z : ℂ)⁻¹ / Complex.I = ((z : ℂ) / Complex.I)⁻¹ := by
      field_simp
      ring_nf
      simp [Complex.I_sq]
    have hpow : (((z : ℂ) / Complex.I)⁻¹) ^ (-(n : ℂ) / 2) =
        ((z : ℂ) / Complex.I) ^ ((n : ℂ) / 2) := by
      rw [neg_div, Complex.inv_cpow _ _ harg, Complex.cpow_neg, inv_inv]
    have hexp : (-1 : ℂ) / -(z : ℂ)⁻¹ = (z : ℂ) := by
      field_simp
    rw [hratio, hpow, hexp]
  calc
    ZLattice.thetaSeries L σ
      = ∑' ℓ : L, (SchwartzMap.gaussian hb : EuclideanSpace ℝ (Fin n) → ℂ) (0 + ℓ) := by
        rw [ZLattice.thetaSeries_apply, hg]
        simp
    _ = (ZLattice.covolume L MeasureTheory.volume : ℂ)⁻¹ *
          ∑' m : ZLattice.dual L, ((z : ℂ) / Complex.I) ^ ((n : ℂ) / 2) *
            Complex.exp (Real.pi * Complex.I * (‖(m : EuclideanSpace ℝ (Fin n))‖ ^ 2 : ℝ) *
              (z : ℂ)) := by
        rw [SchwartzMap.tsum_eq_tsum_dual_fourier]
        congr 1
        refine tsum_congr fun m ↦ ?_
        rw [hF]
        simp
    _ = (ZLattice.covolume L MeasureTheory.volume : ℂ)⁻¹ *
          ((z : ℂ) / Complex.I) ^ ((n : ℂ) / 2) *
          ZLattice.thetaSeries (ZLattice.dual L) z := by
        rw [tsum_mul_left, ← mul_assoc, ZLattice.thetaSeries_apply]

/-- Theta-series inversion formula for the Construction A lattice `Γ_C` in arbitrary dimension
`n`: `ϑ_{Γ_C}(-1/z) = covolume(Γ_C)⁻¹ (z/i)^{n/2} ϑ_{Γ_C^*}(z)`. -/
theorem prop3_thetaSeries_neg_inv {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (z : ℍ) :
    ZLattice.thetaSeries (constructionALattice C) (ModularGroup.S • z) =
      (ZLattice.covolume (constructionALattice C) : ℂ)⁻¹ *
        ((z : ℂ) / Complex.I) ^ ((n : ℂ) / 2) *
        ZLattice.thetaSeries (ZLattice.dual (constructionALattice C)) z :=
  thetaSeries_S_smul_euclidean (constructionALattice C) z

end Proposition3

section Proposition2

/-- Characterization of level-one modular forms of weight `m`: `f : ℍ → ℂ` is the coercion of a
modular form for `SL(2, ℤ)` if and only if it is holomorphic on `ℍ`, satisfies the weight-`m`
automorphy transformation law `f (g • z) = (g 1 0 * z + g 1 1)^m * f z` for all `g ∈ SL(2, ℤ)`,
and is bounded as `Im z → ∞`. -/
theorem modularForm_levelOne_iff_def6 {m : ℤ} {f : ℍ → ℂ} :
    (∃ F : ModularForm 𝒮ℒ m, ⇑F = f) ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
        (∀ (g : SL(2, ℤ)) (z : ℍ),
          f (g • z) = ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) ^ m * f z) ∧
        UpperHalfPlane.IsBoundedAtImInfty f := by
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨F.holo', ?_, ?_⟩
    · intro g z
      have hg : ((g : GL (Fin 2) ℝ)) ∈ 𝒮ℒ := ⟨g, rfl⟩
      have heq := SlashInvariantForm.slash_action_eqn' F hg z
      rw [← ModularGroup.sl_moeb] at heq
      exact heq
    · have hc : IsCusp OnePoint.infty 𝒮ℒ := Fact.out
      have hbdd := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mp (F.bdd_at_cusps' hc) 1
        (by simp)
      simpa using hbdd
  · rintro ⟨hholo, hslash, hbdd⟩
    have hslash_op : ∀ g : SL(2, ℤ), f ∣[m] g = f := by
      intro g
      ext z
      exact (ModularForm.slash_action_eq'_iff m f g z).mpr (hslash g z)
    refine ⟨{
      toFun := f
      slash_action_eq' := fun A hA ↦ by
        obtain ⟨g, rfl⟩ := hA
        exact hslash_op g
      holo' := hholo
      bdd_at_cusps' := fun hc ↦ (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦ by
        rw [hslash_op γ]
        exact hbdd
    }, rfl⟩

/-- The length `n` of a `k`-ary Type II code is divisible by `8`. -/
theorem prop2_eight_dvd_length {k n : ℕ} [NeZero k]
    {C : TauCeti.LinearCode (ZMod k) (Fin n)} (hC : IsTypeII C) : 8 ∣ n := by
  obtain ⟨hDual, hDE⟩ := (isTypeII_iff C).mp hC
  have hk : Even k := ((isDoublyEven_iff C).mp hDE).1
  have hEven : ZLattice.IsEven (constructionALattice C) :=
    (prop1_doublyEven_iff_isEven hk C).mp hDE
  have hUnimod : ZLattice.IsUnimodular (constructionALattice C) :=
    (prop1_selfDual_iff_isUnimodular C).mp hDual
  simpa [finrank_euclideanSpace_fin] using hEven.eight_dvd_finrank hUnimod

/-- The theta series of the Construction A lattice of a Type II code `C ⊆ (ZMod k)^n` as a
level-one modular form of weight `n / 2`. -/
noncomputable def prop2_modularForm {k n : ℕ} [NeZero k]
    {C : TauCeti.LinearCode (ZMod k) (Fin n)} (hC : IsTypeII C) :
    ModularForm 𝒮ℒ (n / 2 : ℕ) :=
  ZLattice.thetaForm
    ((prop1_doublyEven_iff_isEven ((isDoublyEven_iff C).mp ((isTypeII_iff C).mp hC).2).1 C).mp
      ((isTypeII_iff C).mp hC).2)
    ((prop1_selfDual_iff_isUnimodular C).mp ((isTypeII_iff C).mp hC).1)
    (by
      have h8 := prop2_eight_dvd_length hC
      rw [finrank_euclideanSpace_fin]
      omega)

@[simp]
theorem coe_prop2_modularForm {k n : ℕ} [NeZero k]
    {C : TauCeti.LinearCode (ZMod k) (Fin n)} (hC : IsTypeII C) :
    ⇑(prop2_modularForm hC) = ZLattice.thetaSeries (constructionALattice C) :=
  ZLattice.coe_thetaForm _ _ _

/-- Holomorphicity on `ℍ` of the theta series of a Type II code. -/
theorem prop2_thetaSeries_holomorphic {k n : ℕ} [NeZero k]
    {C : TauCeti.LinearCode (ZMod k) (Fin n)} (hC : IsTypeII C) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ZLattice.thetaSeries (constructionALattice C)) :=
  (modularForm_levelOne_iff_def6.mp ⟨prop2_modularForm hC, coe_prop2_modularForm hC⟩).1

/-- Modular transformation law `ϑ_{Γ_C}(g • z) = (cz + d)^(n/2) ϑ_{Γ_C}(z)` for all
`g ∈ SL(2, ℤ)` when `C` is a Type II code. -/
theorem prop2_thetaSeries_slash_action {k n : ℕ} [NeZero k]
    {C : TauCeti.LinearCode (ZMod k) (Fin n)} (hC : IsTypeII C)
    (g : SL(2, ℤ)) (z : ℍ) :
    ZLattice.thetaSeries (constructionALattice C) (g • z) =
      ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) ^ (n / 2 : ℕ) *
        ZLattice.thetaSeries (constructionALattice C) z := by
  have hmod :=
    (modularForm_levelOne_iff_def6.mp ⟨prop2_modularForm hC, coe_prop2_modularForm hC⟩).2.1 g z
  rwa [zpow_natCast] at hmod

/-- Boundedness at `i∞` of the theta series of a Type II code. -/
theorem prop2_thetaSeries_isBoundedAtImInfty {k n : ℕ} [NeZero k]
    {C : TauCeti.LinearCode (ZMod k) (Fin n)} (hC : IsTypeII C) :
    UpperHalfPlane.IsBoundedAtImInfty (ZLattice.thetaSeries (constructionALattice C)) :=
  (modularForm_levelOne_iff_def6.mp ⟨prop2_modularForm hC, coe_prop2_modularForm hC⟩).2.2

end Proposition2

end Papers.arxiv_2504_12604
