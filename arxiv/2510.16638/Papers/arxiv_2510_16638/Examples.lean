module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Nistiuk, Yulia Zaitseva, "Root
   monoids and active algebraic groups", arXiv:2510.16638, https://arxiv.org/abs/2510.16638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16638.Defs
public import Papers.arxiv_2510_16638.DemazureRoots
public import Papers.arxiv_2510_16638.RootMonoid
public import Papers.arxiv_2510_16638.Center
public import TauCeti.Geometry.Toric.Algebraic.Regular
public import TauCeti.Geometry.Toric.Algebraic.Ray.Face

import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

/-!
# Examples of Root Monoids, Centers, and Section 9 Counterexamples

Formalization of Section 6 (affine space $\mathbb{A}^n$ and the cylinder over a quadratic cone
$X = \{x_1 x_2 = x_4 x_5\} \subseteq \mathbb{A}^5$), Example 9.5 (center of the root monoid on the
cylinder over a quadratic cone), and formal counterexamples documenting the hypotheses needed in
Lemma 9.3 and Remark 9.4 from Nistiuk and Zaitseva, *Root monoids and active algebraic groups*
(`arXiv:2510.16638`), using standard Lean axioms.

## Main declarations

- Standard lattice: `intCastHom`, `coordChar`, `coordCharEquiv`.
- Affine space $\mathbb{A}^n$: `orthantCone`, `orthantFaceCone`, `orthantRayEquiv`,
  `orthantFaceRayEquiv`, `affineRoot`, `isCompatibleRootFamily_affine`,
  `affine_compatible_characterization`, `affineToricPointEquiv`, `affineRootMul_apply`,
  `affineRootMonoid_active_iff`, `example_6_1_nonactive_A4`, `example_6_1_active_A4`.
- Quadratic cylinder: `quadCylGen`, `quadCylCone`, `quadCylTau`, `quadCylTauRayEquiv`,
  `quadCylDualGen`, `quadCylDualGen_relation`, `quadCylPointEquiv`, `quadCylRoot`,
  `isCompatibleRootFamily_quadCyl`, `quadCylRootMul_apply`, `quadCyl_active_iff`.
- Center & counterexamples: `example_9_5_quadCyl_center`, `example_9_5_implied_fifth_eq`,
  `lemma_9_3_counterexample_without_orbitClosure`, `remark_9_4_counterexample_nonactive`.
-/

public section

open TauCeti.Toric

namespace Papers.arxiv_2510_16638

/-- The standard integral lattice embedding $\mathbb{Z}^n \hookrightarrow \mathbb{R}^n$. -/
abbrev intCastHom (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℝ) := (Int.castAddHom ℝ).compLeft (Fin n)

/-- The lattice character $\mathbb{Z}^n \to \mathbb{Z}$ given by dot product with $v$. -/
def coordChar {n : ℕ} (v : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun w := ∑ j : Fin n, v j * w j
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]

/-- Definitional unfolding of `coordChar`. -/
theorem coordChar_def {n : ℕ} (v : Fin n → ℤ) :
    (coordChar v : (Fin n → ℤ) → ℤ) = fun w => ∑ j : Fin n, v j * w j := by rfl

theorem coordChar_apply {n : ℕ} (v w : Fin n → ℤ) : coordChar v w = ∑ j : Fin n, v j * w j := by rfl

@[simp] theorem coordChar_single {n : ℕ} (v : Fin n → ℤ) (j : Fin n) :
    coordChar v (Pi.single j (1 : ℤ)) = v j := by
  classical
  rw [coordChar_apply, Finset.sum_eq_single j (fun _ _ h => by simp [h])
    (fun h => absurd (Finset.mem_univ j) h)]; simp

theorem coordChar_add {n : ℕ} (u v : Fin n → ℤ) : coordChar (u + v) = coordChar u + coordChar v :=
  AddMonoidHom.ext fun _ => by simp [coordChar_apply, add_mul, Finset.sum_add_distrib]

theorem coordChar_sub {n : ℕ} (u v : Fin n → ℤ) : coordChar (u - v) = coordChar u - coordChar v :=
  AddMonoidHom.ext fun _ => by simp [coordChar_apply, sub_mul, Finset.sum_sub_distrib]

theorem coordChar_zsmul {n : ℕ} (c : ℤ) (v : Fin n → ℤ) : coordChar (c • v) = c • coordChar v :=
  AddMonoidHom.ext fun w => by
    simp only [coordChar_apply, AddMonoidHom.zsmul_apply, zsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by change (c * v j) * w j = c * (v j * w j); ring

theorem coordChar_eq_self {n : ℕ} (m : (Fin n → ℤ) →+ ℤ) :
    coordChar (fun j : Fin n => m (Pi.single j (1 : ℤ))) = m :=
  AddMonoidHom.ext fun w => by
    have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : ℤ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    rw [map_sum, coordChar_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm]

/-- Linear equivalence identifying $\mathbb{Z}^n$ with the dual lattice
$\mathrm{Hom}_{\mathbb{Z}}(\mathbb{Z}^n, \mathbb{Z})$. -/
def coordCharEquiv (n : ℕ) : (Fin n → ℤ) ≃ₗ[ℤ] ((Fin n → ℤ) →+ ℤ) where
  toFun := coordChar
  invFun m j := m (Pi.single j 1)
  map_add' := coordChar_add
  map_smul' := coordChar_zsmul
  left_inv v := by ext j; simp
  right_inv := coordChar_eq_self

@[simp] theorem coordCharEquiv_apply {n : ℕ} (v : Fin n → ℤ) :
    coordCharEquiv n v = coordChar v := by rfl

@[simp] theorem coordCharEquiv_symm_apply {n : ℕ} (m : (Fin n → ℤ) →+ ℤ) (j : Fin n) :
    (coordCharEquiv n).symm m j = m (Pi.single j (1 : ℤ)) := by rfl

private theorem intCastHom_single_one {n : ℕ} (j : Fin n) :
    intCastHom n (Pi.single j (1 : ℤ)) = Pi.single j (1 : ℝ) := by
  classical
  ext k; change (Pi.single (M := fun _ : Fin n => ℤ) j 1 k : ℝ) = Pi.single (M := fun _ => ℝ) j 1 k
  by_cases h : k = j <;> simp [h]

private theorem linearIndependent_single_real (n : ℕ) :
    LinearIndependent ℝ (fun j : Fin n => (Pi.single j (1 : ℝ) : Fin n → ℝ)) := by
  rw [← funext (Pi.basisFun_apply ℝ (Fin n))]; exact (Pi.basisFun ℝ (Fin n)).linearIndependent

private theorem linearIndependent_castLE_single_real {n k : ℕ} (hk : k ≤ n) :
    LinearIndependent ℝ (fun r : Fin k => (Pi.single (Fin.castLE hk r) (1 : ℝ) : Fin n → ℝ)) :=
  (linearIndependent_single_real n).comp (Fin.castLE hk) (Fin.castLE_injective hk)

/-- The standard positive orthant cone $\sigma = \mathrm{cone}(e_1, \dots, e_n) \subseteq
\mathbb{R}^n$ defining affine space $\mathbb{A}^n$. -/
def orthantCone (n : ℕ) : PointedCone ℝ (Fin n → ℝ) :=
  PointedCone.hull ℝ (Set.range fun j : Fin n => (Pi.single j (1 : ℝ) : Fin n → ℝ))

/-- Definitional unfolding of `orthantCone`. -/
theorem orthantCone_def (n : ℕ) : orthantCone n =
    PointedCone.hull ℝ (Set.range fun j : Fin n => (Pi.single j (1 : ℝ) : Fin n → ℝ)) := by rfl

/-- The $k$-dimensional standard coordinate face $\tau = \mathrm{cone}(e_1, \dots, e_k)$ of
`orthantCone n`. -/
def orthantFaceCone (n k : ℕ) (hk : k ≤ n) : PointedCone ℝ (Fin n → ℝ) :=
  PointedCone.hull ℝ (Set.range fun r : Fin k => (Pi.single (Fin.castLE hk r) 1 : Fin n → ℝ))

/-- Definitional unfolding of `orthantFaceCone`. -/
theorem orthantFaceCone_def (n k : ℕ) (hk : k ≤ n) : orthantFaceCone n k hk = PointedCone.hull ℝ
    (Set.range fun r : Fin k => (Pi.single (Fin.castLE hk r) (1 : ℝ) : Fin n → ℝ)) := by rfl

/-- The positive orthant cone `orthantCone n` is regular with respect to the standard lattice. -/
theorem isRegularCone_orthantCone (n : ℕ) : IsRegularCone (intCastHom n) (orthantCone n) := by
  rw [orthantCone_def, ← show intCastHom n '' (Pi.basisFun ℤ (Fin n) '' Set.univ) =
      Set.range (fun j : Fin n => (Pi.single j (1 : ℝ) : Fin n → ℝ)) by
    ext x; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_range]
    exact ⟨fun ⟨_, ⟨j, rfl⟩, h⟩ => ⟨j, by rw [← h, Pi.basisFun_apply, intCastHom_single_one]⟩,
      fun ⟨j, h⟩ => ⟨Pi.basisFun ℤ (Fin n) j, ⟨j, rfl⟩, by
        rw [Pi.basisFun_apply, intCastHom_single_one, h]⟩⟩]
  exact isRegularCone_hull_image_basis (isIntegralLattice_intCast n) (Pi.basisFun ℤ (Fin n)) _

/-- The positive orthant cone `orthantCone n` is a toric cone. -/
theorem isToricCone_orthantCone (n : ℕ) : IsToricCone (intCastHom n) (orthantCone n) :=
  (isRegularCone_orthantCone n).toIsToricCone

/-- The $k$-dimensional coordinate cone `orthantFaceCone n k hk` is a face of `orthantCone n`. -/
theorem orthantFaceCone_isFaceOf (n k : ℕ) (hk : k ≤ n) :
    (orthantFaceCone n k hk).IsFaceOf (orthantCone n) := by
  rw [orthantFaceCone_def, ← show (fun j : Fin n => (Pi.single j (1 : ℝ) : Fin n → ℝ)) ''
      Set.range (Fin.castLE hk) =
      Set.range (fun r : Fin k => (Pi.single (Fin.castLE hk r) (1 : ℝ) : Fin n → ℝ)) by
    ext x; simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, ⟨r, rfl⟩, hx⟩ => ⟨r, hx⟩, fun ⟨r, hx⟩ => ⟨Fin.castLE hk r, ⟨r, rfl⟩, hx⟩⟩]
  exact PointedCone.isFaceOf_hull_image (linearIndependent_single_real n) (orthantCone_def n) _

/-- Every standard coordinate face `orthantFaceCone n k hk` is a regular cone. -/
theorem isRegularCone_orthantFaceCone (n k : ℕ) (hk : k ≤ n) :
    IsRegularCone (intCastHom n) (orthantFaceCone n k hk) :=
  (isRegularCone_orthantCone n).of_isFaceOf (orthantFaceCone_isFaceOf n k hk)

/-- Bijection between rays of `orthantCone n` and coordinates `Fin n`. -/
noncomputable def orthantRayEquiv (n : ℕ) : ToricRay (orthantCone n) ≃ Fin n :=
  toricRayEquivOfLinearIndependent (fun j : Fin n => (Pi.single j (1 : ℝ) : Fin n → ℝ))
    (linearIndependent_single_real n) (orthantCone_def n)

/-- Bijection between rays of `orthantFaceCone n k hk` and coordinates `Fin k`. -/
noncomputable def orthantFaceRayEquiv (n k : ℕ) (hk : k ≤ n) :
    ToricRay (orthantFaceCone n k hk) ≃ Fin k :=
  toricRayEquivOfLinearIndependent
    (fun r : Fin k => (Pi.single (Fin.castLE hk r) (1 : ℝ) : Fin n → ℝ))
    (linearIndependent_castLE_single_real hk) (orthantFaceCone_def n k hk)

/-- Scoped `Fintype` instance on the rays of `orthantFaceCone n k hk`. -/
noncomputable scoped instance instFintypeToricRayOrthantFaceCone (n k : ℕ) (hk : k ≤ n) :
    Fintype (ToricRay (orthantFaceCone n k hk)) :=
  Fintype.ofEquiv (Fin k) (orthantFaceRayEquiv n k hk).symm

/-- The primitive generator of a ray of `orthantCone n` is the standard basis vector $e_j$. -/
theorem primitiveGenerator_orthantCone (n : ℕ) (ρ : ToricRay (orthantCone n)) :
    primitiveGenerator (isIntegralLattice_intCast n) (isToricCone_orthantCone n) ρ =
      Pi.single (orthantRayEquiv n ρ) (1 : ℤ) :=
  (IsPrimitiveGenerator.eq_primitiveGenerator (isPrimitiveGenerator_iff.mpr
    ⟨intCastHom_single_one _ ▸ (apply_mem_iff_toricRayEquivOfLinearIndependent _
        (linearIndependent_single_real n) (orthantCone_def n) ρ _).mpr rfl,
     by simpa [Pi.basisFun_apply] using (Pi.basisFun ℤ (Fin n)).isPrimitive (orthantRayEquiv n ρ)⟩)
    (isIntegralLattice_intCast n) (isToricCone_orthantCone n)).symm

/-- The primitive generator of a ray of `orthantFaceCone n k hk` is the standard basis vector
$e_r$ ($r < k$). -/
theorem primitiveGenerator_orthantFaceCone (n k : ℕ) (hk : k ≤ n)
    (ρ : ToricRay (orthantFaceCone n k hk)) :
    primitiveGenerator (isIntegralLattice_intCast n)
        ((isToricCone_orthantCone n).of_isFaceOf (orthantFaceCone_isFaceOf n k hk)) ρ =
      Pi.single (Fin.castLE hk (orthantFaceRayEquiv n k hk ρ)) (1 : ℤ) :=
  (IsPrimitiveGenerator.eq_primitiveGenerator (isPrimitiveGenerator_iff.mpr
    ⟨intCastHom_single_one _ ▸ (apply_mem_iff_toricRayEquivOfLinearIndependent _
        (linearIndependent_castLE_single_real hk) (orthantFaceCone_def n k hk) ρ _).mpr rfl,
     by simpa [Pi.basisFun_apply] using
        (Pi.basisFun ℤ (Fin n)).isPrimitive (Fin.castLE hk (orthantFaceRayEquiv n k hk ρ))⟩)
    (isIntegralLattice_intCast n) _).symm

theorem orthantRayEquiv_faceEmbedding {n k : ℕ} (hk : k ≤ n)
    (ρ : ToricRay (orthantFaceCone n k hk)) :
    orthantRayEquiv n (ToricRay.faceEmbedding (orthantFaceCone_isFaceOf n k hk) ρ) =
      Fin.castLE hk (orthantFaceRayEquiv n k hk ρ) := by
  have h1 := primitiveGenerator_faceEmbedding (isIntegralLattice_intCast n)
    (isToricCone_orthantCone n) (orthantFaceCone_isFaceOf n k hk) ρ
  rw [primitiveGenerator_orthantCone, primitiveGenerator_orthantFaceCone] at h1
  by_contra hne
  have h0 := congrFun h1 (Fin.castLE hk (orthantFaceRayEquiv n k hk ρ)); simp [hne] at h0

/-- Coordinate vector of a Demazure root on $\mathbb{A}^n$ compatible with the $k$-dimensional
coordinate face `orthantFaceCone n k hk`. -/
def affineRootVec {n k : ℕ} (hk : k ≤ n) (a : Fin k → Fin (n - k) → ℕ)
    (r : Fin k) (j : Fin n) : ℤ :=
  if hj : j.1 < k then if j.1 = r.1 then -1 else 0 else (a r ⟨j.1 - k, by omega⟩ : ℤ)

/-- The family of Demazure roots on $\mathbb{A}^n$ parametrized by nonnegative integer exponents
`a : Fin k → Fin (n - k) → ℕ`. -/
noncomputable def affineRoot {n k : ℕ} (hk : k ≤ n) (a : Fin k → Fin (n - k) → ℕ) :
    ToricRay (orthantFaceCone n k hk) → ((Fin n → ℤ) →+ ℤ) :=
  fun ρ => coordChar (affineRootVec hk a (orthantFaceRayEquiv n k hk ρ))

/-- Definitional unfolding of `affineRoot`. -/
theorem affineRoot_def {n k : ℕ} (hk : k ≤ n) (a : Fin k → Fin (n - k) → ℕ)
    (ρ : ToricRay (orthantFaceCone n k hk)) :
    affineRoot hk a ρ = coordChar (affineRootVec hk a (orthantFaceRayEquiv n k hk ρ)) := by rfl

/-- Any pair of exponent tables `a, b : Fin k → Fin (n - k) → ℕ` yields a compatible family of
Demazure roots on `(orthantCone n, orthantFaceCone n k hk)`. -/
theorem isCompatibleRootFamily_affine {n k : ℕ} (hk : k ≤ n) (a b : Fin k → Fin (n - k) → ℕ) :
    IsCompatibleRootFamily (isIntegralLattice_intCast n) (isToricCone_orthantCone n)
      (orthantFaceCone_isFaceOf n k hk) (affineRoot hk a) (affineRoot hk b) := by
  let L := isIntegralLattice_intCast n; let hσ := isToricCone_orthantCone n
  let hτ := orthantFaceCone_isFaceOf n k hk
  have hroot : ∀ c ρ, IsDemazureRoot L hσ (ToricRay.faceEmbedding hτ ρ) (affineRoot hk c ρ) := by
    intro c ρ; rw [isDemazureRoot_iff]; refine ⟨?_, fun ρ' hne => ?_⟩
    · rw [primitiveGenerator_orthantCone, orthantRayEquiv_faceEmbedding, affineRoot_def,
        coordChar_single]; simp [affineRootVec]
    · rw [primitiveGenerator_orthantCone, affineRoot_def, coordChar_single]
      have hne_idx : orthantRayEquiv n ρ' ≠ Fin.castLE hk (orthantFaceRayEquiv n k hk ρ) :=
        fun hEq => hne ((orthantRayEquiv n).injective
          (hEq.trans (orthantRayEquiv_faceEmbedding hk ρ).symm))
      unfold affineRootVec; split_ifs with hlt heq
      · exact absurd (Fin.ext heq) hne_idx
      · exact le_rfl
      · exact Int.natCast_nonneg _
  have hpair : ∀ c ρ ρ', ρ' ≠ ρ →
      affineRoot hk c ρ (primitiveGenerator L (hσ.of_isFaceOf hτ) ρ') = 0 := fun c ρ ρ' hne => by
    rw [primitiveGenerator_orthantFaceCone, affineRoot_def, coordChar_single]
    simp [affineRootVec, show (orthantFaceRayEquiv n k hk ρ').1 ≠ (orthantFaceRayEquiv n k hk ρ).1
      from fun hEq => hne ((orthantFaceRayEquiv n k hk).injective (Fin.ext hEq))]
  exact ⟨hroot a, hroot b, hpair a, hpair b⟩

/-- Conversely, every compatible family of Demazure roots on
`(orthantCone n, orthantFaceCone n k hk)` has the form `(affineRoot hk a, affineRoot hk b)`. -/
theorem affine_compatible_characterization {n k : ℕ} (hk : k ≤ n)
    {e₁ e₂ : ToricRay (orthantFaceCone n k hk) → ((Fin n → ℤ) →+ ℤ)}
    (hcomp : IsCompatibleRootFamily (isIntegralLattice_intCast n)
      (isToricCone_orthantCone n) (orthantFaceCone_isFaceOf n k hk) e₁ e₂) :
    ∃ a b : Fin k → Fin (n - k) → ℕ, e₁ = affineRoot hk a ∧ e₂ = affineRoot hk b := by
  let L := isIntegralLattice_intCast n; let hσ := isToricCone_orthantCone n
  let hτ := orthantFaceCone_isFaceOf n k hk
  let extract (e : ToricRay (orthantFaceCone n k hk) → ((Fin n → ℤ) →+ ℤ)) :
      Fin k → Fin (n - k) → ℕ := fun r j =>
    (e ((orthantFaceRayEquiv n k hk).symm r) (Pi.single ⟨k + j.1, by omega⟩ (1 : ℤ))).toNat
  have hchar : ∀ e, (∀ ρ, IsDemazureRoot L hσ (ToricRay.faceEmbedding hτ ρ) (e ρ)) →
      (∀ ρ ρ', ρ' ≠ ρ → e ρ (primitiveGenerator L (hσ.of_isFaceOf hτ) ρ') = 0) →
      e = affineRoot hk (extract e) := by
    intro e hdem hne; funext ρ
    rw [← coordChar_eq_self (e ρ), affineRoot_def]; congr 1; funext j
    set r := orthantFaceRayEquiv n k hk ρ
    have hρ : (orthantFaceRayEquiv n k hk).symm r = ρ :=
      (orthantFaceRayEquiv n k hk).symm_apply_apply ρ
    simp only [affineRootVec]; split_ifs with hj hEq
    · have hself := ((isDemazureRoot_iff _ _ _ _).mp (hdem ρ)).1
      rw [primitiveGenerator_orthantCone, orthantRayEquiv_faceEmbedding] at hself
      simpa [show j = Fin.castLE hk r from Fin.ext hEq] using hself
    · let ρ' := (orthantFaceRayEquiv n k hk).symm ⟨j.1, hj⟩
      have hz := hne ρ ρ' fun h =>
        hEq (congrArg Fin.val (by simpa [ρ'] using congrArg (orthantFaceRayEquiv n k hk) h))
      rw [primitiveGenerator_orthantFaceCone] at hz; simpa [ρ', Fin.castLE] using hz
    · let ρ_j := (orthantRayEquiv n).symm j
      have hρ_ne : ρ_j ≠ ToricRay.faceEmbedding hτ ρ := fun h => by
        have h' := congrArg (orthantRayEquiv n) h
        rw [Equiv.apply_symm_apply, orthantRayEquiv_faceEmbedding] at h'
        have := congrArg Fin.val h'; dsimp at this; omega
      have hnn := ((isDemazureRoot_iff _ _ _ _).mp (hdem ρ)).2 ρ_j hρ_ne
      rw [primitiveGenerator_orthantCone] at hnn; simp only [ρ_j, Equiv.apply_symm_apply] at hnn
      simp only [extract, hρ, show (⟨k + (j.1 - k), by omega⟩ : Fin n) = j from
        Fin.ext (by dsimp; omega)]
      exact (Int.toNat_of_nonneg hnn).symm
  exact ⟨extract e₁, extract e₂, hchar e₁ hcomp.isDemazureRoot_fst hcomp.pairing_fst_ne,
    hchar e₂ hcomp.isDemazureRoot_snd hcomp.pairing_snd_ne⟩

/-- The $j$-th standard dual semigroup generator $u_j \in S_\sigma$ on $\mathbb{A}^n$. -/
def orthantDualGen (n : ℕ) (j : Fin n) :
    dualSemigroup (isIntegralLattice_intCast n) (orthantCone n) :=
  ⟨coordChar (Pi.single j 1), by
    classical
    rw [mem_dualSemigroup_iff_primitiveGenerator _ (isToricCone_orthantCone n)]
    intro ρ; rw [primitiveGenerator_orthantCone, coordChar_single]
    by_cases h : orthantRayEquiv n ρ = j <;> simp [h]⟩

theorem orthantDualGen_apply (n : ℕ) (j : Fin n) (w : Fin n → ℤ) :
    (orthantDualGen n j).1 w = w j := by
  classical
  change ∑ k : Fin n, (Pi.single j (1 : ℤ) : Fin n → ℤ) k * w k = w j
  rw [Finset.sum_eq_single j (fun _ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ j) h)]
  simp

theorem mem_dualSemigroup_orthantCone_iff {n : ℕ} (m : (Fin n → ℤ) →+ ℤ) :
    m ∈ dualSemigroup (isIntegralLattice_intCast n) (orthantCone n) ↔
      ∀ j : Fin n, 0 ≤ m (Pi.single j (1 : ℤ)) := by
  rw [mem_dualSemigroup_iff_primitiveGenerator _ (isToricCone_orthantCone n)]
  refine ⟨fun h j => ?_, fun h ρ => by rw [primitiveGenerator_orthantCone]; exact h _⟩
  have hρ := h ((orthantRayEquiv n).symm j); rw [primitiveGenerator_orthantCone] at hρ
  simpa using hρ

/-- Identification of the $K$-points of the toric variety attached to `orthantCone n` with
affine $n$-space $\mathbb{A}^n(K) = K^n$. -/
noncomputable def affineToricPointEquiv (K : Type*) [CommRing K] (n : ℕ) :
    ToricPoint K (isIntegralLattice_intCast n) (orthantCone n) ≃ (Fin n → K) where
  toFun x j := x (charMonomial K (orthantDualGen n j))
  invFun v := toricPointEquiv K (isIntegralLattice_intCast n) (orthantCone n)
    { toFun := fun u => ∏ j : Fin n, v j ^ ((Multiplicative.toAdd u).1 (Pi.single j 1)).toNat
      map_one' := by simp
      map_mul' := fun u w => by
        set a := Multiplicative.toAdd u; set b := Multiplicative.toAdd w
        have ha := (mem_dualSemigroup_orthantCone_iff a.1).mp a.2
        have hb := (mem_dualSemigroup_orthantCone_iff b.1).mp b.2
        change (∏ j : Fin n, v j ^ (a.1 (Pi.single j 1) + b.1 (Pi.single j 1)).toNat) = _
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => by
          rw [← pow_add]; congr 1; have := ha j; have := hb j; omega }
  left_inv x := by
    apply toricPoint_ext; intro u
    simp only [toricPointEquiv_apply_charMonomial, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    have hu : u = ∑ j : Fin n, (u.1 (Pi.single j 1)).toNat • orthantDualGen n j := by
      have hnn := (mem_dualSemigroup_orthantCone_iff u.1).mp u.2
      refine Subtype.ext (AddMonoidHom.ext fun w => ?_)
      have hsum : (∑ j : Fin n, (u.1 (Pi.single j 1)).toNat • orthantDualGen n j).1 =
          ∑ j : Fin n, ((u.1 (Pi.single j 1)).toNat • orthantDualGen n j).1 :=
        map_sum (AddSubmonoid.subtype _) _ _
      rw [hsum, show (∑ j : Fin n, ((u.1 (Pi.single j 1)).toNat • orthantDualGen n j).1) w =
          ∑ j : Fin n, ((u.1 (Pi.single j 1)).toNat • orthantDualGen n j).1 w by simp,
        show u.1 w = ∑ j : Fin n, u.1 (Pi.single j 1) * w j by
          simpa [coordChar_apply] using congrArg (fun f : (Fin n → ℤ) →+ ℤ => f w)
            (coordChar_eq_self u.1).symm]
      exact Finset.sum_congr rfl fun j _ => by
        change u.1 (Pi.single j 1) * w j =
          ((u.1 (Pi.single j 1)).toNat : ℤ) * (orthantDualGen n j).1 w
        rw [orthantDualGen_apply, Int.toNat_of_nonneg (hnn j)]
    have hprod : charMonomial K (∑ j : Fin n, (u.1 (Pi.single j 1)).toNat • orthantDualGen n j) =
        ∏ j : Fin n, charMonomial K (orthantDualGen n j) ^ (u.1 (Pi.single j 1)).toNat := by
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => simp
      | cons j s hj ih =>
        rw [Finset.sum_cons, Finset.prod_cons, charMonomial_add, charMonomial_nsmul, ih]
    conv_rhs => rw [hu, hprod, map_prod]
    exact Finset.prod_congr rfl fun j _ => (map_pow x _ _).symm
  right_inv v := by
    classical
    funext j
    simp only [toricPointEquiv_apply_charMonomial, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single j (fun _ _ h => by simp [orthantDualGen_apply, h])
      (fun h => absurd (Finset.mem_univ j) h)]; simp [orthantDualGen_apply]

@[simp] theorem affineToricPointEquiv_apply {K : Type*} [CommRing K] {n : ℕ}
    (x : ToricPoint K (isIntegralLattice_intCast n) (orthantCone n)) (j : Fin n) :
    affineToricPointEquiv K n x j = x (charMonomial K (orthantDualGen n j)) := by rfl

theorem affineToricPointEquiv_charMonomial {K : Type*} [CommRing K] {n : ℕ}
    (x : ToricPoint K (isIntegralLattice_intCast n) (orthantCone n))
    (u : dualSemigroup (isIntegralLattice_intCast n) (orthantCone n)) :
    x (charMonomial K u) =
      ∏ j : Fin n, (affineToricPointEquiv K n x j) ^ (u.1 (Pi.single j (1 : ℤ))).toNat := by
  conv_lhs => rw [← (affineToricPointEquiv K n).symm_apply_apply x]
  simp [affineToricPointEquiv]

/-- Explicit coordinate multiplication formula for a root monoid on affine space $\mathbb{A}^n$:
for $i < k$, $(x * y)_i = x_i y^{\overline{a}_i} + y_i x^{\overline{b}_i}$;
for $i \ge k$, $(x * y)_i = x_i y_i$. -/
theorem affineRootMul_apply {K : Type*} [CommRing K] {n k : ℕ} (hk : k ≤ n)
    (a b : Fin k → Fin (n - k) → ℕ)
    (x y : ToricPoint K (isIntegralLattice_intCast n) (orthantCone n)) (i : Fin n) :
    affineToricPointEquiv K n (rootMul (isCompatibleRootFamily_affine hk a b) x y) i =
      if hi : i.1 < k then
        affineToricPointEquiv K n x i *
            (∏ j : Fin (n - k), affineToricPointEquiv K n y ⟨k + j.1, by omega⟩ ^ a ⟨i.1, hi⟩ j) +
          affineToricPointEquiv K n y i *
            (∏ j : Fin (n - k), affineToricPointEquiv K n x ⟨k + j.1, by omega⟩ ^ b ⟨i.1, hi⟩ j)
      else affineToricPointEquiv K n x i * affineToricPointEquiv K n y i := by
  classical
  let L := isIntegralLattice_intCast n; let hσ := isToricCone_orthantCone n
  let hτ := orthantFaceCone_isFaceOf n k hk; let uᵢ := orthantDualGen n i
  let hcomp := isCompatibleRootFamily_affine hk a b
  rw [affineToricPointEquiv_apply, rootMul_charMonomial, rootMulVal_def]
  split_ifs with hi
  · let r₀ : Fin k := ⟨i.1, hi⟩
    let ρ₀ : ToricRay (orthantFaceCone n k hk) := (orthantFaceRayEquiv n k hk).symm r₀
    have hpair : ∀ ρ, uᵢ.1 (primitiveGenerator L (hσ.of_isFaceOf hτ) ρ) =
        if ρ = ρ₀ then 1 else 0 := fun ρ => by
      rw [primitiveGenerator_orthantFaceCone, orthantDualGen_apply, Pi.single_apply]
      by_cases h : ρ = ρ₀
      · subst h; simp [ρ₀, r₀]
      · simp [h, show i ≠ Fin.castLE hk (orthantFaceRayEquiv n k hk ρ) from fun hEq => h <|
          (orthantFaceRayEquiv n k hk).injective <| by
            simp only [ρ₀, Equiv.apply_symm_apply]; exact Fin.ext (congrArg Fin.val hEq).symm]
    let c₀ : ToricRay (orthantFaceCone n k hk) → ℕ := 0
    let c₁ : ToricRay (orthantFaceCone n k hk) → ℕ := Pi.single ρ₀ 1
    have hc0 : c₀ ∈ rootIndexBox L hσ hτ uᵢ := mem_rootIndexBox_iff.mpr fun _ => Nat.zero_le _
    have hc1 : c₁ ∈ rootIndexBox L hσ hτ uᵢ :=
      mem_rootIndexBox_iff.mpr fun ρ => by rw [hpair ρ]; by_cases h : ρ = ρ₀ <;> simp [c₁, h]
    have hbox : rootIndexBox L hσ hτ uᵢ = {c₀, c₁} := by
      ext c; rw [mem_rootIndexBox_iff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hc => ?_, fun h => h.elim (fun h => h ▸ mem_rootIndexBox_iff.mp hc0)
        (fun h => h ▸ mem_rootIndexBox_iff.mp hc1)⟩
      have hzero : ∀ ρ, ρ ≠ ρ₀ → c ρ = 0 := fun ρ hne => by
        have h := hc ρ; rw [hpair ρ] at h
        simp only [hne, ↓reduceIte, Int.toNat_zero, nonpos_iff_eq_zero] at h; exact h
      have hle : c ρ₀ ≤ 1 := by have h := hc ρ₀; rw [hpair ρ₀] at h; simpa using h
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · left; ext ρ; by_cases h : ρ = ρ₀
        · exact h ▸ h0
        · exact hzero ρ h
      · right; ext ρ; by_cases h : ρ = ρ₀
        · subst h; simp [c₁, h1]
        · simp [c₁, h, hzero ρ h]
    rw [hbox, Finset.sum_pair (fun h => by have := congrFun h ρ₀; simp [c₀, c₁] at this)]
    have hshift_eval : ∀ (c : Fin k → Fin (n - k) → ℕ)
        (u : dualSemigroup L (orthantCone n)) (z : ToricPoint K L (orthantCone n)),
        u.1 = uᵢ.1 + affineRoot hk c ρ₀ → z (charMonomial K u) =
          ∏ j : Fin (n - k), affineToricPointEquiv K n z ⟨k + j.1, by omega⟩ ^ c r₀ j := by
      intro c u z hu; rw [affineToricPointEquiv_charMonomial]
      have heval_j : ∀ m : Fin n, (u.1 (Pi.single m (1 : ℤ))).toNat =
          if hm : m.1 < k then 0 else c r₀ ⟨m.1 - k, by omega⟩ := fun m => by
        rw [hu, AddMonoidHom.add_apply, orthantDualGen_apply, affineRoot_def, coordChar_single]
        simp only [ρ₀, Equiv.apply_symm_apply, affineRootVec, Pi.single_apply]
        by_cases hm : m.1 < k
        · by_cases hmi : i = m
          · subst hmi; simp [hm, r₀]
          · simp [hm, hmi, show m.1 ≠ r₀.1 from fun h => hmi (Fin.ext h.symm)]
        · simp [hm, show i ≠ m from fun h => by subst h; exact hm hi]
      trans ∏ m ∈ (Finset.univ : Finset (Fin n)).filter (fun m => k ≤ m.1),
          affineToricPointEquiv K n z m ^ (u.1 (Pi.single m (1 : ℤ))).toNat
      · symm; refine Finset.prod_subset (Finset.filter_subset _ _) fun m _ hm => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm
          rw [heval_j m]; simp [hm]
      · symm; refine Finset.prod_bij (fun j _ => (⟨k + j.1, by omega⟩ : Fin n)) (fun _ _ => by simp)
          (fun _ _ _ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega))
          (fun m hm => ⟨⟨m.1 - k, by rw [Finset.mem_filter] at hm; omega⟩, Finset.mem_univ _,
            Fin.ext (by rw [Finset.mem_filter] at hm; dsimp; omega)⟩)
          (fun j _ => by simp only [heval_j, show ¬ k + j.1 < k by omega, ↓reduceDIte]
                         congr 2; exact Fin.ext (by dsimp; omega))
    rw [show rootBinomCoeff L hσ hτ uᵢ c₀ = 1 by rw [rootBinomCoeff_def]; simp [c₀],
      show rootBinomCoeff L hσ hτ uᵢ c₁ = 1 by
        rw [rootBinomCoeff_def]
        exact Finset.prod_eq_one fun ρ _ => by rw [hpair ρ]; by_cases h : ρ = ρ₀ <;> simp [c₁, h],
      show rootShiftSnd hcomp uᵢ c₀ = uᵢ from
        Subtype.ext (by rw [rootShiftSnd_coe hcomp hc0]; simp [c₀]),
      show rootShiftFstCompl hcomp uᵢ c₁ = uᵢ from Subtype.ext (by
        rw [rootShiftFstCompl_coe hcomp hc1, Finset.sum_eq_zero fun ρ _ => by
          rw [hpair ρ]; by_cases h : ρ = ρ₀ <;> simp [c₁, h]]; simp),
      hshift_eval a (rootShiftFstCompl hcomp uᵢ c₀) y (by
        rw [rootShiftFstCompl_coe hcomp hc0]; congr 1
        rw [Finset.sum_eq_single ρ₀ (fun ρ _ hne => by simp [hpair ρ, hne, c₀])
          (fun h => absurd (Finset.mem_univ ρ₀) h)]; simp [hpair ρ₀, c₀]),
      hshift_eval b (rootShiftSnd hcomp uᵢ c₁) x (by
        rw [rootShiftSnd_coe hcomp hc1]; congr 1
        rw [Finset.sum_eq_single ρ₀ (fun ρ _ hne => by simp [c₁, hne])
          (fun h => absurd (Finset.mem_univ ρ₀) h)]; simp [c₁])]
    simp only [Nat.cast_one, one_mul, affineToricPointEquiv_apply]; ring
  · have hpair : ∀ ρ, uᵢ.1 (primitiveGenerator L (hσ.of_isFaceOf hτ) ρ) = 0 := fun ρ => by
      rw [primitiveGenerator_orthantFaceCone, orthantDualGen_apply, Pi.single_apply]
      simp [show i ≠ Fin.castLE hk (orthantFaceRayEquiv n k hk ρ) from fun h => by
        have := congrArg Fin.val h; dsimp at this; omega]
    have h0 : (0 : ToricRay (orthantFaceCone n k hk) → ℕ) ∈ rootIndexBox L hσ hτ uᵢ :=
      mem_rootIndexBox_iff.mpr fun _ => Nat.zero_le _
    rw [Finset.sum_eq_single (0 : ToricRay (orthantFaceCone n k hk) → ℕ)
      (fun c hc hne => absurd (funext fun ρ => by
        have hle := mem_rootIndexBox_iff.mp hc ρ
        simp only [hpair ρ, Int.toNat_zero, nonpos_iff_eq_zero] at hle; exact hle) hne)
      (fun h => absurd h0 h), rootBinomCoeff_def,
      show rootShiftSnd hcomp uᵢ 0 = uᵢ from Subtype.ext (by rw [rootShiftSnd_coe hcomp h0]; simp),
      show rootShiftFstCompl hcomp uᵢ 0 = uᵢ from
        Subtype.ext (by rw [rootShiftFstCompl_coe hcomp h0]; simp [uᵢ, hpair])]
    simp [affineToricPointEquiv_apply, uᵢ]

/-- Active criterion for root monoids on affine space $\mathbb{A}^n$: the root monoid is active
iff the exponent difference vectors $\overline{b}_1 - \overline{a}_1, \dots,
\overline{b}_k - \overline{a}_k \in \mathbb{Z}^{n-k}$ are $\mathbb{Z}$-linearly independent. -/
theorem affineRootMonoid_active_iff {n k : ℕ} (hk : k ≤ n) (a b : Fin k → Fin (n - k) → ℕ) :
    LinearIndependent ℤ
        (fun ρ : ToricRay (orthantFaceCone n k hk) => affineRoot hk b ρ - affineRoot hk a ρ) ↔
      LinearIndependent ℤ (fun r : Fin k => fun j : Fin (n - k) => (b r j : ℤ) - (a r j : ℤ)) := by
  let e := orthantFaceRayEquiv n k hk; rw [← linearIndependent_equiv e.symm]
  let φ : (Fin (n - k) → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
    { toFun := fun v j => if hj : j.1 < k then 0 else v ⟨j.1 - k, by omega⟩
      map_add' := fun _ _ => by ext j; dsimp; split_ifs <;> simp
      map_smul' := fun _ _ => by ext j; dsimp; split_ifs <;> simp }
  have hφ_inj : Function.Injective φ := fun u v hEq => funext fun j => by
    have hj := congrFun hEq ⟨k + j.1, by omega⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, show ¬ k + j.1 < k by omega, ↓reduceDIte] at hj
    simpa [show (⟨k + j.1 - k, by omega⟩ : Fin (n - k)) = j from Fin.ext (by dsimp; omega)] using hj
  have hcomp : (fun r : Fin k => affineRoot hk b (e.symm r) - affineRoot hk a (e.symm r)) =
      (coordCharEquiv n).toLinearMap.comp φ ∘
        (fun r : Fin k => fun j : Fin (n - k) => (b r j : ℤ) - (a r j : ℤ)) := by
    funext r; simp only [Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      coordCharEquiv_apply, affineRoot_def, ← coordChar_sub]
    congr 1; funext j; simp only [Pi.sub_apply, affineRootVec, φ, LinearMap.coe_mk, AddHom.coe_mk,
      e, Equiv.apply_symm_apply]; split_ifs <;> ring
  rw [show ((fun ρ => affineRoot hk b ρ - affineRoot hk a ρ) ∘ e.symm) =
        (fun r : Fin k => affineRoot hk b (e.symm r) - affineRoot hk a (e.symm r)) from rfl, hcomp]
  exact LinearMap.linearIndependent_iff_of_injOn _ ((coordCharEquiv n).injective.comp hφ_inj).injOn

/-- First exponent table for the $\mathbb{A}^4$ root monoid examples. -/
def example61NonactiveA : Fin 2 → Fin 2 → ℕ := ![![0, 0], ![1, 0]]

/-- Second exponent table for the non-active root monoid on $\mathbb{A}^4$. -/
def example61NonactiveB : Fin 2 → Fin 2 → ℕ := ![![1, 2], ![3, 4]]

private theorem affineRootMul_A4_eval {K : Type*} [CommRing K] (a b : Fin 2 → Fin 2 → ℕ)
    (x y : ToricPoint K (isIntegralLattice_intCast 4) (orthantCone 4)) :
    let vx := affineToricPointEquiv K 4 x; let vy := affineToricPointEquiv K 4 y
    let vxy := affineToricPointEquiv K 4
      (rootMul (isCompatibleRootFamily_affine (by decide : 2 ≤ 4) a b) x y)
    vxy 0 = vx 0 * (vy 2 ^ a 0 0 * vy 3 ^ a 0 1) + vy 0 * (vx 2 ^ b 0 0 * vx 3 ^ b 0 1) ∧
    vxy 1 = vx 1 * (vy 2 ^ a 1 0 * vy 3 ^ a 1 1) + vy 1 * (vx 2 ^ b 1 0 * vx 3 ^ b 1 1) ∧
    vxy 2 = vx 2 * vy 2 ∧ vxy 3 = vx 3 * vy 3 := by
  refine ⟨?_, ?_, by rw [affineRootMul_apply]; simp, by rw [affineRootMul_apply]; simp⟩ <;>
    (rw [affineRootMul_apply]; simp only [Fin.val_zero, Fin.val_one, Nat.reduceLT, ↓reduceDIte,
      Nat.reduceSub, Fin.prod_univ_two]; rfl)

/-- Non-active root monoid on $\mathbb{A}^4$ with multiplication
$(x_1 + y_1 x_3 x_4^2,\; x_2 y_3 + y_2 x_3^3 x_4^4,\; x_3 y_3,\; x_4 y_4)$. -/
theorem example_6_1_nonactive_A4 {K : Type*} [CommRing K] :
    (∀ x y : ToricPoint K (isIntegralLattice_intCast 4) (orthantCone 4),
      let vx := affineToricPointEquiv K 4 x; let vy := affineToricPointEquiv K 4 y
      let vxy := affineToricPointEquiv K 4 (rootMul (isCompatibleRootFamily_affine
        (by decide : 2 ≤ 4) example61NonactiveA example61NonactiveB) x y)
      vxy 0 = vx 0 + vy 0 * vx 2 * vx 3 ^ 2 ∧ vxy 1 = vx 1 * vy 2 + vy 1 * vx 2 ^ 3 * vx 3 ^ 4 ∧
      vxy 2 = vx 2 * vy 2 ∧ vxy 3 = vx 3 * vy 3) ∧
    ¬ LinearIndependent ℤ (fun ρ : ToricRay (orthantFaceCone 4 2 (by decide : 2 ≤ 4)) =>
        affineRoot (by decide : 2 ≤ 4) example61NonactiveB ρ -
          affineRoot (by decide : 2 ≤ 4) example61NonactiveA ρ) := by
  refine ⟨fun x y => ?_, ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := affineRootMul_A4_eval example61NonactiveA example61NonactiveB x y
    simp only [example61NonactiveA, example61NonactiveB, Matrix.cons_val_zero,
      Matrix.cons_val_one, pow_zero, pow_one, mul_one] at h0 h1
    exact ⟨h0.trans (by ring), h1.trans (by ring), h2, h3⟩
  · rw [affineRootMonoid_active_iff]; intro hli
    have h0 := Fintype.linearIndependent_iff.mp hli ![2, -1] (by
      ext j; fin_cases j <;> simp [Fin.sum_univ_two, example61NonactiveA, example61NonactiveB]) 0
    simp at h0

/-- Second exponent table for the active root monoid on $\mathbb{A}^4$. -/
def example61ActiveB : Fin 2 → Fin 2 → ℕ := ![![1, 1], ![3, 4]]

/-- Active root monoid on $\mathbb{A}^4$ with multiplication
$(x_1 + y_1 x_3 x_4,\; x_2 y_3 + y_2 x_3^3 x_4^4,\; x_3 y_3,\; x_4 y_4)$. -/
theorem example_6_1_active_A4 {K : Type*} [CommRing K] :
    (∀ x y : ToricPoint K (isIntegralLattice_intCast 4) (orthantCone 4),
      let vx := affineToricPointEquiv K 4 x; let vy := affineToricPointEquiv K 4 y
      let vxy := affineToricPointEquiv K 4 (rootMul (isCompatibleRootFamily_affine
        (by decide : 2 ≤ 4) example61NonactiveA example61ActiveB) x y)
      vxy 0 = vx 0 + vy 0 * vx 2 * vx 3 ∧ vxy 1 = vx 1 * vy 2 + vy 1 * vx 2 ^ 3 * vx 3 ^ 4 ∧
      vxy 2 = vx 2 * vy 2 ∧ vxy 3 = vx 3 * vy 3) ∧
    LinearIndependent ℤ (fun ρ : ToricRay (orthantFaceCone 4 2 (by decide : 2 ≤ 4)) =>
        affineRoot (by decide : 2 ≤ 4) example61ActiveB ρ -
          affineRoot (by decide : 2 ≤ 4) example61NonactiveA ρ) := by
  refine ⟨fun x y => ?_, ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := affineRootMul_A4_eval example61NonactiveA example61ActiveB x y
    simp only [example61NonactiveA, example61ActiveB, Matrix.cons_val_zero,
      Matrix.cons_val_one, pow_zero, pow_one, mul_one] at h0 h1
    exact ⟨h0.trans (by ring), h1.trans (by ring), h2, h3⟩
  · rw [affineRootMonoid_active_iff, Fintype.linearIndependent_iff]; intro g hg i
    have h0 := congrFun hg 0; have h1 := congrFun hg 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_two,
      example61NonactiveA, example61ActiveB, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    fin_cases i <;> [change g 0 = 0; change g 1 = 0] <;> omega

/-- The 5 primitive ray generators $p_1, \dots, p_5 \in \mathbb{Z}^4$ of the cone defining the
cylinder over a quadratic cone. -/
def quadCylGen : Fin 5 → (Fin 4 → ℤ)
  | 0 => ![1, 0, 0, 0]
  | 1 => ![0, 1, 0, 0]
  | 2 => ![0, 0, 1, 0]
  | 3 => ![0, 1, 0, 1]
  | 4 => ![1, 0, 0, 1]

/-- The cone $\sigma = \mathrm{cone}(p_1, p_2, p_3, p_4, p_5) \subseteq \mathbb{R}^4$ defining
the cylinder over a quadratic cone $X = \{x_1 x_2 = x_4 x_5\} \subseteq \mathbb{A}^5$. -/
def quadCylCone : PointedCone ℝ (Fin 4 → ℝ) :=
  PointedCone.hull ℝ (Set.range fun j : Fin 5 => intCastHom 4 (quadCylGen j))

/-- Definitional unfolding of `quadCylCone`. -/
theorem quadCylCone_def : quadCylCone =
    PointedCone.hull ℝ (Set.range fun j : Fin 5 => intCastHom 4 (quadCylGen j)) := by rfl

/-- The two-dimensional regular face $\tau = \mathrm{cone}(p_1, p_2)$ of `quadCylCone`. -/
def quadCylTau : PointedCone ℝ (Fin 4 → ℝ) :=
  PointedCone.hull ℝ
    (Set.range fun r : Fin 2 => intCastHom 4 (quadCylGen (Fin.castLE (by omega) r)))

/-- Definitional unfolding of `quadCylTau`. -/
theorem quadCylTau_def : quadCylTau = PointedCone.hull ℝ
    (Set.range fun r : Fin 2 => intCastHom 4 (quadCylGen (Fin.castLE (by omega) r))) := by rfl

/-- Explicit linear-inequality characterization of `quadCylCone`. -/
theorem mem_quadCylCone_iff {x : Fin 4 → ℝ} :
    x ∈ quadCylCone ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ x 3 ≤ x 0 + x 1 := by
  refine ⟨fun hx => ?_, fun ⟨h0, h1, h2, h3, h301⟩ => ?_⟩
  · let P : PointedCone ℝ (Fin 4 → ℝ) :=
      { carrier := {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ 0 ≤ y 3 ∧ y 3 ≤ y 0 + y 1}
        add_mem' := fun hu hv => ⟨add_nonneg hu.1 hv.1, add_nonneg hu.2.1 hv.2.1,
          add_nonneg hu.2.2.1 hv.2.2.1, add_nonneg hu.2.2.2.1 hv.2.2.2.1,
          by simp only [Pi.add_apply]; linarith [hu.2.2.2.2, hv.2.2.2.2]⟩
        zero_mem' := by simp
        smul_mem' := fun c {y} hy => ⟨mul_nonneg c.2 hy.1, mul_nonneg c.2 hy.2.1,
          mul_nonneg c.2 hy.2.2.1, mul_nonneg c.2 hy.2.2.2.1,
          by change (c : ℝ) * y 3 ≤ (c : ℝ) * y 0 + (c : ℝ) * y 1; nlinarith [c.2, hy.2.2.2.2]⟩ }
    exact (show quadCylCone ≤ P by
      rw [quadCylCone_def, PointedCone.hull, Submodule.span_le]
      rintro _ ⟨j, rfl⟩; fin_cases j <;> simp [P, quadCylGen]) hx
  · have hs : ∀ (c : ℝ) (j : Fin 5), 0 ≤ c → c • intCastHom 4 (quadCylGen j) ∈ quadCylCone :=
      fun _ j hc => quadCylCone.smul_mem hc (PointedCone.subset_hull ⟨j, rfl⟩)
    by_cases h30 : x 3 ≤ x 0
    · rw [show x = (x 0 - x 3) • intCastHom 4 (quadCylGen 0) + x 1 • intCastHom 4 (quadCylGen 1) +
          x 2 • intCastHom 4 (quadCylGen 2) + x 3 • intCastHom 4 (quadCylGen 4) by
        ext k; fin_cases k <;> simp [quadCylGen]]
      exact quadCylCone.add_mem (quadCylCone.add_mem (quadCylCone.add_mem
        (hs _ 0 (by linarith)) (hs _ 1 h1)) (hs _ 2 h2)) (hs _ 4 h3)
    · rw [show x = (x 1 - (x 3 - x 0)) • intCastHom 4 (quadCylGen 1) +
          x 2 • intCastHom 4 (quadCylGen 2) + (x 3 - x 0) • intCastHom 4 (quadCylGen 3) +
          x 0 • intCastHom 4 (quadCylGen 4) by ext k; fin_cases k <;> simp [quadCylGen]]
      exact quadCylCone.add_mem (quadCylCone.add_mem (quadCylCone.add_mem
        (hs _ 1 (by linarith)) (hs _ 2 h2)) (hs _ 3 (by linarith))) (hs _ 4 h0)

/-- Explicit coordinate characterization of `quadCylTau`. -/
theorem mem_quadCylTau_iff {x : Fin 4 → ℝ} :
    x ∈ quadCylTau ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 2 = 0 ∧ x 3 = 0 := by
  refine ⟨fun hx => ?_, fun ⟨h0, h1, h2, h3⟩ => ?_⟩
  · let P : PointedCone ℝ (Fin 4 → ℝ) :=
      { carrier := {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 2 = 0 ∧ y 3 = 0}
        add_mem' := fun hu hv => ⟨add_nonneg hu.1 hv.1, add_nonneg hu.2.1 hv.2.1,
          by simp [hu.2.2.1, hv.2.2.1], by simp [hu.2.2.2, hv.2.2.2]⟩
        zero_mem' := by simp
        smul_mem' := fun c {y} hy => ⟨mul_nonneg c.2 hy.1, mul_nonneg c.2 hy.2.1,
          by change (c : ℝ) * y 2 = 0; simp [hy.2.2.1],
          by change (c : ℝ) * y 3 = 0; simp [hy.2.2.2]⟩ }
    exact (show quadCylTau ≤ P by
      rw [quadCylTau_def, PointedCone.hull, Submodule.span_le]
      rintro _ ⟨r, rfl⟩; fin_cases r <;> simp [P, quadCylGen]) hx
  · rw [show x = x 0 • intCastHom 4 (quadCylGen (Fin.castLE (by omega) (0 : Fin 2))) +
        x 1 • intCastHom 4 (quadCylGen (Fin.castLE (by omega) (1 : Fin 2))) by
      ext k; fin_cases k <;> simp [quadCylGen, h2, h3]]
    exact quadCylTau.add_mem (quadCylTau.smul_mem h0 (PointedCone.subset_hull ⟨0, rfl⟩))
      (quadCylTau.smul_mem h1 (PointedCone.subset_hull ⟨1, rfl⟩))

/-- The quadratic-cylinder cone `quadCylCone` is a toric cone. -/
theorem isToricCone_quadCylCone : IsToricCone (intCastHom 4) quadCylCone where
  rational := by
    rw [quadCylCone_def, ← show intCastHom 4 '' ((Finset.univ.image quadCylGen :
      Finset (Fin 4 → ℤ)) : Set (Fin 4 → ℤ)) =
        Set.range (fun j : Fin 5 => intCastHom 4 (quadCylGen j)) by ext x; simp]
    exact isLatticeRational_hull_image (intCastHom 4) (Finset.univ.image quadCylGen)
  salient := fun x hx hne hneg => by
    have h1 := mem_quadCylCone_iff.mp hx; have h2 := mem_quadCylCone_iff.mp hneg
    simp only [Pi.neg_apply] at h2; apply hne; ext k
    fin_cases k <;>
      (first | change x 0 = 0 | change x 1 = 0 | change x 2 = 0 | change x 3 = 0) <;> linarith

/-- The two-dimensional cone `quadCylTau` is a face of `quadCylCone`. -/
theorem quadCylTau_isFaceOf : quadCylTau.IsFaceOf quadCylCone where
  le := fun _ hx => by
    rcases mem_quadCylTau_iff.mp hx with ⟨h0, h1, h2, h3⟩
    exact mem_quadCylCone_iff.mpr ⟨h0, h1, by linarith, by linarith, by linarith⟩
  mem_of_smul_add_mem := fun {x y a} hx hy ha haxy => by
    have hx' := mem_quadCylCone_iff.mp hx; have hy' := mem_quadCylCone_iff.mp hy
    have haxy' := mem_quadCylTau_iff.mp haxy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at haxy'
    exact mem_quadCylTau_iff.mpr ⟨hx'.1, hx'.2.1, by nlinarith, by nlinarith⟩

/-- The face `quadCylTau` is a regular cone. -/
theorem isRegularCone_quadCylTau : IsRegularCone (intCastHom 4) quadCylTau := by
  rw [show quadCylTau = orthantFaceCone 4 2 (by decide : 2 ≤ 4) by
    rw [quadCylTau_def, orthantFaceCone_def]; congr 1; ext x; simp only [Set.mem_range]
    constructor <;> rintro ⟨r, rfl⟩ <;> refine ⟨r, ?_⟩ <;> fin_cases r <;> ext k <;>
      fin_cases k <;> simp [quadCylGen]]
  exact isRegularCone_orthantFaceCone 4 2 (by decide : 2 ≤ 4)

/-- Bijection between the two rays of `quadCylTau` and `Fin 2`. -/
noncomputable def quadCylTauRayEquiv : ToricRay quadCylTau ≃ Fin 2 :=
  toricRayEquivOfLinearIndependent
    (fun r : Fin 2 => intCastHom 4 (quadCylGen (Fin.castLE (by omega) r)))
    (by
      rw [show (fun r : Fin 2 => intCastHom 4 (quadCylGen (Fin.castLE (by omega) r))) =
          (fun r : Fin 2 => (Pi.single (Fin.castLE (by decide : 2 ≤ 4) r) (1 : ℝ) : Fin 4 → ℝ)) by
        funext r; fin_cases r <;> ext k <;> fin_cases k <;> simp [quadCylGen]]
      exact linearIndependent_castLE_single_real (by decide : 2 ≤ 4))
    quadCylTau_def

/-- Scoped `Fintype` instance on the rays of `quadCylTau`. -/
noncomputable scoped instance instFintypeToricRayQuadCylTau : Fintype (ToricRay quadCylTau) :=
  Fintype.ofEquiv (Fin 2) quadCylTauRayEquiv.symm

private theorem isPrimitive_quadCylGen (j : Fin 5) : TauCeti.IsPrimitive (quadCylGen j) :=
  TauCeti.isPrimitive_def.mpr
    ⟨LinearMap.proj (if j = 0 ∨ j = 4 then 0 else if j = 1 ∨ j = 3 then 1 else 2),
      by fin_cases j <;> simp [quadCylGen]⟩

/-- The primitive generators of the two rays of `quadCylTau` are $p_1$ and $p_2$. -/
theorem primitiveGenerator_quadCylTau (ρ : ToricRay quadCylTau) :
    primitiveGenerator (isIntegralLattice_intCast 4)
        (isToricCone_quadCylCone.of_isFaceOf quadCylTau_isFaceOf) ρ =
      quadCylGen (Fin.castLE (by omega) (quadCylTauRayEquiv ρ)) :=
  (IsPrimitiveGenerator.eq_primitiveGenerator (isPrimitiveGenerator_iff.mpr
    ⟨(apply_mem_iff_toricRayEquivOfLinearIndependent
      (fun r : Fin 2 => intCastHom 4 (quadCylGen (Fin.castLE (by omega) r))) _ quadCylTau_def ρ
      (quadCylTauRayEquiv ρ)).mpr rfl, isPrimitive_quadCylGen _⟩)
    (isIntegralLattice_intCast 4) (isToricCone_quadCylCone.of_isFaceOf quadCylTau_isFaceOf)).symm

private noncomputable def quadCylRay0 : ToricRay quadCylTau := quadCylTauRayEquiv.symm 0
private noncomputable def quadCylRay1 : ToricRay quadCylTau := quadCylTauRayEquiv.symm 1

private theorem quadCylTau_sum {M : Type*} [AddCommMonoid M] (f : ToricRay quadCylTau → M) :
    ∑ ρ : ToricRay quadCylTau, f ρ = f quadCylRay0 + f quadCylRay1 := by
  rw [← Fintype.sum_equiv quadCylTauRayEquiv.symm _ _ (fun _ => rfl), Fin.sum_univ_two]; rfl

private theorem quadCylTau_prod {M : Type*} [CommMonoid M] (f : ToricRay quadCylTau → M) :
    ∏ ρ : ToricRay quadCylTau, f ρ = f quadCylRay0 * f quadCylRay1 := by
  rw [← Fintype.prod_equiv quadCylTauRayEquiv.symm _ _ (fun _ => rfl), Fin.prod_univ_two]; rfl

private theorem quadCyl_pairing_apply
    (u : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone) (ρ : ToricRay quadCylTau) :
    u.1 (primitiveGenerator (isIntegralLattice_intCast 4)
      (isToricCone_quadCylCone.of_isFaceOf quadCylTau_isFaceOf) ρ) =
    if quadCylTauRayEquiv ρ = 0 then u.1 (Pi.single 0 1) else u.1 (Pi.single 1 1) := by
  rw [primitiveGenerator_quadCylTau]; generalize quadCylTauRayEquiv ρ = r
  fin_cases r <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      congr 1; ext k; fin_cases k <;> simp [quadCylGen]

/-- Every ray of `quadCylCone` has primitive generator among $p_1, \dots, p_5$. -/
theorem exists_quadCylGen_eq_primitiveGenerator (ρ : ToricRay quadCylCone) :
    ∃ j : Fin 5, primitiveGenerator (isIntegralLattice_intCast 4) isToricCone_quadCylCone ρ =
      quadCylGen j := by
  obtain ⟨x, hxρ, hx0⟩ := ρ.exists_mem_ne_zero
  obtain ⟨f, _, hf_nonneg, hfx⟩ := (PointedCone.mem_hull_image_iff_linearCombination
    (R := ℝ) (v := fun j : Fin 5 => intCastHom 4 (quadCylGen j)) (A := Set.univ)).mp
    (by simpa [quadCylCone_def] using ρ.1.2.le hxρ)
  have hxeq : x = ∑ j : Fin 5, f j • intCastHom 4 (quadCylGen j) := by
    rw [← hfx, Finsupp.linearCombination_apply, Finsupp.sum_fintype]; intro j; simp
  have hex : ∃ j : Fin 5, 0 < f j := by
    by_contra hall; push Not at hall; apply hx0; rw [hxeq]
    exact Finset.sum_eq_zero fun j _ => by simp [le_antisymm (hall j) (hf_nonneg j)]
  rcases hex with ⟨j, hj⟩
  have hgen_mem : intCastHom 4 (quadCylGen j) ∈ ρ :=
    ρ.1.2.mem_of_smul_add_mem (PointedCone.subset_hull ⟨j, rfl⟩)
      (Submodule.sum_mem _ fun k _ =>
        quadCylCone.smul_mem (hf_nonneg k) (PointedCone.subset_hull ⟨k, rfl⟩))
      hj (((Finset.add_sum_erase _ _ (Finset.mem_univ j)).trans hxeq.symm).symm ▸ hxρ)
  exact ⟨j, (IsPrimitiveGenerator.eq_primitiveGenerator
    (isPrimitiveGenerator_iff.mpr ⟨hgen_mem, isPrimitive_quadCylGen j⟩)
    (isIntegralLattice_intCast 4) isToricCone_quadCylCone).symm⟩

/-- Explicit characterization of the dual semigroup $S_\sigma$ of `quadCylCone`. -/
theorem mem_dualSemigroup_quadCylCone_iff (m : (Fin 4 → ℤ) →+ ℤ) :
    m ∈ dualSemigroup (isIntegralLattice_intCast 4) quadCylCone ↔
      0 ≤ m (Pi.single 0 1) ∧ 0 ≤ m (Pi.single 1 1) ∧ 0 ≤ m (Pi.single 2 1) ∧
      0 ≤ m (Pi.single 1 1) + m (Pi.single 3 1) ∧ 0 ≤ m (Pi.single 0 1) + m (Pi.single 3 1) := by
  have heval : ∀ j : Fin 5, m (quadCylGen j) = match j with
      | 0 => m (Pi.single 0 1) | 1 => m (Pi.single 1 1) | 2 => m (Pi.single 2 1)
      | 3 => m (Pi.single 1 1) + m (Pi.single 3 1) | 4 => m (Pi.single 0 1) + m (Pi.single 3 1) :=
    fun j => by
      have h := congrArg (fun f : (Fin 4 → ℤ) →+ ℤ => f (quadCylGen j)) (coordChar_eq_self m)
      fin_cases j <;> simpa [coordChar_apply, Fin.sum_univ_four, quadCylGen] using h.symm
  refine ⟨fun hm => ?_, fun ⟨h0, h1, h2, h3, h4⟩ => ?_⟩
  · have hgen : ∀ j : Fin 5, 0 ≤ m (quadCylGen j) := fun j => by
      have h := (mem_dualSemigroup (isIntegralLattice_intCast 4) m).mp hm
        (PointedCone.subset_hull ⟨j, rfl⟩)
      rw [(isIntegralLattice_intCast 4).realCharacter_apply] at h; exact_mod_cast h
    exact ⟨by simpa [heval 0] using hgen 0, by simpa [heval 1] using hgen 1,
      by simpa [heval 2] using hgen 2, by simpa [heval 3] using hgen 3,
      by simpa [heval 4] using hgen 4⟩
  · rw [mem_dualSemigroup_iff_primitiveGenerator (isIntegralLattice_intCast 4)
      isToricCone_quadCylCone]
    intro ρ; rcases exists_quadCylGen_eq_primitiveGenerator ρ with ⟨j, hj⟩
    rw [hj, heval j]; fin_cases j <;> assumption

/-- The 5 generators $q_1, \dots, q_5 \in S_\sigma$ of the dual semigroup of `quadCylCone`. -/
def quadCylDualGen : Fin 5 → dualSemigroup (isIntegralLattice_intCast 4) quadCylCone
  | 0 => ⟨coordChar ![1, 0, 0, 0], (mem_dualSemigroup_quadCylCone_iff _).mpr (by simp)⟩
  | 1 => ⟨coordChar ![0, 1, 0, 0], (mem_dualSemigroup_quadCylCone_iff _).mpr (by simp)⟩
  | 2 => ⟨coordChar ![0, 0, 1, 0], (mem_dualSemigroup_quadCylCone_iff _).mpr (by simp)⟩
  | 3 => ⟨coordChar ![0, 0, 0, 1], (mem_dualSemigroup_quadCylCone_iff _).mpr (by simp)⟩
  | 4 => ⟨coordChar ![1, 1, 0, -1], (mem_dualSemigroup_quadCylCone_iff _).mpr (by simp)⟩

/-- Defining relation $q_1 + q_2 = q_4 + q_5$ among the dual semigroup generators of
`quadCylCone`. -/
theorem quadCylDualGen_relation :
    quadCylDualGen 0 + quadCylDualGen 1 = quadCylDualGen 3 + quadCylDualGen 4 :=
  Subtype.ext (AddMonoidHom.ext fun _ => by
    simp [quadCylDualGen, coordChar_apply, Fin.sum_univ_four])

/-- Explicit decomposition of every $u \in S_\sigma$ into a nonnegative integer linear
combination of $q_1, \dots, q_5$. -/
theorem quadCylDualSemigroup_decomp
    (u : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone) :
    if 0 ≤ u.1 (Pi.single 3 1) then
      u = (u.1 (Pi.single 0 1)).toNat • quadCylDualGen 0 +
          (u.1 (Pi.single 1 1)).toNat • quadCylDualGen 1 +
          (u.1 (Pi.single 2 1)).toNat • quadCylDualGen 2 +
          (u.1 (Pi.single 3 1)).toNat • quadCylDualGen 3
    else
      u = (u.1 (Pi.single 0 1) + u.1 (Pi.single 3 1)).toNat • quadCylDualGen 0 +
          (u.1 (Pi.single 1 1) + u.1 (Pi.single 3 1)).toNat • quadCylDualGen 1 +
          (u.1 (Pi.single 2 1)).toNat • quadCylDualGen 2 +
          (-u.1 (Pi.single 3 1)).toNat • quadCylDualGen 4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := (mem_dualSemigroup_quadCylCone_iff u.1).mp u.2
  have hnsmul : ∀ (c : ℕ) (g : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone)
      (w : Fin 4 → ℤ), (c • g).1 w = (c : ℤ) * g.1 w := fun c g _ => by
    rw [show (c • g).1 = c • g.1 from map_nsmul (AddSubmonoid.subtype _) c g]; simp
  split_ifs with hm3 <;>
    · refine Subtype.ext (AddMonoidHom.ext fun w => ?_)
      rw [congrArg (fun f : (Fin 4 → ℤ) →+ ℤ => f w) (coordChar_eq_self u.1).symm]
      simp only [AddSubmonoid.coe_add, AddMonoidHom.add_apply, hnsmul, quadCylDualGen,
        coordChar_apply, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      try rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2,
        Int.toNat_of_nonneg hm3]
      try rw [Int.toNat_of_nonneg h4, Int.toNat_of_nonneg h3, Int.toNat_of_nonneg h2,
        Int.toNat_of_nonneg (by omega : 0 ≤ -u.1 (Pi.single 3 1))]
      ring

/-- The 5 elements $q_1, \dots, q_5$ generate the dual semigroup $S_\sigma$ of `quadCylCone`. -/
theorem quadCylDualSemigroup_eq_closure : AddSubmonoid.closure (Set.range quadCylDualGen) = ⊤ := by
  rw [eq_top_iff]; intro u _; have hd := quadCylDualSemigroup_decomp u
  have hm : ∀ j : Fin 5, quadCylDualGen j ∈ AddSubmonoid.closure (Set.range quadCylDualGen) :=
    fun j => AddSubmonoid.subset_closure ⟨j, rfl⟩
  split_ifs at hd <;> rw [hd] <;> exact add_mem (add_mem (add_mem (nsmul_mem (hm 0) _)
    (nsmul_mem (hm 1) _)) (nsmul_mem (hm 2) _)) (nsmul_mem (hm _) _)

private def quadCylEvalMonoid {K : Type*} [CommRing K] (v : Fin 5 → K)
    (u : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone) : K :=
  if 0 ≤ u.1 (Pi.single 3 1) then
    v 0 ^ (u.1 (Pi.single 0 1)).toNat * v 1 ^ (u.1 (Pi.single 1 1)).toNat *
      v 2 ^ (u.1 (Pi.single 2 1)).toNat * v 3 ^ (u.1 (Pi.single 3 1)).toNat
  else
    v 0 ^ (u.1 (Pi.single 0 1) + u.1 (Pi.single 3 1)).toNat *
      v 1 ^ (u.1 (Pi.single 1 1) + u.1 (Pi.single 3 1)).toNat *
      v 2 ^ (u.1 (Pi.single 2 1)).toNat * v 4 ^ (-u.1 (Pi.single 3 1)).toNat

private theorem quadCylEvalMonoid_mul_aux {K : Type*} [CommRing K] {v : Fin 5 → K}
    (hv : v 0 * v 1 = v 3 * v 4) (a b : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone)
    (ha3 : 0 ≤ a.1 (Pi.single 3 1)) (hb3 : ¬ 0 ≤ b.1 (Pi.single 3 1)) :
    quadCylEvalMonoid v (a + b) = quadCylEvalMonoid v a * quadCylEvalMonoid v b := by
  obtain ⟨ha0, ha1, ha2, _, _⟩ := (mem_dualSemigroup_quadCylCone_iff a.1).mp a.2
  obtain ⟨_, _, hb2, hb13, hb03⟩ := (mem_dualSemigroup_quadCylCone_iff b.1).mp b.2
  have hmp : ∀ r : ℕ, v 3 ^ r * v 4 ^ r = v 0 ^ r * v 1 ^ r := fun _ => by
    rw [← mul_pow, ← hv, mul_pow]
  have hsum : ∀ j, (a + b).1 (Pi.single j 1) = a.1 (Pi.single j 1) + b.1 (Pi.single j 1) :=
    fun _ => rfl
  simp only [quadCylEvalMonoid, hsum, ha3, hb3, ↓reduceIte]
  set a0 := a.1 (Pi.single 0 1); set a1 := a.1 (Pi.single 1 1); set a2 := a.1 (Pi.single 2 1)
  set a3 := a.1 (Pi.single 3 1); set b0 := b.1 (Pi.single 0 1); set b1 := b.1 (Pi.single 1 1)
  set b2 := b.1 (Pi.single 2 1); set b3 := b.1 (Pi.single 3 1)
  split_ifs with hab3
  · set r := (-b3).toNat
    rw [show (a0 + b0).toNat = a0.toNat + (b0 + b3).toNat + r by omega,
      show (a1 + b1).toNat = a1.toNat + (b1 + b3).toNat + r by omega,
      show (a2 + b2).toNat = a2.toNat + b2.toNat by omega,
      show a3.toNat = (a3 + b3).toNat + r by omega]; simp only [pow_add]
    linear_combination -(v 0 ^ a0.toNat * v 0 ^ (b0 + b3).toNat * v 1 ^ a1.toNat *
      v 1 ^ (b1 + b3).toNat * v 2 ^ a2.toNat * v 2 ^ b2.toNat * v 3 ^ (a3 + b3).toNat) * hmp r
  · set r := a3.toNat
    rw [show (a0 + b0 + (a3 + b3)).toNat = a0.toNat + (b0 + b3).toNat + r by omega,
      show (a1 + b1 + (a3 + b3)).toNat = a1.toNat + (b1 + b3).toNat + r by omega,
      show (a2 + b2).toNat = a2.toNat + b2.toNat by omega,
      show (-b3).toNat = (-(a3 + b3)).toNat + r by omega]; simp only [pow_add]
    linear_combination -(v 0 ^ a0.toNat * v 0 ^ (b0 + b3).toNat * v 1 ^ a1.toNat *
      v 1 ^ (b1 + b3).toNat * v 2 ^ a2.toNat * v 2 ^ b2.toNat * v 4 ^ (-(a3 + b3)).toNat) * hmp r

private theorem quadCylEvalMonoid_add {K : Type*} [CommRing K] {v : Fin 5 → K}
    (hv : v 0 * v 1 = v 3 * v 4) (a b : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone) :
    quadCylEvalMonoid v (a + b) = quadCylEvalMonoid v a * quadCylEvalMonoid v b := by
  obtain ⟨ha0, ha1, ha2, ha13, ha03⟩ := (mem_dualSemigroup_quadCylCone_iff a.1).mp a.2
  obtain ⟨hb0, hb1, hb2, hb13, hb03⟩ := (mem_dualSemigroup_quadCylCone_iff b.1).mp b.2
  have hsum : ∀ j, (a + b).1 (Pi.single j 1) = a.1 (Pi.single j 1) + b.1 (Pi.single j 1) :=
    fun _ => rfl
  have htn : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → (x + y).toNat = x.toNat + y.toNat := fun _ _ _ _ => by omega
  by_cases ha3 : 0 ≤ a.1 (Pi.single 3 1) <;> by_cases hb3 : 0 ≤ b.1 (Pi.single 3 1)
  · simp only [quadCylEvalMonoid, hsum, ha3, hb3, add_nonneg ha3 hb3, ↓reduceIte,
      htn _ _ ha0 hb0, htn _ _ ha1 hb1, htn _ _ ha2 hb2, htn _ _ ha3 hb3, pow_add]; ring
  · exact quadCylEvalMonoid_mul_aux hv a b ha3 hb3
  · rw [add_comm, mul_comm]; exact quadCylEvalMonoid_mul_aux hv b a hb3 ha3
  · have htn4 : ∀ x y z w : ℤ, 0 ≤ x + z → 0 ≤ y + w →
        (x + y + (z + w)).toNat = (x + z).toNat + (y + w).toNat := fun _ _ _ _ _ _ => by omega
    have htnn : ∀ z w : ℤ, ¬ 0 ≤ z → ¬ 0 ≤ w → (-(z + w)).toNat = (-z).toNat + (-w).toNat :=
      fun _ _ _ _ => by omega
    simp only [quadCylEvalMonoid, hsum, ha3, hb3, show ¬ 0 ≤ a.1 (Pi.single 3 1) +
      b.1 (Pi.single 3 1) by omega, ↓reduceIte, htn _ _ ha2 hb2, htn4 _ _ _ _ ha03 hb03,
      htn4 _ _ _ _ ha13 hb13, htnn _ _ ha3 hb3, pow_add]; ring

/-- Identification of $K$-points of the toric variety attached to `quadCylCone` with the
hypersurface $\{x \in K^5 \mid x_1 x_2 = x_4 x_5\}$. -/
noncomputable def quadCylPointEquiv (K : Type*) [CommRing K] :
    ToricPoint K (isIntegralLattice_intCast 4) quadCylCone ≃
      {x : Fin 5 → K // x 0 * x 1 = x 3 * x 4} where
  toFun p := ⟨fun j => p (charMonomial K (quadCylDualGen j)), by
    rw [← map_mul, ← map_mul, ← charMonomial_add, ← charMonomial_add, quadCylDualGen_relation]⟩
  invFun v := toricPointEquiv K (isIntegralLattice_intCast 4) quadCylCone
    { toFun := fun u => quadCylEvalMonoid v.1 (Multiplicative.toAdd u)
      map_one' := by simp [quadCylEvalMonoid]
      map_mul' := fun _ _ => quadCylEvalMonoid_add v.2 _ _ }
  left_inv p := by
    apply toricPoint_ext; intro u
    simp only [toricPointEquiv_apply_charMonomial, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      quadCylEvalMonoid]
    have hd := quadCylDualSemigroup_decomp u
    split_ifs at hd ⊢ <;>
      · conv_rhs => rw [hd]; simp [charMonomial_add, charMonomial_nsmul, map_mul, map_pow]
  right_inv v := by
    ext j; simp only [toricPointEquiv_apply_charMonomial, MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd, quadCylEvalMonoid]; fin_cases j <;> simp [quadCylDualGen]

@[simp] theorem quadCylPointEquiv_apply {K : Type*} [CommRing K]
    (p : ToricPoint K (isIntegralLattice_intCast 4) quadCylCone) (j : Fin 5) :
    (quadCylPointEquiv K p).1 j = p (charMonomial K (quadCylDualGen j)) := by rfl

theorem quadCylPointEquiv_charMonomial {K : Type*} [CommRing K]
    (p : ToricPoint K (isIntegralLattice_intCast 4) quadCylCone)
    (u : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone) :
    p (charMonomial K u) =
      if 0 ≤ u.1 (Pi.single 3 1) then
        (quadCylPointEquiv K p).1 0 ^ (u.1 (Pi.single 0 1)).toNat *
          (quadCylPointEquiv K p).1 1 ^ (u.1 (Pi.single 1 1)).toNat *
          (quadCylPointEquiv K p).1 2 ^ (u.1 (Pi.single 2 1)).toNat *
          (quadCylPointEquiv K p).1 3 ^ (u.1 (Pi.single 3 1)).toNat
      else
        (quadCylPointEquiv K p).1 0 ^ (u.1 (Pi.single 0 1) + u.1 (Pi.single 3 1)).toNat *
          (quadCylPointEquiv K p).1 1 ^ (u.1 (Pi.single 1 1) + u.1 (Pi.single 3 1)).toNat *
          (quadCylPointEquiv K p).1 2 ^ (u.1 (Pi.single 2 1)).toNat *
          (quadCylPointEquiv K p).1 4 ^ (-u.1 (Pi.single 3 1)).toNat := by
  conv_lhs => rw [← (quadCylPointEquiv K).symm_apply_apply p]
  simp [quadCylPointEquiv, quadCylEvalMonoid]

/-- The Demazure root family on `quadCylTau` sending ray $p_1$ to $(-1, 0, a, b)$ and ray $p_2$
to $(0, -1, c, d)$. -/
noncomputable def quadCylRoot (a b c d : ℕ) : ToricRay quadCylTau → ((Fin 4 → ℤ) →+ ℤ) := fun ρ =>
  match quadCylTauRayEquiv ρ with
  | 0 => coordChar ![-1, 0, (a : ℤ), (b : ℤ)]
  | 1 => coordChar ![0, -1, (c : ℤ), (d : ℤ)]

/-- Definitional unfolding of `quadCylRoot`. -/
theorem quadCylRoot_def (a b c d : ℕ) (ρ : ToricRay quadCylTau) :
    quadCylRoot a b c d ρ = match quadCylTauRayEquiv ρ with
      | 0 => coordChar ![-1, 0, (a : ℤ), (b : ℤ)]
      | 1 => coordChar ![0, -1, (c : ℤ), (d : ℤ)] := by rfl

/-- The two pairs of Demazure roots $e_1^{(1)} = (-1, 0, a_1, b_1)$,
$e_2^{(1)} = (-1, 0, a_2, b_2)$, $e_1^{(2)} = (0, -1, c_1, d_1)$,
$e_2^{(2)} = (0, -1, c_2, d_2)$ form a compatible family on `(quadCylCone, quadCylTau)` whenever
$b_1, b_2, d_1, d_2 > 0$. -/
theorem isCompatibleRootFamily_quadCyl (a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℕ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    IsCompatibleRootFamily (isIntegralLattice_intCast 4) isToricCone_quadCylCone
      quadCylTau_isFaceOf (quadCylRoot a₁ b₁ c₁ d₁) (quadCylRoot a₂ b₂ c₂ d₂) := by
  let L := isIntegralLattice_intCast 4; let hσ := isToricCone_quadCylCone
  let hτ := quadCylTau_isFaceOf
  have hroot : ∀ {a b c d : ℕ}, 0 < b → 0 < d → ∀ ρ,
      IsDemazureRoot L hσ (ToricRay.faceEmbedding hτ ρ) (quadCylRoot a b c d ρ) := by
    intro a b c d hb hd ρ; rw [isDemazureRoot_iff]; refine ⟨?_, fun ρ' hne => ?_⟩
    · rw [primitiveGenerator_faceEmbedding, primitiveGenerator_quadCylTau, quadCylRoot_def]
      generalize quadCylTauRayEquiv ρ = r
      fin_cases r <;> simp [coordChar_apply, Fin.sum_univ_four, quadCylGen]
    · rcases exists_quadCylGen_eq_primitiveGenerator ρ' with ⟨j, hj⟩
      rw [hj, quadCylRoot_def]
      have hj_ne : ∀ r : Fin 2, quadCylTauRayEquiv ρ = r → j ≠ Fin.castLE (by omega) r := by
        intro r hr hEq; apply hne
        have hmem : intCastHom 4 (primitiveGenerator L hσ ρ') ∈ ToricRay.faceEmbedding hτ ρ := by
          rw [hj, hEq, ← hr, ← primitiveGenerator_quadCylTau, ← primitiveGenerator_faceEmbedding]
          exact primitiveGenerator_mem L hσ _
        have hnz : intCastHom 4 (primitiveGenerator L hσ ρ') ≠ 0 := fun h0 =>
          primitiveGenerator_ne_zero L hσ ρ' (L.injective (h0.trans (map_zero _).symm))
        exact ToricRay.eq_of_toPointedCone_le hσ.salient (by
          rw [ρ'.eq_hull_singleton (hσ.of_isFaceOf ρ'.1.2).salient
            (primitiveGenerator_mem L hσ ρ') hnz, PointedCone.hull, Submodule.span_le]
          exact Set.singleton_subset_iff.mpr hmem)
      generalize hr : quadCylTauRayEquiv ρ = r; have hne_j := hj_ne r hr
      fin_cases r <;> fin_cases j <;>
        simp [coordChar_apply, Fin.sum_univ_four, quadCylGen] at hne_j ⊢ <;> omega
  have hpair : ∀ (a b c d : ℕ) (ρ ρ' : ToricRay quadCylTau), ρ' ≠ ρ →
      quadCylRoot a b c d ρ (primitiveGenerator L (hσ.of_isFaceOf hτ) ρ') = 0 := by
    intro a b c d ρ ρ' hne; rw [primitiveGenerator_quadCylTau, quadCylRoot_def]
    have hne_r : quadCylTauRayEquiv ρ' ≠ quadCylTauRayEquiv ρ :=
      fun h => hne (quadCylTauRayEquiv.injective h)
    generalize quadCylTauRayEquiv ρ = r at hne_r ⊢
    generalize quadCylTauRayEquiv ρ' = r' at hne_r ⊢
    fin_cases r <;> fin_cases r' <;>
      simp [coordChar_apply, Fin.sum_univ_four, quadCylGen] at hne_r ⊢
  exact ⟨hroot hb₁ hd₁, hroot hb₂ hd₂, hpair a₁ b₁ c₁ d₁, hpair a₂ b₂ c₂ d₂⟩

private noncomputable def quadCylIndex (i j : ℕ) : ToricRay quadCylTau → ℕ :=
  fun ρ => if quadCylTauRayEquiv ρ = 0 then i else j

private theorem quadCylRootMul_eq_sum {K : Type*} [CommRing K] {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (x y : ToricPoint K (isIntegralLattice_intCast 4) quadCylCone)
    (u : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone) :
    let hcomp := isCompatibleRootFamily_quadCyl a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hb₁ hb₂ hd₁ hd₂
    rootMul hcomp x y (charMonomial K u) =
      ∑ i ∈ Finset.range ((u.1 (Pi.single 0 1)).toNat + 1),
        ∑ j ∈ Finset.range ((u.1 (Pi.single 1 1)).toNat + 1),
          ((Nat.choose (u.1 (Pi.single 0 1)).toNat i *
              Nat.choose (u.1 (Pi.single 1 1)).toNat j : ℕ) : K) *
            x (charMonomial K (rootShiftSnd hcomp u (quadCylIndex i j))) *
            y (charMonomial K (rootShiftFstCompl hcomp u (quadCylIndex i j))) := by
  classical
  dsimp only; let hcomp := isCompatibleRootFamily_quadCyl a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hb₁ hb₂ hd₁ hd₂
  rw [rootMul_charMonomial, rootMulVal_def, ← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ => quadCylIndex p.1 p.2)
    (fun ⟨i, j⟩ hp => mem_rootIndexBox_iff.mpr fun ρ => by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [quadCyl_pairing_apply]; simp only [quadCylIndex]; split_ifs <;> omega)
    (fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hEq => Prod.ext
      (by simpa [quadCylIndex, quadCylRay0] using congrFun hEq quadCylRay0)
      (by simpa [quadCylIndex, quadCylRay1] using congrFun hEq quadCylRay1))
    (fun c hc => ⟨(c quadCylRay0, c quadCylRay1), by
      rw [mem_rootIndexBox_iff] at hc; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have h0 := hc quadCylRay0; have h1 := hc quadCylRay1; rw [quadCyl_pairing_apply] at h0 h1
      simp only [quadCylRay0, quadCylRay1, Equiv.apply_symm_apply, ↓reduceIte,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h0 h1
      exact ⟨Nat.lt_succ_of_le h0, Nat.lt_succ_of_le h1⟩, by
      ext ρ; simp only [quadCylIndex]; have hr := quadCylTauRayEquiv.symm_apply_apply ρ
      generalize quadCylTauRayEquiv ρ = r at hr; fin_cases r
      · simpa [quadCylRay0] using congrArg c hr
      · simpa [quadCylRay1] using congrArg c hr⟩)
    (fun ⟨i, j⟩ _ => by
      congr 2; congr 1
      rw [rootBinomCoeff_def, quadCylTau_prod, quadCyl_pairing_apply, quadCyl_pairing_apply]
      simp [quadCylIndex, quadCylRay0, quadCylRay1])

/-- Explicit multiplication formula on the cylinder over a quadratic cone. -/
theorem quadCylRootMul_apply {K : Type*} [CommRing K] {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (x y : ToricPoint K (isIntegralLattice_intCast 4) quadCylCone) :
    let hcomp := isCompatibleRootFamily_quadCyl a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hb₁ hb₂ hd₁ hd₂
    let vx := (quadCylPointEquiv K x).1; let vy := (quadCylPointEquiv K y).1
    let vxy := (quadCylPointEquiv K (rootMul hcomp x y)).1
    vxy 0 = vx 0 * vy 2 ^ a₁ * vy 3 ^ b₁ + vy 0 * vx 2 ^ a₂ * vx 3 ^ b₂ ∧
    vxy 1 = vx 1 * vy 2 ^ c₁ * vy 3 ^ d₁ + vy 1 * vx 2 ^ c₂ * vx 3 ^ d₂ ∧
    vxy 2 = vx 2 * vy 2 ∧ vxy 3 = vx 3 * vy 3 ∧
    vxy 4 = vx 4 * vy 2 ^ (a₁ + c₁) * vy 3 ^ (b₁ + d₁ - 1) +
            vy 4 * vx 2 ^ (a₂ + c₂) * vx 3 ^ (b₂ + d₂ - 1) +
            vx 0 * vx 2 ^ c₂ * vx 3 ^ (d₂ - 1) * vy 1 * vy 2 ^ a₁ * vy 3 ^ (b₁ - 1) +
            vy 0 * vy 2 ^ c₁ * vy 3 ^ (d₁ - 1) * vx 1 * vx 2 ^ a₂ * vx 3 ^ (b₂ - 1) := by
  let hcomp := isCompatibleRootFamily_quadCyl a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hb₁ hb₂ hd₁ hd₂
  have hbox : ∀ (u : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone) (i j : ℕ),
      i ≤ (u.1 (Pi.single 0 1)).toNat → j ≤ (u.1 (Pi.single 1 1)).toNat →
      quadCylIndex i j ∈ rootIndexBox (isIntegralLattice_intCast 4) isToricCone_quadCylCone
        quadCylTau_isFaceOf u := fun _ _ _ _ _ => mem_rootIndexBox_iff.mpr fun ρ => by
    rw [quadCyl_pairing_apply]; simp only [quadCylIndex]; split_ifs <;> assumption
  have hshift : ∀ (z : ToricPoint K (isIntegralLattice_intCast 4) quadCylCone)
      (u u' : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone) (a b c d p q : ℕ),
      (∀ k : Fin 4, u'.1 (Pi.single k 1) = u.1 (Pi.single k 1) +
        (p : ℤ) * (![-1, 0, (a : ℤ), (b : ℤ)] k) + (q : ℤ) * (![0, -1, (c : ℤ), (d : ℤ)] k)) →
      let s0 := u.1 (Pi.single 0 1) - p; let s1 := u.1 (Pi.single 1 1) - q
      let s2 := u.1 (Pi.single 2 1) + (p : ℤ) * a + (q : ℤ) * c
      let s3 := u.1 (Pi.single 3 1) + (p : ℤ) * b + (q : ℤ) * d
      let v := (quadCylPointEquiv K z).1
      z (charMonomial K u') =
        if 0 ≤ s3 then v 0 ^ s0.toNat * v 1 ^ s1.toNat * v 2 ^ s2.toNat * v 3 ^ s3.toNat
        else v 0 ^ (s0 + s3).toNat * v 1 ^ (s1 + s3).toNat * v 2 ^ s2.toNat *
          v 4 ^ (-s3).toNat := fun _ _ _ _ _ _ _ _ _ hc => by
    rw [quadCylPointEquiv_charMonomial]
    simp only [hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; congr 1 <;> ring_nf
  have hsnd := fun (u : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone) (i j : ℕ)
      (hi : i ≤ (u.1 (Pi.single 0 1)).toNat) (hj : j ≤ (u.1 (Pi.single 1 1)).toNat) =>
    hshift x u _ a₂ b₂ c₂ d₂ i j fun _ => by
      rw [rootShiftSnd_coe hcomp (hbox u i j hi hj), quadCylTau_sum]
      simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul, quadCylIndex,
        quadCylRoot_def, quadCylRay0, quadCylRay1, Equiv.apply_symm_apply, ↓reduceIte,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff, coordChar_single]; ring
  have hfst := fun (u : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone) (i j : ℕ)
      (hi : i ≤ (u.1 (Pi.single 0 1)).toNat) (hj : j ≤ (u.1 (Pi.single 1 1)).toNat) =>
    hshift y u _ a₁ b₁ c₁ d₁ ((u.1 (Pi.single 0 1)).toNat - i) ((u.1 (Pi.single 1 1)).toNat - j)
      fun _ => by
        rw [rootShiftFstCompl_coe hcomp (hbox u i j hi hj), quadCylTau_sum,
          quadCyl_pairing_apply, quadCyl_pairing_apply]
        simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul, quadCylIndex,
          quadCylRoot_def, quadCylRay0, quadCylRay1, Equiv.apply_symm_apply, ↓reduceIte,
          Fin.one_eq_zero_iff, Nat.reduceEqDiff, coordChar_single]; ring
  have hz : ∀ m k, 0 ≤ ((quadCylDualGen m).1 (Pi.single k 1)).toNat := fun _ _ => Nat.zero_le _
  have h00 : ∀ m : Fin 5, ((quadCylDualGen m).1 (Pi.single 0 1)).toNat = 0 →
      ((quadCylDualGen m).1 (Pi.single 1 1)).toNat = 0 →
      (quadCylPointEquiv K (rootMul hcomp x y)).1 m =
        x (charMonomial K (rootShiftSnd hcomp (quadCylDualGen m) (quadCylIndex 0 0))) *
        y (charMonomial K (rootShiftFstCompl hcomp (quadCylDualGen m) (quadCylIndex 0 0))) :=
    fun _ h0 h1 => by
      rw [quadCylPointEquiv_apply, quadCylRootMul_eq_sum hb₁ hb₂ hd₁ hd₂, h0, h1]; simp
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [quadCylPointEquiv_apply, quadCylRootMul_eq_sum hb₁ hb₂ hd₁ hd₂,
      show ((quadCylDualGen 0).1 (Pi.single 0 1)).toNat = 1 by simp [quadCylDualGen],
      show ((quadCylDualGen 0).1 (Pi.single 1 1)).toNat = 0 by simp [quadCylDualGen]]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hsnd _ 0 0 (hz 0 0) (hz 0 1), hsnd _ 1 0 (by simp [quadCylDualGen]) (hz 0 1),
      hfst _ 0 0 (hz 0 0) (hz 0 1), hfst _ 1 0 (by simp [quadCylDualGen]) (hz 0 1)]
    simp [quadCylDualGen]; ring
  · rw [quadCylPointEquiv_apply, quadCylRootMul_eq_sum hb₁ hb₂ hd₁ hd₂,
      show ((quadCylDualGen 1).1 (Pi.single 0 1)).toNat = 0 by simp [quadCylDualGen],
      show ((quadCylDualGen 1).1 (Pi.single 1 1)).toNat = 1 by simp [quadCylDualGen]]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hsnd _ 0 0 (hz 1 0) (hz 1 1), hsnd _ 0 1 (hz 1 0) (by simp [quadCylDualGen]),
      hfst _ 0 0 (hz 1 0) (hz 1 1), hfst _ 0 1 (hz 1 0) (by simp [quadCylDualGen])]
    simp [quadCylDualGen]; ring
  · rw [h00 2 (by simp [quadCylDualGen]) (by simp [quadCylDualGen]),
      hsnd _ 0 0 (hz 2 0) (hz 2 1), hfst _ 0 0 (hz 2 0) (hz 2 1)]; simp [quadCylDualGen]
  · rw [h00 3 (by simp [quadCylDualGen]) (by simp [quadCylDualGen]),
      hsnd _ 0 0 (hz 3 0) (hz 3 1), hfst _ 0 0 (hz 3 0) (hz 3 1)]; simp [quadCylDualGen]
  · rw [quadCylPointEquiv_apply, quadCylRootMul_eq_sum hb₁ hb₂ hd₁ hd₂,
      show ((quadCylDualGen 4).1 (Pi.single 0 1)).toNat = 1 by simp [quadCylDualGen],
      show ((quadCylDualGen 4).1 (Pi.single 1 1)).toNat = 1 by simp [quadCylDualGen]]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h40 : 1 ≤ ((quadCylDualGen 4).1 (Pi.single 0 1)).toNat := by simp [quadCylDualGen]
    have h41 : 1 ≤ ((quadCylDualGen 4).1 (Pi.single 1 1)).toNat := by simp [quadCylDualGen]
    rw [hsnd _ 0 0 (hz 4 0) (hz 4 1), hsnd _ 0 1 (hz 4 0) h41, hsnd _ 1 0 h40 (hz 4 1),
      hsnd _ 1 1 h40 h41, hfst _ 0 0 (hz 4 0) (hz 4 1), hfst _ 0 1 (hz 4 0) h41,
      hfst _ 1 0 h40 (hz 4 1), hfst _ 1 1 h40 h41]
    have h1 : ∀ p : ℕ, 0 < p → (0 : ℤ) ≤ -1 + p ∧ (-1 + (p : ℤ)).toNat = p - 1 :=
      fun _ _ => by omega
    have h2 : ∀ p q : ℕ, 0 < p → (0 : ℤ) ≤ -1 + p + q ∧ (-1 + (p : ℤ) + q).toNat = p + q - 1 :=
      fun _ _ _ => by omega
    have hadd : ∀ p q : ℕ, ((p : ℤ) + q).toNat = p + q := fun _ _ => by omega
    simp only [quadCylDualGen, coordChar_single, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Nat.choose_zero_right, Nat.choose_self, mul_one, Nat.cast_one, one_mul,
      Nat.cast_zero, zero_mul, add_zero, zero_add, sub_zero, sub_self, Int.toNat_one, Nat.sub_zero,
      Nat.sub_self, neg_neg, show ¬ (0 : ℤ) ≤ -1 by omega, (h1 _ hb₁).1, (h1 _ hb₂).1,
      (h1 _ hd₁).1, (h1 _ hd₂).1, (h2 _ _ hb₁).1, (h2 _ _ hb₂).1, ↓reduceIte, hadd, (h1 _ hb₁).2,
      (h1 _ hb₂).2, (h1 _ hd₁).2, (h1 _ hd₂).2, (h2 _ _ hb₁).2, (h2 _ _ hb₂).2, Int.toNat_zero,
      Int.toNat_natCast, pow_zero, pow_one, add_neg_cancel]; ring

/-- Active criterion on the cylinder over a quadratic cone: the root monoid is active iff
$(a_1 - a_2)(d_1 - d_2) - (b_1 - b_2)(c_1 - c_2) \ne 0$. -/
theorem quadCyl_active_iff (a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℕ) :
    LinearIndependent ℤ (fun ρ : ToricRay quadCylTau =>
        quadCylRoot a₂ b₂ c₂ d₂ ρ - quadCylRoot a₁ b₁ c₁ d₁ ρ) ↔
      ((a₁ : ℤ) - a₂) * ((d₁ : ℤ) - d₂) - ((b₁ : ℤ) - b₂) * ((c₁ : ℤ) - c₂) ≠ 0 := by
  let u₁ : ℤ := (a₂ : ℤ) - a₁; let u₂ : ℤ := (b₂ : ℤ) - b₁
  let v₁ : ℤ := (c₂ : ℤ) - c₁; let v₂ : ℤ := (d₂ : ℤ) - d₁
  rw [show ((a₁ : ℤ) - a₂) * ((d₁ : ℤ) - d₂) - ((b₁ : ℤ) - b₂) * ((c₁ : ℤ) - c₂) =
      u₁ * v₂ - u₂ * v₁ by dsimp only [u₁, u₂, v₁, v₂]; ring,
    ← linearIndependent_equiv quadCylTauRayEquiv.symm, Fintype.linearIndependent_iff]
  have hcomb : ∀ g : Fin 2 → ℤ,
      (∑ i : Fin 2, g i • ((fun ρ => quadCylRoot a₂ b₂ c₂ d₂ ρ - quadCylRoot a₁ b₁ c₁ d₁ ρ) ∘
          quadCylTauRayEquiv.symm) i = 0) ↔
        g 0 * u₁ + g 1 * v₁ = 0 ∧ g 0 * u₂ + g 1 * v₂ = 0 := fun g =>
    ⟨fun h => by
      have h2 := congrArg (fun f : (Fin 4 → ℤ) →+ ℤ => f (Pi.single 2 1)) h
      have h3 := congrArg (fun f : (Fin 4 → ℤ) →+ ℤ => f (Pi.single 3 1)) h
      simp only [Fin.sum_univ_two, Function.comp_apply, quadCylRoot_def, Equiv.apply_symm_apply,
        AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply, AddMonoidHom.sub_apply,
        AddMonoidHom.zero_apply, coordChar_single, zsmul_eq_mul, Int.cast_id,
        Matrix.cons_val] at h2 h3
      exact ⟨by dsimp only [u₁, v₁]; linarith, by dsimp only [u₂, v₂]; linarith⟩,
    fun ⟨h2, h3⟩ => by
      rw [← coordChar_eq_self (∑ i : Fin 2, g i • _)]
      have hvec : (fun j : Fin 4 => (∑ i : Fin 2, g i • ((fun ρ => quadCylRoot a₂ b₂ c₂ d₂ ρ -
          quadCylRoot a₁ b₁ c₁ d₁ ρ) ∘ quadCylTauRayEquiv.symm) i) (Pi.single j 1)) = 0 := by
        ext j; fin_cases j <;> simp only [Fin.sum_univ_two, Function.comp_apply, quadCylRoot_def,
          Equiv.apply_symm_apply, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply,
          AddMonoidHom.sub_apply, coordChar_single, zsmul_eq_mul, Int.cast_id, Pi.zero_apply] <;>
          (first | (simp; done) | (dsimp only [u₁, u₂, v₁, v₂] at h2 h3; simp; linarith))
      rw [hvec]; exact AddMonoidHom.ext fun _ => by simp [coordChar_apply]⟩
  refine ⟨fun hli hdet0 => ?_, fun hne g hg i => ?_⟩
  · by_cases hu1 : u₁ = 0
    · by_cases hu2 : u₂ = 0
      · have h0 := hli ![1, 0] ((hcomb ![1, 0]).mpr (by simp [hu1, hu2])) 0; simp at h0
      · have hv1 : v₁ = 0 := (mul_eq_zero.mp (by linear_combination -hdet0 + hu1 * v₂ :
          u₂ * v₁ = 0)).resolve_left hu2
        have h1 := hli ![-v₂, u₂] ((hcomb ![-v₂, u₂]).mpr (by simp [hu1, hv1]; ring)) 1
        simp [hu2] at h1
    · have h1 := hli ![-v₁, u₁] ((hcomb ![-v₁, u₁]).mpr ⟨by simp; ring, by simp; linarith⟩) 1
      simp [hu1] at h1
  · obtain ⟨h2, h3⟩ := (hcomb g).mp hg; fin_cases i
    · exact (mul_eq_zero.mp (by linear_combination v₂ * h2 - v₁ * h3 :
        g 0 * (u₁ * v₂ - u₂ * v₁) = 0)).resolve_right hne
    · exact (mul_eq_zero.mp (by linear_combination -u₂ * h2 + u₁ * h3 :
        g 1 * (u₁ * v₂ - u₂ * v₁) = 0)).resolve_right hne

private theorem mem_torusOrbitClosure_quadCyl_iff {K : Type*} [CommRing K]
    (x : ToricPoint K (isIntegralLattice_intCast 4) quadCylCone) :
    x ∈ torusOrbitClosure K (isIntegralLattice_intCast 4) quadCylCone quadCylTau ↔
      (quadCylPointEquiv K x).1 0 = 0 ∧ (quadCylPointEquiv K x).1 1 = 0 ∧
      (quadCylPointEquiv K x).1 4 = 0 := by
  rw [mem_torusOrbitClosure_iff quadCylTau_isFaceOf.le]
  refine ⟨fun hx => ?_, fun ⟨hx0, hx1, hx4⟩ u hu => ?_⟩
  · have hnot : ∀ j ρ, (quadCylDualGen j).1 (primitiveGenerator (isIntegralLattice_intCast 4)
        (isToricCone_quadCylCone.of_isFaceOf quadCylTau_isFaceOf) ρ) ≠ 0 →
        quadCylDualGen j ∉ dualSemigroupPerp (isIntegralLattice_intCast 4)
          quadCylCone quadCylTau := fun _ ρ hne h =>
      hne ((mem_dualSemigroupPerp_iff_forall_ray isToricCone_quadCylCone
        quadCylTau_isFaceOf _).mp h ρ)
    exact ⟨hx _ (hnot 0 quadCylRay0
        (by rw [quadCyl_pairing_apply]; simp [quadCylRay0, quadCylDualGen])),
      hx _ (hnot 1 quadCylRay1 (by rw [quadCyl_pairing_apply]; simp [quadCylRay1, quadCylDualGen])),
      hx _ (hnot 4 quadCylRay0 (by rw [quadCyl_pairing_apply]; simp [quadCylRay0, quadCylDualGen]))⟩
  · rw [mem_dualSemigroupPerp_iff_forall_ray isToricCone_quadCylCone quadCylTau_isFaceOf] at hu
    push Not at hu; rcases hu with ⟨ρ, hρ⟩; rw [quadCyl_pairing_apply] at hρ
    obtain ⟨h0, h1, _, _, _⟩ := (mem_dualSemigroup_quadCylCone_iff u.1).mp u.2
    have hpos : 1 ≤ u.1 (Pi.single 0 1) ∨ 1 ≤ u.1 (Pi.single 1 1) := by split_ifs at hρ <;> omega
    rw [quadCylPointEquiv_charMonomial]; split_ifs with hm3
    · rcases hpos with h0' | h1'
      · rw [hx0, zero_pow (by omega : (u.1 (Pi.single 0 1)).toNat ≠ 0)]; ring
      · rw [hx1, zero_pow (by omega : (u.1 (Pi.single 1 1)).toNat ≠ 0)]; ring
    · rw [hx4, zero_pow (by omega : (-u.1 (Pi.single 3 1)).toNat ≠ 0)]; ring

private theorem quadCyl_centerEqIndex_iff {K : Type*} [CommRing K]
    (a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℕ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (x : ToricPoint K (isIntegralLattice_intCast 4) quadCylCone) :
    let hcomp := isCompatibleRootFamily_quadCyl a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hb₁ hb₂ hd₁ hd₂
    (∀ (ρ : ToricRay quadCylTau) (u : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone),
      (ρ, u) ∈ CenterEqIndex (isIntegralLattice_intCast 4) isToricCone_quadCylCone
          quadCylTau_isFaceOf →
        x (charMonomial K (rootShiftFstOne hcomp u ρ)) =
          x (charMonomial K (rootShiftSndOne hcomp u ρ))) ↔
      (quadCylPointEquiv K x).1 2 ^ a₁ * (quadCylPointEquiv K x).1 3 ^ b₁ =
        (quadCylPointEquiv K x).1 2 ^ a₂ * (quadCylPointEquiv K x).1 3 ^ b₂ ∧
      (quadCylPointEquiv K x).1 2 ^ c₁ * (quadCylPointEquiv K x).1 3 ^ d₁ =
        (quadCylPointEquiv K x).1 2 ^ c₂ * (quadCylPointEquiv K x).1 3 ^ d₂ := by
  dsimp only; let L := isIntegralLattice_intCast 4; let hσ := isToricCone_quadCylCone
  let hτ := quadCylTau_isFaceOf
  let hcomp := isCompatibleRootFamily_quadCyl a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hb₁ hb₂ hd₁ hd₂
  refine ⟨fun h => ?_, fun ⟨heq1, heq2⟩ ρ u hidx => ?_⟩
  · have hmem : ∀ r : Fin 2, (quadCylTauRayEquiv.symm r, quadCylDualGen (Fin.castLE (by omega) r)) ∈
        CenterEqIndex L hσ hτ := fun r => mem_CenterEqIndex_iff.mpr
      ⟨by rw [quadCyl_pairing_apply]; fin_cases r <;> simp [quadCylDualGen], fun ρ' hne => by
        rw [quadCyl_pairing_apply]
        have hne' : quadCylTauRayEquiv ρ' ≠ r :=
          fun h => hne (quadCylTauRayEquiv.injective (by simp [h]))
        generalize quadCylTauRayEquiv ρ' = r' at hne'
        fin_cases r <;> fin_cases r' <;> simp [quadCylDualGen] at hne' ⊢⟩
    have h0 := h _ _ (hmem 0); have h1 := h _ _ (hmem 1)
    rw [quadCylPointEquiv_charMonomial, quadCylPointEquiv_charMonomial,
      rootShiftFstOne_coe hcomp (by rw [quadCyl_pairing_apply]; simp [quadCylDualGen]),
      rootShiftSndOne_coe hcomp (by rw [quadCyl_pairing_apply]; simp [quadCylDualGen])] at h0 h1
    exact ⟨by simpa [quadCylDualGen, quadCylRoot_def] using h0,
      by simpa [quadCylDualGen, quadCylRoot_def] using h1⟩
  · rw [mem_CenterEqIndex_iff] at hidx
    obtain ⟨_, _, hu2, hu13, hu03⟩ := (mem_dualSemigroup_quadCylCone_iff u.1).mp u.2
    have hu_pos : 1 ≤ u.1 (primitiveGenerator L (hσ.of_isFaceOf hτ) ρ) := by omega
    have h0 := hidx.1; rw [quadCyl_pairing_apply] at h0
    rw [quadCylPointEquiv_charMonomial, quadCylPointEquiv_charMonomial,
      rootShiftFstOne_coe hcomp hu_pos, rootShiftSndOne_coe hcomp hu_pos]
    set u2 := u.1 (Pi.single 2 1); set u3 := u.1 (Pi.single 3 1)
    set vx := (quadCylPointEquiv K x).1
    have hfin : ∀ (p₁ q₁ p₂ q₂ : ℕ) (e₁ e₂ : K), 0 < q₁ → 0 < q₂ → 0 ≤ u3 →
        vx 2 ^ p₁ * vx 3 ^ q₁ = vx 2 ^ p₂ * vx 3 ^ q₂ →
        (if 0 ≤ u3 + (q₁ : ℤ) then vx 0 ^ (0 : ℤ).toNat * vx 1 ^ (0 : ℤ).toNat *
            vx 2 ^ (u2 + (p₁ : ℤ)).toNat * vx 3 ^ (u3 + (q₁ : ℤ)).toNat else e₁) =
        (if 0 ≤ u3 + (q₂ : ℤ) then vx 0 ^ (0 : ℤ).toNat * vx 1 ^ (0 : ℤ).toNat *
            vx 2 ^ (u2 + (p₂ : ℤ)).toNat * vx 3 ^ (u3 + (q₂ : ℤ)).toNat else e₂) := by
      intro p₁ q₁ p₂ q₂ _ _ _ _ hu3 heq
      have ha : ∀ (z : ℤ) (m : ℕ), 0 ≤ z → (z + m).toNat = z.toNat + m := fun _ _ _ => by omega
      simp only [show 0 ≤ u3 + (q₁ : ℤ) by omega, show 0 ≤ u3 + (q₂ : ℤ) by omega, ↓reduceIte,
        Int.toNat_zero, pow_zero, one_mul, ha u2 p₁ hu2, ha u2 p₂ hu2, ha u3 q₁ hu3, ha u3 q₂ hu3,
        pow_add]; linear_combination (vx 2 ^ u2.toNat * vx 3 ^ u3.toNat) * heq
    generalize hr : quadCylTauRayEquiv ρ = r at h0; fin_cases r
    · have hu1 : u.1 (Pi.single 1 1) = 0 := by
        have h := hidx.2 quadCylRay1 fun h => by
          have := congrArg quadCylTauRayEquiv h; simp [quadCylRay1, hr] at this
        rw [quadCyl_pairing_apply] at h; simpa [quadCylRay1] using h
      simpa only [AddMonoidHom.add_apply, quadCylRoot_def, hr, coordChar_single,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show u.1 (Pi.single 0 1) = 1
        by simpa using h0, hu1, add_neg_cancel, add_zero] using
        hfin a₁ b₁ a₂ b₂ _ _ hb₁ hb₂ (by omega) heq1
    · have hu0 : u.1 (Pi.single 0 1) = 0 := by
        have h := hidx.2 quadCylRay0 fun h => by
          have := congrArg quadCylTauRayEquiv h; simp [quadCylRay0, hr] at this
        rw [quadCyl_pairing_apply] at h; simpa [quadCylRay0] using h
      simpa only [AddMonoidHom.add_apply, quadCylRoot_def, hr, coordChar_single,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, show u.1 (Pi.single 1 1) = 1
        by simpa using h0, hu0, add_neg_cancel, add_zero] using
        hfin c₁ d₁ c₂ d₂ _ _ hd₁ hd₂ (by omega) heq2

/-- Center of an active root monoid on the cylinder over a quadratic cone over a field of
characteristic zero is given by $x_1 = x_2 = x_5 = 0$, $x_3^{a_1} x_4^{b_1} = x_3^{a_2} x_4^{b_2}$,
and $x_3^{c_1} x_4^{d_1} = x_3^{c_2} x_4^{d_2}$. -/
theorem example_9_5_quadCyl_center {K : Type*} [Field K] [CharZero K]
    {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hact : ((a₁ : ℤ) - a₂) * ((d₁ : ℤ) - d₂) - ((b₁ : ℤ) - b₂) * ((c₁ : ℤ) - c₂) ≠ 0)
    (x : ToricPoint K (isIntegralLattice_intCast 4) quadCylCone) :
    x ∈ rootCenter (isCompatibleRootFamily_quadCyl a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hb₁ hb₂ hd₁ hd₂) ↔
      (quadCylPointEquiv K x).1 0 = 0 ∧ (quadCylPointEquiv K x).1 1 = 0 ∧
      (quadCylPointEquiv K x).1 4 = 0 ∧
      (quadCylPointEquiv K x).1 2 ^ a₁ * (quadCylPointEquiv K x).1 3 ^ b₁ =
        (quadCylPointEquiv K x).1 2 ^ a₂ * (quadCylPointEquiv K x).1 3 ^ b₂ ∧
      (quadCylPointEquiv K x).1 2 ^ c₁ * (quadCylPointEquiv K x).1 3 ^ d₁ =
        (quadCylPointEquiv K x).1 2 ^ c₂ * (quadCylPointEquiv K x).1 3 ^ d₂ := by
  have hc := quadCyl_centerEqIndex_iff a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hb₁ hb₂ hd₁ hd₂ x; dsimp only at hc
  rw [theorem_9_2_active_center
      (isCompatibleRootFamily_quadCyl a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hb₁ hb₂ hd₁ hd₂)
      ((quadCyl_active_iff a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂).mpr hact),
    Set.mem_inter_iff, mem_torusOrbitClosure_quadCyl_iff, Set.mem_ofPred_eq, hc]; tauto

/-- The two center equations $x_3^{a_1} x_4^{b_1} = x_3^{a_2} x_4^{b_2}$ and
$x_3^{c_1} x_4^{d_1} = x_3^{c_2} x_4^{d_2}$ with $b_1, b_2, d_1, d_2 > 0$ imply
$x_3^{a_1 + c_1} x_4^{b_1 + d_1 - 1} = x_3^{a_2 + c_2} x_4^{b_2 + d_2 - 1}$ over any integral
domain $K$. -/
theorem example_9_5_implied_fifth_eq {K : Type*} [CommRing K] [IsDomain K]
    {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {x₃ x₄ : K} (h1 : x₃ ^ a₁ * x₄ ^ b₁ = x₃ ^ a₂ * x₄ ^ b₂)
    (h2 : x₃ ^ c₁ * x₄ ^ d₁ = x₃ ^ c₂ * x₄ ^ d₂) :
    x₃ ^ (a₁ + c₁) * x₄ ^ (b₁ + d₁ - 1) = x₃ ^ (a₂ + c₂) * x₄ ^ (b₂ + d₂ - 1) := by
  by_cases hx4 : x₄ = 0
  · subst hx4; rw [zero_pow (by omega), zero_pow (by omega), mul_zero, mul_zero]
  · apply mul_right_cancel₀ hx4
    have hpow : ∀ p q : ℕ, 1 ≤ p + q → x₄ ^ (p + q - 1) * x₄ = x₄ ^ p * x₄ ^ q :=
      fun _ _ h => by rw [← pow_succ, Nat.sub_add_cancel h, pow_add]
    rw [mul_assoc, mul_assoc, hpow b₁ d₁ (by omega), hpow b₂ d₂ (by omega), pow_add, pow_add]
    linear_combination (x₃ ^ c₁ * x₄ ^ d₁) * h1 + (x₃ ^ a₂ * x₄ ^ b₂) * h2

/-- Counterexample showing that the orbit-closure hypothesis $x \in \overline{O_\tau}$ is
essential for the center-difference vanishing lemma: on `quadCylCone` over $\mathbb{Q}$ with
active parameters $(a_1, b_1, a_2, b_2, c_1, d_1, c_2, d_2) = (0, 1, 1, 1, 0, 1, 0, 2)$ and
$x = (0, 1, 2, 0, 1)$, all $I$-equations hold, yet `centerDiffTerm hcomp x q₅ (0, 1) = -1 ≠ 0`. -/
theorem lemma_9_3_counterexample_without_orbitClosure :
    let hcomp := isCompatibleRootFamily_quadCyl 0 1 1 1 0 1 0 2
      Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_two
    let x : ToricPoint ℚ (isIntegralLattice_intCast 4) quadCylCone :=
      (quadCylPointEquiv ℚ).symm ⟨![0, 1, 2, 0, 1], by norm_num⟩
    LinearIndependent ℤ
        (fun ρ : ToricRay quadCylTau => quadCylRoot 1 1 0 2 ρ - quadCylRoot 0 1 0 1 ρ) ∧
    (∀ (ρ : ToricRay quadCylTau) (u : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone),
      (ρ, u) ∈ CenterEqIndex (isIntegralLattice_intCast 4) isToricCone_quadCylCone
          quadCylTau_isFaceOf →
        x (charMonomial ℚ (rootShiftFstOne hcomp u ρ)) =
          x (charMonomial ℚ (rootShiftSndOne hcomp u ρ))) ∧
    ∃ (u : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone) (t : ToricRay quadCylTau → ℕ),
      t ∈ rootIndexBox (isIntegralLattice_intCast 4) isToricCone_quadCylCone
          quadCylTau_isFaceOf u ∧
      (∃ ρ : ToricRay quadCylTau, t ρ < (u.1 (primitiveGenerator (isIntegralLattice_intCast 4)
          (isToricCone_quadCylCone.of_isFaceOf quadCylTau_isFaceOf) ρ)).toNat) ∧
      centerDiffTerm hcomp x u t ≠ 0 := by
  let L := isIntegralLattice_intCast 4; let hσ := isToricCone_quadCylCone
  let hτ := quadCylTau_isFaceOf; let t := quadCylIndex 0 1
  let hcomp := isCompatibleRootFamily_quadCyl 0 1 1 1 0 1 0 2
    Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_two
  let x : ToricPoint ℚ L quadCylCone := (quadCylPointEquiv ℚ).symm ⟨![0, 1, 2, 0, 1], by norm_num⟩
  have hx_eq : (quadCylPointEquiv ℚ x).1 = ![0, 1, 2, 0, 1] := by simp [x]
  refine ⟨(quadCyl_active_iff 0 1 1 1 0 1 0 2).mpr (by norm_num),
    (quadCyl_centerEqIndex_iff 0 1 1 1 0 1 0 2 Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one
      Nat.zero_lt_two x).mpr (by rw [hx_eq]; norm_num), ?_⟩
  have hlt : t quadCylRay0 <
      ((quadCylDualGen 4).1 (primitiveGenerator L (hσ.of_isFaceOf hτ) quadCylRay0)).toNat := by
    rw [quadCyl_pairing_apply]; simp [t, quadCylIndex, quadCylRay0, quadCylDualGen]
  refine ⟨quadCylDualGen 4, t, mem_rootIndexBox_iff.mpr fun ρ => by
    rw [quadCyl_pairing_apply]; simp only [t, quadCylIndex]; split_ifs <;> simp [quadCylDualGen],
    ⟨quadCylRay0, hlt⟩, ?_⟩
  rw [centerDiffTerm_pascal hcomp x (quadCylDualGen 4) hlt]
  have hu_pos : 1 ≤ (quadCylDualGen 4).1 (primitiveGenerator L (hσ.of_isFaceOf hτ) quadCylRay0) :=
    by rw [quadCyl_pairing_apply]; simp [quadCylRay0, quadCylDualGen]
  have h1 := rootShiftFstOne_coe hcomp hu_pos; have h2 := rootShiftSndOne_coe hcomp hu_pos
  have htop : ∀ u', (∀ ρ, t ρ = (u'.1 (primitiveGenerator L (hσ.of_isFaceOf hτ) ρ)).toNat) →
      centerDiffTerm hcomp x u' t = x (charMonomial ℚ u') := fun u' hu' => by
    rw [show t = _ from funext hu']; exact centerDiffTerm_top hcomp x u'
  rw [htop _ fun ρ => by
      rw [quadCyl_pairing_apply, h1]; simp only [t, quadCylIndex]
      split_ifs <;> simp [quadCylRay0, quadCylDualGen, quadCylRoot_def],
    htop _ fun ρ => by
      rw [quadCyl_pairing_apply, h2]; simp only [t, quadCylIndex]
      split_ifs <;> simp [quadCylRay0, quadCylDualGen, quadCylRoot_def],
    quadCylPointEquiv_charMonomial, quadCylPointEquiv_charMonomial, h1, h2]
  simp only [AddMonoidHom.add_apply, quadCylDualGen, quadCylRoot_def, quadCylRay0,
    Equiv.apply_symm_apply, coordChar_single, hx_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- Counterexample in the non-active case: on `quadCylCone` over $\mathbb{Q}$ with non-active
parameters $(a_1, b_1, a_2, b_2, c_1, d_1, c_2, d_2) = (0, 1, 1, 1, 0, 1, 0, 1)$
($e_1^{(2)} = e_2^{(2)}$) and $x = (0, 1, 2, 0, 0)$, the point $x$ satisfies both the enlarged
vanishing condition and all $I$-equations, yet $x \notin Z(X)$ (witnessed by
$y = (1, 1, 1, 1, 1)$ where $(x * y)_5 = 2 \ne 1 = (y * x)_5$). -/
theorem remark_9_4_counterexample_nonactive :
    let hcomp := isCompatibleRootFamily_quadCyl 0 1 1 1 0 1 0 1
      Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one
    let x : ToricPoint ℚ (isIntegralLattice_intCast 4) quadCylCone :=
      (quadCylPointEquiv ℚ).symm ⟨![0, 1, 2, 0, 0], by norm_num⟩
    ¬ LinearIndependent ℤ
        (fun ρ : ToricRay quadCylTau => quadCylRoot 1 1 0 1 ρ - quadCylRoot 0 1 0 1 ρ) ∧
    (∀ u : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone,
      (∑ ρ : ToricRay quadCylTau, (u.1 (primitiveGenerator (isIntegralLattice_intCast 4)
          (isToricCone_quadCylCone.of_isFaceOf quadCylTau_isFaceOf) ρ)).toNat •
            (quadCylRoot 1 1 0 1 ρ - quadCylRoot 0 1 0 1 ρ)) ≠ 0 →
        x (charMonomial ℚ u) = 0) ∧
    (∀ (ρ : ToricRay quadCylTau) (u : dualSemigroup (isIntegralLattice_intCast 4) quadCylCone),
      (ρ, u) ∈ CenterEqIndex (isIntegralLattice_intCast 4) isToricCone_quadCylCone
          quadCylTau_isFaceOf →
        x (charMonomial ℚ (rootShiftFstOne hcomp u ρ)) =
          x (charMonomial ℚ (rootShiftSndOne hcomp u ρ))) ∧
    x ∉ rootCenter hcomp := by
  let hcomp := isCompatibleRootFamily_quadCyl 0 1 1 1 0 1 0 1
    Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one
  let x : ToricPoint ℚ (isIntegralLattice_intCast 4) quadCylCone :=
    (quadCylPointEquiv ℚ).symm ⟨![0, 1, 2, 0, 0], by norm_num⟩
  have hx_eq : (quadCylPointEquiv ℚ x).1 = ![0, 1, 2, 0, 0] := by simp [x]
  refine ⟨by rw [quadCyl_active_iff]; norm_num, ?_,
    (quadCyl_centerEqIndex_iff 0 1 1 1 0 1 0 1 Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one
      Nat.zero_lt_one x).mpr (by rw [hx_eq]; norm_num), ?_⟩
  · intro u hne
    have hsum : (∑ ρ : ToricRay quadCylTau, (u.1 (primitiveGenerator (isIntegralLattice_intCast 4)
        (isToricCone_quadCylCone.of_isFaceOf quadCylTau_isFaceOf) ρ)).toNat •
          (quadCylRoot 1 1 0 1 ρ - quadCylRoot 0 1 0 1 ρ)) = (u.1 (Pi.single 0 1)).toNat •
            (quadCylRoot 1 1 0 1 quadCylRay0 - quadCylRoot 0 1 0 1 quadCylRay0) := by
      rw [quadCylTau_sum, show quadCylRoot 1 1 0 1 quadCylRay1 - quadCylRoot 0 1 0 1 quadCylRay1 = 0
        by simp [quadCylRoot_def, quadCylRay1], smul_zero, add_zero, quadCyl_pairing_apply]
      simp [quadCylRay0]
    have hm0_ne : (u.1 (Pi.single 0 1)).toNat ≠ 0 := fun h0 => hne (by rw [hsum, h0, zero_smul])
    rw [quadCylPointEquiv_charMonomial, hx_eq]; split_ifs with hm3
    · simp [zero_pow hm0_ne]
    · simp [zero_pow (by omega : (-u.1 (Pi.single 3 1)).toNat ≠ 0)]
  · intro hx_center
    let y : ToricPoint ℚ (isIntegralLattice_intCast 4) quadCylCone :=
      (quadCylPointEquiv ℚ).symm ⟨![1, 1, 1, 1, 1], by norm_num⟩
    have hcomm := congrArg (fun p => (quadCylPointEquiv ℚ p).1 4)
      ((mem_rootCenter_iff hcomp).mp hx_center y)
    have hxy := (quadCylRootMul_apply (K := ℚ) Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one
      Nat.zero_lt_one (a₁ := 0) (a₂ := 1) (c₁ := 0) (c₂ := 0) x y).2.2.2.2
    have hyx := (quadCylRootMul_apply (K := ℚ) Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one
      Nat.zero_lt_one (a₁ := 0) (a₂ := 1) (c₁ := 0) (c₂ := 0) y x).2.2.2.2
    rw [hxy, hyx, hx_eq, show (quadCylPointEquiv ℚ y).1 = ![1, 1, 1, 1, 1] by simp [y]] at hcomm
    norm_num at hcomm

end Papers.arxiv_2510_16638
