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

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2510_16638.Defs
public import Papers.arxiv_2510_16638.DemazureRoots
public import Papers.arxiv_2510_16638.RootMonoid

import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The Center of an Active Root Monoid

Formalization of Section 9 (Lemma 9.1, Eq. `\eqref{form:z}`, Lemma 9.3, Theorem 9.2, and
Remark 9.4) from Nistiuk and Zaitseva, *Root monoids and active algebraic groups*
(`arXiv:2510.16638`), using standard Lean axioms:

- **Center and open-dense unit-group characterization**: `rootCenter`,
  `mem_rootCenter_iff_conj_face`.
- **Inversion formula on the unit group (Lemma 9.1)**: `lemma_9_1_face_inv_charMonomial`,
  `lemma_9_1_face_inv_unique`, `lemma_9_1_existsUnique_face_inv`.
- **Conjugation formula and general center equations (Eq. `\eqref{form:z}` and sharp repair of
  Remark 9.4)**: `rootShiftFstOne`, `rootShiftSndOne`, `rootShiftMixed`, `conjFaceShift`,
  `centerDiffTerm`, `conj_charMonomial_eq`, `conj_charMonomial_sub_eq`,
  `mem_rootCenter_iff_general`.
- **Alternating-difference reduction (sharp repair of Lemma 9.3)**: `CenterEqIndex`,
  `centerDiffTerm_pascal`, `lemma_9_3_centerDiffTerm_eq_zero_of_mem_orbitClosure`.
- **Center of an active monoid and commutative case (Theorem 9.2 and Remark 9.4)**:
  `theorem_9_2_active_center`, `remark_9_4_commutative_center`.
-/

public section

open TauCeti.Toric

namespace Papers.arxiv_2510_16638

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
variable {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ}
variable {hτ : τ.IsFaceOf σ} {e₁ e₂ : ToricRay τ → (N →+ ℤ)}

private theorem finset_sum_hom_apply {α : Type*} (s : Finset α) (f : α → N →+ ℤ) (n : N) :
    (∑ a ∈ s, f a) n = ∑ a ∈ s, f a n :=
  map_sum (AddMonoidHom.eval n) f s

private theorem dualSemigroup_pairing_nonneg (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ)
    (u : dualSemigroup hi σ) (ρ : ToricRay τ) :
    0 ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) := by
  rw [← primitiveGenerator_faceEmbedding hi hσ hτ ρ]
  exact (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 _

private theorem rootShiftSnd_pairing (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {u : dualSemigroup hi σ} {c : ToricRay τ → ℕ}
    (hc : c ∈ rootIndexBox hi hσ hτ u) (ρ : ToricRay τ) :
    (rootShiftSnd hcomp u c).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) =
      u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) - (c ρ : ℤ) := by
  classical
  rw [rootShiftSnd_coe hcomp hc, AddMonoidHom.add_apply, finset_sum_hom_apply,
    Finset.sum_eq_single ρ]
  · simp [hcomp.pairing_snd_self ρ, sub_eq_add_neg]
  · intro r _ hne; simp [hcomp.pairing_snd_ne r ρ (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_univ ρ) h

private theorem rootShiftFstCompl_pairing (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {u : dualSemigroup hi σ} {c : ToricRay τ → ℕ}
    (hc : c ∈ rootIndexBox hi hσ hτ u) (ρ : ToricRay τ) :
    (rootShiftFstCompl hcomp u c).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) =
      (c ρ : ℤ) := by
  classical
  rw [rootShiftFstCompl_coe hcomp hc, AddMonoidHom.add_apply, finset_sum_hom_apply,
    Finset.sum_eq_single ρ]
  · have hu0 := dualSemigroup_pairing_nonneg hσ hτ u ρ
    have hle := mem_rootIndexBox_iff.mp hc ρ
    simp only [AddMonoidHom.smul_apply, nsmul_eq_mul, hcomp.pairing_fst_self ρ]; omega
  · intro r _ hne; simp [hcomp.pairing_fst_ne r ρ (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_univ ρ) h

private theorem zpow_two_eq_one_iff {K : Type*} [Field K] [CharZero K] (m : ℤ) :
    (Units.mk0 (2 : K) two_ne_zero) ^ m = 1 ↔ m = 0 := by
  refine ⟨fun hm => ?_, by rintro rfl; simp⟩
  have hnat : ∀ n : ℕ, (Units.mk0 (2 : K) two_ne_zero) ^ (n : ℤ) = 1 → n = 0 := fun n hn => by
    have h2 : 2 ^ n = 1 := Nat.cast_injective
      (by simpa [zpow_natCast] using congrArg Units.val hn : ((2 ^ n : ℕ) : K) = ((1 : ℕ) : K))
    by_contra hne
    have hge : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hne)
    omega
  rcases Int.natAbs_eq m with hpos | hneg
  · have := hnat m.natAbs (by rwa [← hpos]); omega
  · have hinv : (Units.mk0 (2 : K) two_ne_zero) ^ (m.natAbs : ℤ) = 1 := by
      have h : ((Units.mk0 (2 : K) two_ne_zero) ^ m)⁻¹ = 1 := by rw [hm, inv_one]
      rwa [← zpow_neg, hneg, neg_neg] at h
    have := hnat m.natAbs hinv; omega

private noncomputable def toricPointOfTorus {K : Type*} [CommRing K] (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) (t : LatticeTorus K N) : ToricPoint K hi σ :=
  toricPointEquiv K hi σ
    { toFun := fun u => (t (Multiplicative.ofAdd (Multiplicative.toAdd u).1) : K)
      map_one' := by change (t (Multiplicative.ofAdd (0 : N →+ ℤ)) : K) = 1; simp
      map_mul' := fun u v => by
        change (t (Multiplicative.ofAdd ((Multiplicative.toAdd u).1 +
            (Multiplicative.toAdd v).1)) : K) = _
        rw [ofAdd_add, map_mul, Units.val_mul] }

private theorem toricPointOfTorus_charMonomial {K : Type*} [CommRing K]
    (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) (t : LatticeTorus K N)
    (u : dualSemigroup hi σ) :
    toricPointOfTorus hi σ t (charMonomial K u) = (t (Multiplicative.ofAdd u.1) : K) := by
  simp [toricPointOfTorus]

private theorem restrictToricPoint_toricPointOfTorus {K : Type*} [CommRing K]
    (hτle : τ ≤ σ) (t : LatticeTorus K N) :
    restrictToricPoint hτle (toricPointOfTorus hi τ t) = toricPointOfTorus hi σ t := by
  apply toricPoint_ext; intro u
  rw [restrictToricPoint_charMonomial, toricPointOfTorus_charMonomial,
    toricPointOfTorus_charMonomial]

/-- Linear independence of distinct lattice characters on `LatticeTorus K N` over a field of
characteristic zero (Dedekind's lemma). -/
private theorem finset_sum_torus_eq_zero {K : Type*} [Field K] [CharZero K]
    (S : Finset (N →+ ℤ)) (c : (N →+ ℤ) → K)
    (h : ∀ t : LatticeTorus K N, ∑ m ∈ S, c m * (t (Multiplicative.ofAdd m) : K) = 0) :
    ∀ m ∈ S, c m = 0 := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => intro m hm; exact absurd hm (Finset.notMem_empty m)
  | @insert m₀ S' hm₀ ih =>
    have hS' : ∀ m ∈ S', c m = 0 := fun m hm => by
      have hne : m ≠ m₀ := fun hEq => hm₀ (hEq ▸ hm)
      have hex : ∃ n : N, m n ≠ m₀ n := by
        by_contra hall; push Not at hall; exact hne (DFunLike.ext _ _ hall)
      rcases hex with ⟨n, hn⟩
      let a : Kˣ := Units.mk0 (2 : K) two_ne_zero
      let t₀ : LatticeTorus K N := oneParamSubgroup K n a
      let c' : (N →+ ℤ) → K := fun w =>
        c w * ((t₀ (Multiplicative.ofAdd w) : K) - (t₀ (Multiplicative.ofAdd m₀) : K))
      have hc' : ∀ t : LatticeTorus K N,
          ∑ w ∈ S', c' w * (t (Multiplicative.ofAdd w) : K) = 0 := fun t => by
        have h1 := h (t₀ * t); have h2 := h t
        rw [Finset.sum_insert hm₀] at h1 h2
        have hsub : (c m₀ * ((t₀ * t) (Multiplicative.ofAdd m₀) : K) +
              ∑ w ∈ S', c w * ((t₀ * t) (Multiplicative.ofAdd w) : K)) -
            (t₀ (Multiplicative.ofAdd m₀) : K) * (c m₀ * (t (Multiplicative.ofAdd m₀) : K) +
              ∑ w ∈ S', c w * (t (Multiplicative.ofAdd w) : K)) = 0 := by
          rw [h1, h2, mul_zero, sub_self]
        rw [← hsub, mul_add, Finset.mul_sum]
        have hmul : ∀ w : N →+ ℤ, ((t₀ * t) (Multiplicative.ofAdd w) : K) =
            (t₀ (Multiplicative.ofAdd w) : K) * (t (Multiplicative.ofAdd w) : K) :=
          fun w => by rw [MonoidHom.mul_apply, Units.val_mul]
        simp_rw [hmul]
        have hcancel : ∀ (x₁ x₂ s₁ s₂ : K), x₁ = x₂ → (x₁ + s₁) - (x₂ + s₂) = s₁ - s₂ := by
          intro x₁ x₂ s₁ s₂ hx; rw [hx]; ring
        rw [hcancel _ _ _ _ (by ring), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => by simp only [c']; ring
      have hdiff_ne : (t₀ (Multiplicative.ofAdd m) : K) -
          (t₀ (Multiplicative.ofAdd m₀) : K) ≠ 0 := fun hEq => by
        have heq_u : t₀ (Multiplicative.ofAdd m) = t₀ (Multiplicative.ofAdd m₀) :=
          Units.ext (sub_eq_zero.mp hEq)
        have hzpow : a ^ (m n - m₀ n) = 1 := by
          rw [zpow_sub, show a ^ (m n) = a ^ (m₀ n) from by
            simpa [t₀, oneParamSubgroup_apply] using heq_u, mul_inv_cancel]
        exact hn (sub_eq_zero.mp ((zpow_two_eq_one_iff (K := K) _).mp hzpow))
      exact (mul_eq_zero.mp (ih c' hc' m hm)).resolve_right hdiff_ne
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · have h1 := h 1; rw [Finset.sum_insert hm₀] at h1
      rw [Finset.sum_eq_zero fun w hw => by simp [hS' w hw], add_zero] at h1
      simpa using h1
    · exact hS' m hm'

private theorem toricRing_eq_zero_of_forall_toricPointOfTorus {K : Type*} [Field K] [CharZero K]
    (f : ToricRing K hi σ) (hf : ∀ t : LatticeTorus K N, toricPointOfTorus hi σ t f = 0) :
    f = 0 := by
  classical
  let c : (N →+ ℤ) → K := fun m => if hm : m ∈ dualSemigroup hi σ then f.coeff ⟨m, hm⟩ else 0
  have hc_apply : ∀ u : dualSemigroup hi σ, c u.1 = f.coeff u := fun u => by
    have hu : u.1 ∈ dualSemigroup hi σ := u.2
    simp only [c, hu, ↓reduceDIte, Subtype.eta]
  have hsum : ∀ t : LatticeTorus K N,
      ∑ m ∈ f.coeff.support.image Subtype.val, c m * (t (Multiplicative.ofAdd m) : K) = 0 :=
    fun t => by
      rw [Finset.sum_image (fun _ _ _ _ hEq => Subtype.ext hEq)]
      have hval : toricPointOfTorus hi σ t f =
          ∑ u ∈ f.coeff.support, f.coeff u * (t (Multiplicative.ofAdd u.1) : K) := by
        rw [AddMonoidAlgebra.lift_unique (toricPointOfTorus hi σ t) f]
        simp only [Finsupp.sum, smul_eq_mul, ← charMonomial_def, toricPointOfTorus_charMonomial]
      rw [← hf t, hval]
      exact Finset.sum_congr rfl fun u _ => by rw [hc_apply u]
  have hc0 := finset_sum_torus_eq_zero (f.coeff.support.image Subtype.val) c hsum
  ext u
  by_cases hu : u ∈ f.coeff.support
  · rw [← hc_apply u]; exact hc0 u.1 (Finset.mem_image_of_mem Subtype.val hu)
  · exact Finsupp.notMem_support_iff.mp hu

section CenterAndInversion

/-- The center $Z(X) = \{x \in X \mid \forall y \in X,\ x * y = y * x\}$ of a root monoid. -/
def rootCenter {K : Type*} [CommRing K] (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] : Set (ToricPoint K hi σ) :=
  {x | ∀ y : ToricPoint K hi σ, rootMul hcomp x y = rootMul hcomp y x}

/-- Definitional unfolding of `rootCenter`. -/
theorem rootCenter_def {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    rootCenter (K := K) hcomp =
      {x | ∀ y : ToricPoint K hi σ, rootMul hcomp x y = rootMul hcomp y x} := by rfl

@[simp]
theorem mem_rootCenter_iff {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    {x : ToricPoint K hi σ} :
    x ∈ rootCenter hcomp ↔ ∀ y : ToricPoint K hi σ, rootMul hcomp x y = rootMul hcomp y x := by
  rfl

/-- Open-dense unit-group characterization of the center over a field of characteristic zero:
$x \in Z(X)$ iff $y * x * y^{-1} = x$ for every $y \in X_\tau$. -/
theorem mem_rootCenter_iff_conj_face {K : Type*} [Field K] [CharZero K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x : ToricPoint K hi σ) :
    x ∈ rootCenter hcomp ↔
      ∀ y : ToricPoint K hi τ,
        rootMul hcomp (rootMul hcomp (restrictToricPoint hτ.le y) x)
          (restrictToricPoint hτ.le (rootFaceInv hcomp y)) = x := by
  constructor
  · intro hx y
    rw [← hx (restrictToricPoint hτ.le y), rootMul_assoc, ← restrictToricPoint_rootMulFace,
      rootMulFace_inv_right, restrictToricPoint_distinguishedPoint, rootMul_one_right]
  · intro hconj
    have hcomm_face : ∀ y : ToricPoint K hi τ,
        rootMul hcomp x (restrictToricPoint hτ.le y) =
          rootMul hcomp (restrictToricPoint hτ.le y) x := fun y => by
      calc
        rootMul hcomp x (restrictToricPoint hτ.le y)
            = rootMul hcomp
                (rootMul hcomp (rootMul hcomp (restrictToricPoint hτ.le y) x)
                  (restrictToricPoint hτ.le (rootFaceInv hcomp y)))
                (restrictToricPoint hτ.le y) := by rw [hconj y]
        _ = rootMul hcomp (rootMul hcomp (restrictToricPoint hτ.le y) x)
              (restrictToricPoint hτ.le (rootMulFace hcomp (rootFaceInv hcomp y) y)) := by
            rw [rootMul_assoc, ← restrictToricPoint_rootMulFace]
        _ = rootMul hcomp (restrictToricPoint hτ.le y) x := by
            rw [rootMulFace_inv_left, restrictToricPoint_distinguishedPoint, rootMul_one_right]
    intro z; apply toricPoint_ext; intro u
    let f : ToricRing K hi σ :=
      (∑ c ∈ rootIndexBox hi hσ hτ u, ((rootBinomCoeff hi hσ hτ u c : K) *
          x (charMonomial K (rootShiftSnd hcomp u c))) •
            charMonomial K (rootShiftFstCompl hcomp u c)) -
      (∑ c ∈ rootIndexBox hi hσ hτ u, ((rootBinomCoeff hi hσ hτ u c : K) *
          x (charMonomial K (rootShiftFstCompl hcomp u c))) •
            charMonomial K (rootShiftSnd hcomp u c))
    have heval : ∀ w : ToricPoint K hi σ,
        w f = rootMul hcomp x w (charMonomial K u) - rootMul hcomp w x (charMonomial K u) :=
      fun w => by
        simp only [f, map_sub, map_sum, map_smul, smul_eq_mul, rootMul_charMonomial, rootMulVal_def]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    have hf0 : f = 0 := toricRing_eq_zero_of_forall_toricPointOfTorus f fun t => by
      rw [heval, ← restrictToricPoint_toricPointOfTorus hτ.le t, hcomm_face, sub_self]
    have hz := heval z; rw [hf0, map_zero] at hz
    exact sub_eq_zero.mp hz.symm

/-- Explicit character formula for the inverse on the unit group $X_\tau$. -/
theorem lemma_9_1_face_inv_charMonomial {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (y : ToricPoint K hi τ) (u : dualSemigroup hi τ) :
    rootFaceInv hcomp y (charMonomial K u) =
      ((-1 : K) ^ ∑ ρ : ToricRay τ,
        (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) *
        y (charMonomial K (rootFaceInvShift hcomp u)) :=
  rootFaceInv_charMonomial hcomp y u

/-- Uniqueness of the inverse on $X_\tau$ together with its explicit character formula. -/
theorem lemma_9_1_face_inv_unique {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (y z : ToricPoint K hi τ)
    (hyz : rootMulFace hcomp y z = distinguishedPoint K hi τ τ le_rfl) :
    z = rootFaceInv hcomp y ∧
      ∀ u : dualSemigroup hi τ,
        z (charMonomial K u) =
          ((-1 : K) ^ ∑ ρ : ToricRay τ,
            (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) *
            y (charMonomial K (rootFaceInvShift hcomp u)) := by
  have hz : z = rootFaceInv hcomp y := by
    calc
      z = rootMulFace hcomp (distinguishedPoint K hi τ τ le_rfl) z := by
            rw [rootMulFace_def, rootMul_one_left]
      _ = rootMulFace hcomp (rootMulFace hcomp (rootFaceInv hcomp y) y) z := by
            rw [rootMulFace_inv_left]
      _ = rootMulFace hcomp (rootFaceInv hcomp y) (rootMulFace hcomp y z) := by
            simp only [rootMulFace_def, rootMul_assoc]
      _ = rootFaceInv hcomp y := by rw [hyz, rootMulFace_def, rootMul_one_right]
  exact ⟨hz, fun u => by rw [hz, rootFaceInv_charMonomial]⟩

/-- Existence and uniqueness of the two-sided inverse on $X_\tau$, together with its explicit
character formula. -/
theorem lemma_9_1_existsUnique_face_inv {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (y : ToricPoint K hi τ) :
    ∃! z : ToricPoint K hi τ,
      rootMulFace hcomp y z = distinguishedPoint K hi τ τ le_rfl ∧
        rootMulFace hcomp z y = distinguishedPoint K hi τ τ le_rfl ∧
        ∀ u : dualSemigroup hi τ,
          z (charMonomial K u) =
            ((-1 : K) ^ ∑ ρ : ToricRay τ,
              (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) *
              y (charMonomial K (rootFaceInvShift hcomp u)) :=
  ⟨rootFaceInv hcomp y,
    ⟨rootMulFace_inv_right hcomp y, rootMulFace_inv_left hcomp y,
      rootFaceInv_charMonomial hcomp y⟩,
    fun z hz => (lemma_9_1_face_inv_unique hcomp y z hz.1).1⟩

end CenterAndInversion

section ConjugationAndDiffTerm

/-- Single-step shift $u + e_1^{(\rho)} \in S_\sigma$ along the first root family when
$\langle p_\rho, u \rangle \ge 1$. -/
noncomputable def rootShiftFstOne (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (u : dualSemigroup hi σ) (ρ : ToricRay τ) : dualSemigroup hi σ :=
  demazureShift (hcomp.isDemazureRoot_fst ρ) u 1

/-- Single-step shift $u + e_2^{(\rho)} \in S_\sigma$ along the second root family when
$\langle p_\rho, u \rangle \ge 1$. -/
noncomputable def rootShiftSndOne (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (u : dualSemigroup hi σ) (ρ : ToricRay τ) : dualSemigroup hi σ :=
  demazureShift (hcomp.isDemazureRoot_snd ρ) u 1

theorem rootShiftFstOne_coe (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    {u : dualSemigroup hi σ} {ρ : ToricRay τ}
    (hu : 1 ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)) :
    (rootShiftFstOne hcomp u ρ : N →+ ℤ) = u.1 + e₁ ρ := by
  have hm : ((1 : ℕ) : ℤ) ≤ u.1 (primitiveGenerator hi hσ (ToricRay.faceEmbedding hτ ρ)) := by
    rw [primitiveGenerator_faceEmbedding hi hσ hτ ρ]; exact_mod_cast hu
  simpa [rootShiftFstOne] using demazureShift_coe (hcomp.isDemazureRoot_fst ρ) u hm

theorem rootShiftSndOne_coe (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    {u : dualSemigroup hi σ} {ρ : ToricRay τ}
    (hu : 1 ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)) :
    (rootShiftSndOne hcomp u ρ : N →+ ℤ) = u.1 + e₂ ρ := by
  have hm : ((1 : ℕ) : ℤ) ≤ u.1 (primitiveGenerator hi hσ (ToricRay.faceEmbedding hτ ρ)) := by
    rw [primitiveGenerator_faceEmbedding hi hσ hτ ρ]; exact_mod_cast hu
  simpa [rootShiftSndOne] using demazureShift_coe (hcomp.isDemazureRoot_snd ρ) u hm

private theorem rootShiftFstOne_pairing (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    {u : dualSemigroup hi σ} {ρ : ToricRay τ}
    (hu : 1 ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ))
    [DecidableEq (ToricRay τ)] (ρ' : ToricRay τ) :
    (rootShiftFstOne hcomp u ρ).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') =
      if ρ' = ρ then u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) - 1
      else u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') := by
  rw [rootShiftFstOne_coe hcomp hu, AddMonoidHom.add_apply, hcomp.pairing_fst_apply]
  split_ifs with h
  · subst h; ring
  · simp

private theorem rootShiftSndOne_pairing (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    {u : dualSemigroup hi σ} {ρ : ToricRay τ}
    (hu : 1 ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ))
    [DecidableEq (ToricRay τ)] (ρ' : ToricRay τ) :
    (rootShiftSndOne hcomp u ρ).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') =
      if ρ' = ρ then u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) - 1
      else u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') := by
  rw [rootShiftSndOne_coe hcomp hu, AddMonoidHom.add_apply, hcomp.pairing_snd_apply]
  split_ifs with h
  · subst h; ring
  · simp

private theorem add_sum_fst_snd_mem_dualSemigroup
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    {u : dualSemigroup hi σ} {a b : ToricRay τ → ℕ}
    (hab : ∀ ρ : ToricRay τ,
      ((a ρ + b ρ : ℕ) : ℤ) ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)) :
    u.1 + (∑ ρ : ToricRay τ, a ρ • e₁ ρ) + (∑ ρ : ToricRay τ, b ρ • e₂ ρ) ∈
      dualSemigroup hi σ := by
  classical
  rw [mem_dualSemigroup_iff_primitiveGenerator hi hσ]; intro q
  rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, finset_sum_hom_apply, finset_sum_hom_apply]
  by_cases hq : ∃ ρ₀ : ToricRay τ, ToricRay.faceEmbedding hτ ρ₀ = q
  · rcases hq with ⟨ρ₀, rfl⟩
    rw [primitiveGenerator_faceEmbedding hi hσ hτ ρ₀,
      Finset.sum_eq_single ρ₀, Finset.sum_eq_single ρ₀]
    · simp only [AddMonoidHom.smul_apply, nsmul_eq_mul,
        hcomp.pairing_fst_self ρ₀, hcomp.pairing_snd_self ρ₀]
      have hle := hab ρ₀; push_cast at hle; linarith
    · intro ρ _ hne; simp [hcomp.pairing_snd_ne ρ ρ₀ (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ ρ₀) h
    · intro ρ _ hne; simp [hcomp.pairing_fst_ne ρ ρ₀ (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ ρ₀) h
  · have huq := (mem_dualSemigroup_iff_primitiveGenerator hi hσ u.1).mp u.2 q
    have h1 : 0 ≤ ∑ ρ : ToricRay τ, (a ρ • e₁ ρ) (primitiveGenerator hi hσ q) :=
      Finset.sum_nonneg fun ρ _ => by
        have heq := ((isDemazureRoot_iff hi hσ _ _).mp (hcomp.isDemazureRoot_fst ρ)).2 q
          (fun h => hq ⟨ρ, h.symm⟩)
        rw [AddMonoidHom.smul_apply, nsmul_eq_mul]; positivity
    have h2 : 0 ≤ ∑ ρ : ToricRay τ, (b ρ • e₂ ρ) (primitiveGenerator hi hσ q) :=
      Finset.sum_nonneg fun ρ _ => by
        have heq := ((isDemazureRoot_iff hi hσ _ _).mp (hcomp.isDemazureRoot_snd ρ)).2 q
          (fun h => hq ⟨ρ, h.symm⟩)
        rw [AddMonoidHom.smul_apply, nsmul_eq_mul]; positivity
    linarith

/-- The mixed-root shifted dual semigroup element
$u + \sum_\rho a_\rho e_1^{(\rho)} + \sum_\rho b_\rho e_2^{(\rho)} \in S_\sigma$ whenever
$a_\rho + b_\rho \le \langle p_\rho, u \rangle$ for all $\rho \in \mathrm{Ray}(\tau)$. -/
noncomputable def rootShiftMixed (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (u : dualSemigroup hi σ) (a b : ToricRay τ → ℕ) :
    dualSemigroup hi σ := by
  classical
  exact if hab : ∀ ρ : ToricRay τ,
      ((a ρ + b ρ : ℕ) : ℤ) ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) then
    ⟨u.1 + (∑ ρ : ToricRay τ, a ρ • e₁ ρ) + ∑ ρ : ToricRay τ, b ρ • e₂ ρ,
      add_sum_fst_snd_mem_dualSemigroup hcomp hab⟩
  else u

theorem rootShiftMixed_coe (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {u : dualSemigroup hi σ} {a b : ToricRay τ → ℕ}
    (hab : ∀ ρ : ToricRay τ,
      a ρ + b ρ ≤ (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) :
    (rootShiftMixed hcomp u a b : N →+ ℤ) =
      u.1 + (∑ ρ : ToricRay τ, a ρ • e₁ ρ) + ∑ ρ : ToricRay τ, b ρ • e₂ ρ := by
  classical
  have hle : ∀ ρ : ToricRay τ,
      ((a ρ + b ρ : ℕ) : ℤ) ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) := fun ρ => by
    have hu0 := dualSemigroup_pairing_nonneg hσ hτ u ρ; have h := hab ρ; omega
  unfold rootShiftMixed
  split_ifs with h
  · rfl
  · exact absurd hle h

/-- The face dual semigroup element
$\sum_\rho t_\rho e_2^{(\rho)} - \sum_\rho \langle p_\rho, u \rangle e_1^{(\rho)} \in S_\tau$
attached to $u \in S_\sigma$ and $t \in \mathrm{rootIndexBox}(u)$. -/
noncomputable def conjFaceShift (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (u : dualSemigroup hi σ) (t : ToricRay τ → ℕ) :
    dualSemigroup hi τ := by
  classical
  exact if ht : t ∈ rootIndexBox hi hσ hτ u then
    ⟨(∑ ρ : ToricRay τ, t ρ • e₂ ρ) -
        ∑ ρ : ToricRay τ, (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • e₁ ρ, by
      rw [mem_dualSemigroup_iff_primitiveGenerator hi (hσ.of_isFaceOf hτ)]; intro ρ'
      rw [AddMonoidHom.sub_apply, finset_sum_hom_apply, finset_sum_hom_apply,
        Finset.sum_eq_single ρ', Finset.sum_eq_single ρ']
      · simp only [AddMonoidHom.smul_apply, nsmul_eq_mul,
          hcomp.pairing_snd_self ρ', hcomp.pairing_fst_self ρ']
        have hle := mem_rootIndexBox_iff.mp ht ρ'; omega
      · intro ρ _ hne; simp [hcomp.pairing_fst_ne ρ ρ' (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ ρ') h
      · intro ρ _ hne; simp [hcomp.pairing_snd_ne ρ ρ' (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ ρ') h⟩
  else 0

theorem conjFaceShift_coe (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {u : dualSemigroup hi σ} {t : ToricRay τ → ℕ}
    (ht : t ∈ rootIndexBox hi hσ hτ u) :
    (conjFaceShift hcomp u t : N →+ ℤ) =
      (∑ ρ : ToricRay τ, t ρ • e₂ ρ) -
        ∑ ρ : ToricRay τ, (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • e₁ ρ := by
  classical
  simp [conjFaceShift, ht]

theorem conjFaceShift_top_coe (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (u : dualSemigroup hi σ) :
    (conjFaceShift hcomp u
        (fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) : N →+ ℤ) =
      ∑ ρ : ToricRay τ,
        (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • (e₂ ρ - e₁ ρ) := by
  rw [conjFaceShift_coe hcomp (mem_rootIndexBox_iff.mpr fun _ => le_rfl)]
  ext n
  rw [AddMonoidHom.sub_apply, finset_sum_hom_apply, finset_sum_hom_apply, finset_sum_hom_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ρ _ => by
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.sub_apply, nsmul_eq_mul]; ring

private theorem conjFaceShift_pairing (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] {u : dualSemigroup hi σ} {t : ToricRay τ → ℕ}
    (ht : t ∈ rootIndexBox hi hσ hτ u) (ρ' : ToricRay τ) :
    (conjFaceShift hcomp u t).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') =
      ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ')).toNat : ℤ) - (t ρ' : ℤ) := by
  classical
  rw [conjFaceShift_coe hcomp ht, AddMonoidHom.sub_apply, finset_sum_hom_apply,
    finset_sum_hom_apply, Finset.sum_eq_single ρ', Finset.sum_eq_single ρ']
  · simp only [AddMonoidHom.smul_apply, nsmul_eq_mul,
      hcomp.pairing_snd_self ρ', hcomp.pairing_fst_self ρ']; ring
  · intro ρ _ hne; simp [hcomp.pairing_fst_ne ρ ρ' (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_univ ρ') h
  · intro ρ _ hne; simp [hcomp.pairing_snd_ne ρ ρ' (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_univ ρ') h

private theorem conjFaceShift_injOn (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    [Fintype (ToricRay τ)] (u : dualSemigroup hi σ) :
    Set.InjOn (fun t => (conjFaceShift hcomp u t : N →+ ℤ))
      (rootIndexBox hi hσ hτ u : Set (ToricRay τ → ℕ)) := fun t₁ ht₁ t₂ ht₂ hEq => by
  ext ρ
  have h1 := conjFaceShift_pairing hcomp ht₁ ρ
  have h2 := conjFaceShift_pairing hcomp ht₂ ρ
  dsimp only at hEq; rw [hEq] at h1; omega

/-- The alternating-difference coefficient
$\bigl(\chi^u \prod_{\rho} (\chi^{e_1^{(\rho)}} - \chi^{e_2^{(\rho)}})^{\langle p_\rho, u
\rangle - t_\rho}\bigr)(x)$ in the conjugation expansion of $\chi^u(y * x * y^{-1})$. -/
noncomputable def centerDiffTerm {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x : ToricPoint K hi σ) (u : dualSemigroup hi σ) (t : ToricRay τ → ℕ) : K :=
  have := Classical.decEq (ToricRay τ)
  ∑ c ∈ Fintype.piFinset (fun ρ : ToricRay τ =>
      Finset.range ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ + 1)),
    ((-1 : K) ^ ∑ ρ : ToricRay τ, c ρ) *
      (∏ ρ : ToricRay τ, (Nat.choose
        ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ) (c ρ) : K)) *
      x (charMonomial K (rootShiftMixed hcomp u
        (fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ - c ρ) c))

/-- Definitional unfolding of `centerDiffTerm`. -/
theorem centerDiffTerm_def {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    [DecidableEq (ToricRay τ)] (x : ToricPoint K hi σ) (u : dualSemigroup hi σ)
    (t : ToricRay τ → ℕ) :
    centerDiffTerm hcomp x u t =
      ∑ c ∈ Fintype.piFinset (fun ρ : ToricRay τ =>
          Finset.range ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ + 1)),
        ((-1 : K) ^ ∑ ρ : ToricRay τ, c ρ) *
          (∏ ρ : ToricRay τ, (Nat.choose
            ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ) (c ρ) : K)) *
          x (charMonomial K (rootShiftMixed hcomp u
            (fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ - c ρ)
            c)) := by
  unfold centerDiffTerm
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext c; simp [Fintype.mem_piFinset]

/-- At the top index $t_\rho = \langle p_\rho, u \rangle$, `centerDiffTerm` evaluates to
$\chi^u(x)$. -/
theorem centerDiffTerm_top {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x : ToricPoint K hi σ) (u : dualSemigroup hi σ) :
    centerDiffTerm hcomp x u
        (fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) =
      x (charMonomial K u) := by
  classical
  rw [centerDiffTerm_def]
  have h0 : (0 : ToricRay τ → ℕ) ∈ Fintype.piFinset (fun ρ : ToricRay τ =>
      Finset.range ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat -
        (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat + 1)) :=
    Fintype.mem_piFinset.mpr fun _ => by simp
  rw [Finset.sum_eq_single (0 : ToricRay τ → ℕ)]
  · simp only [Pi.zero_apply, tsub_self, Finset.sum_const_zero, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, Finset.prod_const_one, mul_one, one_mul]
    rw [show rootShiftMixed hcomp u (fun _ => 0) 0 = u from by
      ext n; rw [rootShiftMixed_coe hcomp (fun _ => by simp)]; simp]
  · intro c hc hne; exfalso; apply hne; ext ρ
    simpa using (Fintype.mem_piFinset.mp hc) ρ
  · intro h; exact absurd h0 h

private theorem choose_mul_swap (d i t : ℕ) :
    Nat.choose d i * Nat.choose (d - i) t = Nat.choose d t * Nat.choose (d - t) i := by
  have h1 : Nat.choose d (i + t) * Nat.choose (i + t) i = Nat.choose d i * Nat.choose (d - i) t :=
    by simpa [Nat.add_sub_cancel_left] using
      (Nat.choose_mul (n := d) (k := i + t) (s := i) (Nat.le_add_right i t))
  have h2 : Nat.choose d (i + t) * Nat.choose (i + t) t = Nat.choose d t * Nat.choose (d - t) i :=
    by simpa [Nat.add_sub_cancel_right] using
      (Nat.choose_mul (n := d) (k := i + t) (s := t) (Nat.le_add_left t i))
  rw [← h1, ← h2]; congr 1
  simpa [Nat.add_sub_cancel_left] using (Nat.choose_symm (Nat.le_add_right i t)).symm

/-- Explicit conjugation formula for $\chi^u(y * x * y^{-1})$ with $x \in X_\sigma$ and
$y \in X_\tau$. -/
theorem conj_charMonomial_eq {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x : ToricPoint K hi σ) (y : ToricPoint K hi τ) (u : dualSemigroup hi σ) :
    rootMul hcomp (rootMul hcomp (restrictToricPoint hτ.le y) x)
        (restrictToricPoint hτ.le (rootFaceInv hcomp y)) (charMonomial K u) =
      ∑ t ∈ rootIndexBox hi hσ hτ u,
        (rootBinomCoeff hi hσ hτ u t : K) * centerDiffTerm hcomp x u t *
          y (charMonomial K (conjFaceShift hcomp u t)) := by
  classical
  let d : ToricRay τ → ℕ := fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat
  have hdeg_snd : ∀ {a : ToricRay τ → ℕ}, a ∈ rootIndexBox hi hσ hτ u → ∀ ρ : ToricRay τ,
      ((rootShiftSnd hcomp u a).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat =
        d ρ - a ρ := fun {a} ha_mem ρ => by
    have hp := rootShiftSnd_pairing hcomp ha_mem ρ
    have hu0 := dualSemigroup_pairing_nonneg hσ hτ u ρ
    have hle := mem_rootIndexBox_iff.mp ha_mem ρ
    dsimp only [d]; omega
  rw [rootMul_charMonomial, rootMulVal_def]
  have hlhs :
      (∑ a ∈ rootIndexBox hi hσ hτ u, (rootBinomCoeff hi hσ hτ u a : K) *
          rootMul hcomp (restrictToricPoint hτ.le y) x (charMonomial K (rootShiftSnd hcomp u a)) *
          restrictToricPoint hτ.le (rootFaceInv hcomp y)
            (charMonomial K (rootShiftFstCompl hcomp u a))) =
      ∑ a ∈ rootIndexBox hi hσ hτ u, ∑ t ∈ rootIndexBox hi hσ hτ (rootShiftSnd hcomp u a),
        (rootBinomCoeff hi hσ hτ u a : K) *
          (rootBinomCoeff hi hσ hτ (rootShiftSnd hcomp u a) t : K) *
          ((-1 : K) ^ ∑ ρ : ToricRay τ, a ρ) *
          x (charMonomial K (rootShiftMixed hcomp u (fun ρ => d ρ - t ρ - a ρ) a)) *
          y (charMonomial K (conjFaceShift hcomp u t)) := by
    refine Finset.sum_congr rfl fun a ha_mem => ?_
    rw [rootMul_charMonomial, rootMulVal_def, restrictToricPoint_charMonomial,
      rootFaceInv_charMonomial, Finset.mul_sum, Finset.sum_mul]
    have hdeg_a : ∀ ρ : ToricRay τ,
        ((rootShiftFstCompl hcomp u a).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat =
          a ρ := fun ρ => by
      rw [rootShiftFstCompl_pairing hcomp ha_mem ρ]; exact Int.toNat_natCast _
    refine Finset.sum_congr rfl fun t ht_mem => ?_
    have hat : ∀ ρ : ToricRay τ, a ρ + t ρ ≤ d ρ := fun ρ => by
      have h1 : a ρ ≤ d ρ := mem_rootIndexBox_iff.mp ha_mem ρ
      have h2 := mem_rootIndexBox_iff.mp ht_mem ρ
      rw [hdeg_snd ha_mem ρ] at h2; omega
    have ht_box : t ∈ rootIndexBox hi hσ hτ u :=
      mem_rootIndexBox_iff.mpr fun ρ => by have := hat ρ; change t ρ ≤ d ρ; omega
    have hx_eq : rootShiftFstCompl hcomp (rootShiftSnd hcomp u a) t =
        rootShiftMixed hcomp u (fun ρ => d ρ - t ρ - a ρ) a := by
      ext n
      rw [rootShiftFstCompl_coe hcomp ht_mem, rootShiftMixed_coe hcomp
          (fun ρ => by have := hat ρ; change d ρ - t ρ - a ρ + a ρ ≤ d ρ; omega)]
      simp only [AddMonoidHom.add_apply, finset_sum_hom_apply]
      rw [show ∑ ρ : ToricRay τ, ((((rootShiftSnd hcomp u a).1
            (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ) • e₁ ρ) n =
          ∑ ρ : ToricRay τ, ((d ρ - t ρ - a ρ) • e₁ ρ) n from
            Finset.sum_congr rfl fun ρ _ => by rw [hdeg_snd ha_mem ρ, Nat.sub_right_comm],
        rootShiftSnd_coe hcomp ha_mem, AddMonoidHom.add_apply, finset_sum_hom_apply]
      ring
    have hy_eq :
        (⟨(rootShiftSnd hcomp (rootShiftSnd hcomp u a) t).1,
            dualSemigroup_anti hi hτ.le (rootShiftSnd hcomp (rootShiftSnd hcomp u a) t).2⟩ :
          dualSemigroup hi τ) +
        rootFaceInvShift hcomp ⟨(rootShiftFstCompl hcomp u a).1,
            dualSemigroup_anti hi hτ.le (rootShiftFstCompl hcomp u a).2⟩ =
        conjFaceShift hcomp u t := by
      ext n
      rw [AddSubmonoid.coe_add, AddMonoidHom.add_apply, rootFaceInvShift_coe,
        AddMonoidHom.sub_apply, AddMonoidHom.neg_apply, rootShiftSnd_coe hcomp ht_mem,
        rootShiftSnd_coe hcomp ha_mem, conjFaceShift_coe hcomp ht_box]
      simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, finset_sum_hom_apply]
      have hinv : ∑ ρ : ToricRay τ, (((rootShiftFstCompl hcomp u a).1
            (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • (e₁ ρ + e₂ ρ)) n =
          (∑ ρ, (a ρ • e₁ ρ) n) + ∑ ρ, (a ρ • e₂ ρ) n := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ρ _ => by
          rw [hdeg_a ρ]; simp only [AddMonoidHom.smul_apply, AddMonoidHom.add_apply, nsmul_eq_mul]
          ring
      have hcompl : (∑ ρ, ((d ρ - a ρ) • e₁ ρ) n) + ∑ ρ, (a ρ • e₁ ρ) n =
          ∑ ρ, (d ρ • e₁ ρ) n := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ρ _ => by
          have hle : a ρ ≤ d ρ := mem_rootIndexBox_iff.mp ha_mem ρ
          simp only [AddMonoidHom.smul_apply, nsmul_eq_mul]
          have hsub : ((d ρ - a ρ : ℕ) : ℤ) + (a ρ : ℤ) = (d ρ : ℤ) := by omega
          linear_combination hsub * e₁ ρ n
      rw [hinv, rootShiftFstCompl_coe hcomp ha_mem, AddMonoidHom.add_apply, finset_sum_hom_apply]
      change (u.1 n + (∑ ρ, (a ρ • e₂ ρ) n) + ∑ ρ, (t ρ • e₂ ρ) n) +
        (-(u.1 n + ∑ ρ, ((d ρ - a ρ) • e₁ ρ) n) - ((∑ ρ, (a ρ • e₁ ρ) n) + ∑ ρ, (a ρ • e₂ ρ) n)) =
        (∑ ρ, (t ρ • e₂ ρ) n) - ∑ ρ, (d ρ • e₁ ρ) n
      linarith
    rw [restrictToricPoint_charMonomial, hx_eq,
      show (∑ ρ : ToricRay τ, ((rootShiftFstCompl hcomp u a).1
        (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) = ∑ ρ, a ρ from
          Finset.sum_congr rfl fun ρ _ => hdeg_a ρ]
    have hy_mul : y (charMonomial K ⟨(rootShiftSnd hcomp (rootShiftSnd hcomp u a) t).1,
            dualSemigroup_anti hi hτ.le (rootShiftSnd hcomp (rootShiftSnd hcomp u a) t).2⟩) *
        y (charMonomial K (rootFaceInvShift hcomp ⟨(rootShiftFstCompl hcomp u a).1,
            dualSemigroup_anti hi hτ.le (rootShiftFstCompl hcomp u a).2⟩)) =
        y (charMonomial K (conjFaceShift hcomp u t)) := by
      rw [← map_mul, ← charMonomial_add, hy_eq]
    linear_combination
      ((rootBinomCoeff hi hσ hτ u a : K) *
        (rootBinomCoeff hi hσ hτ (rootShiftSnd hcomp u a) t : K) *
        ((-1 : K) ^ ∑ ρ, a ρ) *
        x (charMonomial K (rootShiftMixed hcomp u (fun ρ => d ρ - t ρ - a ρ) a))) * hy_mul
  have hrhs :
      (∑ t ∈ rootIndexBox hi hσ hτ u, (rootBinomCoeff hi hσ hτ u t : K) *
          centerDiffTerm hcomp x u t * y (charMonomial K (conjFaceShift hcomp u t))) =
      ∑ t ∈ rootIndexBox hi hσ hτ u,
        ∑ i ∈ Fintype.piFinset (fun ρ : ToricRay τ => Finset.range (d ρ - t ρ + 1)),
          (rootBinomCoeff hi hσ hτ u t : K) *
            (∏ ρ : ToricRay τ, (Nat.choose (d ρ - t ρ) (i ρ) : K)) *
            ((-1 : K) ^ ∑ ρ : ToricRay τ, i ρ) *
            x (charMonomial K (rootShiftMixed hcomp u (fun ρ => d ρ - t ρ - i ρ) i)) *
            y (charMonomial K (conjFaceShift hcomp u t)) :=
    Finset.sum_congr rfl fun t _ => by
      rw [centerDiffTerm_def, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [d]; ring
  rw [hlhs, hrhs, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, t⟩ hp
    simp only [Finset.mem_sigma, mem_rootIndexBox_iff, Fintype.mem_piFinset,
      Finset.mem_range] at hp ⊢
    refine ⟨fun ρ => ?_, fun ρ => ?_⟩ <;>
      · have h1 := hp.1 ρ; have h2 := hp.2 ρ
        rw [hdeg_snd (mem_rootIndexBox_iff.mpr hp.1) ρ] at h2; dsimp only [d] at h1 h2 ⊢; omega
  · rintro ⟨i₁, t₁⟩ _ ⟨i₂, t₂⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Sigma.ext h.2 (heq_of_eq h.1)
  · rintro ⟨t, i⟩ hp
    simp only [Finset.mem_sigma, mem_rootIndexBox_iff, Fintype.mem_piFinset,
      Finset.mem_range] at hp
    have hi_le : ∀ ρ : ToricRay τ, i ρ ≤ d ρ := fun ρ => by
      have h1 := hp.1 ρ; have h2 := hp.2 ρ; dsimp only [d] at h1 h2 ⊢; omega
    refine ⟨⟨i, t⟩, Finset.mem_sigma.mpr ⟨mem_rootIndexBox_iff.mpr hi_le,
      mem_rootIndexBox_iff.mpr fun ρ => ?_⟩, rfl⟩
    rw [hdeg_snd (mem_rootIndexBox_iff.mpr hi_le) ρ]
    have h1 := hp.1 ρ; have h2 := hp.2 ρ; dsimp only [d] at h1 h2 ⊢; omega
  · rintro ⟨i, t⟩ hp; simp only [Finset.mem_sigma] at hp
    have hcoeff :
        (rootBinomCoeff hi hσ hτ u i : K) *
          (rootBinomCoeff hi hσ hτ (rootShiftSnd hcomp u i) t : K) =
        (rootBinomCoeff hi hσ hτ u t : K) *
          ∏ ρ : ToricRay τ, (Nat.choose (d ρ - t ρ) (i ρ) : K) := by
      simp only [rootBinomCoeff_def, Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [hdeg_snd hp.1 ρ]
      simpa only [d, ← Nat.cast_mul] using
        congrArg (Nat.cast (R := K)) (choose_mul_swap (d ρ) (i ρ) (t ρ))
    dsimp only; rw [hcoeff]

/-- Explicit difference formula for $\chi^u(y * x * y^{-1}) - \chi^u(x)$ with $x \in X_\sigma$ and
$y \in X_\tau$. -/
theorem conj_charMonomial_sub_eq {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x : ToricPoint K hi σ) (y : ToricPoint K hi τ) (u : dualSemigroup hi σ) :
    rootMul hcomp (rootMul hcomp (restrictToricPoint hτ.le y) x)
        (restrictToricPoint hτ.le (rootFaceInv hcomp y)) (charMonomial K u) -
        x (charMonomial K u) =
      x (charMonomial K u) *
        (y (charMonomial K (conjFaceShift hcomp u
          (fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat))) - 1) +
      ∑ t ∈ (rootIndexBox hi hσ hτ u).erase
          (fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat),
        (rootBinomCoeff hi hσ hτ u t : K) * centerDiffTerm hcomp x u t *
          y (charMonomial K (conjFaceShift hcomp u t)) := by
  let d : ToricRay τ → ℕ := fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat
  have hd : d ∈ rootIndexBox hi hσ hτ u := mem_rootIndexBox_iff.mpr fun _ => le_rfl
  rw [conj_charMonomial_eq, ← Finset.add_sum_erase _ _ hd,
    show rootBinomCoeff hi hσ hτ u d = 1 from by rw [rootBinomCoeff_def]; simp [d],
    centerDiffTerm_top]
  simp only [Nat.cast_one, one_mul]; ring

/-- General characterization of the center of any root monoid (active or non-active) over a field
of characteristic zero. -/
theorem mem_rootCenter_iff_general {K : Type*} [Field K] [CharZero K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x : ToricPoint K hi σ) :
    x ∈ rootCenter hcomp ↔
      (∀ u : dualSemigroup hi σ,
        (∑ ρ : ToricRay τ,
          (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • (e₂ ρ - e₁ ρ)) ≠ 0 →
          x (charMonomial K u) = 0) ∧
      (∀ u : dualSemigroup hi σ, ∀ t ∈ rootIndexBox hi hσ hτ u,
        (∃ ρ : ToricRay τ,
          t ρ < (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) →
          centerDiffTerm hcomp x u t = 0) := by
  classical
  rw [mem_rootCenter_iff_conj_face]
  constructor
  · intro hconj
    have hstep : ∀ u : dualSemigroup hi σ,
        ((∑ ρ : ToricRay τ,
            (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat • (e₂ ρ - e₁ ρ)) ≠ 0 →
          x (charMonomial K u) = 0) ∧
        (∀ t ∈ rootIndexBox hi hσ hτ u,
          (∃ ρ : ToricRay τ,
            t ρ < (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) →
            centerDiffTerm hcomp x u t = 0) := fun u => by
      let d : ToricRay τ → ℕ := fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat
      let E : Finset (ToricRay τ → ℕ) := (rootIndexBox hi hσ hτ u).erase d
      let φ : (ToricRay τ → ℕ) → (N →+ ℤ) := fun t => (conjFaceShift hcomp u t : N →+ ℤ)
      have hφ_inj := conjFaceShift_injOn hcomp u
      have hφ_injE : Set.InjOn φ (E : Set (ToricRay τ → ℕ)) :=
        hφ_inj.mono fun _ ht => (Finset.mem_erase.mp ht).2
      have hφ_ne0 : ∀ t ∈ E, φ t ≠ 0 := fun t ht h0 => (Finset.mem_erase.mp ht).1 <| by
        ext ρ
        have hp := conjFaceShift_pairing hcomp (Finset.mem_erase.mp ht).2 ρ
        have h0' : (conjFaceShift hcomp u t).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) = 0 :=
          by change φ t _ = 0; rw [h0]; rfl
        dsimp only [d]; omega
      have hφ_ned : ∀ t ∈ E, φ t ≠ φ d := fun t ht hEq => (Finset.mem_erase.mp ht).1
        (hφ_inj (Finset.mem_erase.mp ht).2 (mem_rootIndexBox_iff.mpr fun _ => le_rfl) hEq)
      have hvanish : ∀ t_tor : LatticeTorus K N,
          x (charMonomial K u) * ((t_tor (Multiplicative.ofAdd (φ d)) : K) - 1) +
            ∑ t ∈ E, (rootBinomCoeff hi hσ hτ u t : K) * centerDiffTerm hcomp x u t *
              (t_tor (Multiplicative.ofAdd (φ t)) : K) = 0 := fun t_tor => by
        have hEq := congrArg (fun p : ToricPoint K hi σ => p (charMonomial K u))
          (hconj (toricPointOfTorus hi τ t_tor))
        have hsub := conj_charMonomial_sub_eq hcomp x (toricPointOfTorus hi τ t_tor) u
        rw [hEq, sub_self] at hsub
        simpa only [toricPointOfTorus_charMonomial, φ, d, E] using hsub.symm
      have hbinom_ne : ∀ t ∈ E, (rootBinomCoeff hi hσ hτ u t : K) ≠ 0 := fun t ht =>
        Nat.cast_ne_zero.mpr (by
          rw [rootBinomCoeff_def]
          exact (Finset.prod_pos fun ρ _ =>
            Nat.choose_pos (mem_rootIndexBox_iff.mp (Finset.mem_erase.mp ht).2 ρ)).ne')
      have hex_E : ∀ t ∈ rootIndexBox hi hσ hτ u, (∃ ρ : ToricRay τ, t ρ < d ρ) → t ∈ E :=
        fun t ht ⟨_, hlt⟩ =>
          Finset.mem_erase.mpr ⟨fun hEq => by subst hEq; exact lt_irrefl _ hlt, ht⟩
      let cE : (N →+ ℤ) → K := fun m =>
        if hm : ∃ s ∈ E, φ s = m then
          (rootBinomCoeff hi hσ hτ u hm.choose : K) * centerDiffTerm hcomp x u hm.choose
        else 0
      have hcE : ∀ s ∈ E, cE (φ s) =
          (rootBinomCoeff hi hσ hτ u s : K) * centerDiffTerm hcomp x u s := fun s hs => by
        have hex : ∃ s' ∈ E, φ s' = φ s := ⟨s, hs, rfl⟩
        simp only [cE, hex, ↓reduceDIte, hφ_injE hex.choose_spec.1 hs hex.choose_spec.2]
      by_cases hφd : φ d = 0
      · refine ⟨fun hne => absurd (by simpa [φ, conjFaceShift_top_coe, d] using hφd) hne,
          fun t ht hlt => ?_⟩
        have htE := hex_E t ht hlt
        have hsum0 : ∀ t_tor : LatticeTorus K N,
            ∑ m ∈ E.image φ, cE m * (t_tor (Multiplicative.ofAdd m) : K) = 0 := fun t_tor => by
          rw [Finset.sum_image (fun _ ha _ hb hEq => hφ_injE ha hb hEq)]
          have hv := hvanish t_tor
          rw [hφd, ofAdd_zero, map_one, Units.val_one, sub_self, mul_zero, zero_add] at hv
          rw [← hv]; exact Finset.sum_congr rfl fun s hs => by rw [hcE s hs]
        have hc0 := finset_sum_torus_eq_zero (E.image φ) cE hsum0 (φ t)
          (Finset.mem_image_of_mem φ htE)
        rw [hcE t htE] at hc0; exact (mul_eq_zero.mp hc0).resolve_left (hbinom_ne t htE)
      · let c : (N →+ ℤ) → K := fun m =>
          if m = 0 then -x (charMonomial K u) else if m = φ d then x (charMonomial K u) else cE m
        have h0_nm : (0 : N →+ ℤ) ∉ insert (φ d) (E.image φ) := by
          rw [Finset.mem_insert, Finset.mem_image]
          rintro (hEq | ⟨s, hs, hEq⟩); exacts [hφd hEq.symm, hφ_ne0 s hs hEq]
        have hd_nm : φ d ∉ E.image φ := by
          rw [Finset.mem_image]; rintro ⟨s, hs, hEq⟩; exact hφ_ned s hs hEq
        have hsum0 : ∀ t_tor : LatticeTorus K N,
            ∑ m ∈ insert (0 : N →+ ℤ) (insert (φ d) (E.image φ)),
              c m * (t_tor (Multiplicative.ofAdd m) : K) = 0 := fun t_tor => by
          rw [Finset.sum_insert h0_nm, Finset.sum_insert hd_nm,
            Finset.sum_image (fun _ ha _ hb hEq => hφ_injE ha hb hEq)]
          have hc0' : c 0 = -x (charMonomial K u) := by simp [c]
          have hcd' : c (φ d) = x (charMonomial K u) := by simp [c, hφd]
          rw [hc0', hcd', ofAdd_zero, map_one, Units.val_one,
            show ∑ s ∈ E, c (φ s) * (t_tor (Multiplicative.ofAdd (φ s)) : K) =
              ∑ s ∈ E, (rootBinomCoeff hi hσ hτ u s : K) * centerDiffTerm hcomp x u s *
                (t_tor (Multiplicative.ofAdd (φ s)) : K) from
              Finset.sum_congr rfl fun s hs => by simp [c, hφ_ne0 s hs, hφ_ned s hs, hcE s hs],
            ← hvanish t_tor]; ring
        have hall := finset_sum_torus_eq_zero _ c hsum0
        refine ⟨fun _ => by
          simpa [c, hφd] using hall (φ d) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
          fun t ht hlt => ?_⟩
        have htE := hex_E t ht hlt
        have h := hall (φ t) (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ htE)))
        simp only [c, hφ_ne0 t htE, hφ_ned t htE, ↓reduceIte, hcE t htE] at h
        exact (mul_eq_zero.mp h).resolve_left (hbinom_ne t htE)
    exact ⟨fun u => (hstep u).1, fun u => (hstep u).2⟩
  · rintro ⟨h1, h2⟩ y; apply toricPoint_ext; intro u; apply sub_eq_zero.mp
    rw [conj_charMonomial_sub_eq]
    let d : ToricRay τ → ℕ := fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat
    have hfirst : x (charMonomial K u) * (y (charMonomial K (conjFaceShift hcomp u d)) - 1) = 0 :=
      by
        by_cases hsum : (∑ ρ : ToricRay τ, d ρ • (e₂ ρ - e₁ ρ)) = 0
        · rw [show conjFaceShift hcomp u d = 0 from by
            ext n; change (conjFaceShift hcomp u d).1 n = 0
            rw [conjFaceShift_top_coe hcomp u, hsum]; rfl,
            charMonomial_zero, map_one, sub_self, mul_zero]
        · rw [h1 u hsum, zero_mul]
    have hsecond : ∑ t ∈ (rootIndexBox hi hσ hτ u).erase d,
        (rootBinomCoeff hi hσ hτ u t : K) * centerDiffTerm hcomp x u t *
          y (charMonomial K (conjFaceShift hcomp u t)) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have ht_box := (Finset.mem_erase.mp ht).2
        have hlt : ∃ ρ : ToricRay τ, t ρ < d ρ := by
          by_contra hall; push Not at hall; apply (Finset.mem_erase.mp ht).1; ext ρ
          have hle := mem_rootIndexBox_iff.mp ht_box ρ
          have hge := hall ρ; dsimp only [d] at *; omega
        rw [h2 u t ht_box hlt, mul_zero, zero_mul]
    rw [hfirst, hsecond, add_zero]

end ConjugationAndDiffTerm

section ActiveCenterTheorem

/-- The index set $I = \{(\rho, u) \in \mathrm{Ray}(\tau) \times S_\sigma \mid
\langle p_{\rho'}, u \rangle = \delta_{\rho'\rho}\}$. -/
def CenterEqIndex (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ) :
    Set (ToricRay τ × dualSemigroup hi σ) :=
  {p | p.2.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) p.1) = 1 ∧
    ∀ ρ' : ToricRay τ, ρ' ≠ p.1 →
      p.2.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = 0}

/-- Definitional unfolding of `CenterEqIndex`. -/
theorem CenterEqIndex_def (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V}
    (hσ : IsToricCone i σ) (hτ : τ.IsFaceOf σ) :
    CenterEqIndex hi hσ hτ =
      {p | p.2.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) p.1) = 1 ∧
        ∀ ρ' : ToricRay τ, ρ' ≠ p.1 →
          p.2.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = 0} := by rfl

@[simp]
theorem mem_CenterEqIndex_iff {ρ : ToricRay τ} {u : dualSemigroup hi σ} :
    (ρ, u) ∈ CenterEqIndex hi hσ hτ ↔
      u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) = 1 ∧
        ∀ ρ' : ToricRay τ, ρ' ≠ ρ →
          u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = 0 := by rfl

theorem mem_CenterEqIndex_iff_ite [DecidableEq (ToricRay τ)]
    {ρ : ToricRay τ} {u : dualSemigroup hi σ} :
    (ρ, u) ∈ CenterEqIndex hi hσ hτ ↔
      ∀ ρ' : ToricRay τ,
        u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ') = if ρ' = ρ then 1 else 0 :=
  ⟨fun ⟨hself, hne⟩ ρ' => by split_ifs with h; exacts [h ▸ hself, hne ρ' h],
   fun h => ⟨by simpa using h ρ, fun ρ' hne => by simpa [hne] using h ρ'⟩⟩

/-- Pascal-identity recurrence for `centerDiffTerm`. -/
theorem centerDiffTerm_pascal {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (x : ToricPoint K hi σ) (u : dualSemigroup hi σ) {t : ToricRay τ → ℕ}
    {ρ₀ : ToricRay τ}
    (hρ₀ : t ρ₀ < (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀)).toNat) :
    centerDiffTerm hcomp x u t =
      centerDiffTerm hcomp x (rootShiftFstOne hcomp u ρ₀) t -
        centerDiffTerm hcomp x (rootShiftSndOne hcomp u ρ₀) t := by
  classical
  let d : ToricRay τ → ℕ := fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat
  have hu0_pos : 1 ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀) := by
    have := dualSemigroup_pairing_nonneg hσ hτ u ρ₀; omega
  let u₁ := rootShiftFstOne hcomp u ρ₀
  let u₂ := rootShiftSndOne hcomp u ρ₀
  let s : ToricRay τ → ℕ := fun ρ => d ρ - t ρ
  let m : ℕ := s ρ₀ - 1
  have hs0 : s ρ₀ = m + 1 := by dsimp only [m, s, d]; omega
  let s' : ToricRay τ → ℕ := fun ρ => if ρ = ρ₀ then m else s ρ
  have hd1 : ∀ ρ, (u₁.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ = s' ρ :=
    fun ρ => by
      have hp := rootShiftFstOne_pairing hcomp hu0_pos ρ
      have := dualSemigroup_pairing_nonneg hσ hτ u ρ
      by_cases h : ρ = ρ₀
      · subst h; simp only [u₁, hp, ↓reduceIte, s', m, s, d]; omega
      · simp only [u₁, hp, h, ↓reduceIte, s', s, d]
  have hd2 : ∀ ρ, (u₂.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ = s' ρ :=
    fun ρ => by
      have hp := rootShiftSndOne_pairing hcomp hu0_pos ρ
      have := dualSemigroup_pairing_nonneg hσ hτ u ρ
      by_cases h : ρ = ρ₀
      · subst h; simp only [u₂, hp, ↓reduceIte, s', m, s, d]; omega
      · simp only [u₂, hp, h, ↓reduceIte, s', s, d]
  let box : Finset (ToricRay τ → ℕ) := Fintype.piFinset fun ρ => Finset.range (s ρ + 1)
  let box' : Finset (ToricRay τ → ℕ) := Fintype.piFinset fun ρ => Finset.range (s' ρ + 1)
  let term (v : dualSemigroup hi σ) (r c : ToricRay τ → ℕ) : K :=
    ((-1 : K) ^ ∑ ρ : ToricRay τ, c ρ) *
      (∏ ρ : ToricRay τ, (Nat.choose (r ρ) (c ρ) : K)) *
      x (charMonomial K (rootShiftMixed hcomp v (fun ρ => r ρ - c ρ) c))
  let F1 (c : ToricRay τ → ℕ) : K :=
    ((-1 : K) ^ ∑ ρ : ToricRay τ, c ρ) *
      ((if c ρ₀ ≤ m then (Nat.choose m (c ρ₀) : K) else 0) *
        ∏ ρ ∈ Finset.univ.erase ρ₀, (Nat.choose (s ρ) (c ρ) : K)) *
      x (charMonomial K (rootShiftMixed hcomp u (fun ρ => s ρ - c ρ) c))
  let F2 (c : ToricRay τ → ℕ) : K :=
    ((-1 : K) ^ ∑ ρ : ToricRay τ, c ρ) *
      ((if 1 ≤ c ρ₀ then (Nat.choose m (c ρ₀ - 1) : K) else 0) *
        ∏ ρ ∈ Finset.univ.erase ρ₀, (Nat.choose (s ρ) (c ρ) : K)) *
      x (charMonomial K (rootShiftMixed hcomp u (fun ρ => s ρ - c ρ) c))
  have hchoose_split : ∀ k : ℕ, k ≤ m + 1 →
      (Nat.choose (m + 1) k : K) = (if k ≤ m then (Nat.choose m k : K) else 0) +
        (if 1 ≤ k then (Nat.choose m (k - 1) : K) else 0) := fun k hk => by
    cases k with
    | zero => simp
    | succ k' =>
      by_cases hle : k' + 1 ≤ m
      · simp only [hle, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel]
        rw [Nat.choose_succ_succ, add_comm]; push_cast; rfl
      · have heq : k' = m := by omega
        subst heq; simp
  have hlhs_split : ∑ c ∈ box, term u s c = (∑ c ∈ box, F1 c) + ∑ c ∈ box, F2 c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc0 : c ρ₀ ≤ m + 1 := by
      have := (Fintype.mem_piFinset.mp hc) ρ₀; rw [Finset.mem_range, hs0] at this; omega
    dsimp only [term, F1, F2]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀), hs0, hchoose_split (c ρ₀) hc0]
    ring
  have hpart1 : ∑ c ∈ box, F1 c = ∑ c ∈ box', term u₁ s' c := by
    symm; refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
    · intro c hc; rw [Fintype.mem_piFinset] at hc ⊢; intro ρ
      have hρ := hc ρ; rw [Finset.mem_range] at hρ ⊢
      by_cases h : ρ = ρ₀
      · subst h; simp only [s', ↓reduceIte] at hρ; omega
      · simp only [s', h, ↓reduceIte] at hρ; exact hρ
    · intro c hc; rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset] at hc
      have hgt : ¬ c ρ₀ ≤ m := fun hle => hc.2 fun ρ => by
        by_cases h : ρ = ρ₀
        · subst h; simp only [s', ↓reduceIte, Finset.mem_range]; omega
        · simp only [s', h, ↓reduceIte]; exact hc.1 ρ
      simp [F1, hgt]
    · intro c hc
      have hcm : c ρ₀ ≤ m := by
        have := (Fintype.mem_piFinset.mp hc) ρ₀
        simp only [s', ↓reduceIte, Finset.mem_range] at this; omega
      have hprod : (∏ ρ : ToricRay τ, (Nat.choose (s' ρ) (c ρ) : K)) =
          (if c ρ₀ ≤ m then (Nat.choose m (c ρ₀) : K) else 0) *
            ∏ ρ ∈ Finset.univ.erase ρ₀, (Nat.choose (s ρ) (c ρ) : K) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀)]
        simp only [hcm, ↓reduceIte, s']; congr 1
        exact Finset.prod_congr rfl fun ρ hρ => by simp [(Finset.mem_erase.mp hρ).1]
      have hmix : rootShiftMixed hcomp u₁ (fun ρ => s' ρ - c ρ) c =
          rootShiftMixed hcomp u (fun ρ => s ρ - c ρ) c := by
        have hle1 : ∀ ρ, (s' ρ - c ρ) + c ρ ≤
            (u₁.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat := fun ρ => by
          have := (Fintype.mem_piFinset.mp hc) ρ; rw [Finset.mem_range] at this
          have := hd1 ρ; omega
        have hle0 : ∀ ρ, (s ρ - c ρ) + c ρ ≤ d ρ := fun ρ => by
          have h := (Fintype.mem_piFinset.mp hc) ρ; rw [Finset.mem_range] at h
          by_cases hρ : ρ = ρ₀
          · subst hρ; simp only [s', ↓reduceIte] at h; dsimp only [m, s, d] at h ⊢; omega
          · simp only [s', hρ, ↓reduceIte] at h; dsimp only [s, d] at h ⊢; omega
        ext n
        rw [rootShiftMixed_coe hcomp hle1, rootShiftMixed_coe hcomp hle0,
          rootShiftFstOne_coe hcomp hu0_pos]
        simp only [AddMonoidHom.add_apply, finset_sum_hom_apply]
        have hsum1 : e₁ ρ₀ n + ∑ ρ, ((s' ρ - c ρ) • e₁ ρ) n = ∑ ρ, ((s ρ - c ρ) • e₁ ρ) n := by
          have hrest : ∑ ρ ∈ Finset.univ.erase ρ₀, ((s' ρ - c ρ) • e₁ ρ) n =
              ∑ ρ ∈ Finset.univ.erase ρ₀, ((s ρ - c ρ) • e₁ ρ) n :=
            Finset.sum_congr rfl fun ρ hρ => by simp [s', (Finset.mem_erase.mp hρ).1]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ ρ₀), hrest, ← add_assoc]
          congr 1; simp only [s', ↓reduceIte, hs0, AddMonoidHom.smul_apply, nsmul_eq_mul]
          have hsub : 1 + ((m - c ρ₀ : ℕ) : ℤ) = ((m + 1 - c ρ₀ : ℕ) : ℤ) := by omega
          linear_combination hsub * e₁ ρ₀ n
        linarith
      simp only [term, F1, hprod, hmix]
  have hpart2 : ∑ c ∈ box, F2 c = -∑ c ∈ box', term u₂ s' c := by
    have hfilt : ∑ c ∈ box, F2 c = ∑ c ∈ box.filter (fun c => 1 ≤ c ρ₀), F2 c := by
      symm; refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) (fun c hc => ?_)
        (fun _ _ => rfl)
      rw [Finset.mem_sdiff, Finset.mem_filter] at hc
      simp [F2, show ¬ 1 ≤ c ρ₀ from fun h1 => hc.2 ⟨hc.1, h1⟩]
    rw [hfilt, ← Finset.sum_neg_distrib]; symm
    refine Finset.sum_bij (fun c' _ => Function.update c' ρ₀ (c' ρ₀ + 1)) ?_ ?_ ?_ ?_
    · intro c' hc'; rw [Finset.mem_filter, Fintype.mem_piFinset]; refine ⟨fun ρ => ?_, by simp⟩
      have hρ := (Fintype.mem_piFinset.mp hc') ρ; rw [Finset.mem_range] at hρ ⊢
      by_cases h : ρ = ρ₀
      · subst h; simp only [Function.update_self, s', ↓reduceIte] at hρ ⊢; omega
      · simp only [Function.update_of_ne h, s', h, ↓reduceIte] at hρ ⊢; exact hρ
    · intro c₁ _ c₂ _ hEq; ext ρ
      by_cases h : ρ = ρ₀
      · subst h; have hρ := congrFun hEq ρ; simp only [Function.update_self] at hρ; omega
      · simpa [Function.update_of_ne h] using congrFun hEq ρ
    · intro c hc; rw [Finset.mem_filter, Fintype.mem_piFinset] at hc
      refine ⟨Function.update c ρ₀ (c ρ₀ - 1), Fintype.mem_piFinset.mpr fun ρ => ?_, ?_⟩
      · have hρ := hc.1 ρ; rw [Finset.mem_range] at hρ ⊢
        by_cases h : ρ = ρ₀
        · subst h; simp only [Function.update_self, s', ↓reduceIte]; omega
        · simp only [Function.update_of_ne h, s', h, ↓reduceIte]; exact hρ
      · ext ρ; by_cases h : ρ = ρ₀
        · subst h; simp only [Function.update_self]; have := hc.2; omega
        · simp [Function.update_of_ne h]
    · intro c' hc'
      let c := Function.update c' ρ₀ (c' ρ₀ + 1)
      have hsign : ((-1 : K) ^ ∑ ρ : ToricRay τ, c ρ) = -((-1 : K) ^ ∑ ρ : ToricRay τ, c' ρ) := by
        have hsum_c : (∑ ρ, c ρ) = (∑ ρ, c' ρ) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ ρ₀),
            Finset.sum_congr rfl fun ρ hρ => Function.update_of_ne (Finset.mem_erase.mp hρ).1 _ _]
          simp only [c, Function.update_self]; ring
        rw [hsum_c, pow_succ]; ring
      have hprod : (Nat.choose m (c ρ₀ - 1) : K) *
            ∏ ρ ∈ Finset.univ.erase ρ₀, (Nat.choose (s ρ) (c ρ) : K) =
          ∏ ρ : ToricRay τ, (Nat.choose (s' ρ) (c' ρ) : K) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀)]
        simp only [c, Function.update_self, Nat.add_sub_cancel, s', ↓reduceIte]; congr 1
        exact Finset.prod_congr rfl fun ρ hρ => by simp [(Finset.mem_erase.mp hρ).1]
      have hmix : rootShiftMixed hcomp u₂ (fun ρ => s' ρ - c' ρ) c' =
          rootShiftMixed hcomp u (fun ρ => s ρ - c ρ) c := by
        have hle2 : ∀ ρ, (s' ρ - c' ρ) + c' ρ ≤
            (u₂.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat := fun ρ => by
          have := (Fintype.mem_piFinset.mp hc') ρ; rw [Finset.mem_range] at this
          have := hd2 ρ; omega
        have hle0 : ∀ ρ, (s ρ - c ρ) + c ρ ≤ d ρ := fun ρ => by
          have h := (Fintype.mem_piFinset.mp hc') ρ; rw [Finset.mem_range] at h
          by_cases hρ : ρ = ρ₀
          · subst hρ; simp only [c, Function.update_self, s', ↓reduceIte] at h ⊢
            dsimp only [m, s, d] at h ⊢; omega
          · simp only [c, Function.update_of_ne hρ, s', hρ, ↓reduceIte] at h ⊢
            dsimp only [s, d] at h ⊢; omega
        ext n
        rw [rootShiftMixed_coe hcomp hle2, rootShiftMixed_coe hcomp hle0,
          rootShiftSndOne_coe hcomp hu0_pos]
        simp only [AddMonoidHom.add_apply, finset_sum_hom_apply]
        have hsum1 : ∑ ρ, ((s' ρ - c' ρ) • e₁ ρ) n = ∑ ρ, ((s ρ - c ρ) • e₁ ρ) n :=
          Finset.sum_congr rfl fun ρ _ => by
            by_cases hρ : ρ = ρ₀
            · subst hρ; simp only [c, Function.update_self, s', ↓reduceIte, hs0]
              rw [Nat.add_sub_add_right]
            · simp [c, s', hρ]
        have hsum2 : e₂ ρ₀ n + ∑ ρ, (c' ρ • e₂ ρ) n = ∑ ρ, (c ρ • e₂ ρ) n := by
          have hrest : ∑ ρ ∈ Finset.univ.erase ρ₀, (c' ρ • e₂ ρ) n =
              ∑ ρ ∈ Finset.univ.erase ρ₀, (c ρ • e₂ ρ) n :=
            Finset.sum_congr rfl fun ρ hρ => by
              simp [c, Function.update_of_ne (Finset.mem_erase.mp hρ).1]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ ρ₀), hrest, ← add_assoc]
          congr 1; simp only [c, Function.update_self, AddMonoidHom.smul_apply, nsmul_eq_mul]
          push_cast; ring
        linarith
      change -(term u₂ s' c') = F2 c
      simp only [term, F2, show 1 ≤ c ρ₀ from by simp [c], ↓reduceIte, hsign, hprod, hmix]; ring
  rw [centerDiffTerm_def, centerDiffTerm_def, centerDiffTerm_def]
  have h1 : (∑ c ∈ Fintype.piFinset (fun ρ : ToricRay τ =>
        Finset.range ((u₁.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ + 1)),
      ((-1 : K) ^ ∑ ρ, c ρ) * (∏ ρ, (Nat.choose
        ((u₁.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ) (c ρ) : K)) *
      x (charMonomial K (rootShiftMixed hcomp u₁
        (fun ρ => (u₁.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ - c ρ) c))) =
      ∑ c ∈ box', term u₁ s' c := by simp only [hd1, box', term]
  have h2 : (∑ c ∈ Fintype.piFinset (fun ρ : ToricRay τ =>
        Finset.range ((u₂.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ + 1)),
      ((-1 : K) ^ ∑ ρ, c ρ) * (∏ ρ, (Nat.choose
        ((u₂.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ) (c ρ) : K)) *
      x (charMonomial K (rootShiftMixed hcomp u₂
        (fun ρ => (u₂.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ - c ρ) c))) =
      ∑ c ∈ box', term u₂ s' c := by simp only [hd2, box', term]
  change (∑ c ∈ box, term u s c) = _ - _
  rw [hlhs_split, hpart1, hpart2, h1, h2, sub_eq_add_neg]

private theorem shift_one_sum_sub_eq [Fintype (ToricRay τ)] [DecidableEq (ToricRay τ)]
    {u v : dualSemigroup hi σ} {t : ToricRay τ → ℕ} {ρ₀ : ToricRay τ} {n : ℕ}
    (ht : t ∈ rootIndexBox hi hσ hτ u)
    (hρ₀ : t ρ₀ < (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀)).toNat)
    (hsum : ∑ ρ : ToricRay τ,
      ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ) = n)
    (hpair : ∀ ρ : ToricRay τ, v.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) =
      if ρ = ρ₀ then u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀) - 1
      else u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)) :
    t ∈ rootIndexBox hi hσ hτ v ∧
      (∑ ρ : ToricRay τ, ((v.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ)) =
        n - 1 := by
  have hu0 := dualSemigroup_pairing_nonneg hσ hτ u ρ₀
  have htv : t ∈ rootIndexBox hi hσ hτ v := mem_rootIndexBox_iff.mpr fun ρ => by
    have hle := mem_rootIndexBox_iff.mp ht ρ; rw [hpair ρ]
    by_cases h : ρ = ρ₀
    · subst h; simp only [↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; exact hle
  refine ⟨htv, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ₀)]
  have hsum_split : ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀)).toNat - t ρ₀) +
      ∑ ρ ∈ Finset.univ.erase ρ₀,
        ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ) = n :=
    (Finset.add_sum_erase Finset.univ
      (fun ρ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ)
      (Finset.mem_univ ρ₀)).trans hsum
  have hrest : ∑ ρ ∈ Finset.univ.erase ρ₀,
        ((v.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ) =
      ∑ ρ ∈ Finset.univ.erase ρ₀,
        ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ) :=
    Finset.sum_congr rfl fun ρ hρ => by
      simp only [hpair ρ, (Finset.mem_erase.mp hρ).1, ↓reduceIte]
  rw [hrest,
    show (v.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀)).toNat - t ρ₀ =
      ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀)).toNat - t ρ₀) - 1 from by
        simp only [hpair ρ₀, ↓reduceIte]; omega]
  omega

/-- If $x \in \overline{O_\tau}$ satisfies
$\chi^{u + e_1^{(\rho)}}(x) = \chi^{u + e_2^{(\rho)}}(x)$ for all $(\rho, u) \in I$, then every
alternating-difference coefficient `centerDiffTerm hcomp x u t` with
$0 \le t < \langle \overline{p}, u \rangle$ vanishes. -/
theorem lemma_9_3_centerDiffTerm_eq_zero_of_mem_orbitClosure {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    {x : ToricPoint K hi σ} (hx_cl : x ∈ torusOrbitClosure K hi σ τ)
    (hx_eq : ∀ (ρ : ToricRay τ) (u : dualSemigroup hi σ),
      (ρ, u) ∈ CenterEqIndex hi hσ hτ →
        x (charMonomial K (rootShiftFstOne hcomp u ρ)) =
          x (charMonomial K (rootShiftSndOne hcomp u ρ)))
    (u : dualSemigroup hi σ) {t : ToricRay τ → ℕ} (ht : t ∈ rootIndexBox hi hσ hτ u)
    (hlt : ∃ ρ : ToricRay τ,
      t ρ < (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat) :
    centerDiffTerm hcomp x u t = 0 := by
  classical
  suffices h : ∀ n : ℕ, ∀ (u : dualSemigroup hi σ) (t : ToricRay τ → ℕ),
      t ∈ rootIndexBox hi hσ hτ u →
      (∑ ρ : ToricRay τ, ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ)) = n →
      1 ≤ n → centerDiffTerm hcomp x u t = 0 by
    rcases hlt with ⟨ρ₀, hρ₀⟩
    have hle := Finset.single_le_sum
      (f := fun ρ : ToricRay τ => (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ρ₀)
    exact h _ u t ht rfl (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u t ht hsum hn1
    have hex : ∃ ρ₀ : ToricRay τ,
        t ρ₀ < (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀)).toNat := by
      by_contra hall; push Not at hall
      have h0 : ∑ ρ : ToricRay τ,
          ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat - t ρ) = 0 :=
        Finset.sum_eq_zero fun ρ _ => Nat.sub_eq_zero_of_le (hall ρ)
      omega
    rcases hex with ⟨ρ₀, hρ₀⟩
    have hu0_pos : 1 ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ₀) := by
      have := dualSemigroup_pairing_nonneg hσ hτ u ρ₀; omega
    let u₁ := rootShiftFstOne hcomp u ρ₀
    let u₂ := rootShiftSndOne hcomp u ρ₀
    obtain ⟨ht1, hsum1⟩ :=
      shift_one_sum_sub_eq (v := u₁) ht hρ₀ hsum (rootShiftFstOne_pairing hcomp hu0_pos)
    obtain ⟨ht2, hsum2⟩ :=
      shift_one_sum_sub_eq (v := u₂) ht hρ₀ hsum (rootShiftSndOne_pairing hcomp hu0_pos)
    rw [centerDiffTerm_pascal hcomp x u hρ₀]
    by_cases hn2 : 2 ≤ n
    · rw [ih (n - 1) (by omega) u₁ t ht1 hsum1 (by omega),
        ih (n - 1) (by omega) u₂ t ht2 hsum2 (by omega), sub_self]
    · have hn_eq : n = 1 := by omega
      rw [hn_eq, Nat.sub_self] at hsum1 hsum2
      have ht_eq1 : t = fun ρ => (u₁.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat := by
        ext ρ; have := Finset.sum_eq_zero_iff.mp hsum1 ρ (Finset.mem_univ ρ)
        have := mem_rootIndexBox_iff.mp ht1 ρ; omega
      have ht_eq2 : t = fun ρ => (u₂.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat := by
        ext ρ; have := Finset.sum_eq_zero_iff.mp hsum2 ρ (Finset.mem_univ ρ)
        have := mem_rootIndexBox_iff.mp ht2 ρ; omega
      rw [show centerDiffTerm hcomp x u₁ t = x (charMonomial K u₁) from by
            rw [ht_eq1, centerDiffTerm_top],
        show centerDiffTerm hcomp x u₂ t = x (charMonomial K u₂) from by
            rw [ht_eq2, centerDiffTerm_top]]
      by_cases ht0 : ∀ ρ : ToricRay τ, t ρ = 0
      · have hidx : (ρ₀, u) ∈ CenterEqIndex hi hσ hτ := by
          rw [mem_CenterEqIndex_iff]; refine ⟨?_, fun ρ' hne => ?_⟩
          · have h1 := congrFun ht_eq1 ρ₀; rw [ht0 ρ₀] at h1
            have hp := rootShiftFstOne_pairing hcomp hu0_pos ρ₀
            simp only [u₁, hp, ↓reduceIte] at h1; omega
          · have h1 := congrFun ht_eq1 ρ'; rw [ht0 ρ'] at h1
            have hp := rootShiftFstOne_pairing hcomp hu0_pos ρ'
            have := dualSemigroup_pairing_nonneg hσ hτ u ρ'
            simp only [u₁, hp, hne, ↓reduceIte] at h1; omega
        rw [hx_eq ρ₀ u hidx, sub_self]
      · push Not at ht0; rcases ht0 with ⟨ρ₁, hρ₁⟩
        have hnot1 : u₁ ∉ dualSemigroupPerp hi σ τ := by
          rw [mem_dualSemigroupPerp_iff_forall_ray hσ hτ]; push Not; refine ⟨ρ₁, ?_⟩
          have := congrFun ht_eq1 ρ₁; have := dualSemigroup_pairing_nonneg hσ hτ u₁ ρ₁; omega
        have hnot2 : u₂ ∉ dualSemigroupPerp hi σ τ := by
          rw [mem_dualSemigroupPerp_iff_forall_ray hσ hτ]; push Not; refine ⟨ρ₁, ?_⟩
          have := congrFun ht_eq2 ρ₁; have := dualSemigroup_pairing_nonneg hσ hτ u₂ ρ₁; omega
        rw [(mem_torusOrbitClosure_iff hτ.le).mp hx_cl u₁ hnot1,
          (mem_torusOrbitClosure_iff hτ.le).mp hx_cl u₂ hnot2, sub_self]

/-- Center of an active root monoid over a field of characteristic zero:
$Z(X) = \overline{O_\tau} \cap \{x \mid \chi^{u + e_1^{(\rho)}}(x) = \chi^{u + e_2^{(\rho)}}(x)
\text{ for all } (\rho, u) \in I\}$. -/
theorem theorem_9_2_active_center {K : Type*} [Field K] [CharZero K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (hact : LinearIndependent ℤ (fun ρ : ToricRay τ => e₂ ρ - e₁ ρ)) :
    rootCenter (K := K) hcomp =
      torusOrbitClosure K hi σ τ ∩
        {x | ∀ (ρ : ToricRay τ) (u : dualSemigroup hi σ),
          (ρ, u) ∈ CenterEqIndex hi hσ hτ →
            x (charMonomial K (rootShiftFstOne hcomp u ρ)) =
              x (charMonomial K (rootShiftSndOne hcomp u ρ))} := by
  refine Set.ext fun x => ?_
  rw [mem_rootCenter_iff_general, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(mem_torusOrbitClosure_iff hτ.le).mpr fun u hu => h1 u fun hzero => hu ?_, ?_⟩
    · rw [mem_dualSemigroupPerp_iff_forall_ray hσ hτ]; intro ρ
      have hlin := Fintype.linearIndependent_iff.mp hact
        (fun r => ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) r)).toNat : ℤ))
        (by
          rw [show ∑ r : ToricRay τ,
              ((u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) r)).toNat : ℤ) • (e₂ r - e₁ r) =
            ∑ r : ToricRay τ, (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) r)).toNat •
              (e₂ r - e₁ r) from Finset.sum_congr rfl fun r _ => natCast_zsmul _ _, hzero]) ρ
      have := dualSemigroup_pairing_nonneg hσ hτ u ρ; omega
    · intro ρ u hidx; rw [mem_CenterEqIndex_iff] at hidx
      have h0_mem : (0 : ToricRay τ → ℕ) ∈ rootIndexBox hi hσ hτ u :=
        mem_rootIndexBox_iff.mpr fun _ => Nat.zero_le _
      have hlt : (0 : ToricRay τ → ℕ) ρ <
          (u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ)).toNat := by simp [hidx.1]
      have hdiff0 := h2 u 0 h0_mem ⟨ρ, hlt⟩
      rw [centerDiffTerm_pascal hcomp x u hlt] at hdiff0
      classical
      have hu_pos : 1 ≤ u.1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ) := by omega
      have hz1 : (0 : ToricRay τ → ℕ) = fun ρ' =>
          ((rootShiftFstOne hcomp u ρ).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ')).toNat := by
        ext ρ'; rw [rootShiftFstOne_pairing hcomp hu_pos ρ']
        split_ifs with h; exacts [by subst h; simp [hidx.1], by simp [hidx.2 ρ' h]]
      have hz2 : (0 : ToricRay τ → ℕ) = fun ρ' =>
          ((rootShiftSndOne hcomp u ρ).1 (primitiveGenerator hi (hσ.of_isFaceOf hτ) ρ')).toNat := by
        ext ρ'; rw [rootShiftSndOne_pairing hcomp hu_pos ρ']
        split_ifs with h; exacts [by subst h; simp [hidx.1], by simp [hidx.2 ρ' h]]
      rw [show centerDiffTerm hcomp x (rootShiftFstOne hcomp u ρ) 0 =
            x (charMonomial K (rootShiftFstOne hcomp u ρ)) from by
              conv_lhs => rw [hz1]; exact centerDiffTerm_top hcomp x _,
        show centerDiffTerm hcomp x (rootShiftSndOne hcomp u ρ) 0 =
            x (charMonomial K (rootShiftSndOne hcomp u ρ)) from by
              conv_lhs => rw [hz2]; exact centerDiffTerm_top hcomp x _] at hdiff0
      exact sub_eq_zero.mp hdiff0
  · rintro ⟨hx_cl, hx_eq⟩
    refine ⟨fun u hsum => (mem_torusOrbitClosure_iff hτ.le).mp hx_cl u fun hperp => hsum ?_,
      fun u t ht hlt =>
        lemma_9_3_centerDiffTerm_eq_zero_of_mem_orbitClosure hcomp hx_cl hx_eq u ht hlt⟩
    have h0 := (mem_dualSemigroupPerp_iff_forall_ray hσ hτ u).mp hperp
    exact Finset.sum_eq_zero fun ρ _ => by simp [h0 ρ]

/-- If $e_1^{(\rho)} = e_2^{(\rho)}$ for all rays $\rho$ of $\tau$, then the center is the entire
root monoid $X_\sigma$. -/
theorem remark_9_4_commutative_center {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)]
    (heq : ∀ ρ : ToricRay τ, e₁ ρ = e₂ ρ) :
    rootCenter (K := K) hcomp = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x y => rootMul_comm_of_eq hcomp heq x y

end ActiveCenterTheorem

end Papers.arxiv_2510_16638
