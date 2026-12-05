module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2510_15546.Complex

/-!
# Skew-Symmetric Cochains, Weighted `ℓ²(m_k)` Spaces, and Core Density

Formalizes Section 3.2.1 (`sec:prelim-analytic`, `eq:2-2-1`, `lem:density-Cc`) of Ennaceur and
Jadlaoui (`arXiv:2510.15546`): skew and symmetric cochain spaces, the unweighted and weighted
Hilbert cochain spaces, the unitary transport `unweightedToWeightedEquiv`, and density of the
compactly supported skew core.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:

* `IsSkewCochain`, `IsSymCochain`, `skewL2Subspace`, `unweightedToCochain`,
  `unweightedL2_inner_eq_tsum`.
* `WeightedL2Cochain`, `unweightedToWeightedEquiv`, `weightedL2_inner_eq_tsum`,
  `weightedL2_norm_sq_eq_tsum`, `weightedL2OfCompact`, `compactSkewCore`, `dense_compactSkewCore`.

## Source correspondence

* `eq:2-2-1` — `WeightedL2Cochain`, `weightedL2_inner_eq_tsum`, `unweightedToWeightedEquiv`.
* `lem:density-Cc` — `compactSkewCore`, `dense_compactSkewCore`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2510_15546

/-! ### 5. Skew/symmetric cochains and weighted Hilbert spaces -/

noncomputable section CochainSpaces

variable {V : Type*} {n : ℕ}

/-- Skew-symmetric `k`-cochain predicate (`\mathcal{C}^k_{\mathrm{skew}}`). -/
def IsSkewCochain (G : SimpleGraph V) (k : ℕ) (f : OrderedClique G k → ℂ) : Prop :=
  ∀ (x : OrderedClique G k) (π : Equiv.Perm (Fin (k + 1))),
    f (x.permute π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * f x

/-- Symmetric `k`-cochain predicate (`\mathcal{C}^k_{\mathrm{sym}}`). -/
def IsSymCochain (G : SimpleGraph V) (k : ℕ) (f : OrderedClique G k → ℂ) : Prop :=
  ∀ (x : OrderedClique G k) (π : Equiv.Perm (Fin (k + 1))), f (x.permute π) = f x

theorem isSkewCochain_zero (G : SimpleGraph V) (k : ℕ) :
    IsSkewCochain G k (0 : OrderedClique G k → ℂ) := fun _ _ ↦ by simp

/-- A cochain is skew-symmetric iff it factors through `OrientedSimplex G k` and reverses sign
under odd permutations (`def:Fk-clique`). -/
theorem isSkewCochain_iff_factors_orientedSimplex {G : SimpleGraph V} {k : ℕ}
    {f : OrderedClique G k → ℂ} :
    IsSkewCochain G k f ↔ ∃ F : OrientedSimplex G k → ℂ,
      (∀ x : OrderedClique G k, f x = F x.toOriented) ∧
        ∀ (x : OrderedClique G k) (π : Equiv.Perm (Fin (k + 1))),
          Equiv.Perm.sign π = -1 → F (x.permute π).toOriented = -F x.toOriented := by
  refine ⟨fun hf ↦ ⟨Quotient.lift f (fun x _ h ↦ by
      rcases h with ⟨π, hπ, hy⟩; subst hy; simp [hf x π, hπ]), fun _ ↦ rfl, fun x π hπ ↦ ?_⟩,
    fun ⟨F, hF, hodd⟩ x π ↦ ?_⟩
  · change f (x.permute π) = -f x; simp [hf x π, hπ]
  · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ
    · have heq : (x.permute π).toOriented = x.toOriented :=
        Quotient.sound ⟨π⁻¹, by simp [hπ], (x.permute_symm π).symm⟩
      rw [hF (x.permute π), hF x, heq, hπ]; simp
    · rw [hF (x.permute π), hF x, hodd x π hπ, hπ]; simp

/-- Closed subspace of unweighted `ℓ²(OrderedClique G k, ℂ)` of skew-symmetric cochains. -/
def skewL2Subspace (G : SimpleGraph V) (k : ℕ) :
    Submodule ℂ (lp (fun _ : OrderedClique G k ↦ ℂ) 2) where
  carrier := { u | IsSkewCochain G k (fun x ↦ u x) }
  zero_mem' _ _ := by simp
  add_mem' {u v} hu hv x π := by simp [hu x π, hv x π, mul_add]
  smul_mem' _ {u} hu x π := by simp [hu x π, mul_left_comm]

@[simp] theorem mem_skewL2Subspace_iff {G : SimpleGraph V} {k : ℕ}
    {u : lp (fun _ : OrderedClique G k ↦ ℂ) 2} :
    u ∈ skewL2Subspace G k ↔ IsSkewCochain G k (fun x ↦ u x) := Iff.rfl

private theorem continuous_lp_eval {α : Type*} (x : α) :
    Continuous (fun u : lp (fun _ : α ↦ ℂ) 2 ↦ u x) :=
  Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε, hε, fun v hvu ↦ by
    rw [dist_eq_norm] at hvu ⊢
    exact lt_of_le_of_lt
      (by simpa using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (v - u) x) hvu⟩

/-- The skew-symmetric subspace `skewL2Subspace G k` is closed in `ℓ²`. -/
theorem isClosed_skewL2Subspace (G : SimpleGraph V) (k : ℕ) :
    IsClosed (skewL2Subspace G k : Set (lp (fun _ : OrderedClique G k ↦ ℂ) 2)) := by
  have heq : (skewL2Subspace G k : Set (lp (fun _ : OrderedClique G k ↦ ℂ) 2)) =
      ⋂ (x : OrderedClique G k) (π : Equiv.Perm (Fin (k + 1))),
        { u | u (x.permute π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * u x } := by
    ext u; simp [IsSkewCochain]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun π ↦
    isClosed_eq (continuous_lp_eval (x.permute π)) (continuous_const.mul (continuous_lp_eval x))

instance instCompleteSpaceSkewL2Subspace (G : SimpleGraph V) (k : ℕ) :
    CompleteSpace (skewL2Subspace G k) := (isClosed_skewL2Subspace G k).completeSpace_coe

/-- Unweighted cochain evaluation on `skewL2Subspace G k`, normalized by `√((k + 1)!)`. -/
def unweightedToCochain {G : SimpleGraph V} {k : ℕ}
    (u : skewL2Subspace G k) (x : OrderedClique G k) : ℂ :=
  u.1 x * (Real.sqrt ((k + 1).factorial) : ℂ)

theorem isSkewCochain_unweightedToCochain {G : SimpleGraph V} {k : ℕ}
    (u : skewL2Subspace G k) : IsSkewCochain G k (unweightedToCochain u) :=
  fun x π ↦ by simp only [unweightedToCochain, u.2 x π, mul_assoc]

/-- Inner product formula on unweighted `skewL2Subspace G k` with factor `((k + 1)!)⁻¹`. -/
theorem unweightedL2_inner_eq_tsum {G : SimpleGraph V} {k : ℕ} (u v : skewL2Subspace G k) :
    ⟪u, v⟫_ℂ = (((k + 1).factorial : ℝ)⁻¹ : ℂ) *
      ∑' x : OrderedClique G k, star (unweightedToCochain u x) * unweightedToCochain v x := by
  have hfac : (0 : ℝ) < (k + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsq : (Real.sqrt ((k + 1).factorial) : ℂ) * (Real.sqrt ((k + 1).factorial) : ℂ) =
      (((k + 1).factorial : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hfac.le]
  have hterm : ∀ x : OrderedClique G k, star (unweightedToCochain u x) * unweightedToCochain v x =
      (((k + 1).factorial : ℝ) : ℂ) * ⟪u.1 x, v.1 x⟫_ℂ := fun x ↦ by
    simp only [unweightedToCochain, star_mul', Complex.star_def, Complex.conj_ofReal,
      RCLike.inner_apply]
    linear_combination (v.1 x * (starRingEnd ℂ) (u.1 x)) * hsq
  simp_rw [hterm, tsum_mul_left, ← mul_assoc, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hfac.ne', Complex.ofReal_one, one_mul]; rfl

/-- Weighted Hilbert space `\ell^2(m_k)` of skew-symmetric `k`-cochains (`eq:2-2-1`). -/
@[ext]
structure WeightedL2Cochain (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) where
  /-- Underlying normalized skew `ℓ²` coordinate sequence. -/
  toSkewLp : skewL2Subspace S.graph.toSimpleGraph k

namespace WeightedL2Cochain

variable {S : WeightedFlagComplex V n} {k : ℕ} {hk : k ≤ n}

/-- Zero element of `WeightedL2Cochain`. -/
instance instZero : Zero (WeightedL2Cochain S k hk) := ⟨⟨0⟩⟩
/-- Addition on `WeightedL2Cochain`. -/
instance instAdd : Add (WeightedL2Cochain S k hk) := ⟨fun f g ↦ ⟨f.1 + g.1⟩⟩
/-- Negation on `WeightedL2Cochain`. -/
instance instNeg : Neg (WeightedL2Cochain S k hk) := ⟨fun f ↦ ⟨-f.1⟩⟩
/-- Subtraction on `WeightedL2Cochain`. -/
instance instSub : Sub (WeightedL2Cochain S k hk) := ⟨fun f g ↦ ⟨f.1 - g.1⟩⟩
/-- Natural-number scalar multiplication on `WeightedL2Cochain`. -/
instance instSMulNat : SMul ℕ (WeightedL2Cochain S k hk) := ⟨fun m f ↦ ⟨m • f.1⟩⟩
/-- Integer scalar multiplication on `WeightedL2Cochain`. -/
instance instSMulInt : SMul ℤ (WeightedL2Cochain S k hk) := ⟨fun m f ↦ ⟨m • f.1⟩⟩
/-- Complex scalar multiplication on `WeightedL2Cochain`. -/
instance instSMulComplex : SMul ℂ (WeightedL2Cochain S k hk) := ⟨fun c f ↦ ⟨c • f.1⟩⟩

@[simp] theorem toSkewLp_zero : (0 : WeightedL2Cochain S k hk).toSkewLp = 0 := rfl
@[simp] theorem toSkewLp_add (f g : WeightedL2Cochain S k hk) :
    (f + g).toSkewLp = f.toSkewLp + g.toSkewLp := rfl
@[simp] theorem toSkewLp_neg (f : WeightedL2Cochain S k hk) : (-f).toSkewLp = -f.toSkewLp := rfl
@[simp] theorem toSkewLp_sub (f g : WeightedL2Cochain S k hk) :
    (f - g).toSkewLp = f.toSkewLp - g.toSkewLp := rfl
@[simp] theorem toSkewLp_smul (c : ℂ) (f : WeightedL2Cochain S k hk) :
    (c • f).toSkewLp = c • f.toSkewLp := rfl

/-- Additive commutative group structure on `WeightedL2Cochain`. -/
instance instAddCommGroup : AddCommGroup (WeightedL2Cochain S k hk) :=
  Function.Injective.addCommGroup toSkewLp (fun _ _ ↦ WeightedL2Cochain.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive group equivalence between `WeightedL2Cochain` and `skewL2Subspace`. -/
def toSkewLpAddEquiv : WeightedL2Cochain S k hk ≃+ skewL2Subspace S.graph.toSimpleGraph k :=
  ⟨⟨toSkewLp, fun u ↦ ⟨u⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Normed group structure induced from `skewL2Subspace`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedL2Cochain S k hk) :=
  NormedAddCommGroup.induced (WeightedL2Cochain S k hk)
    (skewL2Subspace S.graph.toSimpleGraph k) toSkewLpAddEquiv toSkewLpAddEquiv.injective

/-- Complex vector space structure on `WeightedL2Cochain`. -/
instance instModule : Module ℂ (WeightedL2Cochain S k hk) :=
  Function.Injective.module ℂ toSkewLpAddEquiv.toAddMonoidHom toSkewLpAddEquiv.injective
    fun _ _ ↦ rfl

/-- Complex inner product on `WeightedL2Cochain`. -/
instance instInner : Inner ℂ (WeightedL2Cochain S k hk) := ⟨fun f g ↦ ⟪f.toSkewLp, g.toSkewLp⟫_ℂ⟩

theorem norm_toSkewLp (f : WeightedL2Cochain S k hk) : ‖f.toSkewLp‖ = ‖f‖ := rfl
@[simp] theorem norm_coe_toSkewLp (f : WeightedL2Cochain S k hk) :
    ‖(f.toSkewLp : lp (fun _ : OrderedClique S.graph.toSimpleGraph k ↦ ℂ) 2)‖ = ‖f‖ := rfl
theorem inner_toSkewLp (f g : WeightedL2Cochain S k hk) :
    ⟪f.toSkewLp, g.toSkewLp⟫_ℂ = ⟪f, g⟫_ℂ := rfl
@[simp] theorem inner_coe_toSkewLp (f g : WeightedL2Cochain S k hk) :
    ⟪(f.toSkewLp : lp (fun _ : OrderedClique S.graph.toSimpleGraph k ↦ ℂ) 2),
      (g.toSkewLp : lp (fun _ : OrderedClique S.graph.toSimpleGraph k ↦ ℂ) 2)⟫_ℂ = ⟪f, g⟫_ℂ := rfl

/-- Hilbert inner product space structure on `WeightedL2Cochain`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (WeightedL2Cochain S k hk) where
  norm_smul_le c f := norm_smul_le c f.toSkewLp
  norm_sq_eq_re_inner f := (inner_self_eq_norm_sq (𝕜 := ℂ) f.toSkewLp).symm
  conj_inner_symm f g := InnerProductSpace.conj_inner_symm (𝕜 := ℂ) f.toSkewLp g.toSkewLp
  add_left f g h := InnerProductSpace.add_left (𝕜 := ℂ) f.toSkewLp g.toSkewLp h.toSkewLp
  smul_left f g c := InnerProductSpace.smul_left f.toSkewLp g.toSkewLp c

instance instCompleteSpace : CompleteSpace (WeightedL2Cochain S k hk) :=
  (IsUniformInducing.completeSpace_congr ⟨rfl⟩ toSkewLpAddEquiv.surjective).mpr inferInstance

/-- Underlying skew-symmetric cochain `f : OrderedClique → ℂ` of `f ∈ \ell^2(m_k)`. -/
def toCochain (f : WeightedL2Cochain S k hk) (x : OrderedClique S.graph.toSimpleGraph k) : ℂ :=
  (f.toSkewLp.1 x) / (Real.sqrt (S.weightOnClique x / (k + 1).factorial) : ℂ)

theorem toCochain_def (f : WeightedL2Cochain S k hk)
    (x : OrderedClique S.graph.toSimpleGraph k) :
    f.toCochain x =
      (f.toSkewLp.1 x) / (Real.sqrt (S.weightOnClique x / (k + 1).factorial) : ℂ) := rfl
@[simp] theorem toCochain_zero (x : OrderedClique S.graph.toSimpleGraph k) :
    (0 : WeightedL2Cochain S k hk).toCochain x = 0 := by simp [toCochain]
@[simp] theorem toCochain_add (f g : WeightedL2Cochain S k hk)
    (x : OrderedClique S.graph.toSimpleGraph k) :
    (f + g).toCochain x = f.toCochain x + g.toCochain x := by simp [toCochain, add_div]
@[simp] theorem toCochain_sub (f g : WeightedL2Cochain S k hk)
    (x : OrderedClique S.graph.toSimpleGraph k) :
    (f - g).toCochain x = f.toCochain x - g.toCochain x := by simp [toCochain, sub_div]
@[simp] theorem toCochain_smul (c : ℂ) (f : WeightedL2Cochain S k hk)
    (x : OrderedClique S.graph.toSimpleGraph k) :
    (c • f).toCochain x = c * f.toCochain x := by simp [toCochain, mul_div_assoc]

end WeightedL2Cochain

/-- Unitary isomorphism `M_k^{-1/2} : \ell^2 → \ell^2(m_k)` from unweighted skew `ℓ²` onto
`WeightedL2Cochain S k hk`. -/
def unweightedToWeightedEquiv (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    skewL2Subspace S.graph.toSimpleGraph k ≃ₗᵢ[ℂ] WeightedL2Cochain S k hk where
  toFun u := ⟨u⟩
  invFun f := f.toSkewLp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

section WeightedL2Properties

variable {S : WeightedFlagComplex V n} {k : ℕ} {hk : k ≤ n}

@[simp] theorem unweightedToWeightedEquiv_toCochain
    (u : skewL2Subspace S.graph.toSimpleGraph k) (x : OrderedClique S.graph.toSimpleGraph k) :
    (unweightedToWeightedEquiv S k hk u).toCochain x =
      unweightedToCochain u x / (Real.sqrt (S.weightOnClique x) : ℂ) := by
  rw [WeightedL2Cochain.toCochain_def, unweightedToCochain,
    Real.sqrt_div (S.weightOnClique_nonneg x), Complex.ofReal_div]
  change u.1 x / ((Real.sqrt (S.weightOnClique x) : ℂ) / (Real.sqrt ((k + 1).factorial) : ℂ)) = _
  rw [div_div_eq_mul_div]

/-- Positivity of `Real.sqrt (S.weightOnClique x / (k + 1)!)` for `k ≤ n`. -/
theorem sqrt_weight_div_factorial_pos (S : WeightedFlagComplex V n) (hk : k ≤ n)
    (x : OrderedClique S.graph.toSimpleGraph k) :
    0 < Real.sqrt (S.weightOnClique x / (k + 1).factorial) :=
  Real.sqrt_pos.mpr <| div_pos (S.weightOnClique_pos hk x) (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Relation between `WeightedL2Cochain.toSkewLp` and `WeightedL2Cochain.toCochain`. -/
theorem toSkewLp_apply_eq_sqrt_mul_toCochain (f : WeightedL2Cochain S k hk)
    (x : OrderedClique S.graph.toSimpleGraph k) :
    f.toSkewLp.1 x = (Real.sqrt (S.weightOnClique x / (k + 1).factorial) : ℂ) * f.toCochain x :=
  (mul_div_cancel₀ _ <|
    Complex.ofReal_ne_zero.mpr (sqrt_weight_div_factorial_pos S hk x).ne').symm

/-- Every element of `WeightedL2Cochain S k hk` represents a skew-symmetric cochain. -/
theorem isSkewCochain_toCochain (f : WeightedL2Cochain S k hk) :
    IsSkewCochain S.graph.toSimpleGraph k f.toCochain :=
  fun x π ↦ by simp only [WeightedL2Cochain.toCochain_def, f.toSkewLp.2 x π,
    S.weightOnClique_permute, mul_div_assoc]

/-- Weighted inner product formula (`eq:2-2-1`) on `\ell^2(m_k)`. -/
theorem weightedL2_inner_eq_tsum (f g : WeightedL2Cochain S k hk) :
    ⟪f, g⟫_ℂ = (((k + 1).factorial : ℝ)⁻¹ : ℂ) *
      ∑' x : OrderedClique S.graph.toSimpleGraph k,
        (S.weightOnClique x : ℂ) * star (f.toCochain x) * g.toCochain x := by
  let G := S.graph.toSimpleGraph
  have hterm : ∀ x : OrderedClique G k, ⟪f.toSkewLp.1 x, g.toSkewLp.1 x⟫_ℂ =
      (((k + 1).factorial : ℝ)⁻¹ : ℂ) *
        ((S.weightOnClique x : ℂ) * star (f.toCochain x) * g.toCochain x) := fun x ↦ by
    have hw : 0 ≤ S.weightOnClique x / (k + 1).factorial :=
      div_nonneg (S.weightOnClique_nonneg x) (Nat.cast_nonneg _)
    have hsq : (Real.sqrt (S.weightOnClique x / (k + 1).factorial) : ℂ) *
        (Real.sqrt (S.weightOnClique x / (k + 1).factorial) : ℂ) =
        (((k + 1).factorial : ℝ)⁻¹ : ℂ) * (S.weightOnClique x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw, div_eq_inv_mul, Complex.ofReal_mul,
        Complex.ofReal_inv]
    rw [toSkewLp_apply_eq_sqrt_mul_toCochain f x, toSkewLp_apply_eq_sqrt_mul_toCochain g x]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.star_def]
    linear_combination ((starRingEnd ℂ) (f.toCochain x) * g.toCochain x) * hsq
  change (∑' x, ⟪f.toSkewLp.1 x, g.toSkewLp.1 x⟫_ℂ) = _; simp_rw [hterm, tsum_mul_left]

/-- Weighted squared-norm formula on `\ell^2(m_k)`. -/
theorem weightedL2_norm_sq_eq_tsum (f : WeightedL2Cochain S k hk) :
    ‖f‖ ^ 2 = ((k + 1).factorial : ℝ)⁻¹ *
      ∑' x : OrderedClique S.graph.toSimpleGraph k, S.weightOnClique x * ‖f.toCochain x‖ ^ 2 := by
  have hterm : ∀ x : OrderedClique S.graph.toSimpleGraph k, ‖f.toSkewLp.1 x‖ ^ 2 =
      ((k + 1).factorial : ℝ)⁻¹ * (S.weightOnClique x * ‖f.toCochain x‖ ^ 2) := fun x ↦ by
    have hw_pos := sqrt_weight_div_factorial_pos S hk x
    have hw := div_nonneg (S.weightOnClique_nonneg x) (Nat.cast_nonneg (k + 1).factorial)
    rw [toSkewLp_apply_eq_sqrt_mul_toCochain f x, norm_mul, Complex.norm_of_nonneg hw_pos.le,
      mul_pow, Real.sq_sqrt hw, div_eq_inv_mul, mul_assoc]
  have hlp : ‖f‖ ^ 2 = ∑' x : OrderedClique S.graph.toSimpleGraph k, ‖f.toSkewLp.1 x‖ ^ 2 := by
    change ‖f.toSkewLp.1‖ ^ 2 = _
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f.toSkewLp.1
  rw [hlp]; simp_rw [hterm, tsum_mul_left]

end WeightedL2Properties

/-- Canonical embedding of a finitely supported skew-symmetric `k`-cochain into
`WeightedL2Cochain S k hk`. -/
def weightedL2OfCompact (S : WeightedFlagComplex V n) {k : ℕ} (hk : k ≤ n)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (hf : IsSkewCochain S.graph.toSimpleGraph k f)
    (hsupp : (Function.support f).Finite) : WeightedL2Cochain S k hk :=
  ⟨⟨⟨fun x ↦ (Real.sqrt (S.weightOnClique x / (k + 1).factorial) : ℂ) * f x,
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr <|
        summable_of_ne_finset_zero (s := hsupp.toFinset) fun x hx ↦ by
          have hfx : f x = 0 := by by_contra hne; exact hx (hsupp.mem_toFinset.mpr hne)
          simp [hfx]⟩,
    fun x π ↦ by
      change (Real.sqrt (S.weightOnClique (x.permute π) / (k + 1).factorial) : ℂ) *
          f (x.permute π) = ((Equiv.Perm.sign π : ℤ) : ℂ) *
          ((Real.sqrt (S.weightOnClique x / (k + 1).factorial) : ℂ) * f x)
      rw [S.weightOnClique_permute, hf x π]; ring⟩⟩

@[simp] theorem toCochain_weightedL2OfCompact (S : WeightedFlagComplex V n) {k : ℕ} (hk : k ≤ n)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (hf : IsSkewCochain S.graph.toSimpleGraph k f) (hsupp : (Function.support f).Finite) :
    (weightedL2OfCompact S hk f hf hsupp).toCochain = f := by
  ext x; exact mul_div_cancel_left₀ (f x)
    (Complex.ofReal_ne_zero.mpr (sqrt_weight_div_factorial_pos S hk x).ne')

/-- Submodule `\mathcal{C}^k_c(V)` of finitely supported skew cochains in `\ell^2(m_k)`. -/
def compactSkewCore (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    Submodule ℂ (WeightedL2Cochain S k hk) where
  carrier := { f | (Function.support f.toCochain).Finite }
  zero_mem' := by
    have h0 : (0 : WeightedL2Cochain S k hk).toCochain = 0 := by ext; simp
    simp [h0]
  add_mem' {f g} hf hg := (hf.union hg).subset fun x hx ↦ by
    simp only [Function.mem_support, WeightedL2Cochain.toCochain_add] at hx
    by_contra h; simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hx (by simp [h.1, h.2])
  smul_mem' c {f} hf := hf.subset fun x hx ↦ by
    simp only [Function.mem_support, WeightedL2Cochain.toCochain_smul] at hx
    exact right_ne_zero_of_mul hx

@[simp] theorem mem_compactSkewCore_iff {S : WeightedFlagComplex V n} {k : ℕ} {hk : k ≤ n}
    {f : WeightedL2Cochain S k hk} :
    f ∈ compactSkewCore S k hk ↔ (Function.support f.toCochain).Finite := Iff.rfl

theorem weightedL2OfCompact_mem_compactSkewCore (S : WeightedFlagComplex V n) {k : ℕ} (hk : k ≤ n)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (hf : IsSkewCochain S.graph.toSimpleGraph k f) (hsupp : (Function.support f).Finite) :
    weightedL2OfCompact S hk f hf hsupp ∈ compactSkewCore S k hk := by
  simpa [mem_compactSkewCore_iff] using hsupp

/-- **Lemma 3.6 (`lem:density-Cc`)**: finitely supported skew cochains `\mathcal{C}^k_c(V)` are
dense in `\ell^2(m_k)`. -/
theorem dense_compactSkewCore (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    Dense (compactSkewCore S k hk : Set (WeightedL2Cochain S k hk)) := by
  classical
  let G := S.graph.toSimpleGraph
  rw [Metric.dense_iff]; intro f ε hε
  let u := f.toSkewLp.1
  have hsum : HasSum (fun x : OrderedClique G k ↦ ‖u x‖ ^ 2) (‖u‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp hsum (ε ^ 2) (sq_pos_of_pos hε)
  let F : Finset (OrderedClique G k) :=
    F₀.biUnion fun x ↦ Finset.univ.image fun π : Equiv.Perm (Fin (k + 1)) ↦ x.permute π
  have hF₀_sub : F₀ ⊆ F := fun x hx ↦
    Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩⟩
  have hF_perm : ∀ y (σ : Equiv.Perm (Fin (k + 1))), y.permute σ ∈ F ↔ y ∈ F := by
    have hdir : ∀ y (σ : Equiv.Perm (Fin (k + 1))), y ∈ F → y.permute σ ∈ F := fun y σ hy ↦ by
      rcases Finset.mem_biUnion.mp hy with ⟨x, hx, hy'⟩
      rcases Finset.mem_image.mp hy' with ⟨π, -, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨π * σ, Finset.mem_univ _, rfl⟩⟩
    exact fun y σ ↦ ⟨fun h ↦ by simpa [y.permute_symm σ] using hdir (y.permute σ) σ.symm h,
      hdir y σ⟩
  let g₀ : OrderedClique G k → ℂ := fun y ↦ if y ∈ F then f.toCochain y else 0
  have hg₀_skew : IsSkewCochain G k g₀ := fun y σ ↦ by
    simp only [g₀, hF_perm y σ]; split_ifs with hy; exacts [isSkewCochain_toCochain f y σ, by simp]
  have hg₀_fin : (Function.support g₀).Finite := F.finite_toSet.subset fun y hy ↦ by
    rw [Finset.mem_coe]; by_contra h; exact hy (by simp [g₀, h])
  let g := weightedL2OfCompact S hk g₀ hg₀_skew hg₀_fin
  refine ⟨g, ?_, weightedL2OfCompact_mem_compactSkewCore S hk g₀ hg₀_skew hg₀_fin⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff : ∀ y : OrderedClique G k,
      ‖(g - f).toSkewLp.1 y‖ ^ 2 = if y ∈ F then 0 else ‖u y‖ ^ 2 := fun y ↦ by
    change ‖g.toSkewLp.1 y - f.toSkewLp.1 y‖ ^ 2 = _
    rw [toSkewLp_apply_eq_sqrt_mul_toCochain g y, toSkewLp_apply_eq_sqrt_mul_toCochain f y,
      toCochain_weightedL2OfCompact]
    by_cases hy : y ∈ F
    · simp [g₀, hy]
    · simp only [g₀, hy, ↓reduceIte, mul_zero, zero_sub, norm_neg,
        ← toSkewLp_apply_eq_sqrt_mul_toCochain f y]
  have hsum_diff : HasSum (fun y ↦ ‖(g - f).toSkewLp.1 y‖ ^ 2) (‖g - f‖ ^ 2) := by
    change HasSum (fun y ↦ ‖(g - f).toSkewLp.1 y‖ ^ 2) (‖(g - f).toSkewLp.1‖ ^ 2)
    simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (g - f).toSkewLp.1
  have hsum_F : HasSum (fun y ↦ if y ∈ F then ‖u y‖ ^ 2 else 0) (∑ y ∈ F, ‖u y‖ ^ 2) := by
    simpa using (hasSum_sum_of_ne_finset_zero
      (f := fun y ↦ if y ∈ F then ‖u y‖ ^ 2 else 0) (s := F) (fun y hy ↦ by simp [hy]) :
      HasSum (fun y ↦ if y ∈ F then ‖u y‖ ^ 2 else 0) _)
  have h_add : HasSum (fun y ↦ ‖u y‖ ^ 2) (‖g - f‖ ^ 2 + ∑ y ∈ F, ‖u y‖ ^ 2) := by
    convert hsum_diff.add hsum_F using 1; ext y; rw [hdiff y]; split_ifs <;> ring
  have hd := hF₀ F hF₀_sub; rw [Real.dist_eq, abs_lt] at hd
  have hlt_sq : ‖g - f‖ ^ 2 < ε ^ 2 := by linarith [hsum.unique h_add]
  nlinarith [norm_nonneg (g - f)]


/-- Unfolding formula for `IsSkewCochain`. -/
theorem isSkewCochain_def (G : SimpleGraph V) (k : ℕ) (f : OrderedClique G k → ℂ) :
    IsSkewCochain G k f ↔ ∀ (x : OrderedClique G k) (π : Equiv.Perm (Fin (k + 1))),
      f (x.permute π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * f x := Iff.rfl

/-- Unfolding formula for `IsSymCochain`. -/
theorem isSymCochain_def (G : SimpleGraph V) (k : ℕ) (f : OrderedClique G k → ℂ) :
    IsSymCochain G k f ↔ ∀ (x : OrderedClique G k) (π : Equiv.Perm (Fin (k + 1))),
      f (x.permute π) = f x := Iff.rfl

/-- Unfolding formula for `unweightedToCochain`. -/
theorem unweightedToCochain_def {G : SimpleGraph V} {k : ℕ}
    (u : skewL2Subspace G k) (x : OrderedClique G k) :
    unweightedToCochain u x = u.1 x * (Real.sqrt ((k + 1).factorial) : ℂ) := rfl

@[simp] theorem unweightedToWeightedEquiv_apply_toSkewLp (S : WeightedFlagComplex V n)
    (k : ℕ) (hk : k ≤ n) (u : skewL2Subspace S.graph.toSimpleGraph k) :
    (unweightedToWeightedEquiv S k hk u).toSkewLp = u := rfl

@[simp] theorem unweightedToWeightedEquiv_symm_apply (S : WeightedFlagComplex V n)
    (k : ℕ) (hk : k ≤ n) (f : WeightedL2Cochain S k hk) :
    (unweightedToWeightedEquiv S k hk).symm f = f.toSkewLp := rfl

@[simp] theorem toSkewLp_weightedL2OfCompact_apply (S : WeightedFlagComplex V n) {k : ℕ}
    (hk : k ≤ n) (f : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (hf : IsSkewCochain S.graph.toSimpleGraph k f) (hsupp : (Function.support f).Finite)
    (x : OrderedClique S.graph.toSimpleGraph k) :
    (weightedL2OfCompact S hk f hf hsupp).toSkewLp.1 x =
      (Real.sqrt (S.weightOnClique x / (k + 1).factorial) : ℂ) * f x := rfl

end CochainSpaces


end Papers.arxiv_2510_15546
