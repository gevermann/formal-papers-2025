module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofeng Guan, Gaojun Luo, Lan Luo,
   Yangyang Fei, Hong Wang, "Generalized Repetition Codes and Their Application to HARQ",
   arXiv:2511.15207 (v1), https://arxiv.org/abs/2511.15207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15207.HierarchyDecoding
public import Papers.arxiv_2511_15207.SpectralSubcode

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Type-II Generalized Repetition Code Distance Bounds and Irreducible-Orbit Constructions

Upper and lower bounds on the sub-Hamming and sub-block distance hierarchies of Type-II generalized
repetition codes over finite fields (`arXiv:2511.15207v1`, Section V.A):
* **Projective invertibility & SBDH optimality**: `IsProjectivelyInvertible`,
  `isProjectivelyInvertible_def`, `IsProjectivelyInvertible.isNonDegenerateTypeIIGRC`,
  `finrank_subBlockCode_typeIIGRCCode`, `finrank_subBlockCodeFinset_typeIIGRCCode`, and
  `subBlockMinDist_eq_and_isSBDHOptimalTypeII_of_lt_blockGriesmerBound`.
* **Theorem 6, counterexample, and Example 5**: `subHammingMinDist_typeIIGRC_tradeoff`,
  `subHammingMinDist_typeIIGRC_le`, `counterexample_theorem6_singular_combination`, and
  `example5_typeII_tradeoff_check`.
* **Theorem 7 and Example 6**: `isProjectivelyInvertible_pow_of_irreducible_charpoly`,
  `subBlockMinDist_regularTypeIIGRC_irreducible_charpoly_ge`, `example6_G`, `example6_B₁`, and
  `example6_sbdh_optimal_eleven_four_five`.

## Source correspondence & formalization notes

* Section V.A of `arXiv:2511.15207v1`: `\label{Theorem_Type-II_Bound}` (lines 1451–1475),
  Example 5 (lines 1480–1489), `\label{nonCyclic_mound}` (lines 1502–1532), and Example 6
  (lines 1564–1583), proved under standard Lean axioms.
* In `\label{Theorem_Type-II_Bound}`, bare `IsNonDegenerateTypeIIGRC B` allows singular nonzero
  projective combinations (`counterexample_theorem6_singular_combination`);
  `IsProjectivelyInvertible B` repairs the bound (`subHammingMinDist_typeIIGRC_tradeoff`) and holds
  automatically in Theorem 7 (`isProjectivelyInvertible_pow_of_irreducible_charpoly`). In Example 5
  (line 1487), $2^{2-1} \cdot 11 - ((2^2 - 1)/(2 - 1) - 2) \cdot 6 = 16$
  (`example5_typeII_tradeoff_check`).
-/

public section

open scoped Matrix
open Finset Matrix Polynomial

namespace Papers.arxiv_2511_15207

/-! ### 1. Projective Invertibility, Sub-Block Dimension, and Griesmer-Optimality Criterion -/

section ProjectiveInvertibility

/-- A matrix family `B : Fin m → Matrix (Fin k) (Fin k) F` is **projectively invertible** if every
nonzero `F`-linear combination `∑ r : Fin m, α r • B r` is a unit in `Matrix (Fin k) (Fin k) F`. -/
def IsProjectivelyInvertible {F : Type*} [Semiring F] {k m : ℕ}
    (B : Fin m → Matrix (Fin k) (Fin k) F) : Prop :=
  ∀ α : Fin m → F, α ≠ 0 → IsUnit (∑ r : Fin m, α r • B r)

/-- Definitional expansion of `IsProjectivelyInvertible`. -/
theorem isProjectivelyInvertible_def {F : Type*} [Semiring F] {k m : ℕ}
    (B : Fin m → Matrix (Fin k) (Fin k) F) :
    IsProjectivelyInvertible B ↔
      ∀ α : Fin m → F, α ≠ 0 → IsUnit (∑ r : Fin m, α r • B r) := by rfl

/-- Over a nontrivial semiring, projective invertibility implies that each `B r` is invertible. -/
theorem IsProjectivelyInvertible.isUnit {F : Type*} [Semiring F] [Nontrivial F] {k m : ℕ}
    {B : Fin m → Matrix (Fin k) (Fin k) F} (hproj : IsProjectivelyInvertible B) (r : Fin m) :
    IsUnit (B r) := by
  let α : Fin m → F := fun s ↦ if s = r then 1 else 0
  have hα : α ≠ 0 := fun h ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa [α] using congrFun h r)
  have hsum : (∑ s : Fin m, α s • B s) = B r :=
    (Finset.sum_eq_single r (fun s _ hs ↦ by simp [α, hs])
      (fun h ↦ absurd (Finset.mem_univ r) h)).trans (by simp [α])
  exact hsum ▸ hproj α hα

/-- Projective invertibility together with `B 0 = 1` implies `IsTypeIIGRC B`. -/
theorem IsProjectivelyInvertible.isTypeIIGRC {F : Type*} [Semiring F] [Nontrivial F] {k m : ℕ}
    {B : Fin m → Matrix (Fin k) (Fin k) F} (hproj : IsProjectivelyInvertible B)
    (h0 : ∀ h : 0 < m, B ⟨0, h⟩ = 1) : IsTypeIIGRC B :=
  (isTypeIIGRC_def B).mpr ⟨h0, hproj.isUnit⟩

/-- Over a field with `1 ≤ k`, projective invertibility implies non-degeneracy
(`IsNonDegenerateTypeIIGRC B`, i.e. `LinearIndependent F B`). -/
theorem IsProjectivelyInvertible.isNonDegenerateTypeIIGRC {F : Type*} [Field F] {k m : ℕ}
    (hk : 1 ≤ k) {B : Fin m → Matrix (Fin k) (Fin k) F} (hproj : IsProjectivelyInvertible B) :
    IsNonDegenerateTypeIIGRC B := by
  rw [isNonDegenerateTypeIIGRC_def, Fintype.linearIndependent_iff]; intro α hsum r
  by_contra hr; have hunit := hproj α (fun h ↦ hr (by rw [h]; rfl))
  rw [hsum] at hunit; have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩; exact not_isUnit_zero hunit

/-- Projective invertibility is preserved under injective reindexing of the block family. -/
theorem IsProjectivelyInvertible.comp {F : Type*} [Semiring F] {k m r : ℕ}
    {B : Fin m → Matrix (Fin k) (Fin k) F} (hproj : IsProjectivelyInvertible B)
    (T : Fin r ↪ Fin m) : IsProjectivelyInvertible (B ∘ T) := by
  classical
  intro α hα; obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hα
  let α' : Fin m → F := fun j ↦ ∑ s ∈ Finset.univ.filter (fun s : Fin r ↦ T s = j), α s
  have hα's₀ : α' (T s₀) = α s₀ := by
    dsimp only [α']; refine Finset.sum_eq_single s₀
      (fun s hmem hs ↦ absurd (T.injective (Finset.mem_filter.mp hmem).2) hs) (fun hnot ↦ ?_)
    exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, rfl⟩)
  have hα'_ne : α' ≠ 0 := fun h0 ↦ hs₀ (by rw [← hα's₀, h0]; rfl)
  have hsum : (∑ j : Fin m, α' j • B j) = ∑ s : Fin r, α s • B (T s) := by
    dsimp only [α']; simp_rw [Finset.sum_smul, Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ by simp
  simpa only [Function.comp_apply, ← hsum] using hproj α' hα'_ne

/-- Every nonempty `r`-block projection `subBlockCode (typeIIGRCCode G B) T` (`1 ≤ r`) of a
Type-II GRC with row-independent `G` has dimension `k`. -/
theorem finrank_subBlockCode_typeIIGRCCode {F : Type*} [Field F] {k m n r : ℕ} (hr : 1 ≤ r)
    {G : Matrix (Fin k) (Fin n) F} (hG : LinearIndependent F G.row)
    {B : Fin m → Matrix (Fin k) (Fin k) F} (hB : IsTypeIIGRC B) (T : Fin r ↪ Fin m) :
    Module.finrank F (subBlockCode (typeIIGRCCode G B) T) = k := by
  let projMap : (Fin (m * n) → F) →ₗ[F] (Fin (r * n) → F) := LinearMap.funLeft F F fun idx ↦
    let p := finProdFinEquiv.symm idx; finProdFinEquiv (T p.1, p.2)
  let φ : (Fin k → F) →ₗ[F] (Fin (r * n) → F) := projMap.comp (typeIIGRCGenMatrix G B).vecMulLinear
  have hrange : LinearMap.range φ = subBlockCode (typeIIGRCCode G B) T := by
    rw [subBlockCode_def, typeIIGRCCode_def, Matrix.generatedBy_def]
    exact LinearMap.range_comp (typeIIGRCGenMatrix G B).vecMulLinear projMap
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun u hu ↦ by
    let s₀ : Fin r := ⟨0, hr⟩
    obtain ⟨U, hU⟩ := ((isTypeIIGRC_def B).mp hB).2 (T s₀)
    have hblk : (u ᵥ* B (T s₀)) ᵥ* G = 0 := funext fun j ↦ by
      have hj := congrFun hu (finProdFinEquiv (s₀, j))
      dsimp only [φ, projMap, LinearMap.comp_apply, LinearMap.funLeft_apply,
        Matrix.vecMulLinear_apply, Pi.zero_apply] at hj
      rw [Equiv.symm_apply_apply] at hj; rw [Matrix.vecMul_vecMul]
      simpa [Matrix.vecMul_apply, dotProduct] using hj
    have huB : u ᵥ* B (T s₀) = 0 :=
      funext (Fintype.linearIndependent_iff.mp hG (u ᵥ* B (T s₀)) (funext fun j ↦ by
        simpa [Matrix.vecMul_apply, dotProduct] using congrFun hblk j))
    calc u = u ᵥ* ((U : Matrix (Fin k) (Fin k) F) * ↑U⁻¹) := by
          rw [Units.mul_inv, Matrix.vecMul_one]
      _ = (u ᵥ* B (T s₀)) ᵥ* ↑U⁻¹ := by rw [hU, Matrix.vecMul_vecMul]
      _ = 0 := by rw [huB, Matrix.zero_vecMul]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- Every nonempty `Finset` sub-block code `subBlockCodeFinset (typeIIGRCCode G B) T`
(`1 ≤ T.card`) of a Type-II GRC with row-independent `G` has dimension `k`. -/
theorem finrank_subBlockCodeFinset_typeIIGRCCode {F : Type*} [Field F] {k m n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : LinearIndependent F G.row)
    {B : Fin m → Matrix (Fin k) (Fin k) F} (hB : IsTypeIIGRC B)
    {T : Finset (Fin m)} (hT : 1 ≤ T.card) :
    Module.finrank F (subBlockCodeFinset (typeIIGRCCode G B) T) = k := by
  rw [subBlockCodeFinset_def]
  exact finrank_subBlockCode_typeIIGRCCode hT hG hB (T.orderEmbOfFin rfl).toEmbedding

/-- **Block-Griesmer SBDH optimality criterion**: if `C : TauCeti.LinearCode F (Fin (m * n))` has
dimension `k ≥ 1`, every nonempty sub-block code `subBlockCodeFinset C T` has dimension `k`, and
for each `1 ≤ r ≤ m` we have `D r ≤ subBlockMinDist C r` and
`n * projSum (Fintype.card F) r < blockGriesmerBound (Fintype.card F) r k (D r + 1)`, then
`subBlockMinDist C r = D r`, every nonempty `subBlockCodeFinset C T` is an optimal block code of
minimum block distance `D T.card`, and `C` is SBDH-optimal (`IsSBDHOptimalTypeII C`). -/
theorem subBlockMinDist_eq_and_isSBDHOptimalTypeII_of_lt_blockGriesmerBound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n : ℕ} (hk : 1 ≤ k)
    (C : TauCeti.LinearCode F (Fin (m * n))) (hdim : Module.finrank F C = k)
    (hsub_dim : ∀ T : Finset (Fin m), 1 ≤ T.card →
      Module.finrank F (subBlockCodeFinset C T) = k)
    (D : ℕ → ℕ) (hD_le : ∀ r : ℕ, 1 ≤ r → r ≤ m → D r ≤ subBlockMinDist C r)
    (hD_strict : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      n * projSum (Fintype.card F) r <
        blockGriesmerBound (Fintype.card F) r k (D r + 1)) :
    (∀ r : ℕ, 1 ≤ r → r ≤ m → subBlockMinDist C r = D r) ∧
      (∀ T : Finset (Fin m), 1 ≤ T.card →
        blockMinDist T.card n (subBlockCodeFinset C T : Set (Fin (T.card * n) → F)) = D T.card ∧
          IsOptimalBlockCode (subBlockCodeFinset C T)) ∧
      IsSBDHOptimalTypeII C := by
  have hno_exceed : ∀ {r : ℕ}, 1 ≤ r → r ≤ m →
      ∀ E : TauCeti.LinearCode F (Fin (r * n)), Module.finrank F E = k →
        blockMinDist r n (E : Set (Fin (r * n) → F)) ≤ D r := fun {r} hr_pos hr_le E hE_dim ↦ by
    by_contra hgt
    have hE_ne : E ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hE_dim; omega
    have hg1 := blockGriesmerBound_mono_dist
      (by omega : D r + 1 ≤ blockMinDist r n (E : Set (Fin (r * n) → F))) (Fintype.card F) r k
    have hg2 := blockGriesmerBound_le_mul_projSum hr_pos hE_ne
    rw [hE_dim] at hg2; have := hD_strict r hr_pos hr_le; omega
  have hT_dist : ∀ T : Finset (Fin m), 1 ≤ T.card →
      blockMinDist T.card n (subBlockCodeFinset C T : Set (Fin (T.card * n) → F)) = D T.card := by
    intro T hT_pos
    have hT_le : T.card ≤ m := (Finset.card_le_univ T).trans_eq (Fintype.card_fin m)
    exact le_antisymm (hno_exceed hT_pos hT_le _ (hsub_dim T hT_pos))
      ((hD_le T.card hT_pos hT_le).trans (subBlockMinDist_le C rfl))
  have hr_eq : ∀ r : ℕ, 1 ≤ r → r ≤ m → subBlockMinDist C r = D r := fun r hr_pos hr_le ↦ by
    obtain ⟨T, _, hTr⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
      (by simpa using hr_le : r ≤ (Finset.univ : Finset (Fin m)).card)
    refine le_antisymm ?_ (hD_le r hr_pos hr_le)
    have h1 := subBlockMinDist_le C hTr; rw [hT_dist T (by omega), hTr] at h1; exact h1
  refine ⟨hr_eq, fun T hT_pos ↦ ⟨hT_dist T hT_pos, ?_⟩, ?_⟩
  · have hT_le : T.card ≤ m := (Finset.card_le_univ T).trans_eq (Fintype.card_fin m)
    rw [isOptimalBlockCode_def, hsub_dim T hT_pos, hT_dist T hT_pos]
    rintro ⟨E, hE_dim, hE_dist⟩; have := hno_exceed hT_pos hT_le E hE_dim; omega
  · rw [isSBDHOptimalTypeII_def]; intro r hr_pos hr_le ⟨G', B', _, _, _, hdim', hdist'⟩
    generalize hk' : Module.finrank F C = k' at G' B' hdim' hdist'
    rw [hdim] at hk'; subst hk'; rw [hr_eq r hr_pos hr_le] at hdist'
    have := hno_exceed hr_pos hr_le (typeIIGRCCode G' B') hdim'; omega

end ProjectiveInvertibility

/-! ### 2. Theorem 6 (SHDH–SBDH Trade-off Bound), Counterexample, and Example 5 -/

section Theorem6AndExample5

private lemma projExpandMap_slice_typeIIGRC {F : Type*} [Field F] {k m n : ℕ}
    (u : Fin k → F) (G : Matrix (Fin k) (Fin n) F) (B : Fin m → Matrix (Fin k) (Fin k) F)
    (p : Projectivization F (Fin m → F)) :
    (fun j : Fin n ↦ projExpandMap F m n (u ᵥ* typeIIGRCGenMatrix G B) (p, j)) =
      (u ᵥ* (∑ r : Fin m, p.rep r • B r)) ᵥ* G := by
  ext j; rw [projExpandMap_apply, Matrix.vecMul_sum]; simp_rw [Matrix.vecMul_smul]
  rw [Matrix.sum_vecMul]
  simp only [Matrix.smul_vecMul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hval : (u ᵥ* typeIIGRCGenMatrix G B) (finProdFinEquiv (r, j)) = ((u ᵥ* B r) ᵥ* G) j := by
    rw [Matrix.vecMul_vecMul]; simp [Matrix.vecMul_apply, dotProduct]
  rw [hval]

private lemma hammingNorm_smul_ne_zero {F : Type*} [Semiring F] [NoZeroDivisors F]
    [DecidableEq F] {ι : Type*} [Fintype ι] {a : F} (ha : a ≠ 0) (v : ι → F) :
    hammingNorm (a • v) = hammingNorm v := by
  rw [hammingNorm, hammingNorm]; congr 1; ext x; simp [ha]

/-- **Theorem 6 — Projective-invertibility SHDH–SBDH trade-off bound (additive form)**
(`\label{Theorem_Type-II_Bound}`, repaired): for any `[(n, m), k, d_m]_q` Type-II GRC
`C = typeIIGRCCode G B` (`1 ≤ m`) with row-independent `G` and projectively invertible `B`,
`subHammingMinDist C m + (projSum q m - m) * subHammingMinDist C 1 ≤ q ^ (m - 1) * d_m`. -/
theorem subHammingMinDist_typeIIGRC_tradeoff
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n : ℕ} (hm : 1 ≤ m)
    {G : Matrix (Fin k) (Fin n) F} (hG : LinearIndependent F G.row)
    {B : Fin m → Matrix (Fin k) (Fin k) F} (hB : IsTypeIIGRC B)
    (hproj : IsProjectivelyInvertible B) :
    let C := typeIIGRCCode G B
    subHammingMinDist C m +
        (projSum (Fintype.card F) m - m) * subHammingMinDist C 1 ≤
      Fintype.card F ^ (m - 1) * blockMinDist m n (C : Set (Fin (m * n) → F)) := by
  classical
  intro C
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hC_sub : (C : Set (Fin (m * n) → F)).Subsingleton := fun x hx y hy ↦ by
      obtain ⟨u, rfl⟩ := mem_typeIIGRCCode.mp hx; obtain ⟨v, rfl⟩ := mem_typeIIGRCCode.mp hy
      rw [Subsingleton.elim u v]
    have hG_sub : (G.generatedBy : Set (Fin n → F)).Subsingleton := fun x hx y hy ↦ by
      obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
      obtain ⟨v, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
      rw [Subsingleton.elim u v]
    rw [subHammingMinDist_self, Set.hammingMinDist_eq_zero_of_subsingleton hC_sub,
      subHammingMinDist_one_typeIIGRC hm G hB, Set.hammingMinDist_eq_zero_of_subsingleton hG_sub]
    simp
  · have hdim : Module.finrank F C = k := finrank_typeIIGRCCode hm hG hB
    have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
    obtain ⟨w, hwC, hw0, hw_wt⟩ := exists_blockWeight_eq_blockMinDist hC_ne
    obtain ⟨u, rfl⟩ := mem_typeIIGRCCode.mp hwC
    have hu0 : u ≠ 0 := fun h0 ↦ hw0 (by simp [h0])
    let _ : Fintype (Projectivization F (Fin m → F)) := Fintype.ofFinite _
    have hexpand : hammingNorm (projExpandMap F m n (u ᵥ* typeIIGRCGenMatrix G B)) =
        Fintype.card F ^ (m - 1) * blockMinDist m n (C : Set (Fin (m * n) → F)) := by
      rw [hammingNorm_projExpandMap, hw_wt]
    have hsum_proj : hammingNorm (projExpandMap F m n (u ᵥ* typeIIGRCGenMatrix G B)) =
        ∑ p : Projectivization F (Fin m → F), hammingNorm
          (fun j : Fin n ↦ projExpandMap F m n (u ᵥ* typeIIGRCGenMatrix G B) (p, j)) := by
      rw [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hammingNorm, Finset.card_filter]
    let stdVec : Fin m → Fin m → F := fun r s ↦ if s = r then 1 else 0
    have hstd_ne : ∀ r : Fin m, stdVec r ≠ 0 :=
      fun r h0 ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa [stdVec] using congrFun h0 r)
    let stdProj : Fin m → Projectivization F (Fin m → F) :=
      fun r ↦ Projectivization.mk F (stdVec r) (hstd_ne r)
    have hstd_inj : Function.Injective stdProj := fun r₁ r₂ heq ↦ by
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp heq
      by_contra hne; have hr₁ := congrFun ha r₁; simp [stdVec, hne] at hr₁
    let S_std : Finset (Projectivization F (Fin m → F)) := Finset.univ.image stdProj
    let S_rem : Finset (Projectivization F (Fin m → F)) := Finset.univ \ S_std
    have hcard_rem : S_rem.card = projSum (Fintype.card F) m - m := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_eq_nat_card,
        Projectivization.card_of_finrank F (Fin m → F) (Module.finrank_fin_fun (R := F) (n := m)),
        Nat.card_eq_fintype_card, projSum_def, Finset.card_image_of_injective _ hstd_inj,
        Finset.card_univ, Fintype.card_fin]
    have hstd_sum : (∑ p ∈ S_std, hammingNorm
          (fun j : Fin n ↦ projExpandMap F m n (u ᵥ* typeIIGRCGenMatrix G B) (p, j))) =
        hammingNorm (u ᵥ* typeIIGRCGenMatrix G B) := by
      rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ hstd_inj h)]
      have hterm : ∀ r : Fin m, hammingNorm (fun j : Fin n ↦
            projExpandMap F m n (u ᵥ* typeIIGRCGenMatrix G B) (stdProj r, j)) =
          hammingNorm ((u ᵥ* B r) ᵥ* G) := fun r ↦ by
        rw [projExpandMap_slice_typeIIGRC]
        obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (stdVec r) (hstd_ne r)
        have hrep : (stdProj r).rep = (a : F) • stdVec r := by
          simpa [stdProj, Units.smul_def] using ha.symm
        have hBsum : (∑ s : Fin m, (stdProj r).rep s • B s) = (a : F) • B r := by
          rw [hrep]
          exact (Finset.sum_eq_single r (fun s _ hs ↦ by simp [stdVec, hs])
            (fun h ↦ absurd (Finset.mem_univ r) h)).trans (by simp [stdVec])
        rw [hBsum, Matrix.vecMul_smul, Matrix.smul_vecMul, hammingNorm_smul_ne_zero a.ne_zero]
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r, hammingNorm, Finset.card_filter,
        ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hammingNorm, Finset.card_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : (u ᵥ* typeIIGRCGenMatrix G B) (finProdFinEquiv (r, j)) = ((u ᵥ* B r) ᵥ* G) j := by
        rw [Matrix.vecMul_vecMul]; simp [Matrix.vecMul_apply, dotProduct]
      rw [heq]
    have hstd_ge : subHammingMinDist C m ≤ ∑ p ∈ S_std, hammingNorm
          (fun j : Fin n ↦ projExpandMap F m n (u ᵥ* typeIIGRCGenMatrix G B) (p, j)) := by
      rw [hstd_sum, subHammingMinDist_self]
      exact Set.hammingMinDist_le_hammingNorm C.zero_mem hwC hw0
    have hrem_ge : (projSum (Fintype.card F) m - m) * subHammingMinDist C 1 ≤
        ∑ p ∈ S_rem, hammingNorm
          (fun j : Fin n ↦ projExpandMap F m n (u ᵥ* typeIIGRCGenMatrix G B) (p, j)) := by
      rw [← hcard_rem, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [projExpandMap_slice_typeIIGRC, subHammingMinDist_one_typeIIGRC hm G hB]
      obtain ⟨U, hU⟩ := hproj p.rep p.rep_ne_zero
      have huM : u ᵥ* (∑ r : Fin m, p.rep r • B r) ≠ 0 := fun h0 ↦ hu0 <| by
        calc u = u ᵥ* ((U : Matrix (Fin k) (Fin k) F) * ↑U⁻¹) := by
              rw [Units.mul_inv, Matrix.vecMul_one]
          _ = (u ᵥ* (∑ r : Fin m, p.rep r • B r)) ᵥ* ↑U⁻¹ := by rw [hU, Matrix.vecMul_vecMul]
          _ = 0 := by rw [h0, Matrix.zero_vecMul]
      have hcw_ne : (u ᵥ* (∑ r : Fin m, p.rep r • B r)) ᵥ* G ≠ 0 := fun h0 ↦
        huM (funext (Fintype.linearIndependent_iff.mp hG _ (funext fun j ↦ by
          simpa [Matrix.vecMul_apply, dotProduct] using congrFun h0 j)))
      exact Set.hammingMinDist_le_hammingNorm G.generatedBy.zero_mem
        (Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩) hcw_ne
    have hpart := (Finset.sum_sdiff (Finset.subset_univ S_std) (f := fun p ↦
      hammingNorm (fun j : Fin n ↦ projExpandMap F m n (u ᵥ* typeIIGRCGenMatrix G B) (p, j)))).symm
    rw [← hexpand, hsum_proj, hpart]
    exact (add_comm _ _).trans_le (Nat.add_le_add hrem_ge hstd_ge)

/-- **Theorem 6 — Projective-invertibility SHDH–SBDH trade-off bound (subtracted form)**
(`\label{Theorem_Type-II_Bound}`, Equation (1455), repaired):
`subHammingMinDist C m ≤ q ^ (m - 1) * d_m - (projSum q m - m) * subHammingMinDist C 1`. -/
theorem subHammingMinDist_typeIIGRC_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n : ℕ} (hm : 1 ≤ m)
    {G : Matrix (Fin k) (Fin n) F} (hG : LinearIndependent F G.row)
    {B : Fin m → Matrix (Fin k) (Fin k) F} (hB : IsTypeIIGRC B)
    (hproj : IsProjectivelyInvertible B) :
    let C := typeIIGRCCode G B
    subHammingMinDist C m ≤
      Fintype.card F ^ (m - 1) * blockMinDist m n (C : Set (Fin (m * n) → F)) -
        (projSum (Fintype.card F) m - m) * subHammingMinDist C 1 :=
  Nat.le_sub_of_add_le (subHammingMinDist_typeIIGRC_tradeoff hm hG hB hproj)

private lemma zmod2_eq_ite_beq_b (x : ZMod 2) : x = if (x == 1) then 1 else 0 := by
  fin_cases x <;> rfl

private lemma zmod2_beq_one_eq_false_iff_b (x : ZMod 2) : (x == 1) = false ↔ x = 0 := by
  revert x; decide

private lemma forall_fin2_ne_zero_zmod2_b {P : (Fin 2 → ZMod 2) → Prop}
    (h : ∀ b₀ b₁ : Bool, (b₀ || b₁) = true →
      P (fun i ↦ if i.1 = 0 then (if b₀ then 1 else 0) else (if b₁ then 1 else 0))) :
    ∀ u : Fin 2 → ZMod 2, u ≠ 0 → P u := by
  intro u hu
  have heq : u = fun i ↦
      if i.1 = 0 then (if u 0 == 1 then 1 else 0) else (if u 1 == 1 then 1 else 0) := by
    ext i; fin_cases i
    · exact zmod2_eq_ite_beq_b (u 0)
    · exact zmod2_eq_ite_beq_b (u 1)
  rw [heq]; refine h (u 0 == 1) (u 1 == 1) ?_
  by_contra hfalse; simp only [Bool.not_eq_true, Bool.or_eq_false_iff,
    zmod2_beq_one_eq_false_iff_b] at hfalse
  exact hu (by ext i; fin_cases i <;> simp [hfalse.1, hfalse.2])

private lemma hammingMinDist_generatedBy_eq_b {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (d : ℕ) {i₀ : Fin k} (h0 : G.row i₀ ≠ 0)
    (hd1 : hammingNorm (G.row i₀) = d)
    (hd2 : ∀ u : Fin k → ZMod 2, u ≠ 0 → d ≤ hammingNorm (u ᵥ* G)) :
    (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist = d := by
  have hne : G.generatedBy.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have hm : G.row i₀ ∈ G.generatedBy := Matrix.row_mem_generatedBy G i₀
    rw [← Submodule.mem_toAddSubgroup, hbot, AddSubgroup.mem_bot] at hm; exact h0 hm
  refine le_antisymm ((Set.hammingMinDist_le_hammingNorm G.generatedBy.zero_mem
    (Matrix.row_mem_generatedBy G i₀) h0).trans_eq hd1)
    ((Set.le_hammingMinDist_iff_hammingNorm hne).mpr fun x hx hx0 ↦ ?_)
  obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hx : x ∈ G.generatedBy)
  exact hd2 u (fun h ↦ hx0 (by simp [h]))

private lemma blockMinDist_generatedBy_eq_b {k m n : ℕ}
    (M : Matrix (Fin k) (Fin (m * n)) (ZMod 2)) (d : ℕ) (hne : M.generatedBy ≠ ⊥)
    {i₀ : Fin k} (h0 : M.row i₀ ≠ 0) (hd1 : blockWeight m n (M.row i₀) = d)
    (hd2 : ∀ u : Fin k → ZMod 2, u ≠ 0 → d ≤ blockWeight m n (u ᵥ* M)) :
    blockMinDist m n (M.generatedBy : Set (Fin (m * n) → ZMod 2)) = d := by
  refine le_antisymm (((le_blockMinDist_iff_blockWeight hne).mp le_rfl _
    (Matrix.row_mem_generatedBy M i₀) h0).trans_eq hd1)
    ((le_blockMinDist_iff_blockWeight hne).mpr fun w hw hw0 ↦ ?_)
  obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hw
  exact hd2 u (fun h ↦ hw0 (by simp [h]))

/-- **Statement discrepancy counterexample to bare Theorem 6**:
a full-length, non-degenerate `[(3, 2), 2, 2]_2` Type-II GRC over `ZMod 2` satisfying
`LinearIndependent (ZMod 2) G.row`, `IsFullLength (G.generatedBy : Set _)`, `IsTypeIIGRC B`, and
`IsNonDegenerateTypeIIGRC B` for which `B 0 + B 1` is singular (`¬ IsProjectivelyInvertible B`),
yielding `d_1 = 2`, `d_2 = 2`, and
`\underline{d}_2 = 4 > 2 = 2^(2 - 1) * 2 - (projSum 2 2 - 2) * 2`. -/
theorem counterexample_theorem6_singular_combination :
    ∃ (G : Matrix (Fin 2) (Fin 3) (ZMod 2)) (B : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2)),
      LinearIndependent (ZMod 2) G.row ∧ IsFullLength (G.generatedBy : Set (Fin 3 → ZMod 2)) ∧
        IsTypeIIGRC B ∧ IsNonDegenerateTypeIIGRC B ∧ ¬ IsProjectivelyInvertible B ∧
        Module.finrank (ZMod 2) (typeIIGRCCode G B) = 2 ∧
        subHammingMinDist (typeIIGRCCode G B) 1 = 2 ∧
        blockMinDist 2 3 (typeIIGRCCode G B : Set (Fin (2 * 3) → ZMod 2)) = 2 ∧
        subHammingMinDist (typeIIGRCCode G B) 2 = 4 ∧
        Fintype.card (ZMod 2) ^ (2 - 1) *
            blockMinDist 2 3 (typeIIGRCCode G B : Set (Fin (2 * 3) → ZMod 2)) -
          (projSum (Fintype.card (ZMod 2)) 2 - 2) *
            subHammingMinDist (typeIIGRCCode G B) 1 <
          subHammingMinDist (typeIIGRCCode G B) 2 := by
  let G : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | 1, 2 => 1 | _, _ => 0
  let B₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | _, _ => 0
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2) := fun r ↦ if r.1 = 0 then 1 else B₁
  have hG_li : LinearIndependent (ZMod 2) G.row := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have h0 : g 0 = 0 := by simpa [G, Fin.sum_univ_two] using congrFun hg 0
    have h1 : g 1 = 0 := by simpa [G, Fin.sum_univ_two] using congrFun hg 2
    intro i; fin_cases i <;> assumption
  have hfull : IsFullLength (G.generatedBy : Set (Fin 3 → ZMod 2)) :=
    (isFullLength_iff _).mpr fun j ↦ by
      fin_cases j
      · exact ⟨G.row 0, Matrix.row_mem_generatedBy G 0, by decide⟩
      · exact ⟨G.row 0, Matrix.row_mem_generatedBy G 0, by decide⟩
      · exact ⟨G.row 1, Matrix.row_mem_generatedBy G 1, by decide⟩
  have hB₁_sq : B₁ * B₁ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have htype : IsTypeIIGRC B := (isTypeIIGRC_def B).mpr ⟨fun _ ↦ rfl, fun r ↦ by
    fin_cases r
    · exact isUnit_one
    · exact ⟨⟨B₁, B₁, hB₁_sq, hB₁_sq⟩, rfl⟩⟩
  have hnd : IsNonDegenerateTypeIIGRC B := by
    rw [isNonDegenerateTypeIIGRC_def, Fintype.linearIndependent_iff]; intro g hg
    have h01 : g 1 = 0 := by simpa [B, B₁, Fin.sum_univ_two] using congrFun (congrFun hg 0) 1
    have h00 : g 0 = 0 := by
      simpa [B, B₁, Fin.sum_univ_two, h01] using congrFun (congrFun hg 0) 0
    intro i; fin_cases i <;> assumption
  have hnot_proj : ¬ IsProjectivelyInvertible B := fun hproj ↦ by
    obtain ⟨U, hU⟩ := hproj (fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h 0))
    let v : Fin 2 → ZMod 2 := fun i ↦ if i.1 = 0 then 0 else 1
    have hrow1 : v ᵥ* (∑ r : Fin 2, (1 : ZMod 2) • B r) = 0 := by ext j; fin_cases j <;> decide
    have hmul : v = 0 := by
      calc v = v ᵥ* ((U : Matrix (Fin 2) (Fin 2) (ZMod 2)) * ↑U⁻¹) := by
            rw [Units.mul_inv, Matrix.vecMul_one]
        _ = (v ᵥ* (∑ r : Fin 2, (1 : ZMod 2) • B r)) ᵥ* ↑U⁻¹ := by rw [hU, Matrix.vecMul_vecMul]
        _ = 0 := by rw [hrow1, Matrix.zero_vecMul]
    exact one_ne_zero (congrFun hmul 1)
  have hdim : Module.finrank (ZMod 2) (typeIIGRCCode G B) = 2 :=
    finrank_typeIIGRCCode (by decide : 0 < 2) hG_li htype
  have hd1 : subHammingMinDist (typeIIGRCCode G B) 1 = 2 := by
    rw [subHammingMinDist_one_typeIIGRC (by decide : 1 ≤ 2) G htype]
    exact hammingMinDist_generatedBy_eq_b G 2 (i₀ := 0) (fun h ↦ absurd (congrFun h 0) (by decide))
      (by decide) (forall_fin2_ne_zero_zmod2_b fun b₀ b₁ _ ↦ by
        cases b₀ <;> cases b₁ <;> first | contradiction | decide)
  have hd2_blk : blockMinDist 2 3 (typeIIGRCCode G B : Set (Fin (2 * 3) → ZMod 2)) = 2 := by
    rw [typeIIGRCCode_def]
    have hne0 : (typeIIGRCGenMatrix G B).generatedBy ≠ ⊥ := fun hbot ↦ by
      rw [← typeIIGRCCode_def] at hbot; rw [hbot, finrank_bot] at hdim; omega
    exact blockMinDist_generatedBy_eq_b (typeIIGRCGenMatrix G B) 2 hne0 (i₀ := 1)
      (fun h ↦ absurd (congrFun h 1) (by decide)) (by decide)
      (forall_fin2_ne_zero_zmod2_b fun b₀ b₁ _ ↦ by
        cases b₀ <;> cases b₁ <;> first | contradiction | decide)
  have hd2_ham : subHammingMinDist (typeIIGRCCode G B) 2 = 4 := by
    rw [subHammingMinDist_self, typeIIGRCCode_def]
    exact hammingMinDist_generatedBy_eq_b (typeIIGRCGenMatrix G B) 4 (i₀ := 0)
      (fun h ↦ absurd (congrFun h 0) (by decide)) (by decide)
      (forall_fin2_ne_zero_zmod2_b fun b₀ b₁ _ ↦ by
        cases b₀ <;> cases b₁ <;> first | contradiction | decide)
  refine ⟨G, B, hG_li, hfull, htype, hnd, hnot_proj, hdim, hd1, hd2_blk, hd2_ham, ?_⟩
  rw [hd1, hd2_blk, hd2_ham, ZMod.card]
  have hp : projSum 2 2 = 3 := by decide
  rw [hp]; decide

/-- Generator matrix `G` of the `[15, 6, 6]_2` base cyclic code with generator polynomial
`g = X^9 + X^7 + X^6 + X^3 + X^2 + 1` in Example 5 (`\label{Theorem_Type-II_Bound}`, lines
1480–1489). -/
def example5_G : Matrix (Fin 6) (Fin 15) (ZMod 2) :=
  Matrix.of fun i j ↦
    if i.1 ≤ j.1 ∧ (j.1 - i.1 = 0 ∨ j.1 - i.1 = 2 ∨ j.1 - i.1 = 3 ∨
        j.1 - i.1 = 6 ∨ j.1 - i.1 = 7 ∨ j.1 - i.1 = 9) then 1 else 0

/-- Entrywise expansion of `example5_G`. -/
theorem example5_G_apply (i : Fin 6) (j : Fin 15) :
    example5_G i j =
      if i.1 ≤ j.1 ∧ (j.1 - i.1 = 0 ∨ j.1 - i.1 = 2 ∨ j.1 - i.1 = 3 ∨
          j.1 - i.1 = 6 ∨ j.1 - i.1 = 7 ∨ j.1 - i.1 = 9) then 1 else 0 := by rfl

/-- Companion transition matrix `B₁ ∈ GL_6(𝔽_2)` representing multiplication by `f = X^3 + X^2 + 1`
modulo `h = X^6 + X^4 + X^3 + X^2 + 1` in Example 5 (lines 1480–1489). -/
def example5_B₁ : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 | 0, 2 | 0, 3 => 1
    | 1, 1 | 1, 3 | 1, 4 => 1
    | 2, 2 | 2, 4 | 2, 5 => 1
    | 3, 0 | 3, 2 | 3, 4 | 3, 5 => 1
    | 4, 0 | 4, 1 | 4, 2 | 4, 4 | 4, 5 => 1
    | 5, 0 | 5, 1 | 5, 4 | 5, 5 => 1
    | _, _ => 0

/-- Entrywise expansion of `example5_B₁`. -/
theorem example5_B₁_apply (i j : Fin 6) :
    example5_B₁ i j =
      match i.1, j.1 with
      | 0, 0 | 0, 2 | 0, 3 => 1
      | 1, 1 | 1, 3 | 1, 4 => 1
      | 2, 2 | 2, 4 | 2, 5 => 1
      | 3, 0 | 3, 2 | 3, 4 | 3, 5 => 1
      | 4, 0 | 4, 1 | 4, 2 | 4, 4 | 4, 5 => 1
      | 5, 0 | 5, 1 | 5, 4 | 5, 5 => 1
      | _, _ => 0 := by rfl

/-- $2$-block Type-II GRC transition family `(I_6, B₁)` for Example 5 (lines 1480–1489). -/
def example5_B : Fin 2 → Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  fun s ↦ if s.1 = 0 then 1 else example5_B₁

/-- Blockwise expansion of `example5_B`. -/
theorem example5_B_apply (s : Fin 2) :
    example5_B s = if s.1 = 0 then 1 else example5_B₁ := by rfl

private def pop15_ex5 (x : ℕ) : ℕ :=
  ∑ j : Fin 15, if x.testBit j.1 then 1 else 0

private lemma pop15_ex5_eq (x : ℕ) :
    pop15_ex5 x = (Finset.univ.filter fun j : Fin 15 ↦ x.testBit j.1).card := by
  rw [Finset.card_filter]; rfl

private lemma zmod2_add_ite_xor (a b : Bool) :
    (if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) = if xor a b then 1 else 0 := by
  cases a <;> cases b <;> rfl

private def ex5GMask (i : Fin 6) : ℕ :=
  match i.1 with | 0 => 717 | 1 => 1434 | 2 => 2868 | 3 => 5736 | 4 => 11472 | _ => 22944

private def ex5BGMask (i : Fin 6) : ℕ :=
  match i.1 with | 0 => 8081 | 1 => 16162 | 2 => 32324 | 3 => 31881 | 4 => 30995 | _ => 29223

private def ex5Combo (m : Fin 6 → ℕ) (u : ℕ) : ℕ :=
  (if u.testBit 0 then m 0 else 0) ^^^ (if u.testBit 1 then m 1 else 0) ^^^
  (if u.testBit 2 then m 2 else 0) ^^^ (if u.testBit 3 then m 3 else 0) ^^^
  (if u.testBit 4 then m 4 else 0) ^^^ (if u.testBit 5 then m 5 else 0)

private lemma ex5_entry_eq_mask (M : Matrix (Fin 6) (Fin 15) (ZMod 2)) (m : Fin 6 → ℕ)
    (hm : ∀ i j, M i j = if (m i).testBit j.1 then 1 else 0)
    (u : ℕ) (j : Fin 15) :
    ((fun i : Fin 6 ↦ if u.testBit i.1 then (1 : ZMod 2) else 0) ᵥ* M) j =
      if (ex5Combo m u).testBit j.1 then 1 else 0 := by
  rw [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_six]
  have hterm : ∀ i : Fin 6,
      (if u.testBit i.1 then (1 : ZMod 2) else 0) * M.col j i =
        if u.testBit i.1 && (m i).testBit j.1 then 1 else 0 := fun i ↦ by
    rw [Matrix.col_apply, hm]; cases u.testBit i.1 <;> cases (m i).testBit j.1 <;> rfl
  have hite : ∀ (b : Bool) (n : ℕ),
      (if b then n else 0).testBit j.1 = (b && n.testBit j.1) := fun b n ↦ by
    cases b <;> simp
  simp_rw [hterm, zmod2_add_ite_xor]
  congr 1; simp only [ex5Combo, Nat.testBit_xor, hite]; rfl

private lemma forall_fin6_ne_zero_zmod2_ex5 {P : (Fin 6 → ZMod 2) → Prop}
    (h : ∀ k : Fin 64, k.1 ≠ 0 → P (fun i : Fin 6 ↦ if k.1.testBit i.1 then 1 else 0)) :
    ∀ u : Fin 6 → ZMod 2, u ≠ 0 → P u := fun u hu ↦ by
  have hb : ∀ r : Fin 6, u r = if u r == 1 then 1 else 0 := fun r ↦ zmod2_eq_ite_beq_b (u r)
  let f : Bool → Bool → Bool → Bool → Bool → Bool → ℕ := fun b₀ b₁ b₂ b₃ b₄ b₅ ↦
    (if b₀ then 1 else 0) + (if b₁ then 2 else 0) + (if b₂ then 4 else 0) +
    (if b₃ then 8 else 0) + (if b₄ then 16 else 0) + (if b₅ then 32 else 0)
  have hlt : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool, f b₀ b₁ b₂ b₃ b₄ b₅ < 64 := by decide
  have hne : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool, (b₀ || b₁ || b₂ || b₃ || b₄ || b₅) = true →
      f b₀ b₁ b₂ b₃ b₄ b₅ ≠ 0 := by decide
  have heq : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool, ∀ i : Fin 6,
      (f b₀ b₁ b₂ b₃ b₄ b₅).testBit i.1 =
        match i.1 with
        | 0 => b₀ | 1 => b₁ | 2 => b₂ | 3 => b₃ | 4 => b₄ | _ => b₅ := by decide
  have hbool : ((u 0 == 1) || (u 1 == 1) || (u 2 == 1) || (u 3 == 1) || (u 4 == 1) ||
      (u 5 == 1)) = true := by
    by_contra hf
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, zmod2_beq_one_eq_false_iff_b] at hf
    exact hu (by ext i; fin_cases i <;>
      simp [hf.1.1.1.1.1, hf.1.1.1.1.2, hf.1.1.1.2, hf.1.1.2, hf.1.2, hf.2])
  let kVal := f (u 0 == 1) (u 1 == 1) (u 2 == 1) (u 3 == 1) (u 4 == 1) (u 5 == 1)
  have hu_eq : u = fun i : Fin 6 ↦ if kVal.testBit i.1 then 1 else 0 := by
    ext i; rw [heq _ _ _ _ _ _ i]; fin_cases i <;> exact hb _
  rw [hu_eq]
  exact h ⟨kVal, hlt _ _ _ _ _ _⟩ (hne _ _ _ _ _ _ hbool)

private lemma hammingNorm_eq_pop15_ex5 {v : Fin 15 → ZMod 2} {mask : ℕ}
    (hv : ∀ j : Fin 15, v j = if mask.testBit j.1 then 1 else 0) :
    hammingNorm v = pop15_ex5 mask := by
  rw [hammingNorm, pop15_ex5_eq]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv j]
  cases mask.testBit j.1 <;> decide

private lemma blockWeight_eq_pop15_ex5 {w : Fin (2 * 15) → ZMod 2} {m₀ m₁ : ℕ}
    (h0 : ∀ j : Fin 15, w (finProdFinEquiv (0, j)) = if m₀.testBit j.1 then 1 else 0)
    (h1 : ∀ j : Fin 15, w (finProdFinEquiv (1, j)) = if m₁.testBit j.1 then 1 else 0) :
    blockWeight 2 15 w = pop15_ex5 (m₀ ||| m₁) := by
  rw [blockWeight_def, pop15_ex5_eq]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.exists_fin_two, Fin.isValue,
    h0 j, h1 j, Nat.testBit_or, Bool.or_eq_true]
  cases m₀.testBit j.1 <;> cases m₁.testBit j.1 <;> decide

private lemma hammingNorm2_eq_pop15_ex5 {w : Fin (2 * 15) → ZMod 2} {m₀ m₁ : ℕ}
    (h0 : ∀ j : Fin 15, w (finProdFinEquiv (0, j)) = if m₀.testBit j.1 then 1 else 0)
    (h1 : ∀ j : Fin 15, w (finProdFinEquiv (1, j)) = if m₁.testBit j.1 then 1 else 0) :
    hammingNorm w = pop15_ex5 m₀ + pop15_ex5 m₁ := by
  have hn0 := hammingNorm_eq_pop15_ex5 h0
  have hn1 := hammingNorm_eq_pop15_ex5 h1
  rw [hammingNorm, Finset.card_filter, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_two, ← hn0, ← hn1, hammingNorm, hammingNorm, Finset.card_filter,
    Finset.card_filter]

private lemma ex5_vec_wt
    (hG_mask : ∀ (i : Fin 6) (j : Fin 15),
      example5_G i j = if (ex5GMask i).testBit j.1 then 1 else 0)
    (hBG_mask : ∀ (i : Fin 6) (j : Fin 15),
      (example5_B₁ * example5_G) i j = if (ex5BGMask i).testBit j.1 then 1 else 0)
    (k : Fin 64) :
    let u : Fin 6 → ZMod 2 := fun i ↦ if k.1.testBit i.1 then 1 else 0
    hammingNorm (u ᵥ* example5_G) = pop15_ex5 (ex5Combo ex5GMask k.1) ∧
    blockWeight 2 15 (u ᵥ* typeIIGRCGenMatrix example5_G example5_B) =
      pop15_ex5 (ex5Combo ex5GMask k.1 ||| ex5Combo ex5BGMask k.1) ∧
    hammingNorm (u ᵥ* typeIIGRCGenMatrix example5_G example5_B) =
      pop15_ex5 (ex5Combo ex5GMask k.1) + pop15_ex5 (ex5Combo ex5BGMask k.1) := by
  intro u
  have h0_eq := ex5_entry_eq_mask example5_G ex5GMask hG_mask k.1
  have h1_eq := ex5_entry_eq_mask (example5_B₁ * example5_G) ex5BGMask hBG_mask k.1
  have hrow0 : ∀ j : Fin 15,
      (u ᵥ* typeIIGRCGenMatrix example5_G example5_B) (finProdFinEquiv (0, j)) =
        if (ex5Combo ex5GMask k.1).testBit j.1 then 1 else 0 := fun j ↦ by
    rw [← h0_eq j, Matrix.vecMul_apply, dotProduct, Matrix.vecMul_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.col_apply, Matrix.col_apply, typeIIGRCGenMatrix_apply, example5_B]
    simp [u]
  have hrow1 : ∀ j : Fin 15,
      (u ᵥ* typeIIGRCGenMatrix example5_G example5_B) (finProdFinEquiv (1, j)) =
        if (ex5Combo ex5BGMask k.1).testBit j.1 then 1 else 0 := fun j ↦ by
    rw [← h1_eq j, Matrix.vecMul_apply, dotProduct, Matrix.vecMul_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.col_apply, Matrix.col_apply, typeIIGRCGenMatrix_apply, example5_B]
    simp [u]
  exact ⟨hammingNorm_eq_pop15_ex5 h0_eq,
    blockWeight_eq_pop15_ex5 hrow0 hrow1,
    hammingNorm2_eq_pop15_ex5 hrow0 hrow1⟩

/-- **Example 5 — $[(15, 2), 6, 11]_2$ Type-II GRC trade-off and optimality** (lines 1480–1489):
for `g = X^9 + X^7 + X^6 + X^3 + X^2 + 1`, `h = X^6 + X^4 + X^3 + X^2 + 1`, and
`f = X^3 + X^2 + 1` over `ZMod 2`:
* `g * h = X^15 - 1`, `IsCoprime f h`, `IsCoprime (1 + f) h`;
* `C₅ := typeIIGRCCode example5_G example5_B` is a `[30, 6, 12]_2` Type-II GRC satisfying
  `LinearIndependent (ZMod 2) example5_G.row`, `IsTypeIIGRC example5_B`,
  `IsProjectivelyInvertible example5_B`, `Module.finrank (ZMod 2) C₅ = 6`,
  `subBlockMinDist C₅ 1 = 6`, `subHammingMinDist C₅ 1 = 6`,
  `subBlockMinDist C₅ 2 = 11`, `subHammingMinDist C₅ 2 = 12`, and `IsOptimalBlockCode C₅`;
* Theorem 6 bounds `subHammingMinDist C 2` for any projectively invertible `[(15, 2), 6, 11]_2`
  Type-II GRC with `d_1 = 6` by `2^(2 - 1) * 11 - (projSum 2 2 - 2) * 6 = 16`. -/
theorem example5_typeII_tradeoff_check :
    let g : (ZMod 2)[X] := X ^ 9 + X ^ 7 + X ^ 6 + X ^ 3 + X ^ 2 + 1
    let h : (ZMod 2)[X] := X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + 1
    let f : (ZMod 2)[X] := X ^ 3 + X ^ 2 + 1
    let C₅ := typeIIGRCCode example5_G example5_B
    g * h = X ^ 15 - 1 ∧ IsCoprime f h ∧ IsCoprime (1 + f) h ∧
      LinearIndependent (ZMod 2) example5_G.row ∧
      IsTypeIIGRC example5_B ∧ IsProjectivelyInvertible example5_B ∧
      Module.finrank (ZMod 2) C₅ = 6 ∧
      subBlockMinDist C₅ 1 = 6 ∧ subHammingMinDist C₅ 1 = 6 ∧
      subBlockMinDist C₅ 2 = 11 ∧ subHammingMinDist C₅ 2 = 12 ∧
      IsOptimalBlockCode C₅ ∧
      (∀ C : TauCeti.LinearCode (ZMod 2) (Fin (2 * 15)),
        Module.finrank (ZMod 2) C = 6 →
        blockMinDist 2 15 (C : Set (Fin (2 * 15) → ZMod 2)) = 11 → IsOptimalBlockCode C) ∧
      (∀ (G : Matrix (Fin 6) (Fin 15) (ZMod 2)) (B : Fin 2 → Matrix (Fin 6) (Fin 6) (ZMod 2)),
        LinearIndependent (ZMod 2) G.row → IsTypeIIGRC B → IsProjectivelyInvertible B →
        subHammingMinDist (typeIIGRCCode G B) 1 = 6 →
        blockMinDist 2 15 (typeIIGRCCode G B : Set (Fin (2 * 15) → ZMod 2)) = 11 →
        subHammingMinDist (typeIIGRCCode G B) 2 ≤ 16) ∧
      2 ^ (2 - 1) * 11 - (projSum 2 2 - 2) * 6 = 16 := by
  intro g h f C₅
  have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  have hgh : g * h = X ^ 15 - 1 := by
    dsimp only [g, h]
    calc (X ^ 9 + X ^ 7 + X ^ 6 + X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) *
            (X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + 1)
        = (X ^ 15 - 1) + 2 * (X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + 2 * X ^ 9 + X ^ 8 + X ^ 7 +
            2 * X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1) := by ring
      _ = X ^ 15 - 1 := by rw [htwo, zero_mul, add_zero]
  have hbezout : (1 + f) * f + 1 * h = 1 := by
    dsimp only [f, h]
    calc (1 + (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X])) * (X ^ 3 + X ^ 2 + 1) +
            1 * (X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + 1)
        = 1 + 2 * (X ^ 6 + X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 1) := by ring
      _ = 1 := by rw [htwo, zero_mul, add_zero]
  have hG_li : LinearIndependent (ZMod 2) example5_G.row := Fintype.linearIndependent_iff.mpr
    fun u hu ↦ by
      have h0 : u 0 = 0 := by simpa [example5_G, Fin.sum_univ_six] using congrFun hu 0
      have h1 : u 1 = 0 := by simpa [example5_G, Fin.sum_univ_six, h0] using congrFun hu 1
      have h2 : u 2 = 0 := by simpa [example5_G, Fin.sum_univ_six, h0, h1] using congrFun hu 2
      have h3 : u 3 = 0 := by
        simpa [example5_G, Fin.sum_univ_six, h0, h1, h2] using congrFun hu 3
      have h4 : u 4 = 0 := by
        simpa [example5_G, Fin.sum_univ_six, h0, h1, h2, h3] using congrFun hu 4
      have h5 : u 5 = 0 := by
        simpa [example5_G, Fin.sum_univ_six, h0, h1, h2, h3, h4] using congrFun hu 5
      intro i; fin_cases i <;> assumption
  have hB1_inv1 : example5_B₁ * (1 + example5_B₁) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hB1_inv2 : (1 + example5_B₁) * example5_B₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hB₁_unit : IsUnit example5_B₁ := ⟨⟨example5_B₁, 1 + example5_B₁, hB1_inv1, hB1_inv2⟩, rfl⟩
  have hB₁1_unit : IsUnit (1 + example5_B₁) :=
    ⟨⟨1 + example5_B₁, example5_B₁, hB1_inv2, hB1_inv1⟩, rfl⟩
  have hB_type : IsTypeIIGRC example5_B := (isTypeIIGRC_def example5_B).mpr
    ⟨fun _ ↦ rfl, fun r ↦ by fin_cases r <;> [exact isUnit_one; exact hB₁_unit]⟩
  have hB_proj : IsProjectivelyInvertible example5_B := fun α hα ↦ by
    refine forall_fin2_ne_zero_zmod2_b
      (P := fun β ↦ IsUnit (∑ r : Fin 2, β r • example5_B r)) (fun b₀ b₁ hb ↦ ?_) α hα
    cases b₀ <;> cases b₁
    · exact absurd hb (by decide)
    · rw [Fin.sum_univ_two]; simpa [example5_B] using hB₁_unit
    · rw [Fin.sum_univ_two]; simp [example5_B]
    · rw [Fin.sum_univ_two]; simpa [example5_B] using hB₁1_unit
  have hdim : Module.finrank (ZMod 2) C₅ = 6 :=
    finrank_typeIIGRCCode (by decide : 0 < 2) hG_li hB_type
  have hG_mask : ∀ (i : Fin 6) (j : Fin 15),
      example5_G i j = if (ex5GMask i).testBit j.1 then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  have hBG_mask : ∀ (i : Fin 6) (j : Fin 15),
      (example5_B₁ * example5_G) i j = if (ex5BGMask i).testBit j.1 then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  have hchk_all : ∀ k : Fin 64, k.1 ≠ 0 →
      6 ≤ pop15_ex5 (ex5Combo ex5GMask k.1) ∧
      11 ≤ pop15_ex5 (ex5Combo ex5GMask k.1 ||| ex5Combo ex5BGMask k.1) ∧
      12 ≤ pop15_ex5 (ex5Combo ex5GMask k.1) + pop15_ex5 (ex5Combo ex5BGMask k.1) := by
    decide
  have hwt_facts : ∀ u : Fin 6 → ZMod 2, u ≠ 0 →
      6 ≤ hammingNorm (u ᵥ* example5_G) ∧
      11 ≤ blockWeight 2 15 (u ᵥ* typeIIGRCGenMatrix example5_G example5_B) ∧
      12 ≤ hammingNorm (u ᵥ* typeIIGRCGenMatrix example5_G example5_B) :=
    forall_fin6_ne_zero_zmod2_ex5 fun k hk0 ↦ by
      obtain ⟨h1, h2, h3⟩ := hchk_all k hk0
      obtain ⟨hhn0, hbw, hhn1⟩ := ex5_vec_wt hG_mask hBG_mask k
      exact ⟨hhn0.symm ▸ h1, hbw.symm ▸ h2, hhn1.symm ▸ h3⟩
  have hG_dist : (example5_G.generatedBy : Set (Fin 15 → ZMod 2)).hammingMinDist = 6 :=
    hammingMinDist_generatedBy_eq_b example5_G 6 (i₀ := 0)
      (fun h ↦ absurd (congrFun h 0) (by decide)) (by decide)
      fun u hu ↦ (hwt_facts u hu).1
  have hd1_blk : subBlockMinDist C₅ 1 = 6 := by
    rw [subBlockMinDist_one_typeIIGRC (by decide : 1 ≤ 2) example5_G hB_type, hG_dist]
  have hd1_ham : subHammingMinDist C₅ 1 = 6 := by
    rw [subHammingMinDist_one_typeIIGRC (by decide : 1 ≤ 2) example5_G hB_type, hG_dist]
  have hC5_ne : C₅ ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hdim; omega
  have hd2_blk : subBlockMinDist C₅ 2 = 11 := by
    rw [subBlockMinDist_self]
    let u₁ : Fin 6 → ZMod 2 := fun i ↦ if (1 : ℕ).testBit i.1 then 1 else 0
    have hbw1 : blockWeight 2 15 (u₁ ᵥ* typeIIGRCGenMatrix example5_G example5_B) = 11 :=
      (ex5_vec_wt hG_mask hBG_mask 1).2.1.trans (by decide)
    have hmem1 : u₁ ᵥ* typeIIGRCGenMatrix example5_G example5_B ∈ C₅ := by
      dsimp only [C₅]; rw [typeIIGRCCode_def]; exact Matrix.mem_generatedBy_iff.mpr ⟨u₁, rfl⟩
    have hu₁_ne : u₁ ᵥ* typeIIGRCGenMatrix example5_G example5_B ≠ 0 := fun h0 ↦ by
      rw [h0, blockWeight_zero] at hbw1; omega
    exact le_antisymm (((le_blockMinDist_iff_blockWeight hC5_ne).mp le_rfl _ hmem1 hu₁_ne).trans_eq
        hbw1)
      ((le_blockMinDist_iff_blockWeight hC5_ne).mpr fun w hw hw0 ↦ by
        dsimp only [C₅] at hw; rw [typeIIGRCCode_def] at hw
        obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hw
        exact (hwt_facts u (fun h ↦ hw0 (by simp [h]))).2.1)
  have hd2_ham : subHammingMinDist C₅ 2 = 12 := by
    rw [subHammingMinDist_self]
    let u₀ : Fin 6 → ZMod 2 := fun i ↦ if (9 : ℕ).testBit i.1 then 1 else 0
    have hhn9 : hammingNorm (u₀ ᵥ* typeIIGRCGenMatrix example5_G example5_B) = 12 :=
      (ex5_vec_wt hG_mask hBG_mask 9).2.2.trans (by decide)
    have hne : C₅.toAddSubgroup ≠ ⊥ :=
      fun hb ↦ hC5_ne (Submodule.toAddSubgroup_injective
        (hb.trans Submodule.bot_toAddSubgroup.symm))
    have hu₀_mem : u₀ ᵥ* typeIIGRCGenMatrix example5_G example5_B ∈ C₅ := by
      dsimp only [C₅]; rw [typeIIGRCCode_def]; exact Matrix.mem_generatedBy_iff.mpr ⟨u₀, rfl⟩
    have hu₀_ne : u₀ ᵥ* typeIIGRCGenMatrix example5_G example5_B ≠ 0 := fun h0 ↦ by
      rw [h0] at hhn9; simp at hhn9
    refine le_antisymm ((Set.hammingMinDist_le_hammingNorm C₅.zero_mem hu₀_mem hu₀_ne).trans_eq
      hhn9) ((Set.le_hammingMinDist_iff_hammingNorm hne).mpr fun x hx hx0 ↦ ?_)
    dsimp only [C₅] at hx; rw [typeIIGRCCode_def] at hx
    obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hx : x ∈ _)
    exact (hwt_facts u (fun h ↦ hx0 (by simp [h]))).2.2
  have hopt : ∀ C : TauCeti.LinearCode (ZMod 2) (Fin (2 * 15)),
      Module.finrank (ZMod 2) C = 6 →
      blockMinDist 2 15 (C : Set (Fin (2 * 15) → ZMod 2)) = 11 → IsOptimalBlockCode C := by
    intro C hdimC hdistC; rw [isOptimalBlockCode_def, hdimC, hdistC]
    rintro ⟨D, hD_dim, hD_dist⟩
    have hD_ne : D ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hD_dim; omega
    have hg := blockGriesmerBound_le_mul_projSum (by decide : 1 ≤ 2) hD_ne
    rw [hD_dim, hD_dist, ZMod.card] at hg
    change blockGriesmerBound 2 2 6 12 ≤ 15 * projSum 2 2 at hg
    have hval : blockGriesmerBound 2 2 6 12 = 48 ∧ 15 * projSum 2 2 = 45 := by decide
    omega
  refine ⟨hgh, ⟨1 + f, 1, hbezout⟩, ⟨f, 1, by rw [mul_comm f (1 + f)]; exact hbezout⟩,
    hG_li, hB_type, hB_proj, hdim, hd1_blk, hd1_ham, hd2_blk, hd2_ham,
    hopt C₅ hdim (by simpa [subBlockMinDist_self] using hd2_blk), hopt, ?_, by decide⟩
  intro G B hG_li' hB' hproj' hd1' hd2'
  have hle := subHammingMinDist_typeIIGRC_le (by decide : 1 ≤ 2) hG_li' hB' hproj'
  dsimp only at hle; rw [hd1', hd2', ZMod.card] at hle; exact hle.trans_eq (by decide)

end Theorem6AndExample5

/-! ### 3. Theorem 7 (Irreducible-Charpoly Regular Type-II GRC SBDH Bound) and Example 6 -/

section Theorem7AndExample6

/-- If `B₁ : Matrix (Fin k) (Fin k) F` has irreducible characteristic polynomial and `m ≤ k`, then
the power family `fun r : Fin m ↦ B₁ ^ r.1` is projectively invertible. -/
theorem isProjectivelyInvertible_pow_of_irreducible_charpoly
    {F : Type*} [Field F] {k m : ℕ} (hm_le : m ≤ k) {B₁ : Matrix (Fin k) (Fin k) F}
    (hirr : Irreducible B₁.charpoly) :
    IsProjectivelyInvertible (fun r : Fin m ↦ B₁ ^ r.1) :=
  IsProjectivelyInvertible.comp
    (fun _ hα ↦ isUnit_sum_smul_pow_of_irreducible_charpoly hirr hα) (Fin.castLEEmb hm_le)

/-- **Theorem 7 — SBDH lower bound for regular Type-II GRCs from irreducible characteristic
polynomials**: let `G : Matrix (Fin k) (Fin n) F` have linearly
independent rows over a finite field `F` (`q = Fintype.card F`), and let `B₁ ∈ GL_k(F)` have
irreducible characteristic polynomial `B₁.charpoly`. Then for any `1 ≤ m ≤ k`, the regular power
family `B := fun r : Fin m ↦ B₁ ^ r.1` satisfies `IsRegularTypeIIGRC B`,
`IsProjectivelyInvertible B`, `IsNonDegenerateTypeIIGRC B`, `Module.finrank F (typeIIGRCCode G B) =
k`, and `griesmerBound q r d ≤ subBlockMinDist (typeIIGRCCode G B) r` for all `1 ≤ r ≤ m` where
`d = (G.generatedBy : Set (Fin n → F)).hammingMinDist`. -/
theorem subBlockMinDist_regularTypeIIGRC_irreducible_charpoly_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n : ℕ}
    (hm_pos : 1 ≤ m) (hm_le : m ≤ k)
    {G : Matrix (Fin k) (Fin n) F} (hG : LinearIndependent F G.row)
    {B₁ : Matrix (Fin k) (Fin k) F} (hB₁ : IsUnit B₁) (hirr : Irreducible B₁.charpoly) :
    let B : Fin m → Matrix (Fin k) (Fin k) F := fun r ↦ B₁ ^ r.1
    let C := typeIIGRCCode G B
    IsRegularTypeIIGRC B ∧ IsProjectivelyInvertible B ∧ IsNonDegenerateTypeIIGRC B ∧
      Module.finrank F C = k ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ m →
        TauCeti.griesmerBound (Fintype.card F) r
            (G.generatedBy : Set (Fin n → F)).hammingMinDist ≤
          subBlockMinDist C r := by
  intro B C
  have htype : IsTypeIIGRC B := (isTypeIIGRC_def B).mpr ⟨fun _ ↦ pow_zero B₁, fun r ↦ hB₁.pow r.1⟩
  have hreg : IsRegularTypeIIGRC B := (isRegularTypeIIGRC_def B).mpr ⟨htype, B₁, hB₁, fun _ ↦ rfl⟩
  have hproj : IsProjectivelyInvertible B :=
    isProjectivelyInvertible_pow_of_irreducible_charpoly hm_le hirr
  refine ⟨hreg, hproj, hproj.isNonDegenerateTypeIIGRC (hm_pos.trans hm_le),
    finrank_typeIIGRCCode hm_pos hG htype, fun r _ hr_le ↦ ?_⟩
  rw [le_subBlockMinDist_iff hr_le]; intro T hTr
  have hsub_dim := finrank_subBlockCodeFinset_typeIIGRCCode hG htype (by omega : 1 ≤ T.card)
  have hsub_ne : subBlockCodeFinset C T ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hsub_dim; omega
  rw [le_blockMinDist_iff_blockWeight hsub_ne]; intro y hy hy0
  obtain ⟨w, hwC, hwy⟩ := mem_subBlockCodeFinset.mp hy
  obtain ⟨u, rfl⟩ := mem_typeIIGRCCode.mp hwC
  have hu0 : u ≠ 0 := fun h0 ↦ hy0 (by
    ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨s, j⟩
    rw [(finProdFinEquiv.apply_symm_apply idx).symm.trans (congrArg finProdFinEquiv hpi),
      ← hwy s j, h0]; simp)
  let emb : Fin T.card ↪ Fin k := (T.orderEmbOfFin rfl).toEmbedding.trans (Fin.castLEEmb hm_le)
  have hli_orb :=
    (linearIndependent_vecMul_pow_of_irreducible_charpoly hirr hu0).comp emb emb.injective
  have hG_inj : Function.Injective G.vecMulLinear := (injective_iff_map_eq_zero _).mpr fun v hv ↦
    funext (Fintype.linearIndependent_iff.mp hG v (funext fun j ↦ by
      simpa [Matrix.vecMul_apply, dotProduct] using congrFun hv j))
  let v : Fin T.card → Fin n → F := fun s ↦ (u ᵥ* B₁ ^ (T.orderEmbOfFin rfl s).1) ᵥ* G
  have hbound := griesmerBound_le_card_supportUnion_finset G.generatedBy v
    (fun _ ↦ Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩)
    (hli_orb.map' G.vecMulLinear (LinearMap.ker_eq_bot.mpr hG_inj))
  have hsupp : (Finset.univ.filter fun j : Fin n ↦ ∃ s : Fin T.card, v s j ≠ 0).card =
      blockWeight T.card n y := by
    rw [blockWeight_def]; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact exists_congr fun s ↦ by
      have hval : y (finProdFinEquiv (s, j)) = v s j := by
        rw [← hwy s j]; dsimp only [v, B]; rw [Matrix.vecMul_vecMul]
        simp [Matrix.vecMul_apply, dotProduct]
      rw [hval]
  rw [← hTr]; exact hbound.trans_eq hsupp

/-- Generator matrix `G` of the `[11, 4, 5]_2` binary linear code in Example 6 (lines 1569–1574).
-/
def example6_G : Matrix (Fin 4) (Fin 11) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 3 => 1 | 0, 5 => 1 | 0, 7 => 1 | 0, 8 => 1 | 0, 10 => 1
    | 1, 1 => 1 | 1, 3 => 1 | 1, 4 => 1 | 1, 7 => 1 | 1, 9 => 1 | 1, 10 => 1
    | 2, 2 => 1 | 2, 3 => 1 | 2, 4 => 1 | 2, 5 => 1 | 2, 8 => 1 | 2, 9 => 1 | 2, 10 => 1
    | 3, 6 => 1 | 3, 7 => 1 | 3, 8 => 1 | 3, 9 => 1 | 3, 10 => 1
    | _, _ => 0

/-- Companion matrix `B ∈ GL_4(𝔽_2)` of `X^4 + X + 1` in Example 6 (lines 1574–1579). -/
def example6_B₁ : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => 1 | 1, 2 => 1 | 2, 3 => 1 | 3, 0 => 1 | 3, 1 => 1 | _, _ => 0

private lemma forall_fin4_ne_zero_zmod2 {P : (Fin 4 → ZMod 2) → Prop}
    (h : ∀ b₀ b₁ b₂ b₃ : Bool, (b₀ || b₁ || b₂ || b₃) = true →
      P (fun i ↦ match i.1 with
        | 0 => if b₀ then 1 else 0 | 1 => if b₁ then 1 else 0
        | 2 => if b₂ then 1 else 0 | _ => if b₃ then 1 else 0)) :
    ∀ u : Fin 4 → ZMod 2, u ≠ 0 → P u := by
  intro u hu
  have heq : u = fun i ↦ match i.1 with
      | 0 => if u 0 == 1 then 1 else 0 | 1 => if u 1 == 1 then 1 else 0
      | 2 => if u 2 == 1 then 1 else 0 | _ => if u 3 == 1 then 1 else 0 := by
    ext i; fin_cases i
    · exact zmod2_eq_ite_beq_b (u 0)
    · exact zmod2_eq_ite_beq_b (u 1)
    · exact zmod2_eq_ite_beq_b (u 2)
    · exact zmod2_eq_ite_beq_b (u 3)
  rw [heq]; refine h (u 0 == 1) (u 1 == 1) (u 2 == 1) (u 3 == 1) ?_
  by_contra hfalse; simp only [Bool.not_eq_true, Bool.or_eq_false_iff,
    zmod2_beq_one_eq_false_iff_b] at hfalse
  exact hu (by ext i; fin_cases i <;> simp [hfalse.1.1.1, hfalse.1.1.2, hfalse.1.2, hfalse.2])

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma irreducible_X_pow_four_add_X_add_one :
    Irreducible (X ^ 4 + X + 1 : (ZMod 2)[X]) := by
  set f : (ZMod 2)[X] := X ^ 4 + X + 1
  have hdeg : f.natDegree = 4 := by dsimp [f]; compute_degree!
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have h0 : f.eval 0 ≠ 0 := by simp [f]
  have h1 : f.eval 1 ≠ 0 := by
    have hev : f.eval 1 = (1 : ZMod 2) + 1 + 1 := by simp [f]
    rw [hev]; decide
  have hc1 : f.coeff 1 = 1 := by simp [f, Polynomial.coeff_one]
  rw [irreducible_iff]
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  by_contra hboth; push Not at hboth; rcases hboth with ⟨hna, hnb⟩
  have ha0 : a ≠ 0 := fun h ↦ hf_ne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hf_ne (by rw [hab, h, mul_zero])
  have hpos : ∀ {p : (ZMod 2)[X]}, p ≠ 0 → ¬ IsUnit p → 1 ≤ p.natDegree := fun {p} hp0 hnp ↦ by
    by_contra hle; have hpC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)
    have hc0_ne : p.coeff 0 ≠ 0 := fun h ↦ hp0 (by rw [hpC, h, map_zero])
    exact hnp (hpC ▸ Polynomial.isUnit_C.mpr hc0_ne.isUnit)
  have ha_pos := hpos ha0 hna; have hb_pos := hpos hb0 hnb
  have hsum_deg : a.natDegree + b.natDegree = 4 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  have ha_ev0 : a.eval 0 ≠ 0 := fun h ↦ h0 (by rw [hab, Polynomial.eval_mul, h, zero_mul])
  have ha_ev1 : a.eval 1 ≠ 0 := fun h ↦ h1 (by rw [hab, Polynomial.eval_mul, h, zero_mul])
  have hb_ev0 : b.eval 0 ≠ 0 := fun h ↦ h0 (by rw [hab, Polynomial.eval_mul, h, mul_zero])
  have hb_ev1 : b.eval 1 ≠ 0 := fun h ↦ h1 (by rw [hab, Polynomial.eval_mul, h, mul_zero])
  have hnot_deg1 : ∀ p : (ZMod 2)[X], p.natDegree = 1 → p.eval 0 ≠ 0 → p.eval 1 ≠ 0 → False := by
    intro p hp1 hp0 hp1'
    have hp_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hp1.le
    have hc1_p : p.coeff 1 = 1 := zmod2_eq_one_of_ne_zero (by
      have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h ↦ by
        rw [h] at hp1; exact Nat.one_ne_zero hp1.symm)
      rwa [Polynomial.leadingCoeff, hp1] at hlc)
    have hc0_p : p.coeff 0 = 1 :=
      zmod2_eq_one_of_ne_zero (by rwa [← Polynomial.coeff_zero_eq_eval_zero] at hp0)
    exact hp1' ((by rw [hp_eq, hc1_p, hc0_p]; simp : p.eval 1 = (1 : ZMod 2) + 1).trans (by decide))
  have ha_ne1 : a.natDegree ≠ 1 := fun h ↦ hnot_deg1 a h ha_ev0 ha_ev1
  have hb_ne1 : b.natDegree ≠ 1 := fun h ↦ hnot_deg1 b h hb_ev0 hb_ev1
  have hdeg2_unique : ∀ p : (ZMod 2)[X], p.natDegree = 2 → p.eval 0 ≠ 0 → p.eval 1 ≠ 0 →
      p = X ^ 2 + X + 1 := fun p hp2 hp0 hp1' ↦ by
    have hxp : p = C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
      ext m; rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 2 < m) with rfl | rfl | rfl | hgt
      · simp
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m)]
        simp [Polynomial.coeff_X, Polynomial.coeff_C, show m ≠ 2 by omega,
          show 1 ≠ m by omega, show m ≠ 0 by omega]
    have hc2 : p.coeff 2 = 1 := zmod2_eq_one_of_ne_zero (by
      have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h ↦ by
        rw [h] at hp2; exact absurd hp2.symm (by decide))
      rwa [Polynomial.leadingCoeff, hp2] at hlc)
    have hc0 : p.coeff 0 = 1 :=
      zmod2_eq_one_of_ne_zero (by rwa [← Polynomial.coeff_zero_eq_eval_zero] at hp0)
    have hc1p : p.coeff 1 = 1 := zmod2_eq_one_of_ne_zero (fun h0_c1 ↦ hp1'
      ((by rw [hxp, hc2, hc0, h0_c1]; simp : p.eval 1 = (1 : ZMod 2) + 0 + 1).trans (by decide)))
    rw [hxp, hc2, hc1p, hc0]; simp
  have htwo : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  have hf_eq : f = X ^ 4 + X ^ 2 + 1 := by
    rw [hab, hdeg2_unique a (by omega) ha_ev0 ha_ev1, hdeg2_unique b (by omega) hb_ev0 hb_ev1]
    calc (X ^ 2 + X + 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1)
        = X ^ 4 + X ^ 2 + 1 + 2 * (X ^ 3 + X ^ 2 + X) := by ring
      _ = X ^ 4 + X ^ 2 + 1 := by rw [htwo, zero_mul, add_zero]
  exact one_ne_zero (hc1.symm.trans (by rw [hf_eq]; simp [Polynomial.coeff_one]))

private def example6_B₂ : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 2 => 1 | 1, 3 => 1 | 2, 0 => 1 | 2, 1 => 1 | 3, 1 => 1 | 3, 2 => 1 | _, _ => 0

private lemma charpoly_example6_B₁ : example6_B₁.charpoly = X ^ 4 + X + 1 := by
  set f : (ZMod 2)[X] := X ^ 4 + X + 1
  have hf_irr : Irreducible f := irreducible_X_pow_four_add_X_add_one
  have hf_monic : f.Monic := by dsimp [f]; monicity!
  have hf_deg : f.natDegree = 4 := by dsimp [f]; compute_degree!
  have hB₂ : example6_B₁ * example6_B₁ = example6_B₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hB₄ : example6_B₂ * example6_B₂ + example6_B₁ + 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hpow4 : example6_B₁ ^ 4 = example6_B₂ * example6_B₂ := by
    calc example6_B₁ ^ 4 = (example6_B₁ * example6_B₁) * (example6_B₁ * example6_B₁) := by
          simp [pow_succ, Matrix.mul_assoc]
      _ = example6_B₂ * example6_B₂ := by rw [hB₂]
  have haeval : Polynomial.aeval example6_B₁ f = 0 := by
    dsimp only [f]; rw [map_add, map_add, map_pow, Polynomial.aeval_X, map_one, hpow4, hB₄]
  have hmin_eq : minpoly (ZMod 2) example6_B₁ = f := by
    rcases hf_irr.dvd_iff.mp (minpoly.dvd (ZMod 2) example6_B₁ haeval) with hu | hassoc
    · exact absurd hu (minpoly.not_isUnit (ZMod 2) example6_B₁)
    · exact Polynomial.eq_of_monic_of_associated
        (minpoly.monic ⟨f, hf_monic, haeval⟩) hf_monic hassoc.symm
  obtain ⟨q, hq⟩ : f ∣ example6_B₁.charpoly := hmin_eq ▸ Matrix.minpoly_dvd_charpoly example6_B₁
  have hchar_monic : example6_B₁.charpoly.Monic := Matrix.charpoly_monic example6_B₁
  have hq_ne : q ≠ 0 := fun h0 ↦ hchar_monic.ne_zero (by rw [hq, h0, mul_zero])
  have hdeg_char : example6_B₁.charpoly.natDegree = 4 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hq_deg : q.natDegree = 0 := by
    rw [hq, Polynomial.natDegree_mul hf_monic.ne_zero hq_ne, hf_deg] at hdeg_char; omega
  have hq_monic : q.Monic := by
    have hlc := Polynomial.leadingCoeff_mul f q
    rw [← hq, hchar_monic.leadingCoeff, hf_monic.leadingCoeff, one_mul] at hlc; exact hlc.symm
  rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg, mul_one]

/-- **Example 6 — SBDH-optimal $[(11, 4), 4, 11]_2$ regular Type-II GRC** (lines 1564–1583):
`example6_G` generates an `[11, 4, 5]_2` binary linear code, `example6_B₁ ∈ GL_4(𝔽_2)` has
irreducible characteristic polynomial `X^4 + X + 1`, and `C = typeIIGRCCode example6_G (fun r :
Fin 4 ↦ example6_B₁ ^ r.1)` has dimension `4`, exact sub-block distance hierarchy
`(d_1, d_2, d_3, d_4) = (5, 8, 10, 11)`, optimal sub-block codes for every nonempty `T ⊆ Fin 4`,
and `IsSBDHOptimalTypeII C`. -/
theorem example6_sbdh_optimal_eleven_four_five :
    let B : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2) := fun r ↦ example6_B₁ ^ r.1
    let C := typeIIGRCCode example6_G B
    LinearIndependent (ZMod 2) example6_G.row ∧
      (example6_G.generatedBy : Set (Fin 11 → ZMod 2)).hammingMinDist = 5 ∧
      example6_B₁.charpoly = X ^ 4 + X + 1 ∧ Irreducible example6_B₁.charpoly ∧
      IsRegularTypeIIGRC B ∧ IsProjectivelyInvertible B ∧ IsNonDegenerateTypeIIGRC B ∧
      Module.finrank (ZMod 2) C = 4 ∧
      subBlockMinDist C 1 = 5 ∧ subBlockMinDist C 2 = 8 ∧
      subBlockMinDist C 3 = 10 ∧ subBlockMinDist C 4 = 11 ∧
      (∀ T : Finset (Fin 4), 1 ≤ T.card → IsOptimalBlockCode (subBlockCodeFinset C T)) ∧
      IsSBDHOptimalTypeII C := by
  intro B C
  have hG_li : LinearIndependent (ZMod 2) example6_G.row :=
    Fintype.linearIndependent_iff.mpr fun g hg ↦ by
      have h0 : g 0 = 0 := by simpa [example6_G, Fin.sum_univ_four] using congrFun hg 0
      have h1 : g 1 = 0 := by simpa [example6_G, Fin.sum_univ_four] using congrFun hg 1
      have h2 : g 2 = 0 := by simpa [example6_G, Fin.sum_univ_four] using congrFun hg 2
      have h3 : g 3 = 0 := by simpa [example6_G, Fin.sum_univ_four] using congrFun hg 6
      intro i; fin_cases i <;> assumption
  have hG_dist : (example6_G.generatedBy : Set (Fin 11 → ZMod 2)).hammingMinDist = 5 :=
    hammingMinDist_generatedBy_eq_b example6_G 5 (i₀ := 3)
      (fun h ↦ absurd (congrFun h 6) (by decide)) (by decide)
      (forall_fin4_ne_zero_zmod2 fun b₀ b₁ b₂ b₃ _ ↦ by
        cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> first | contradiction | decide)
  have hchar : example6_B₁.charpoly = X ^ 4 + X + 1 := charpoly_example6_B₁
  have hirr : Irreducible example6_B₁.charpoly := hchar ▸ irreducible_X_pow_four_add_X_add_one
  obtain ⟨hreg, hproj, hnd, hdim, hge⟩ :=
    subBlockMinDist_regularTypeIIGRC_irreducible_charpoly_ge (hm_pos := by decide)
      (hm_le := le_rfl) hG_li (isUnit_of_irreducible_charpoly (by decide : 2 ≤ 4) hirr) hirr
  have htype : IsTypeIIGRC B := ((isRegularTypeIIGRC_def B).mp hreg).1
  rw [hG_dist, ZMod.card] at hge
  obtain ⟨hr_eq, hT_opt, hsbdh⟩ :=
    subBlockMinDist_eq_and_isSBDHOptimalTypeII_of_lt_blockGriesmerBound (by decide : 1 ≤ 4) C hdim
      (fun T hT ↦ finrank_subBlockCodeFinset_typeIIGRCCode hG_li htype hT)
      (fun r ↦ TauCeti.griesmerBound 2 r 5) (fun r hr1 hr4 ↦ hge r hr1 hr4)
      (fun r hr1 hr4 ↦ by
        rw [ZMod.card]
        rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl <;>
          (rw [TauCeti.griesmerBound_def]; decide))
  exact ⟨hG_li, hG_dist, hchar, hirr, hreg, hproj, hnd, hdim,
    (hr_eq 1 (by decide) (by decide)).trans (by rw [TauCeti.griesmerBound_def]; decide),
    (hr_eq 2 (by decide) (by decide)).trans (by rw [TauCeti.griesmerBound_def]; decide),
    (hr_eq 3 (by decide) (by decide)).trans (by rw [TauCeti.griesmerBound_def]; decide),
    (hr_eq 4 (by decide) (by decide)).trans (by rw [TauCeti.griesmerBound_def]; decide),
    fun T hT ↦ (hT_opt T hT).2, hsbdh⟩

end Theorem7AndExample6

end Papers.arxiv_2511_15207
