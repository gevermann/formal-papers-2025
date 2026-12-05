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

public import Papers.arxiv_2511_15207.QuasiCyclicGriesmer
public import Papers.arxiv_2511_15207.SolomonStiffler
public import Papers.arxiv_2511_15207.TypeIIBounds

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Solomon–Stiffler SBDH-Optimal Type-II Generalized Repetition Codes

Infinite SBDH-optimal families of Type-II generalized repetition codes constructed from punctured
Simplex (Solomon–Stiffler) codes over finite fields (`arXiv:2511.15207v1`, Section V.A), proved
under standard Lean axioms:

* **Theorem 8 (`\label{cor_SS-deduce}`, repaired)**: `sbdhOptimal_typeIIGRC_of_solomonStiffler`
  and unconditional existence `exists_sbdhOptimal_solomonStiffler_typeIIGRC`.
* **Statement discrepancy counterexamples**: `counterexample_theorem8_k1_eq_one_delta_max`
  (showing why `¬ (k₁ = 1 ∧ Δ = q - 1)` is needed) and
  `counterexample_theorem8_reducible_no_eigenvalue` (showing `Irreducible B₁.charpoly` is needed
  beyond having no eigenvalue in $\mathbb{F}_q$).
* **Example 7**: `example7_twentyfour_five_typeIIGRC` (`[(24, 5), 5, 24]_2` code attaining
  `(12, 18, 21, 23, 24)`, `IsSBDHOptimalTypeII`, `IsBlockMDS`, and `OutperformsExtensionField`).

## Source correspondence & formalization notes

* Section V.A of `arXiv:2511.15207v1`: `\label{cor_SS-deduce}` (lines 1598–1709) and Example 7
  (lines 1720–1725).
* In Theorem 8, omitting `¬ (k₁ = 1 ∧ Δ = q - 1)` admits the `[5, 3, 2]_2` counterexample
  (`counterexample_theorem8_k1_eq_one_delta_max`), and assuming only that `B₁` has no eigenvalues in
  $\mathbb{F}_q$ rather than `Irreducible B₁.charpoly` admits `B₁ = diag(C₂, C₂)` on `[12, 4, 6]_2`
  (`counterexample_theorem8_reducible_no_eigenvalue`). See `Papers/arxiv_2511_15207/README.md`
  (`## Formalization Notes`).
-/

public section

open scoped Matrix
open Finset Matrix Polynomial

namespace Papers.arxiv_2511_15207

/-! ### 1. Theorem 8 (Solomon–Stiffler SBDH-Optimal Type-II GRCs), Counterexamples, and Example 7 -/

section SolomonStifflerTypeII

/-- **Theorem 8 — SBDH-optimal Type-II GRCs from punctured Simplex codes**
(`\label{cor_SS-deduce}`, repaired): for finite field `F` (`q = Fintype.card F`), `1 ≤ k₁ < k`,
`Δ ≤ q - 1`, and `¬ (k₁ = 1 ∧ Δ = q - 1)`, if `G : Matrix (Fin k) (Fin n) F` generates an
`[n, k, d]_q` code (`n = (q^k - q^k₁)/(q - 1) - Δ`, `d = q^(k-1) - q^(k₁-1) - Δ`) and `B₁ ∈ GL_k(F)`
has irreducible characteristic polynomial, then `C = typeIIGRCCode G (fun r : Fin k ↦ B₁ ^ r.1)` has
exact SBDH `griesmerBound q r d`, optimal sub-block codes, and `IsSBDHOptimalTypeII C`. -/
theorem sbdhOptimal_typeIIGRC_of_solomonStiffler
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k k₁ Δ n : ℕ}
    (hk₁_pos : 1 ≤ k₁) (hk₁_lt : k₁ < k) (hΔ : Δ ≤ Fintype.card F - 1)
    (hne : ¬ (k₁ = 1 ∧ Δ = Fintype.card F - 1))
    (hn : n = (Fintype.card F ^ k - Fintype.card F ^ k₁) / (Fintype.card F - 1) - Δ)
    {G : Matrix (Fin k) (Fin n) F} (hG : LinearIndependent F G.row)
    (hd : (G.generatedBy : Set (Fin n → F)).hammingMinDist =
      Fintype.card F ^ (k - 1) - Fintype.card F ^ (k₁ - 1) - Δ)
    {B₁ : Matrix (Fin k) (Fin k) F} (hB₁ : IsUnit B₁) (hirr : Irreducible B₁.charpoly) :
    let B : Fin k → Matrix (Fin k) (Fin k) F := fun r ↦ B₁ ^ r.1
    let C := typeIIGRCCode G B
    let q := Fintype.card F
    let d := q ^ (k - 1) - q ^ (k₁ - 1) - Δ
    IsRegularTypeIIGRC B ∧ IsProjectivelyInvertible B ∧ IsNonDegenerateTypeIIGRC B ∧
      Module.finrank F C = k ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ k → subBlockMinDist C r = TauCeti.griesmerBound q r d) ∧
      (∀ T : Finset (Fin k), 1 ≤ T.card →
        blockMinDist T.card n (subBlockCodeFinset C T : Set (Fin (T.card * n) → F)) =
            TauCeti.griesmerBound q T.card d ∧
          IsOptimalBlockCode (subBlockCodeFinset C T)) ∧
      IsSBDHOptimalTypeII C := by
  intro B C q d
  have hk_pos : 1 ≤ k := by omega
  obtain ⟨hreg, hproj, hnd, hdim, hge⟩ :=
    subBlockMinDist_regularTypeIIGRC_irreducible_charpoly_ge hk_pos le_rfl hG hB₁ hirr
  have htype : IsTypeIIGRC B := ((isRegularTypeIIGRC_def B).mp hreg).1
  rw [hd] at hge
  obtain ⟨hr_eq, hT_opt, hsbdh⟩ :=
    subBlockMinDist_eq_and_isSBDHOptimalTypeII_of_lt_blockGriesmerBound hk_pos C hdim
      (fun T hT ↦ finrank_subBlockCodeFinset_typeIIGRCCode hG htype hT)
      (fun r ↦ TauCeti.griesmerBound q r d) hge fun r hr_pos hr_le ↦ by
        rw [hn, projSum_def, blockGriesmerBound_eq_griesmerBound]
        exact solomonStiffler_griesmerBound_strict Fintype.one_lt_card hk₁_lt hk₁_pos hΔ hne
          hr_pos hr_le
  exact ⟨hreg, hproj, hnd, hdim, hr_eq, hT_opt, hsbdh⟩

private lemma delta_lt_solomonStiffler_dist {q k k₁ Δ : ℕ} (hq : 2 ≤ q) (hk₁_pos : 1 ≤ k₁)
    (hk₁_lt : k₁ < k) (hΔ : Δ ≤ q - 1) (hne : ¬ (k₁ = 1 ∧ Δ = q - 1)) :
    Δ < q ^ (k - 1) - q ^ (k₁ - 1) := by
  rcases eq_or_lt_of_le hk₁_pos with rfl | hk₁_gt
  · have hpow : q ≤ q ^ (k - 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 1 ≤ k - 1)
    have hsub : q - 1 ≤ q ^ (k - 1) - 1 := Nat.sub_le_sub_right hpow 1
    simp only [Nat.sub_self, pow_zero, true_and] at *; omega
  · have hq1 : q ≤ q ^ (k₁ - 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 1 ≤ k₁ - 1)
    have hmul : q * q ^ (k₁ - 1) ≤ q ^ (k - 1) := pow_succ' q (k₁ - 1) ▸
      Nat.pow_le_pow_right (by omega : 0 < q) (by omega : k₁ - 1 + 1 ≤ k - 1)
    have h1 : (q - 1) * q ≤ (q - 1) * q ^ (k₁ - 1) := Nat.mul_le_mul_left _ hq1
    have h2 : (q - 1) * q ^ (k₁ - 1) = q * q ^ (k₁ - 1) - q ^ (k₁ - 1) := Nat.sub_one_mul _ _
    have hgt : q - 1 < (q - 1) * q := lt_mul_of_one_lt_right (by omega) hq
    omega

private lemma hammingNorm_le_restrict_add_sub {F : Type*} [Zero F] [DecidableEq F] {n n₀ : ℕ}
    (hle : n ≤ n₀) (c : Fin n₀ → F) :
    hammingNorm c ≤ hammingNorm (fun i : Fin n ↦ c (Fin.castLE hle i)) + (n₀ - n) := by
  rw [hammingNorm, Finset.card_filter, (Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin n₀))) (p := fun j : Fin n₀ ↦ j.1 < n)
    (f := fun j : Fin n₀ ↦ if c j ≠ 0 then 1 else 0)).symm]
  have hlt_eq : (Finset.univ.filter fun j : Fin n₀ ↦ j.1 < n) =
      Finset.univ.image (Fin.castLE hle) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin n₀ ↦ j.1 < n), if c j ≠ 0 then 1 else 0) =
      hammingNorm (fun i : Fin n ↦ c (Fin.castLE hle i)) := by
    rw [hlt_eq, Finset.sum_image (fun _ _ _ _ h ↦ (Fin.castLE_injective hle) h),
      hammingNorm, Finset.card_filter]
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n₀)))
    (fun j : Fin n₀ ↦ j.1 < n)
  rw [hlt_eq, Finset.card_image_of_injective _ (Fin.castLE_injective hle),
    Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin] at hcard
  have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin n₀ ↦ ¬ j.1 < n), if c j ≠ 0 then 1 else 0) ≤
      n₀ - n := (Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ by split_ifs <;> omega).trans
    (by simp only [smul_eq_mul, mul_one]; omega)
  omega

/-- **Unconditional existence of SBDH-optimal Solomon–Stiffler Type-II GRCs**: for every finite
field `F` (`q = Fintype.card F`), `1 ≤ k₁ < k`, and `Δ ≤ q - 1` with `¬ (k₁ = 1 ∧ Δ = q - 1)`,
there exist `G : Matrix (Fin k) (Fin n) F` and `B₁ ∈ GL_k(F)` satisfying all hypotheses and
conclusions of `sbdhOptimal_typeIIGRC_of_solomonStiffler`. -/
theorem exists_sbdhOptimal_solomonStiffler_typeIIGRC
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k k₁ Δ n : ℕ}
    (hk₁_pos : 1 ≤ k₁) (hk₁_lt : k₁ < k) (hΔ : Δ ≤ Fintype.card F - 1)
    (hne : ¬ (k₁ = 1 ∧ Δ = Fintype.card F - 1))
    (hn : n = (Fintype.card F ^ k - Fintype.card F ^ k₁) / (Fintype.card F - 1) - Δ) :
    let q := Fintype.card F
    let d := q ^ (k - 1) - q ^ (k₁ - 1) - Δ
    ∃ (G : Matrix (Fin k) (Fin n) F) (B₁ : Matrix (Fin k) (Fin k) F),
      LinearIndependent F G.row ∧ (G.generatedBy : Set (Fin n → F)).hammingMinDist = d ∧
        IsUnit B₁ ∧ Irreducible B₁.charpoly ∧
        let B : Fin k → Matrix (Fin k) (Fin k) F := fun r ↦ B₁ ^ r.1
        let C := typeIIGRCCode G B
        IsRegularTypeIIGRC B ∧ IsProjectivelyInvertible B ∧ IsNonDegenerateTypeIIGRC B ∧
          Module.finrank F C = k ∧
          (∀ r : ℕ, 1 ≤ r → r ≤ k → subBlockMinDist C r = TauCeti.griesmerBound q r d) ∧
          (∀ T : Finset (Fin k), 1 ≤ T.card →
            blockMinDist T.card n (subBlockCodeFinset C T : Set (Fin (T.card * n) → F)) =
                TauCeti.griesmerBound q T.card d ∧
              IsOptimalBlockCode (subBlockCodeFinset C T)) ∧
          IsSBDHOptimalTypeII C := by
  classical
  intro q d
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hk_pos : 1 ≤ k := by omega
  let n₀ := 1 * (∑ i ∈ Finset.range k, q ^ i) - ∑ _i : Fin 1, ∑ i ∈ Finset.range k₁, q ^ i
  let d₀ := 1 * q ^ (k - 1) - ∑ _i : Fin 1, q ^ (k₁ - 1)
  obtain ⟨C₀, hC₀_dim, hC₀_dist, _⟩ :=
    exists_solomonStiffler_linearCode (F := F) (k := k) (t := 1) (s := 1) hk_pos le_rfl
      (fun _ ↦ k₁) (fun _ ↦ hk₁_pos) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne)
      (fun _ ↦ hk₁_lt) (by
        refine (Finset.sum_le_card_nsmul _ _ k₁ fun _ _ ↦ le_rfl).trans ?_
        have hc : (Finset.univ.filter fun i : Fin 1 ↦ i.1 < 2).card ≤ 1 :=
          (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 1)
        simp only [smul_eq_mul, one_mul]; exact (Nat.mul_le_mul_right k₁ hc).trans (by omega))
  have hn₀_eq : n₀ = (q ^ k - q ^ k₁) / (q - 1) := by
    dsimp only [n₀]; rw [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
      ← projSum_def, ← projSum_def]
    have hm1 := sub_one_mul_projSum (by omega : 1 ≤ q) k
    have hm2 := sub_one_mul_projSum (by omega : 1 ≤ q) k₁
    have hle_p := Finset.sum_le_sum_of_subset (f := (q ^ ·)) (Finset.range_mono hk₁_lt.le)
    have hqk₁_pos : 1 ≤ q ^ k₁ := Nat.one_le_pow k₁ q (by omega)
    have hqk_ge : q ^ k₁ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk₁_lt.le
    have hmul_diff : (projSum q k - projSum q k₁) * (q - 1) = q ^ k - q ^ k₁ := by
      rw [mul_comm, Nat.mul_sub_left_distrib, hm1, hm2]; omega
    rw [← hmul_diff, Nat.mul_div_cancel _ (by omega : 0 < q - 1)]
  have hd₀_eq : d₀ = q ^ (k - 1) - q ^ (k₁ - 1) := by
    dsimp only [d₀]; rw [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
  have hΔ_lt_d₀ : Δ < d₀ := hd₀_eq ▸ delta_lt_solomonStiffler_dist hq hk₁_pos hk₁_lt hΔ hne
  have hd₀_dist_eq : (C₀ : Set (Fin n₀ → F)).hammingMinDist = d₀ := hC₀_dist
  have hd₀_le_n₀ : d₀ ≤ n₀ := by
    rw [← hd₀_dist_eq]; simpa using Set.hammingMinDist_le_card (C := (C₀ : Set (Fin n₀ → F)))
  have hn_le_n₀ : n ≤ n₀ := by rw [hn, hn₀_eq]; exact Nat.sub_le _ _
  let res : (Fin n₀ → F) →ₗ[F] (Fin n → F) := LinearMap.funLeft F F (Fin.castLE hn_le_n₀)
  let C₁ : TauCeti.LinearCode F (Fin n) := C₀.map res
  have hwt_res : ∀ c ∈ C₀, c ≠ 0 → d ≤ hammingNorm (res c) := fun c hc hc0 ↦ by
    have h1 := hd₀_dist_eq ▸ Set.hammingMinDist_le_hammingNorm C₀.zero_mem hc hc0
    have h2 := hammingNorm_le_restrict_add_sub hn_le_n₀ c
    have hd_sub : d = d₀ - Δ := by dsimp only [d]; rw [hd₀_eq]
    have hn_sub : n = n₀ - Δ := by rw [hn, hn₀_eq]
    change d ≤ hammingNorm (fun i : Fin n ↦ c (Fin.castLE hn_le_n₀ i)); omega
  have hres_inj : Set.InjOn res C₀ := fun x hx y hy hxy ↦ by
    by_contra hne_xy
    have hw := hwt_res (x - y) (C₀.sub_mem hx hy) (sub_ne_zero.mpr hne_xy)
    have hpos : 1 ≤ d := by dsimp only [d]; rw [← hd₀_eq]; omega
    rw [map_sub, hxy, sub_self, hammingNorm_zero] at hw; omega
  have hC₁_dim : Module.finrank F C₁ = k := by
    have hrng : LinearMap.range (res.domRestrict C₀) = C₁ := by ext x; simp [C₁, Submodule.mem_map]
    rw [← hrng]; exact (LinearEquiv.ofInjective (res.domRestrict C₀)
      (fun u v huv ↦ Subtype.ext (hres_inj u.2 v.2 huv))).finrank_eq.symm.trans hC₀_dim
  have hC₁_ne : C₁ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hC₁_dim; omega
  have hC₁_add : C₁.toAddSubgroup ≠ ⊥ := fun h ↦ hC₁_ne (Submodule.toAddSubgroup_injective h)
  have hd_le_C₁ : d ≤ (C₁ : Set (Fin n → F)).hammingMinDist :=
    (Set.le_hammingMinDist_iff_hammingNorm hC₁_add).mpr fun w hw hw0 ↦ by
      obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp (hw : w ∈ C₁)
      exact hwt_res c hc (fun h0 ↦ hw0 (by simp [h0]))
  have hC₁_dist : (C₁ : Set (Fin n → F)).hammingMinDist = d := by
    refine le_antisymm ?_ hd_le_C₁; by_contra hgt
    have hg1 := TauCeti.griesmerBound_mono_right
      (by omega : d + 1 ≤ (C₁ : Set (Fin n → F)).hammingMinDist) q k
    have hg2 := TauCeti.griesmerBound_le_card hC₁_ne
    rw [hC₁_dim, Fintype.card_fin] at hg2
    have hlt := solomonStiffler_griesmerBound_strict hq hk₁_lt hk₁_pos hΔ hne le_rfl hk_pos
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      Nat.sub_self, one_mul] at hlt
    have hg1_one : TauCeti.griesmerBound q 1 d = d := by simp [TauCeti.griesmerBound_def]
    rw [hg1_one, ← hn] at hlt; dsimp only [q, d] at *; omega
  let b : Module.Basis (Fin k) F C₁ := Module.finBasisOfFinrankEq F C₁ hC₁_dim
  let G : Matrix (Fin k) (Fin n) F := Matrix.of fun i j ↦ (b i).1 j
  have hG_li : LinearIndependent F G.row :=
    b.linearIndependent.map' C₁.subtype (Submodule.ker_subtype C₁)
  have hG_gen : G.generatedBy = C₁ := by
    ext x; rw [Matrix.mem_generatedBy_iff]
    have hmul : ∀ u : Fin k → F, u ᵥ* G = ((b.equivFun.symm u) : Fin n → F) := fun u ↦ by
      ext j; simp [G, Matrix.vecMul_apply, dotProduct, Module.Basis.equivFun_symm_apply]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (hmul u).symm ▸ (b.equivFun.symm u).2,
      fun hx ↦ ⟨b.equivFun ⟨x, hx⟩, by rw [hmul, LinearEquiv.symm_apply_apply]⟩⟩
  have hG_dist : (G.generatedBy : Set (Fin n → F)).hammingMinDist = d := by rw [hG_gen, hC₁_dist]
  obtain ⟨B₁, hB₁, hirr⟩ := exists_isUnit_irreducible_charpoly (F := F) (by omega : 2 ≤ k)
  exact ⟨G, B₁, hG_li, hG_dist, hB₁, hirr,
    sbdhOptimal_typeIIGRC_of_solomonStiffler hk₁_pos hk₁_lt hΔ hne hn hG_li hG_dist hB₁ hirr⟩

private lemma subBlockMinDist_le_card_of_mem {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    {C : TauCeti.LinearCode F (Fin (m * n))} (T : Finset (Fin m)) {w : Fin (m * n) → F}
    (hw : w ∈ C) {r₀ : Fin m} (hr₀ : r₀ ∈ T) {j₀ : Fin n}
    (hne : w (finProdFinEquiv (r₀, j₀)) ≠ 0) :
    subBlockMinDist C T.card ≤
      (Finset.univ.filter fun j : Fin n ↦ ∃ r ∈ T, w (finProdFinEquiv (r, j)) ≠ 0).card := by
  obtain ⟨s₀, hs₀⟩ : r₀ ∈ Set.range (T.orderEmbOfFin rfl) :=
    (Finset.range_orderEmbOfFin T rfl).symm ▸ hr₀
  let y : Fin (T.card * n) → F := fun idx ↦
    let p := finProdFinEquiv.symm idx; w (finProdFinEquiv (T.orderEmbOfFin rfl p.1, p.2))
  have hy_mem : y ∈ subBlockCodeFinset C T :=
    mem_subBlockCodeFinset.mpr ⟨w, hw, fun s j ↦ by dsimp only [y]; rw [Equiv.symm_apply_apply]⟩
  have hy_ne : y ≠ 0 := fun h0 ↦ hne <| by
    have hj := congrFun h0 (finProdFinEquiv (s₀, j₀))
    dsimp only [y, Pi.zero_apply] at hj; rwa [Equiv.symm_apply_apply, hs₀] at hj
  have hsub_ne : subBlockCodeFinset C T ≠ ⊥ :=
    fun hb ↦ hy_ne (by rwa [hb, Submodule.mem_bot] at hy_mem)
  refine (subBlockMinDist_le C rfl).trans
    (((le_blockMinDist_iff_blockWeight hsub_ne).mp le_rfl y hy_mem hy_ne).trans_eq ?_)
  rw [blockWeight_def]; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨T.orderEmbOfFin rfl s, T.orderEmbOfFin_mem rfl s,
      by dsimp only [y] at hs; rwa [Equiv.symm_apply_apply] at hs⟩,
    fun ⟨r, hr, hwr⟩ ↦ by
      obtain ⟨s, rfl⟩ : r ∈ Set.range (T.orderEmbOfFin rfl) :=
        (Finset.range_orderEmbOfFin T rfl).symm ▸ hr
      exact ⟨s, by dsimp only [y]; rwa [Equiv.symm_apply_apply]⟩⟩

private lemma zmod2_eq_ite_beq_c (x : ZMod 2) : x = if (x == 1) then 1 else 0 := by
  fin_cases x <;> rfl

private lemma zmod2_beq_one_eq_false_iff_c (x : ZMod 2) : (x == 1) = false ↔ x = 0 := by
  revert x; decide

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> [exact absurd rfl h; rfl]

private lemma forall_fin3_ne_zero_zmod2 {P : (Fin 3 → ZMod 2) → Prop}
    (h : ∀ b₀ b₁ b₂ : Bool, (b₀ || b₁ || b₂) = true → P (fun i ↦ match i.1 with
      | 0 => if b₀ then 1 else 0 | 1 => if b₁ then 1 else 0 | _ => if b₂ then 1 else 0)) :
    ∀ u : Fin 3 → ZMod 2, u ≠ 0 → P u := fun u hu ↦ by
  have heq : u = fun i ↦ match i.1 with
      | 0 => if u 0 == 1 then 1 else 0 | 1 => if u 1 == 1 then 1 else 0
      | _ => if u 2 == 1 then 1 else 0 := by
    ext i; fin_cases i <;> exact zmod2_eq_ite_beq_c _
  rw [heq]; refine h (u 0 == 1) (u 1 == 1) (u 2 == 1) (by
    by_contra hf; simp only [Bool.not_eq_true, Bool.or_eq_false_iff, zmod2_beq_one_eq_false_iff_c]
      at hf; exact hu (by ext i; fin_cases i <;> simp [hf.1.1, hf.1.2, hf.2]))

private lemma forall_fin4_ne_zero_zmod2_c {P : (Fin 4 → ZMod 2) → Prop}
    (h : ∀ b₀ b₁ b₂ b₃ : Bool, (b₀ || b₁ || b₂ || b₃) = true → P (fun i ↦ match i.1 with
      | 0 => if b₀ then 1 else 0 | 1 => if b₁ then 1 else 0
      | 2 => if b₂ then 1 else 0 | _ => if b₃ then 1 else 0)) :
    ∀ u : Fin 4 → ZMod 2, u ≠ 0 → P u := fun u hu ↦ by
  have heq : u = fun i ↦ match i.1 with
      | 0 => if u 0 == 1 then 1 else 0 | 1 => if u 1 == 1 then 1 else 0
      | 2 => if u 2 == 1 then 1 else 0 | _ => if u 3 == 1 then 1 else 0 := by
    ext i; fin_cases i <;> exact zmod2_eq_ite_beq_c _
  rw [heq]; refine h (u 0 == 1) (u 1 == 1) (u 2 == 1) (u 3 == 1) (by
    by_contra hf; simp only [Bool.not_eq_true, Bool.or_eq_false_iff, zmod2_beq_one_eq_false_iff_c]
      at hf; exact hu (by ext i; fin_cases i <;> simp [hf.1.1.1, hf.1.1.2, hf.1.2, hf.2]))

private lemma forall_fin6_ne_zero_zmod2 {P : (Fin 6 → ZMod 2) → Prop}
    (h : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool, (b₀ || b₁ || b₂ || b₃ || b₄ || b₅) = true →
      P (fun i ↦ match i.1 with
        | 0 => if b₀ then 1 else 0 | 1 => if b₁ then 1 else 0 | 2 => if b₂ then 1 else 0
        | 3 => if b₃ then 1 else 0 | 4 => if b₄ then 1 else 0 | _ => if b₅ then 1 else 0)) :
    ∀ u : Fin 6 → ZMod 2, u ≠ 0 → P u := fun u hu ↦ by
  have heq : u = fun i ↦ match i.1 with
      | 0 => if u 0 == 1 then 1 else 0 | 1 => if u 1 == 1 then 1 else 0
      | 2 => if u 2 == 1 then 1 else 0 | 3 => if u 3 == 1 then 1 else 0
      | 4 => if u 4 == 1 then 1 else 0 | _ => if u 5 == 1 then 1 else 0 := by
    ext i; fin_cases i <;> exact zmod2_eq_ite_beq_c _
  rw [heq]; refine h (u 0 == 1) (u 1 == 1) (u 2 == 1) (u 3 == 1) (u 4 == 1) (u 5 == 1) (by
    by_contra hf; simp only [Bool.not_eq_true, Bool.or_eq_false_iff, zmod2_beq_one_eq_false_iff_c]
      at hf; exact hu (by ext i; fin_cases i <;>
        simp [hf.1.1.1.1.1, hf.1.1.1.1.2, hf.1.1.1.2, hf.1.1.2, hf.1.2, hf.2]))

private lemma hammingMinDist_generatedBy_eq_c {k n : ℕ}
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

private lemma irreducible_of_natDegree_three_zmod2 {f : (ZMod 2)[X]} (hdeg : f.natDegree = 3)
    (h0 : f.eval 0 ≠ 0) (h1 : f.eval 1 ≠ 0) : Irreducible f := by
  have hf_ne : f ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hdeg; omega
  rw [irreducible_iff]
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  by_contra hboth; push Not at hboth; rcases hboth with ⟨hna, hnb⟩
  have ha0 : a ≠ 0 := fun h ↦ hf_ne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hf_ne (by rw [hab, h, mul_zero])
  have hpos : ∀ {p : (ZMod 2)[X]}, p ≠ 0 → ¬ IsUnit p → 1 ≤ p.natDegree := fun {p} hp0 hnp ↦ by
    by_contra hle; have hpC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)
    have hc0 : p.coeff 0 ≠ 0 := fun h ↦ hp0 (by rw [hpC, h, map_zero])
    exact hnp (hpC ▸ Polynomial.isUnit_C.mpr hc0.isUnit)
  have ha_pos := hpos ha0 hna; have hb_pos := hpos hb0 hnb
  have hsum : a.natDegree + b.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  have hdeg1_false : ∀ p : (ZMod 2)[X], p.natDegree = 1 → p.eval 0 ≠ 0 → p.eval 1 ≠ 0 → False :=
    fun p hp1 hp0 hp1' ↦ by
      have hp_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hp1.le
      have hlc : p.coeff 1 ≠ 0 := by
        rw [← hp1, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_ne_zero]
        rintro rfl; exact Nat.one_ne_zero hp1.symm
      have hc1 : p.coeff 1 = 1 := zmod2_eq_one_of_ne_zero hlc
      have hc0 : p.coeff 0 = 1 := zmod2_eq_one_of_ne_zero
        (Polynomial.coeff_zero_eq_eval_zero p ▸ hp0)
      exact hp1' ((by rw [hp_eq, hc1, hc0]; simp : p.eval 1 = (1 : ZMod 2) + 1).trans (by decide))
  rcases (by omega : a.natDegree = 1 ∨ b.natDegree = 1) with ha1 | hb1
  · exact hdeg1_false a ha1 (fun h ↦ h0 (by rw [hab, Polynomial.eval_mul, h, zero_mul]))
      (fun h ↦ h1 (by rw [hab, Polynomial.eval_mul, h, zero_mul]))
  · exact hdeg1_false b hb1 (fun h ↦ h0 (by rw [hab, Polynomial.eval_mul, h, mul_zero]))
      (fun h ↦ h1 (by rw [hab, Polynomial.eval_mul, h, mul_zero]))

/-- **Statement discrepancy counterexample 1 to Theorem 8 (`\label{cor_SS-deduce}`, `k₁ = 1,
Δ = q - 1`)**: at `F = ZMod 2`, `k = 3`, `k₁ = 1`, `Δ = 1 = q - 1` (`n = 5`, `d = 2`), a full-length
code `G` paired with the irreducible companion matrix `B₁` of `X^3 + X + 1` has
`subBlockMinDist C 2 = 3`, whereas another `[5, 3, 2]_2` generator matrix `G'` yields a regular
non-degenerate `[(5, 2), 3, 4]_2` Type-II GRC, refuting `IsSBDHOptimalTypeII C`. -/
theorem counterexample_theorem8_k1_eq_one_delta_max :
    ∃ (G : Matrix (Fin 3) (Fin 5) (ZMod 2)) (B₁ : Matrix (Fin 3) (Fin 3) (ZMod 2)),
      (2 ^ 3 - 2 ^ 1) / (2 - 1) - 1 = 5 ∧ 2 ^ (3 - 1) - 2 ^ (1 - 1) - 1 = 2 ∧
        LinearIndependent (ZMod 2) G.row ∧ IsFullLength (G.generatedBy : Set (Fin 5 → ZMod 2)) ∧
        (G.generatedBy : Set (Fin 5 → ZMod 2)).hammingMinDist = 2 ∧
        IsUnit B₁ ∧ Irreducible B₁.charpoly ∧
        (∀ v : Fin 3 → ZMod 2, v ≠ 0 → ∀ c : ZMod 2, B₁ *ᵥ v ≠ c • v) ∧
        subBlockMinDist (typeIIGRCCode G (fun r : Fin 3 ↦ B₁ ^ r.1)) 2 = 3 ∧
        ¬ IsSBDHOptimalTypeII (typeIIGRCCode G (fun r : Fin 3 ↦ B₁ ^ r.1)) := by
  let G : Matrix (Fin 3) (Fin 5) (ZMod 2) := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 2 => 1 | 2, 3 => 1 | 2, 4 => 1 | _, _ => 0
  let G' : Matrix (Fin 3) (Fin 5) (ZMod 2) := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 0, 3 => 1 | 1, 1 => 1 | 1, 3 => 1 | 1, 4 => 1 | 2, 2 => 1 | 2, 4 => 1 | _, _ => 0
  let B₁ : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 1 => 1 | 1, 2 => 1 | 2, 0 => 1 | 2, 1 => 1 | _, _ => 0
  let B₂ : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 2 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 1 => 1 | 2, 2 => 1 | _, _ => 0
  have hG_li : LinearIndependent (ZMod 2) G.row := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have h0 : g 0 = 0 := by simpa [G, Fin.sum_univ_three] using congrFun hg 1
    have h1 : g 1 = 0 := by simpa [G, Fin.sum_univ_three] using congrFun hg 2
    have h2 : g 2 = 0 := by simpa [G, Fin.sum_univ_three] using congrFun hg 3
    intro i; fin_cases i <;> assumption
  have hG'_li : LinearIndependent (ZMod 2) G'.row := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have h0 : g 0 = 0 := by simpa [G', Fin.sum_univ_three] using congrFun hg 0
    have h1 : g 1 = 0 := by simpa [G', Fin.sum_univ_three] using congrFun hg 1
    have h2 : g 2 = 0 := by simpa [G', Fin.sum_univ_three] using congrFun hg 2
    intro i; fin_cases i <;> assumption
  have hfull : IsFullLength (G.generatedBy : Set (Fin 5 → ZMod 2)) :=
    (isFullLength_iff _).mpr fun j ↦ by
      fin_cases j
      · exact ⟨G.row 0, Matrix.row_mem_generatedBy G 0, by decide⟩
      · exact ⟨G.row 0, Matrix.row_mem_generatedBy G 0, by decide⟩
      · exact ⟨G.row 1, Matrix.row_mem_generatedBy G 1, by decide⟩
      · exact ⟨G.row 2, Matrix.row_mem_generatedBy G 2, by decide⟩
      · exact ⟨G.row 2, Matrix.row_mem_generatedBy G 2, by decide⟩
  have hG_dist : (G.generatedBy : Set (Fin 5 → ZMod 2)).hammingMinDist = 2 :=
    hammingMinDist_generatedBy_eq_c G 2 (i₀ := 0) (fun h ↦ absurd (congrFun h 0) (by decide))
      (by decide) (forall_fin3_ne_zero_zmod2 fun b₀ b₁ b₂ _ ↦ by
        cases b₀ <;> cases b₁ <;> cases b₂ <;> first | contradiction | decide)
  have hf_irr : Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) :=
    irreducible_of_natDegree_three_zmod2 (by compute_degree!) (by simp)
      (by have hev : (X ^ 3 + X + 1 : (ZMod 2)[X]).eval 1 = (1 : ZMod 2) + 1 + 1 := by simp
          rw [hev]; decide)
  have hB₂ : B₁ * B₁ = B₂ := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hB₃ : B₂ * B₁ + B₁ + 1 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have haeval : Polynomial.aeval B₁ (X ^ 3 + X + 1 : (ZMod 2)[X]) = 0 := by
    rw [map_add, map_add, map_pow, Polynomial.aeval_X, map_one]
    have hp3 : B₁ ^ 3 = B₂ * B₁ := by simp [pow_succ, ← hB₂]
    rw [hp3, hB₃]
  have hf_monic : (X ^ 3 + X + 1 : (ZMod 2)[X]).Monic := by monicity!
  have hchar : B₁.charpoly = X ^ 3 + X + 1 := by
    have hmin : minpoly (ZMod 2) B₁ = X ^ 3 + X + 1 := by
      rcases hf_irr.dvd_iff.mp (minpoly.dvd (ZMod 2) B₁ haeval) with hu | hassoc
      · exact absurd hu (minpoly.not_isUnit (ZMod 2) B₁)
      · exact Polynomial.eq_of_monic_of_associated
          (minpoly.monic ⟨_, hf_monic, haeval⟩) hf_monic hassoc.symm
    obtain ⟨q, hq⟩ : X ^ 3 + X + 1 ∣ B₁.charpoly := hmin ▸ Matrix.minpoly_dvd_charpoly B₁
    have hcm := Matrix.charpoly_monic B₁
    have hq_ne : q ≠ 0 := fun h0 ↦ hcm.ne_zero (by rw [hq, h0, mul_zero])
    have hd_char : B₁.charpoly.natDegree = 3 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hd_f : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
    have hq_deg : q.natDegree = 0 := by
      rw [hq, Polynomial.natDegree_mul hf_monic.ne_zero hq_ne, hd_f] at hd_char; omega
    have hq_monic : q.Monic := by
      have hlc := Polynomial.leadingCoeff_mul (X ^ 3 + X + 1) q
      rw [← hq, hcm.leadingCoeff, hf_monic.leadingCoeff, one_mul] at hlc; exact hlc.symm
    rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg, mul_one]
  have hirr : Irreducible B₁.charpoly := hchar ▸ hf_irr
  have hB₁_unit : IsUnit B₁ := isUnit_of_irreducible_charpoly (by decide : 2 ≤ 3) hirr
  have hno_eig : ∀ v : Fin 3 → ZMod 2, v ≠ 0 → ∀ c : ZMod 2, B₁ *ᵥ v ≠ c • v := by
    intro v hv c heig
    have h1 : B₁ *ᵥ (B₁ *ᵥ v) = (c * c) • v := by rw [heig, Matrix.mulVec_smul, heig, smul_smul]
    have h2 : (B₂ * B₁) *ᵥ v = (c * c * c) • v := by
      rw [← hB₂, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1,
        Matrix.mulVec_smul, heig, smul_smul, mul_comm]
    have hsum := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 2) ↦ M *ᵥ v) hB₃
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, h2, heig]
      at hsum
    have hc1 : c * c * c + c + 1 = (1 : ZMod 2) := by fin_cases c <;> decide
    exact hv ((one_smul (ZMod 2) v).symm.trans (by rw [← hc1, add_smul, add_smul, one_smul, hsum]))
  let B : Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 2) := fun r ↦ B₁ ^ r.1
  let C := typeIIGRCCode G B
  obtain ⟨_, _, _, hdim, hge⟩ :=
    subBlockMinDist_regularTypeIIGRC_irreducible_charpoly_ge (by decide : 1 ≤ 3) le_rfl hG_li
      hB₁_unit hirr
  have hd2_ge : 3 ≤ subBlockMinDist C 2 := by
    have h := hge 2 (by decide) (by decide); rw [hG_dist, ZMod.card] at h
    exact (by rw [TauCeti.griesmerBound_def]; decide : 3 ≤ TauCeti.griesmerBound 2 2 2).trans h
  have hd2_le : subBlockMinDist C 2 ≤ 3 := by
    let T₀ : Finset (Fin 3) := {0, 1}
    let w₀ := (typeIIGRCGenMatrix G B).row 0
    have hw₀ : w₀ ∈ C := by
      change w₀ ∈ typeIIGRCCode G B; rw [typeIIGRCCode_def]
      exact Matrix.row_mem_generatedBy (typeIIGRCGenMatrix G B) 0
    have hle := subBlockMinDist_le_card_of_mem T₀ hw₀ (r₀ := 0) (by decide) (j₀ := 0) (by decide)
    rw [show T₀.card = 2 by decide] at hle
    refine hle.trans ((Finset.card_le_card (t := ({0, 1, 2} : Finset (Fin 5))) fun j hj ↦ ?_
      ).trans_eq (by decide))
    obtain ⟨r, hr, hs⟩ := (Finset.mem_filter.mp hj).2
    rcases (by simpa [T₀] using hr : r = 0 ∨ r = 1) with rfl | rfl
    · dsimp only [w₀] at hs
      rw [Matrix.row_apply, typeIIGRCGenMatrix_apply, show B 0 = 1 from rfl, Matrix.one_mul] at hs
      fin_cases j <;> first | exact absurd hs (by decide) | decide
    · dsimp only [w₀] at hs
      rw [Matrix.row_apply, typeIIGRCGenMatrix_apply, show B 1 = B₁ by simp [B]] at hs
      have hBG : (B₁ * G) 0 j = G 1 j := by simp [Matrix.mul_apply, Fin.sum_univ_three, B₁]
      rw [hBG] at hs; fin_cases j <;> first | exact absurd hs (by decide) | decide
  have hd2_eq : subBlockMinDist C 2 = 3 := le_antisymm hd2_le hd2_ge
  have hnot_opt : ¬ IsSBDHOptimalTypeII C := by
    rw [isSBDHOptimalTypeII_def]; intro hopt; apply hopt 2 (by decide) (by decide)
    let B' : Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 2) := fun r ↦ if r.1 = 0 then 1 else B₁
    have hB'_eq : B' = fun r : Fin 2 ↦ B₁ ^ r.1 := by ext r i j; fin_cases r <;> simp [B']
    obtain ⟨hreg', _, hnd', hdim', _⟩ :=
      subBlockMinDist_regularTypeIIGRC_irreducible_charpoly_ge (by decide : 1 ≤ 2)
        (by decide : 2 ≤ 3) hG'_li hB₁_unit hirr
    have htype' : IsTypeIIGRC B' := hB'_eq ▸ ((isRegularTypeIIGRC_def _).mp hreg').1
    have hnd'' : IsNonDegenerateTypeIIGRC B' := hB'_eq ▸ hnd'
    have hdim'' : Module.finrank (ZMod 2) (typeIIGRCCode G' B') = 3 := hB'_eq ▸ hdim'
    have hd'_eq : blockMinDist 2 5 (typeIIGRCCode G' B' : Set (Fin (2 * 5) → ZMod 2)) = 4 := by
      have hne' : typeIIGRCCode G' B' ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hdim''; omega
      refine le_antisymm ?_ ((le_blockMinDist_iff_blockWeight hne').mpr fun w hw hw0 ↦ ?_)
      · have hr0 : (typeIIGRCGenMatrix G' B').row 0 ≠ 0 :=
          fun h ↦ absurd (congrFun h 0) (by decide)
        have hmem0 : (typeIIGRCGenMatrix G' B').row 0 ∈ typeIIGRCCode G' B' := by
          rw [typeIIGRCCode_def]; exact Matrix.row_mem_generatedBy (typeIIGRCGenMatrix G' B') 0
        exact ((le_blockMinDist_iff_blockWeight hne').mp le_rfl _ hmem0 hr0).trans_eq (by decide)
      · obtain ⟨u, rfl⟩ := mem_typeIIGRCCode.mp hw
        exact forall_fin3_ne_zero_zmod2
          (P := fun u ↦ 4 ≤ blockWeight 2 5 (u ᵥ* typeIIGRCGenMatrix G' B'))
          (fun b₀ b₁ b₂ _ ↦ by
            cases b₀ <;> cases b₁ <;> cases b₂ <;> first | contradiction | decide)
          u (fun h ↦ hw0 (by simp [h]))
    generalize hk' : Module.finrank (ZMod 2) C = k'
    change Module.finrank (ZMod 2) C = 3 at hdim; rw [hdim] at hk'; subst hk'
    exact ⟨G', B', hG'_li, htype', hnd'', hdim'', by rw [hd'_eq, hd2_eq]⟩
  exact ⟨G, B₁, by decide, by decide, hG_li, hfull, hG_dist, hB₁_unit, hirr, hno_eig,
    hd2_eq, hnot_opt⟩

/-- **Statement discrepancy counterexample 2 to Theorem 8 (`\label{cor_SS-deduce}`, reducible
charpoly with no eigenvalue in `𝔽_q`)**: at `F = ZMod 2`, `k = 4`, `k₁ = 2`, `Δ = 0` (`n = 12`,
`d = 6`), a punctured Simplex `[12, 4, 6]_2` Griesmer code `G` paired with `B₁ = diag(C₂, C₂) ∈
GL_4(𝔽_2)` has no left or right eigenvalue in `ZMod 2`, yet `¬ Irreducible B₁.charpoly` and
`subBlockMinDist C 2 ≤ 6 < 9 = griesmerBound 2 2 6`. -/
theorem counterexample_theorem8_reducible_no_eigenvalue :
    ∃ (G : Matrix (Fin 4) (Fin 12) (ZMod 2)) (B₁ : Matrix (Fin 4) (Fin 4) (ZMod 2)),
      (2 ^ 4 - 2 ^ 2) / (2 - 1) - 0 = 12 ∧ 2 ^ (4 - 1) - 2 ^ (2 - 1) - 0 = 6 ∧
        LinearIndependent (ZMod 2) G.row ∧
        (G.generatedBy : Set (Fin 12 → ZMod 2)).hammingMinDist = 6 ∧ IsUnit B₁ ∧
        (∀ v : Fin 4 → ZMod 2, v ≠ 0 → ∀ c : ZMod 2, B₁ *ᵥ v ≠ c • v ∧ v ᵥ* B₁ ≠ c • v) ∧
        ¬ Irreducible B₁.charpoly ∧
        subBlockMinDist (typeIIGRCCode G (fun r : Fin 4 ↦ B₁ ^ r.1)) 2 <
          TauCeti.griesmerBound 2 2 6 := by
  let G : Matrix (Fin 4) (Fin 12) (ZMod 2) := Matrix.of fun i j ↦ match i.1, j.1 / 4, j.1 % 4 with
    | 0, 0, _ => 1 | 0, 2, _ => 1 | 1, 1, _ => 1 | 1, 2, _ => 1
    | 2, _, 1 => 1 | 2, _, 3 => 1 | 3, _, 2 => 1 | 3, _, 3 => 1 | _, _, _ => 0
  let B₁ : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 3 => 1 | 3, 2 => 1 | 3, 3 => 1 | _, _ => 0
  have hG_li : LinearIndependent (ZMod 2) G.row := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have h0 : g 0 = 0 := by simpa [G, Fin.sum_univ_four] using congrFun hg 0
    have h1 : g 1 = 0 := by simpa [G, Fin.sum_univ_four] using congrFun hg 4
    have h2 : g 2 = 0 := by simpa [G, Fin.sum_univ_four, h0] using congrFun hg 1
    have h3 : g 3 = 0 := by simpa [G, Fin.sum_univ_four, h0] using congrFun hg 2
    intro i; fin_cases i <;> assumption
  have hG_dist : (G.generatedBy : Set (Fin 12 → ZMod 2)).hammingMinDist = 6 :=
    hammingMinDist_generatedBy_eq_c G 6 (i₀ := 2) (fun h ↦ absurd (congrFun h 1) (by decide))
      (by decide) (forall_fin4_ne_zero_zmod2_c fun b₀ b₁ b₂ b₃ _ ↦ by
        cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> first | contradiction | decide)
  have hmin_eq : B₁ * B₁ + B₁ + 1 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hinv_r : B₁ * (B₁ + 1) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hinv_l : (B₁ + 1) * B₁ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hB₁_unit : IsUnit B₁ := ⟨⟨B₁, B₁ + 1, hinv_r, hinv_l⟩, rfl⟩
  have hB₁_cube : B₁ ^ 3 = 1 := by
    have hsq : B₁ * B₁ = B₁ + 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
    calc B₁ ^ 3 = B₁ * B₁ * B₁ := by simp [pow_succ, Matrix.mul_assoc]
      _ = 1 := by rw [hsq, hinv_l]
  have hno_eig : ∀ v : Fin 4 → ZMod 2, v ≠ 0 → ∀ c : ZMod 2,
      B₁ *ᵥ v ≠ c • v ∧ v ᵥ* B₁ ≠ c • v := by
    intro v hv c; have hc1 : c * c + c + 1 = (1 : ZMod 2) := by fin_cases c <;> decide
    refine ⟨fun hr ↦ hv ?_, fun hl ↦ hv ?_⟩
    · have h2 : (B₁ * B₁) *ᵥ v = (c * c) • v := by
        rw [← Matrix.mulVec_mulVec, hr, Matrix.mulVec_smul, hr, smul_smul]
      have hs := congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod 2) ↦ M *ᵥ v) hmin_eq
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, h2, hr] at hs
      exact (one_smul (ZMod 2) v).symm.trans (by rw [← hc1, add_smul, add_smul, one_smul, hs])
    · have h2 : v ᵥ* (B₁ * B₁) = (c * c) • v := by
        rw [← Matrix.vecMul_vecMul, hl, Matrix.smul_vecMul, hl, smul_smul]
      have hs := congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod 2) ↦ v ᵥ* M) hmin_eq
      rw [Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_zero, h2, hl] at hs
      exact (one_smul (ZMod 2) v).symm.trans (by rw [← hc1, add_smul, add_smul, one_smul, hs])
  let B : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2) := fun r ↦ B₁ ^ r.1
  have hnot_irr : ¬ Irreducible B₁.charpoly := fun hirr ↦ by
    have hnd := (isProjectivelyInvertible_pow_of_irreducible_charpoly le_rfl hirr
      ).isNonDegenerateTypeIIGRC (by decide : 1 ≤ 4)
    rw [isNonDegenerateTypeIIGRC_def, Fintype.linearIndependent_iff] at hnd
    let α : Fin 4 → ZMod 2 := fun r ↦ if r.1 = 3 then 0 else 1
    have hsum : ∑ r : Fin 4, α r • B r = 0 := by
      ext i j; simp only [Fin.sum_univ_four, Fin.isValue, α, B, Fin.val_zero, pow_zero,
        Fin.val_one, pow_one, Fin.val_two, sq B₁, show (3 : Fin 4).1 = 3 from rfl, ite_true,
        zero_smul, add_zero]
      simpa [one_smul, add_assoc, add_comm, add_left_comm] using congrFun (congrFun hmin_eq i) j
    exact one_ne_zero (hnd α hsum 0)
  let C := typeIIGRCCode G B
  have hd2_lt : subBlockMinDist C 2 < TauCeti.griesmerBound 2 2 6 := by
    let T₀ : Finset (Fin 4) := {0, 3}
    let w₀ := (typeIIGRCGenMatrix G B).row 2
    have hw₀ : w₀ ∈ C := by
      change w₀ ∈ typeIIGRCCode G B; rw [typeIIGRCCode_def]
      exact Matrix.row_mem_generatedBy (typeIIGRCGenMatrix G B) 2
    have hB_row : ∀ r : Fin 4, r = 0 ∨ r = 3 → ∀ j : Fin 12,
        w₀ (finProdFinEquiv (r, j)) = G.row 2 j := fun r hr j ↦ by
      have hBr : B r = 1 := by rcases hr with rfl | rfl <;> [rfl; exact hB₁_cube]
      dsimp only [w₀]; rw [Matrix.row_apply, typeIIGRCGenMatrix_apply, hBr, Matrix.one_mul]; rfl
    have hle := subBlockMinDist_le_card_of_mem T₀ hw₀ (r₀ := 0) (by decide) (j₀ := 1)
      (by rw [hB_row 0 (Or.inl rfl) 1]; decide)
    rw [show T₀.card = 2 by decide] at hle
    have hset : (Finset.univ.filter fun j : Fin 12 ↦
        ∃ r ∈ T₀, w₀ (finProdFinEquiv (r, j)) ≠ 0) =
        Finset.univ.filter (fun j : Fin 12 ↦ G.row 2 j ≠ 0) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨r, hr, hs⟩ ↦ ?_, fun hj ↦ ⟨0, by decide, (hB_row 0 (Or.inl rfl) j).symm ▸ hj⟩⟩
      rcases (by simpa [T₀] using hr : r = 0 ∨ r = 3) with rfl | rfl
      · rwa [hB_row 0 (Or.inl rfl) j] at hs
      · rwa [hB_row 3 (Or.inr rfl) j] at hs
    rw [hset] at hle
    have hcard6 : (Finset.univ.filter fun j : Fin 12 ↦ G.row 2 j ≠ 0).card = 6 := by decide
    have hg9 : TauCeti.griesmerBound 2 2 6 = 9 := by rw [TauCeti.griesmerBound_def]; decide
    omega
  exact ⟨G, B₁, by decide, by decide, hG_li, hG_dist, hB₁_unit, hno_eig, hnot_irr, hd2_lt⟩

/-- **Example 7 — SBDH-optimal $[(24, 5), 5, 24]_2$ Solomon–Stiffler Type-II GRC**
(lines 1720–1725): setting `q = 2, k = 5, k₁ = 3, Δ = 0` (`n = 24, d = 12`) in Theorem 8 yields a
regular projectively invertible `[(24, 5), 5, 24]_2` Type-II GRC `C` with SBDH
`(12, 18, 21, 23, 24)`, optimal sub-block codes, `OutperformsExtensionField` at `r = 2, 4`, and
`IsBlockMDS C`. -/
theorem example7_twentyfour_five_typeIIGRC :
    ∃ (G : Matrix (Fin 5) (Fin 24) (ZMod 2)) (B₁ : Matrix (Fin 5) (Fin 5) (ZMod 2)),
      let B : Fin 5 → Matrix (Fin 5) (Fin 5) (ZMod 2) := fun r ↦ B₁ ^ r.1
      let C := typeIIGRCCode G B
      IsRegularTypeIIGRC B ∧ IsProjectivelyInvertible B ∧ IsNonDegenerateTypeIIGRC B ∧
        Module.finrank (ZMod 2) C = 5 ∧
        subBlockMinDist C 1 = 12 ∧ subBlockMinDist C 2 = 18 ∧ subBlockMinDist C 3 = 21 ∧
        subBlockMinDist C 4 = 23 ∧ subBlockMinDist C 5 = 24 ∧
        (∀ T : Finset (Fin 5), 1 ≤ T.card → IsOptimalBlockCode (subBlockCodeFinset C T)) ∧
        IsSBDHOptimalTypeII C ∧
        (∀ T : Finset (Fin 5), T.card = 2 → OutperformsExtensionField (subBlockCodeFinset C T)) ∧
        (∀ T : Finset (Fin 5), T.card = 4 → OutperformsExtensionField (subBlockCodeFinset C T)) ∧
        IsBlockMDS C := by
  obtain ⟨G, B₁, hG_li, _, _, _, hreg, hproj, hnd, hdim, hr_eq, hT_opt, hsbdh⟩ :=
    exists_sbdhOptimal_solomonStiffler_typeIIGRC (F := ZMod 2) (k := 5) (k₁ := 3) (Δ := 0) (n := 24)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  let B : Fin 5 → Matrix (Fin 5) (Fin 5) (ZMod 2) := fun r ↦ B₁ ^ r.1
  let C := typeIIGRCCode G B
  have htype : IsTypeIIGRC B := ((isRegularTypeIIGRC_def B).mp hreg).1
  have hd_val : 2 ^ (5 - 1) - 2 ^ (3 - 1) - 0 = 12 := rfl
  have hr_eval : ∀ r, 1 ≤ r → r ≤ 5 → subBlockMinDist C r = TauCeti.griesmerBound 2 r 12 := by
    intro r hr1 hr5; have h := hr_eq r hr1 hr5; rwa [ZMod.card, hd_val] at h
  refine ⟨G, B₁, hreg, hproj, hnd, hdim,
    (hr_eval 1 (by decide) (by decide)).trans (by rw [TauCeti.griesmerBound_def]; decide),
    (hr_eval 2 (by decide) (by decide)).trans (by rw [TauCeti.griesmerBound_def]; decide),
    (hr_eval 3 (by decide) (by decide)).trans (by rw [TauCeti.griesmerBound_def]; decide),
    (hr_eval 4 (by decide) (by decide)).trans (by rw [TauCeti.griesmerBound_def]; decide),
    (hr_eval 5 (by decide) (by decide)).trans (by rw [TauCeti.griesmerBound_def]; decide),
    fun T hT ↦ (hT_opt T hT).2, hsbdh, ?_, ?_, ?_⟩
  · intro T hT2
    rw [outperformsExtensionField_def, finrank_subBlockCodeFinset_typeIIGRCCode hG_li htype
      (by omega), (hT_opt T (by omega)).1, hT2, ZMod.card, hd_val,
      show TauCeti.griesmerBound 2 2 12 = 18 by rw [TauCeti.griesmerBound_def]; decide]
    rintro ⟨D, hD_dim, hD_dist⟩
    have hbg := blockGriesmerBound_le_mul_projSum (by decide : 1 ≤ 2)
      (fun hb : D = ⊥ ↦ by rw [hb, finrank_bot] at hD_dim; omega)
    rw [hD_dim, hD_dist, ZMod.card] at hbg
    change blockGriesmerBound 2 2 6 18 ≤ 24 * projSum 2 2 at hbg
    have hv : blockGriesmerBound 2 2 6 18 = 73 ∧ 24 * projSum 2 2 = 72 := by decide
    omega
  · intro T hT4
    rw [outperformsExtensionField_def, finrank_subBlockCodeFinset_typeIIGRCCode hG_li htype
      (by omega), (hT_opt T (by omega)).1, hT4, ZMod.card, hd_val,
      show TauCeti.griesmerBound 2 4 12 = 23 by rw [TauCeti.griesmerBound_def]; decide]
    rintro ⟨D, hD_dim, hD_dist⟩
    have hbg := blockGriesmerBound_le_mul_projSum (by decide : 1 ≤ 4)
      (fun hb : D = ⊥ ↦ by rw [hb, finrank_bot] at hD_dim; omega)
    rw [hD_dim, hD_dist, ZMod.card] at hbg
    change blockGriesmerBound 2 4 8 23 ≤ 24 * projSum 2 4 at hbg
    have hv : blockGriesmerBound 2 4 8 23 = 368 ∧ 24 * projSum 2 4 = 360 := by decide
    omega
  · rw [isBlockMDS_def]
    have hC_ne : C ≠ ⊥ := fun hb ↦ by
      change Module.finrank (ZMod 2) C = 5 at hdim; rw [hb, finrank_bot] at hdim; omega
    have hd5 : blockMinDist 5 24 (C : Set (Fin (5 * 24) → ZMod 2)) = 24 :=
      (subBlockMinDist_self C).symm.trans
        ((hr_eval 5 (by decide) (by decide)).trans (by rw [TauCeti.griesmerBound_def]; decide))
    exact ⟨by decide, hC_ne, by change Module.finrank (ZMod 2) C = 5 at hdim; rw [hd5, hdim]⟩

end SolomonStifflerTypeII

end Papers.arxiv_2511_15207
