module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yolanda Cabrera Casado, Manuel Ladra,
   Andrés Pérez-Rodríguez, "Gonosomal algebras and operators associated to genetic systems with
   a single male genotype", arXiv:2502.06299, https://arxiv.org/abs/2502.06299. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.GonosomalAlgebra
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalised Wood Lemming XY System: Algebra, Operator, and Fixed Points

Formalization of the algebraic construction, simplified 2D reduction, and fixed-point analysis in
Section 4.1 of Cabrera Casado, Ladra, and Pérez-Rodríguez (`arXiv:2502.06299v1`), covering
Propositions 4.1–4.2, Corollary 4.3, and the explicit counterexamples showing the necessity of
`λ ≤ (n - 1) / 4` in Proposition 4.2(iii)(b) and Corollary 4.3.

## Main declarations

- `Papers.arxiv_2502_06299.genWoodLemmingGamma`,
  `Papers.arxiv_2502_06299.genWoodLemmingGammaT`,
  `Papers.arxiv_2502_06299.isGonosomalAlgebra_genWoodLemming`,
  `Papers.arxiv_2502_06299.genWoodLemmingOp`
- `Papers.arxiv_2502_06299.simplified2DOp`,
  `Papers.arxiv_2502_06299.embed2D`,
  `Papers.arxiv_2502_06299.isFixedPt_genWoodLemmingOp_iff`
- `Papers.arxiv_2502_06299.simplified2DOp_fixedPoints` (Proposition 4.1)
- `Papers.arxiv_2502_06299.simplified2DOp_nonneg_fixedPoints` (Proposition 4.2)
- `Papers.arxiv_2502_06299.genWoodLemmingOp_all_fixedPoints_nonneg_iff` (Corollary 4.3)
- `Papers.arxiv_2502_06299.genWoodLemmingOp_nonneg_fixedPoint_counterexample`,
  `Papers.arxiv_2502_06299.simplified2DOp_nonneg_fixedPoints_literal_false`,
  `Papers.arxiv_2502_06299.genWoodLemmingOp_all_fixedPoints_nonneg_literal_false`
-/

public section

namespace Papers.arxiv_2502_06299

open NonAssocAlgebra

section AlgebraAndOperator

/-- Female structure constants `γ_{i,j}` of the generalised wood lemming gonosomal algebra
(0-indexed, so `j = 0` corresponds to `f₁` and `j ≠ 0` corresponds to `f₂, ..., fₙ`). -/
@[expose] noncomputable def genWoodLemmingGamma {n : ℕ} [NeZero n] (γ : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  if j = 0 then γ i else (1 - 2 * γ i) / (n - 1)

theorem genWoodLemmingGamma_def {n : ℕ} [NeZero n] (γ : Fin n → ℝ) :
    genWoodLemmingGamma γ = fun i j ↦ if j = 0 then γ i else (1 - 2 * γ i) / (n - 1) := rfl

@[simp]
theorem genWoodLemmingGamma_apply {n : ℕ} [NeZero n] (γ : Fin n → ℝ) (i j : Fin n) :
    genWoodLemmingGamma γ i j = if j = 0 then γ i else (1 - 2 * γ i) / (n - 1) := rfl

/-- Male structure constants `γ̃ᵢ = γᵢ` of the generalised wood lemming gonosomal algebra. -/
@[expose] def genWoodLemmingGammaT {n : ℕ} (γ : Fin n → ℝ) (i : Fin n) : ℝ := γ i

theorem genWoodLemmingGammaT_def {n : ℕ} (γ : Fin n → ℝ) : genWoodLemmingGammaT γ = γ := rfl

@[simp]
theorem genWoodLemmingGammaT_apply {n : ℕ} (γ : Fin n → ℝ) (i : Fin n) :
    genWoodLemmingGammaT γ i = γ i := rfl

theorem cast_sub_one_pos {n : ℕ} (hn : 1 < n) : (0 : ℝ) < n - 1 := by
  have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn; linarith

theorem sum_erase_zero_const {n : ℕ} [NeZero n] (hn : 1 < n) (c : ℝ) :
    ∑ _j ∈ Finset.univ.erase (0 : Fin n), c = (n - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (le_of_lt hn), Nat.cast_one]

theorem sum_erase_le_half {n : ℕ} [NeZero n] (hn : 1 < n) (γ : Fin n → ℝ)
    (hγ : ∀ i : Fin n, 0 ≤ γ i ∧ γ i ≤ 1 / 2) :
    ∑ i ∈ Finset.univ.erase 0, γ i ≤ (n - 1) / 2 := by
  have hsum : ∑ i ∈ Finset.univ.erase (0 : Fin n), γ i ≤
      ∑ _i ∈ Finset.univ.erase (0 : Fin n), (1 / 2 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ (hγ i).2
  rw [sum_erase_zero_const hn] at hsum; linarith

theorem genWoodLemming_row_sum {n : ℕ} [NeZero n] (hn : 1 < n) (γ : Fin n → ℝ) (i : Fin n) :
    ∑ j : Fin n, genWoodLemmingGamma γ i j + genWoodLemmingGammaT γ i = 1 := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := ne_of_gt (cast_sub_one_pos hn)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
  have herase : ∑ j ∈ Finset.univ.erase (0 : Fin n), genWoodLemmingGamma γ i j =
      1 - 2 * γ i := by
    have hconst : ∀ j ∈ Finset.univ.erase (0 : Fin n),
        genWoodLemmingGamma γ i j = (1 - 2 * γ i) / (n - 1) := fun j hj ↦ by
      simp [Finset.ne_of_mem_erase hj]
    rw [Finset.sum_congr rfl hconst, sum_erase_zero_const hn]; field_simp [hn1]
  rw [herase]; simp only [genWoodLemmingGamma_apply, ↓reduceIte, genWoodLemmingGammaT_apply]; ring

/-- The structure constants of the generalised wood lemming system realize a gonosomal
`ℝ`-algebra of type `(n, 1)` on `GonosomalAlgebra ℝ n 1` with non-negative structure constants
whenever `1 < n` and `0 ≤ γ i ≤ 1 / 2`. -/
theorem isGonosomalAlgebra_genWoodLemming {n : ℕ} [NeZero n] (hn : 1 < n)
    (γ : Fin n → ℝ) (hγ : ∀ i : Fin n, 0 ≤ γ i ∧ γ i ≤ 1 / 2) :
    let g : Fin n → Fin 1 → Fin n → ℝ := fun i _ j ↦ genWoodLemmingGamma γ i j
    let gt : Fin n → Fin 1 → Fin 1 → ℝ := fun i _ _ ↦ genWoodLemmingGammaT γ i
    IsGonosomalAlgebra ℝ (GonosomalAlgebra ℝ n 1 g gt) n 1 ∧
      (∀ i p k, 0 ≤ g i p k) ∧ (∀ i p r, 0 ≤ gt i p r) := by
  intro g gt
  refine ⟨isGonosomalAlgebra_gonosomalAlgebra (by norm_num) n 1 g gt (fun i _ ↦ ?_),
    fun i _ j ↦ ?_, fun i _ _ ↦ (hγ i).1⟩
  · simpa [g, gt] using genWoodLemming_row_sum hn γ i
  · simp only [g, genWoodLemmingGamma_apply]
    split_ifs
    · exact (hγ i).1
    · exact div_nonneg (by linarith [(hγ i).2]) (le_of_lt (cast_sub_one_pos hn))

/-- The quadratic gonosomal evolution operator `V_{γ₁,...,γₙ}` associated with the generalised
wood lemming gonosomal algebra. -/
@[expose] noncomputable def genWoodLemmingOp {n : ℕ} [NeZero n] (γ : Fin n → ℝ)
    (z : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  (fun j ↦ if j = 0 then z.2 * ∑ i : Fin n, γ i * z.1 i
      else z.2 * ∑ i : Fin n, ((1 - 2 * γ i) / (n - 1)) * z.1 i,
    z.2 * ∑ i : Fin n, γ i * z.1 i)

theorem genWoodLemmingOp_def {n : ℕ} [NeZero n] (γ : Fin n → ℝ) :
    genWoodLemmingOp γ = fun z ↦
      (fun j ↦ if j = 0 then z.2 * ∑ i : Fin n, γ i * z.1 i
          else z.2 * ∑ i : Fin n, ((1 - 2 * γ i) / (n - 1)) * z.1 i,
        z.2 * ∑ i : Fin n, γ i * z.1 i) :=
  rfl

@[simp]
theorem genWoodLemmingOp_apply {n : ℕ} [NeZero n] (γ : Fin n → ℝ) (z : (Fin n → ℝ) × ℝ) :
    genWoodLemmingOp γ z =
      (fun j ↦ if j = 0 then z.2 * ∑ i : Fin n, γ i * z.1 i
          else z.2 * ∑ i : Fin n, ((1 - 2 * γ i) / (n - 1)) * z.1 i,
        z.2 * ∑ i : Fin n, γ i * z.1 i) :=
  rfl

/-- `genWoodLemmingOp γ` coincides with `singleMaleGonosomalOp` for the generalised wood lemming
structure constants. -/
theorem genWoodLemmingOp_eq_singleMaleGonosomalOp {n : ℕ} [NeZero n] (γ : Fin n → ℝ) :
    genWoodLemmingOp γ =
      singleMaleGonosomalOp (genWoodLemmingGamma γ) (genWoodLemmingGammaT γ) := by
  ext ⟨x, u⟩ j
  · simp only [genWoodLemmingOp_apply, singleMaleGonosomalOp_fst, genWoodLemmingGamma_apply]
    split_ifs <;> rfl
  · rfl

end AlgebraAndOperator

section Simplified2DSystem

/-- The simplified two-dimensional discrete-time dynamical system `SV_{n,γ,λ}`. -/
@[expose] noncomputable def simplified2DOp (n : ℕ) (γ l : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (γ * p.1 + l * p.2),
    p.1 * ((1 - 2 * γ) / (n - 1) * p.1 + (1 - 2 * l / (n - 1)) * p.2))

theorem simplified2DOp_def (n : ℕ) (γ l : ℝ) :
    simplified2DOp n γ l = fun p ↦
      (p.1 * (γ * p.1 + l * p.2),
        p.1 * ((1 - 2 * γ) / (n - 1) * p.1 + (1 - 2 * l / (n - 1)) * p.2)) :=
  rfl

@[simp]
theorem simplified2DOp_apply (n : ℕ) (γ l : ℝ) (p : ℝ × ℝ) :
    simplified2DOp n γ l p =
      (p.1 * (γ * p.1 + l * p.2),
        p.1 * ((1 - 2 * γ) / (n - 1) * p.1 + (1 - 2 * l / (n - 1)) * p.2)) :=
  rfl

/-- Embedding `(x, y) ↦ ((x, y, ..., y), x)` of 2D states into `(Fin n → ℝ) × ℝ`. -/
@[expose] def embed2D (n : ℕ) [NeZero n] (p : ℝ × ℝ) : (Fin n → ℝ) × ℝ :=
  (fun j ↦ if j = 0 then p.1 else p.2, p.1)

theorem embed2D_def (n : ℕ) [NeZero n] :
    embed2D n = fun p ↦ (fun j ↦ if j = 0 then p.1 else p.2, p.1) := rfl

@[simp]
theorem embed2D_fst (n : ℕ) [NeZero n] (p : ℝ × ℝ) (j : Fin n) :
    (embed2D n p).1 j = if j = 0 then p.1 else p.2 := rfl

@[simp]
theorem embed2D_snd (n : ℕ) [NeZero n] (p : ℝ × ℝ) :
    (embed2D n p).2 = p.1 := rfl

theorem embed2D_sum_gamma {n : ℕ} [NeZero n] (γ : Fin n → ℝ) (p : ℝ × ℝ) :
    ∑ i : Fin n, γ i * (embed2D n p).1 i =
      γ 0 * p.1 + (∑ i ∈ Finset.univ.erase 0, γ i) * p.2 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
  simp only [embed2D_fst, ↓reduceIte, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]

theorem embed2D_sum_complement {n : ℕ} [NeZero n] (hn : 1 < n) (γ : Fin n → ℝ) (p : ℝ × ℝ) :
    ∑ i : Fin n, ((1 - 2 * γ i) / (n - 1)) * (embed2D n p).1 i =
      ((1 - 2 * γ 0) * p.1 + (n - 1 - 2 * ∑ i ∈ Finset.univ.erase 0, γ i) * p.2) / (n - 1) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
  simp only [embed2D_fst, ↓reduceIte]
  have hterm : ∀ i ∈ Finset.univ.erase (0 : Fin n),
      ((1 - 2 * γ i) / (n - 1)) * (if i = 0 then p.1 else p.2) =
        ((1 - 2 * γ i) / (n - 1)) * p.2 := fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div,
    Finset.sum_sub_distrib, sum_erase_zero_const hn, ← Finset.mul_sum]; ring

private theorem genWoodLemmingOp_embed2D {n : ℕ} [NeZero n] (hn : 1 < n) (γ : Fin n → ℝ)
    (p : ℝ × ℝ) :
    genWoodLemmingOp γ (embed2D n p) =
      embed2D n (simplified2DOp n (γ 0) (∑ i ∈ Finset.univ.erase 0, γ i) p) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := ne_of_gt (cast_sub_one_pos hn)
  ext j
  · simp only [genWoodLemmingOp_apply, simplified2DOp_apply, embed2D_snd]
    rw [embed2D_sum_gamma, embed2D_sum_complement hn]; simp only [embed2D_fst]
    split_ifs
    · rfl
    · field_simp [hn1]
  · simp only [genWoodLemmingOp_apply, simplified2DOp_apply, embed2D_snd, embed2D_sum_gamma]

private theorem eq_embed2D_of_isFixedPt {n : ℕ} [NeZero n] (hn : 1 < n) (γ : Fin n → ℝ)
    {z : (Fin n → ℝ) × ℝ} (hfix : Function.IsFixedPt (genWoodLemmingOp γ) z) :
    z = embed2D n (z.1 0, z.1 ⟨1, hn⟩) := by
  have h0 : (genWoodLemmingOp γ z).1 0 = z.1 0 := congr_fun (congr_arg Prod.fst hfix) 0
  have hu : (genWoodLemmingOp γ z).2 = z.2 := congr_arg Prod.snd hfix
  have h1 : (genWoodLemmingOp γ z).1 ⟨1, hn⟩ = z.1 ⟨1, hn⟩ :=
    congr_fun (congr_arg Prod.fst hfix) ⟨1, hn⟩
  have h1ne : (⟨1, hn⟩ : Fin n) ≠ 0 := by simp [Fin.ext_iff]
  ext j
  · simp only [embed2D_fst]
    split_ifs with hj
    · subst hj; rfl
    · have hj_eq : (genWoodLemmingOp γ z).1 j = z.1 j := congr_fun (congr_arg Prod.fst hfix) j
      rw [← hj_eq, ← h1]; simp [genWoodLemmingOp, hj, h1ne]
  · simp only [embed2D_snd, ← h0, ← hu]; rfl

private theorem embed2D_ne_zero_iff {n : ℕ} [NeZero n] (hn : 1 < n) (p : ℝ × ℝ) :
    embed2D n p ≠ 0 ↔ p ≠ 0 := by
  have h1ne : (⟨1, hn⟩ : Fin n) ≠ 0 := by simp [Fin.ext_iff]
  refine ⟨fun hp h0 ↦ hp (by ext j <;> simp [h0]), fun hp h0 ↦ hp ?_⟩
  have h1 : (embed2D n p).1 0 = 0 := congr_fun (congr_arg Prod.fst h0) 0
  have h2 : (embed2D n p).1 ⟨1, hn⟩ = 0 := congr_fun (congr_arg Prod.fst h0) ⟨1, hn⟩
  simp only [embed2D_fst, ↓reduceIte, h1ne] at h1 h2; exact Prod.ext h1 h2

private theorem embed2D_nonneg_iff {n : ℕ} [NeZero n] (hn : 1 < n) (p : ℝ × ℝ) :
    ((∀ i : Fin n, 0 ≤ (embed2D n p).1 i) ∧ 0 ≤ (embed2D n p).2) ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  have h1ne : (⟨1, hn⟩ : Fin n) ≠ 0 := by simp [Fin.ext_iff]
  refine ⟨fun ⟨h1, _⟩ ↦ ⟨by simpa using h1 0, by simpa [h1ne] using h1 ⟨1, hn⟩⟩,
    fun ⟨hp1, hp2⟩ ↦ ⟨fun i ↦ ?_, hp1⟩⟩
  simp only [embed2D_fst]; split_ifs <;> assumption

/-- Exact one-to-one correspondence between non-zero fixed points of `genWoodLemmingOp γ` and
non-zero fixed points of `simplified2DOp n (γ 0) (∑ i ∈ Finset.univ.erase 0, γ i)`. -/
theorem isFixedPt_genWoodLemmingOp_iff {n : ℕ} [NeZero n] (hn : 1 < n) (γ : Fin n → ℝ)
    (z : (Fin n → ℝ) × ℝ) :
    z ≠ 0 ∧ Function.IsFixedPt (genWoodLemmingOp γ) z ↔
      ∃ p : ℝ × ℝ, p ≠ 0 ∧
        Function.IsFixedPt (simplified2DOp n (γ 0) (∑ i ∈ Finset.univ.erase 0, γ i)) p ∧
        z = embed2D n p := by
  have h1ne : (⟨1, hn⟩ : Fin n) ≠ 0 := by simp [Fin.ext_iff]
  constructor
  · rintro ⟨hz, hfix⟩
    have hz_eq := eq_embed2D_of_isFixedPt hn γ hfix
    refine ⟨(z.1 0, z.1 ⟨1, hn⟩), (embed2D_ne_zero_iff hn _).mp (hz_eq ▸ hz), ?_, hz_eq⟩
    have hfix' : genWoodLemmingOp γ (embed2D n (z.1 0, z.1 ⟨1, hn⟩)) =
        embed2D n (z.1 0, z.1 ⟨1, hn⟩) := by rw [← hz_eq]; exact hfix
    rw [genWoodLemmingOp_embed2D hn γ] at hfix'
    have hf0 := congr_fun (congr_arg Prod.fst hfix') 0
    have hf1 := congr_fun (congr_arg Prod.fst hfix') ⟨1, hn⟩
    simp only [embed2D_fst, ↓reduceIte, h1ne] at hf0 hf1; exact Prod.ext hf0 hf1
  · rintro ⟨p, hp, hfix, rfl⟩
    refine ⟨(embed2D_ne_zero_iff hn p).mpr hp, ?_⟩
    rw [Function.IsFixedPt, genWoodLemmingOp_embed2D hn γ p, hfix]

end Simplified2DSystem

section FixedPoints

private theorem quadratic_discriminant_sq {a b c x Δ : ℝ} (hΔ : b ^ 2 - 4 * a * c = Δ)
    (hq : a * x ^ 2 + b * x + c = 0) : (2 * a * x + b) ^ 2 = Δ := by
  have hid : (2 * a * x + b) ^ 2 - Δ =
      4 * a * (a * x ^ 2 + b * x + c) + (b ^ 2 - 4 * a * c - Δ) := by ring
  rw [hq, hΔ, sub_self, mul_zero, add_zero] at hid; exact sub_eq_zero.mp hid

private theorem quad_root_of_sq_eq {a b c x Δ : ℝ} (ha : a ≠ 0) (hΔ : b ^ 2 - 4 * a * c = Δ)
    (hsq : (2 * a * x + b) ^ 2 = Δ) : a * x ^ 2 + b * x + c = 0 := by
  have hid : 4 * a * (a * x ^ 2 + b * x + c) = (2 * a * x + b) ^ 2 - Δ := by rw [← hΔ]; ring
  rw [hsq, sub_self] at hid
  exact (mul_eq_zero.mp hid).resolve_left (mul_ne_zero (by norm_num) ha)

private theorem simplified2DOp_nonzero_fst {n : ℕ} {γ l : ℝ} {p : ℝ × ℝ} (hp : p ≠ 0)
    (hfix : Function.IsFixedPt (simplified2DOp n γ l) p) :
    p.1 ≠ 0 ∧ γ * p.1 + l * p.2 = 1 := by
  have hf1 : p.1 * (γ * p.1 + l * p.2) = p.1 := congr_arg Prod.fst hfix
  have hf2 : p.1 * ((1 - 2 * γ) / (n - 1) * p.1 + (1 - 2 * l / (n - 1)) * p.2) = p.2 :=
    congr_arg Prod.snd hfix
  have hp1 : p.1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hf2; exact hp (Prod.ext h0 hf2.symm)
  exact ⟨hp1, mul_left_cancel₀ hp1 (by linear_combination hf1)⟩

private theorem simplified2DOp_quadratic_iff {n : ℕ} (hn : 1 < n) {γ l : ℝ} (hl_ne : l ≠ 0)
    {p : ℝ × ℝ} (hp : p ≠ 0) :
    Function.IsFixedPt (simplified2DOp n γ l) p ↔
      p.2 = (1 - γ * p.1) / l ∧
      (l - (n - 1) * γ) * p.1 ^ 2 + ((n - 1) * (γ + 1) - 2 * l) * p.1 - n + 1 = 0 := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := ne_of_gt (cast_sub_one_pos hn)
  constructor
  · intro hfix
    obtain ⟨_, hlin⟩ := simplified2DOp_nonzero_fst hp hfix
    have hy : p.2 = (1 - γ * p.1) / l := eq_div_of_mul_eq hl_ne (by linarith)
    have hf2 : p.1 * ((1 - 2 * γ) / (n - 1) * p.1 + (1 - 2 * l / (n - 1)) * p.2) = p.2 :=
      congr_arg Prod.snd hfix
    rw [hy] at hf2; field_simp [hl_ne, hn1] at hf2; exact ⟨hy, by linarith⟩
  · rintro ⟨hy, hq⟩
    rw [Function.IsFixedPt, simplified2DOp_apply]
    ext
    · simp only [hy]; field_simp [hl_ne]; ring
    · simp only [hy]; field_simp [hl_ne, hn1]; linarith

/-- **Proposition 4.1** (`prop:fix_points_musminutoides`): Classification of non-zero fixed points
of the simplified two-dimensional dynamical system `SV_{n,γ,λ}` (valid for all `1 < n` and
`γ ≤ 1 / 2`). -/
theorem simplified2DOp_fixedPoints {n : ℕ} (hn : 1 < n) {γ l : ℝ} (hγ1 : γ ≤ 1 / 2) :
    (l = 0 → γ ≠ 0 → ∀ p : ℝ × ℝ,
      p ≠ 0 ∧ Function.IsFixedPt (simplified2DOp n γ l) p ↔
        p = (1 / γ, (1 - 2 * γ) / (γ * (γ - 1) * (n - 1)))) ∧
    (l ≠ 0 → l = (n - 1) * γ → ∀ p : ℝ × ℝ,
      p ≠ 0 ∧ Function.IsFixedPt (simplified2DOp n γ l) p ↔
        p = (1 / (1 - γ), (1 - 2 * γ) / (γ * (1 - γ) * (n - 1)))) ∧
    (l ≠ 0 → l ≠ (n - 1) * γ →
      let Δ := ((n - 1) * γ - 2 * l) ^ 2 + (n - 1) ^ 2 * (1 - 2 * γ)
      0 ≤ Δ ∧
      (∀ x : ℝ,
        (x, (1 - γ * x) / l) ≠ 0 ∧
          Function.IsFixedPt (simplified2DOp n γ l) (x, (1 - γ * x) / l) ↔
        (l - (n - 1) * γ) * x ^ 2 + ((n - 1) * (γ + 1) - 2 * l) * x - n + 1 = 0) ∧
      (∀ p : ℝ × ℝ, p ≠ 0 →
        (Function.IsFixedPt (simplified2DOp n γ l) p ↔
          p.2 = (1 - γ * p.1) / l ∧
          (l - (n - 1) * γ) * p.1 ^ 2 + ((n - 1) * (γ + 1) - 2 * l) * p.1 - n + 1 = 0)) ∧
      ∃ p₁ p₂ : ℝ × ℝ, ∀ p : ℝ × ℝ,
        p ≠ 0 → Function.IsFixedPt (simplified2DOp n γ l) p → p = p₁ ∨ p = p₂) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := ne_of_gt (cast_sub_one_pos hn)
  have hγ_sub1 : γ - 1 ≠ 0 := by linarith
  have h1_subγ : 1 - γ ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hl_eq hγ_ne p
    constructor
    · rintro ⟨hp, hfix⟩
      obtain ⟨_, hlin⟩ := simplified2DOp_nonzero_fst hp hfix
      rw [hl_eq, zero_mul, add_zero] at hlin
      have hx : p.1 = 1 / γ := eq_div_of_mul_eq hγ_ne (by linarith)
      have hf2 : p.1 * ((1 - 2 * γ) / (n - 1) * p.1 + (1 - 2 * l / (n - 1)) * p.2) = p.2 :=
        congr_arg Prod.snd hfix
      rw [hl_eq, hx] at hf2
      have hstep : p.2 * (γ * (γ - 1) * (n - 1)) = 1 - 2 * γ := by
        field_simp [hγ_ne, hn1] at hf2; linarith
      exact Prod.ext hx (eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero hγ_ne hγ_sub1) hn1) hstep)
    · rintro rfl
      refine ⟨fun h0 ↦ one_div_ne_zero hγ_ne (congr_arg Prod.fst h0), ?_⟩
      ext
      · simp only [simplified2DOp_apply, hl_eq]; field_simp [hγ_ne]; ring
      · simp only [simplified2DOp_apply, hl_eq]; field_simp [hγ_ne, hγ_sub1, hn1]; ring
  · intro hl_ne hl_eq p
    have hγ_ne : γ ≠ 0 := fun h0 ↦ hl_ne (by rw [hl_eq, h0, mul_zero])
    constructor
    · rintro ⟨hp, hfix⟩
      obtain ⟨hy, hq⟩ := (simplified2DOp_quadratic_iff hn hl_ne hp).mp hfix
      rw [hl_eq] at hq
      have hstep : p.1 * (1 - γ) = 1 := by
        have hq0 : ((n : ℝ) - 1) * (p.1 * (1 - γ) - 1) = 0 := by linarith
        linarith [(mul_eq_zero.mp hq0).resolve_left hn1]
      have hx : p.1 = 1 / (1 - γ) := eq_div_of_mul_eq h1_subγ hstep
      refine Prod.ext hx ?_
      rw [hy, hl_eq, hx]; field_simp [hγ_ne, h1_subγ, hn1]; ring
    · rintro rfl
      refine ⟨fun h0 ↦ one_div_ne_zero h1_subγ (congr_arg Prod.fst h0), ?_⟩
      ext <;> (simp only [simplified2DOp_apply, hl_eq]; field_simp [hγ_ne, h1_subγ, hn1]; ring)
  · intro hl_ne hl_ne_lin
    dsimp only
    set Δ := ((n - 1) * γ - 2 * l) ^ 2 + (n - 1) ^ 2 * (1 - 2 * γ)
    have hΔ : 0 ≤ Δ := add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))
    let a := l - (n - 1) * γ
    let b := (n - 1) * (γ + 1) - 2 * l
    have ha : a ≠ 0 := sub_ne_zero.mpr hl_ne_lin
    let x₁ := (-b - Real.sqrt Δ) / (2 * a)
    let x₂ := (-b + Real.sqrt Δ) / (2 * a)
    refine ⟨hΔ, fun x ↦ ⟨fun ⟨hp, hfix⟩ ↦ ((simplified2DOp_quadratic_iff hn hl_ne hp).mp hfix).2,
        fun hq ↦ by
          have hp : (x, (1 - γ * x) / l) ≠ 0 := fun h0 ↦ by
            have hx : x = 0 := congr_arg Prod.fst h0
            rw [hx] at hq; linarith [cast_sub_one_pos hn]
          exact ⟨hp, (simplified2DOp_quadratic_iff hn hl_ne hp).mpr ⟨rfl, hq⟩⟩⟩,
      fun p hp ↦ simplified2DOp_quadratic_iff hn hl_ne hp,
      (x₁, (1 - γ * x₁) / l), (x₂, (1 - γ * x₂) / l), ?_⟩
    intro p hp hfix
    obtain ⟨hy, hq⟩ := (simplified2DOp_quadratic_iff hn hl_ne hp).mp hfix
    have hq' : a * p.1 ^ 2 + b * p.1 + (-(n : ℝ) + 1) = 0 := by dsimp [a, b]; linarith
    have hsq : (2 * a * p.1 + b) ^ 2 = Real.sqrt Δ ^ 2 := by
      rw [Real.sq_sqrt hΔ]; exact quadratic_discriminant_sq (by dsimp [a, b, Δ]; ring) hq'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · right
      have hx : p.1 = x₂ := eq_div_of_mul_eq (mul_ne_zero two_ne_zero ha) (by linarith)
      exact Prod.ext hx (hy.trans (by rw [hx]))
    · left
      have hx : p.1 = x₁ := eq_div_of_mul_eq (mul_ne_zero two_ne_zero ha) (by linarith)
      exact Prod.ext hx (hy.trans (by rw [hx]))

private theorem simplified2DOp_nonneg_case_gt {n : ℕ} (hn : 1 < n) {γ l : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) (hl0 : 0 ≤ l) (hl_ne : l ≠ 0) (hlt : (n - 1) * γ < l) :
    ∃! p : ℝ × ℝ, p ≠ 0 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ Function.IsFixedPt (simplified2DOp n γ l) p := by
  have hn1 : (0 : ℝ) < n - 1 := cast_sub_one_pos hn
  have hl_pos : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hl_ne)
  set Δ := ((n - 1) * γ - 2 * l) ^ 2 + (n - 1) ^ 2 * (1 - 2 * γ)
  set a := l - (n - 1) * γ
  set b := (n - 1) * (γ + 1) - 2 * l
  have ha_pos : 0 < a := sub_pos.mpr hlt
  have ha2_ne : 2 * a ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt ha_pos)
  have hΔ : 0 ≤ Δ := add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))
  have habs_lt : |b| < Real.sqrt Δ := by
    have hlt2 : b ^ 2 < Δ := by
      have hid : Δ - b ^ 2 = 4 * a * (n - 1) := by dsimp [Δ, a, b]; ring
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) ha_pos) hn1]
    exact (Real.sqrt_lt_sqrt (sq_nonneg b) hlt2).trans_eq' (Real.sqrt_sq_eq_abs b)
  obtain ⟨hneg_b, hpos_b⟩ := abs_lt.mp habs_lt
  let x₁ := (-b - Real.sqrt Δ) / (2 * a)
  let x₂ := (-b + Real.sqrt Δ) / (2 * a)
  have hx₁_neg : x₁ < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hx₂_pos : 0 < x₂ := div_pos (by linarith) (by linarith)
  have hx₂_lin : 2 * a * x₂ = -b + Real.sqrt Δ := mul_div_cancel₀ _ ha2_ne
  have hx₂_quad : a * x₂ ^ 2 + b * x₂ - n + 1 = 0 := by
    have hd₂ : b ^ 2 - 4 * a * (-(n : ℝ) + 1) = Δ := by dsimp [Δ, a, b]; ring
    have hsq₂ : (2 * a * x₂ + b) ^ 2 = Δ := by
      rw [show 2 * a * x₂ + b = Real.sqrt Δ by linarith, Real.sq_sqrt hΔ]
    linarith [quad_root_of_sq_eq (ne_of_gt ha_pos) hd₂ hsq₂]
  have hy₂_nonneg : 0 ≤ (1 - γ * x₂) / l := by
    refine div_nonneg ?_ (le_of_lt hl_pos)
    by_cases hγ_zero : γ = 0
    · simp [hγ_zero]
    · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγ_zero)
      set R := ((1 - γ) / γ) * (2 * l - γ * (n - 1))
      have h2l : 0 < 2 * l - γ * (n - 1) := by linarith [show (n - 1) * γ = γ * (n - 1) by ring]
      have hR_pos : 0 < R := mul_pos (div_pos (by linarith) hγ_pos) h2l
      have hR_sq : R ^ 2 - Δ = (4 * l / γ ^ 2) * (1 - 2 * γ) * a := by
        dsimp [R, Δ, a]; field_simp [hγ_zero]; ring
      have hΔ_le_R2 : Δ ≤ R ^ 2 := by
        have hnn : 0 ≤ (4 * l / γ ^ 2) * (1 - 2 * γ) * a :=
          mul_nonneg (mul_nonneg (div_nonneg (by linarith) (sq_nonneg γ)) (by linarith))
            (le_of_lt ha_pos)
        linarith
      have hsqrt_le_R : Real.sqrt Δ ≤ R :=
        (Real.sqrt_le_sqrt hΔ_le_R2).trans_eq (Real.sqrt_sq (le_of_lt hR_pos))
      have hR_def : γ * R = (1 - γ) * (2 * l - γ * (n - 1)) := by dsimp [R]; field_simp [hγ_zero]
      have hab : 2 * a + γ * b = γ * R := by rw [hR_def]; dsimp [a, b]; ring
      have hbound : γ * Real.sqrt Δ ≤ γ * R :=
        mul_le_mul_of_nonneg_left hsqrt_le_R (le_of_lt hγ_pos)
      have hstep : 2 * a * (γ * x₂) ≤ 2 * a * 1 := by
        have h1 : 2 * a * (γ * x₂) = γ * (-b + Real.sqrt Δ) := by
          calc 2 * a * (γ * x₂) = γ * (2 * a * x₂) := by ring
            _ = γ * (-b + Real.sqrt Δ) := by rw [hx₂_lin]
        linarith [show γ * (-b + Real.sqrt Δ) = γ * Real.sqrt Δ - γ * b by ring]
      linarith [le_of_mul_le_mul_left hstep (mul_pos two_pos ha_pos)]
  have hp₂_ne : (x₂, (1 - γ * x₂) / l) ≠ 0 := fun h0 ↦ by
    linarith [show x₂ = 0 from congr_arg Prod.fst h0]
  refine ⟨(x₂, (1 - γ * x₂) / l),
    ⟨hp₂_ne, le_of_lt hx₂_pos, hy₂_nonneg,
      (simplified2DOp_quadratic_iff hn hl_ne hp₂_ne).mpr ⟨rfl, hx₂_quad⟩⟩, ?_⟩
  rintro p ⟨hp, hp1, _, hfix⟩
  obtain ⟨hy, hq⟩ := (simplified2DOp_quadratic_iff hn hl_ne hp).mp hfix
  have hq' : a * p.1 ^ 2 + b * p.1 + (-(n : ℝ) + 1) = 0 := by dsimp [a, b]; linarith
  have hsq : (2 * a * p.1 + b) ^ 2 = Real.sqrt Δ ^ 2 := by
    rw [Real.sq_sqrt hΔ]; exact quadratic_discriminant_sq (by dsimp [a, b, Δ]; ring) hq'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · have hx : p.1 = x₂ := eq_div_of_mul_eq ha2_ne (by linarith)
    exact Prod.ext hx (hy.trans (by rw [hx]))
  · have hx : p.1 = x₁ := eq_div_of_mul_eq ha2_ne (by linarith)
    linarith

private theorem simplified2DOp_nonneg_case_lt {n : ℕ} (hn : 1 < n) {γ l : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) (hl0 : 0 ≤ l) (hl_ne : l ≠ 0) (hgt : l < (n - 1) * γ) :
    ((∀ p : ℝ × ℝ, p ≠ 0 → Function.IsFixedPt (simplified2DOp n γ l) p → 0 ≤ p.1 ∧ 0 ≤ p.2) ↔
      γ = 1 / 2 ∧ l ≤ (n - 1) / 4) ∧
    ∃ p : ℝ × ℝ, p ≠ 0 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ Function.IsFixedPt (simplified2DOp n γ l) p := by
  have hn1 : (0 : ℝ) < n - 1 := cast_sub_one_pos hn
  have hl_pos : 0 < l := lt_of_le_of_ne hl0 (Ne.symm hl_ne)
  have hγ_pos : 0 < γ := by
    by_contra! hle
    rw [le_antisymm hle hγ0, mul_zero] at hgt; linarith
  set Δ := ((n - 1) * γ - 2 * l) ^ 2 + (n - 1) ^ 2 * (1 - 2 * γ)
  set a' := (n - 1) * γ - l
  set b := (n - 1) * (γ + 1) - 2 * l
  have ha'_pos : 0 < a' := sub_pos.mpr hgt
  have ha'2_ne : 2 * a' ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt ha'_pos)
  have hb_pos : 0 < b := by
    have : (n - 1) * γ ≤ n - 1 := mul_le_of_le_one_right (le_of_lt hn1) (by linarith)
    dsimp [b]; linarith
  have hΔ : 0 ≤ Δ := add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))
  have hsqrt_lt_b : Real.sqrt Δ < b := by
    have hlt2 : Δ < b ^ 2 := by
      have hid : b ^ 2 - Δ = 4 * a' * (n - 1) := by dsimp [Δ, a', b]; ring
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) ha'_pos) hn1]
    exact (Real.sqrt_lt_sqrt hΔ hlt2).trans_eq (Real.sqrt_sq (le_of_lt hb_pos))
  let x₁ := (b + Real.sqrt Δ) / (2 * a')
  let x₂ := (b - Real.sqrt Δ) / (2 * a')
  have hsqrt_nonneg : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
  have hx₁_pos : 0 < x₁ := div_pos (by linarith) (by linarith)
  have hx₂_pos : 0 < x₂ := div_pos (by linarith) (by linarith)
  have hx₁_lin : 2 * a' * x₁ = b + Real.sqrt Δ := mul_div_cancel₀ _ ha'2_ne
  have hx₂_lin : 2 * a' * x₂ = b - Real.sqrt Δ := mul_div_cancel₀ _ ha'2_ne
  have hd : b ^ 2 - 4 * (-a') * (-(n : ℝ) + 1) = Δ := by dsimp [Δ, a', b]; ring
  have hx₁_quad : (l - (n - 1) * γ) * x₁ ^ 2 + b * x₁ - n + 1 = 0 := by
    have hsq₁ : (2 * (-a') * x₁ + b) ^ 2 = Δ := by
      rw [show 2 * (-a') * x₁ + b = -Real.sqrt Δ by linarith, neg_sq, Real.sq_sqrt hΔ]
    have hq0 := quad_root_of_sq_eq (neg_ne_zero.mpr (ne_of_gt ha'_pos)) hd hsq₁
    dsimp [a'] at hq0; linarith
  have hx₂_quad : (l - (n - 1) * γ) * x₂ ^ 2 + b * x₂ - n + 1 = 0 := by
    have hsq₂ : (2 * (-a') * x₂ + b) ^ 2 = Δ := by
      rw [show 2 * (-a') * x₂ + b = Real.sqrt Δ by linarith, Real.sq_sqrt hΔ]
    have hq0 := quad_root_of_sq_eq (neg_ne_zero.mpr (ne_of_gt ha'_pos)) hd hsq₂
    dsimp [a'] at hq0; linarith
  set L := ((1 - γ) / γ) * ((n - 1) * γ - 2 * l)
  have hL_sq : Δ - L ^ 2 = (4 * l / γ ^ 2) * (1 - 2 * γ) * a' := by
    dsimp [L, Δ, a']; field_simp [ne_of_gt hγ_pos]; ring
  have hL2_le_Δ : L ^ 2 ≤ Δ := by
    have hnn : 0 ≤ (4 * l / γ ^ 2) * (1 - 2 * γ) * a' :=
      mul_nonneg (mul_nonneg (div_nonneg (by linarith) (sq_nonneg γ)) (by linarith))
        (le_of_lt ha'_pos)
    linarith
  have hnegL_le_sqrt : -L ≤ Real.sqrt Δ := by
    by_cases hnegL : -L ≤ 0
    · linarith
    · push Not at hnegL
      have hsq : (-L) ^ 2 ≤ Δ := by linarith [show (-L) ^ 2 = L ^ 2 by ring]
      exact (Real.sqrt_sq (le_of_lt hnegL)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hL_def : γ * L = (1 - γ) * ((n - 1) * γ - 2 * l) := by
    dsimp [L]; field_simp [ne_of_gt hγ_pos]
  have hab : 2 * a' = γ * L + γ * b := by rw [hL_def]; dsimp [a', b]; ring
  have hy₂_nonneg : 0 ≤ (1 - γ * x₂) / l := by
    refine div_nonneg ?_ (le_of_lt hl_pos)
    have hbound : γ * (-L) ≤ γ * Real.sqrt Δ :=
      mul_le_mul_of_nonneg_left hnegL_le_sqrt (le_of_lt hγ_pos)
    have hstep : 2 * a' * (γ * x₂) ≤ 2 * a' * 1 := by
      have h1 : 2 * a' * (γ * x₂) = γ * (b - Real.sqrt Δ) := by
        calc 2 * a' * (γ * x₂) = γ * (2 * a' * x₂) := by ring
          _ = γ * (b - Real.sqrt Δ) := by rw [hx₂_lin]
      linarith [show γ * (b - Real.sqrt Δ) = γ * b - γ * Real.sqrt Δ by ring,
        show γ * (-L) = -(γ * L) by ring]
    linarith [le_of_mul_le_mul_left hstep (mul_pos two_pos ha'_pos)]
  have hp₂_ne : (x₂, (1 - γ * x₂) / l) ≠ 0 := fun h0 ↦ by
    linarith [show x₂ = 0 from congr_arg Prod.fst h0]
  refine ⟨?_, (x₂, (1 - γ * x₂) / l), hp₂_ne, le_of_lt hx₂_pos, hy₂_nonneg,
    (simplified2DOp_quadratic_iff hn hl_ne hp₂_ne).mpr ⟨rfl, hx₂_quad⟩⟩
  constructor
  · intro hall
    have hp₁_ne : (x₁, (1 - γ * x₁) / l) ≠ 0 := fun h0 ↦ by
      linarith [show x₁ = 0 from congr_arg Prod.fst h0]
    have hy₁_nonneg : 0 ≤ (1 - γ * x₁) / l :=
      (hall _ hp₁_ne ((simplified2DOp_quadratic_iff hn hl_ne hp₁_ne).mpr ⟨rfl, hx₁_quad⟩)).2
    have hx₁_le : γ * x₁ ≤ 1 := by
      have : 0 ≤ 1 - γ * x₁ :=
        ((div_nonneg_iff.mp hy₁_nonneg).resolve_right (fun h ↦ by linarith)).1
      linarith
    have hmul : 2 * a' * (γ * x₁) ≤ 2 * a' * 1 :=
      mul_le_mul_of_nonneg_left hx₁_le (mul_nonneg two_pos.le (le_of_lt ha'_pos))
    have hbound : γ * Real.sqrt Δ ≤ γ * L := by
      have h1 : 2 * a' * (γ * x₁) = γ * b + γ * Real.sqrt Δ := by
        calc 2 * a' * (γ * x₁) = γ * (2 * a' * x₁) := by ring
          _ = γ * (b + Real.sqrt Δ) := by rw [hx₁_lin]
          _ = γ * b + γ * Real.sqrt Δ := by ring
      linarith
    have hsqrt_le_L : Real.sqrt Δ ≤ L := le_of_mul_le_mul_left hbound hγ_pos
    have hΔ_le_L2 : Δ ≤ L ^ 2 :=
      (Real.sq_sqrt hΔ).symm.trans_le (sq_le_sq' (by linarith) hsqrt_le_L)
    have h12γ : 1 - 2 * γ ≤ 0 := by
      by_contra! hpos
      have : 0 < (4 * l / γ ^ 2) * (1 - 2 * γ) * a' :=
        mul_pos (mul_pos (div_pos (by linarith) (sq_pos_of_pos hγ_pos)) hpos) ha'_pos
      linarith
    have hγ_half : γ = 1 / 2 := by linarith
    have hL_val : L = (n - 1) / 2 - 2 * l := by dsimp [L]; rw [hγ_half]; ring
    exact ⟨hγ_half, by linarith⟩
  · rintro ⟨hγ_half, hl_quarter⟩ p hp hfix
    obtain ⟨hy, hq⟩ := (simplified2DOp_quadratic_iff hn hl_ne hp).mp hfix
    have hL_val : L = (n - 1) / 2 - 2 * l := by dsimp [L]; rw [hγ_half]; ring
    have hΔ_val : Δ = L ^ 2 := by dsimp [Δ]; rw [hγ_half, hL_val]; ring
    have hsqrt_eq_L : Real.sqrt Δ = L := by rw [hΔ_val, Real.sqrt_sq (by linarith)]
    have hy₁_nonneg : 0 ≤ (1 - γ * x₁) / l := by
      refine div_nonneg ?_ (le_of_lt hl_pos)
      have hstep : 2 * a' * (γ * x₁) ≤ 2 * a' * 1 := by
        calc 2 * a' * (γ * x₁) = γ * (2 * a' * x₁) := by ring
          _ = γ * b + γ * L := by rw [hx₁_lin, hsqrt_eq_L]; ring
          _ ≤ 2 * a' * 1 := by linarith
      linarith [le_of_mul_le_mul_left hstep (mul_pos two_pos ha'_pos)]
    have hq' : (-a') * p.1 ^ 2 + b * p.1 + (-(n : ℝ) + 1) = 0 := by dsimp [a', b]; linarith
    have hsq : (2 * (-a') * p.1 + b) ^ 2 = Real.sqrt Δ ^ 2 := by
      rw [Real.sq_sqrt hΔ]; exact quadratic_discriminant_sq hd hq'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · have hx : p.1 = x₂ := eq_div_of_mul_eq ha'2_ne (by linarith)
      exact ⟨by linarith, by rw [hy, hx]; exact hy₂_nonneg⟩
    · have hx : p.1 = x₁ := eq_div_of_mul_eq ha'2_ne (by linarith)
      exact ⟨by linarith, by rw [hy, hx]; exact hy₁_nonneg⟩

private theorem simplified2DOp_exists_neg_fst_of_gt {n : ℕ} (hn : 1 < n) {γ l : ℝ}
    (hγ1 : γ ≤ 1 / 2) (hl_ne : l ≠ 0) (hgt : (n - 1) * γ < l) :
    ∃ p : ℝ × ℝ, p ≠ 0 ∧ p.1 < 0 ∧ Function.IsFixedPt (simplified2DOp n γ l) p := by
  have hn1 : (0 : ℝ) < n - 1 := cast_sub_one_pos hn
  set Δ := ((n - 1) * γ - 2 * l) ^ 2 + (n - 1) ^ 2 * (1 - 2 * γ)
  set a := l - (n - 1) * γ
  set b := (n - 1) * (γ + 1) - 2 * l
  have ha_pos : 0 < a := sub_pos.mpr hgt
  have ha2_ne : 2 * a ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt ha_pos)
  have hΔ : 0 ≤ Δ := add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))
  have habs_lt : |b| < Real.sqrt Δ := by
    have hlt2 : b ^ 2 < Δ := by
      have hid : Δ - b ^ 2 = 4 * a * (n - 1) := by dsimp [Δ, a, b]; ring
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) ha_pos) hn1]
    exact (Real.sqrt_lt_sqrt (sq_nonneg b) hlt2).trans_eq' (Real.sqrt_sq_eq_abs b)
  obtain ⟨hneg_b, _⟩ := abs_lt.mp habs_lt
  let x₁ := (-b - Real.sqrt Δ) / (2 * a)
  have hx₁_neg : x₁ < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hx₁_lin : 2 * a * x₁ = -b - Real.sqrt Δ := mul_div_cancel₀ _ ha2_ne
  have hx₁_quad : a * x₁ ^ 2 + b * x₁ - n + 1 = 0 := by
    have hd₁ : b ^ 2 - 4 * a * (-(n : ℝ) + 1) = Δ := by dsimp [Δ, a, b]; ring
    have hsq₁ : (2 * a * x₁ + b) ^ 2 = Δ := by
      rw [show 2 * a * x₁ + b = -Real.sqrt Δ by linarith, neg_sq, Real.sq_sqrt hΔ]
    linarith [quad_root_of_sq_eq (ne_of_gt ha_pos) hd₁ hsq₁]
  have hp₁_ne : (x₁, (1 - γ * x₁) / l) ≠ 0 := fun h0 ↦ by
    linarith [show x₁ = 0 from congr_arg Prod.fst h0]
  exact ⟨(x₁, (1 - γ * x₁) / l), hp₁_ne, hx₁_neg,
    (simplified2DOp_quadratic_iff hn hl_ne hp₁_ne).mpr ⟨rfl, hx₁_quad⟩⟩

/-- **Proposition 4.2**: Necessary and sufficient conditions for non-zero fixed points of
`SV_{n,γ,λ}` to be non-negative (with the sharp bound `γ = 1 / 2 ∧ l ≤ (n - 1) / 4` in case
(iii)(b); valid for all `0 ≤ l`). -/
theorem simplified2DOp_nonneg_fixedPoints {n : ℕ} (hn : 1 < n) {γ l : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) (hl0 : 0 ≤ l) (hne : (γ, l) ≠ (0, 0)) :
    (l = 0 → ∀ p : ℝ × ℝ, p ≠ 0 → Function.IsFixedPt (simplified2DOp n γ l) p →
      (0 ≤ p.1 ∧ 0 ≤ p.2 ↔ γ = 1 / 2)) ∧
    (l ≠ 0 → l = (n - 1) * γ → ∀ p : ℝ × ℝ, p ≠ 0 → Function.IsFixedPt (simplified2DOp n γ l) p →
      0 ≤ p.1 ∧ 0 ≤ p.2) ∧
    (l ≠ 0 → (n - 1) * γ < l →
      ∃! p : ℝ × ℝ, p ≠ 0 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ Function.IsFixedPt (simplified2DOp n γ l) p) ∧
    (l ≠ 0 → l < (n - 1) * γ →
      ((∀ p : ℝ × ℝ, p ≠ 0 → Function.IsFixedPt (simplified2DOp n γ l) p → 0 ≤ p.1 ∧ 0 ≤ p.2) ↔
        γ = 1 / 2 ∧ l ≤ (n - 1) / 4) ∧
      ∃ p : ℝ × ℝ, p ≠ 0 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ Function.IsFixedPt (simplified2DOp n γ l) p) := by
  have hn1 : (0 : ℝ) < n - 1 := cast_sub_one_pos hn
  obtain ⟨hfp1, hfp2a, _⟩ := simplified2DOp_fixedPoints hn hγ1
  refine ⟨?_, ?_,
    simplified2DOp_nonneg_case_gt hn hγ0 hγ1 hl0,
    simplified2DOp_nonneg_case_lt hn hγ0 hγ1 hl0⟩
  · intro hl_eq p hp hfix
    have hγ_ne : γ ≠ 0 := fun h0 ↦ hne (Prod.ext h0 hl_eq)
    rw [(hfp1 hl_eq hγ_ne p).mp ⟨hp, hfix⟩]
    have hx_pos : 0 < 1 / γ := one_div_pos.mpr (lt_of_le_of_ne hγ0 (Ne.symm hγ_ne))
    have hden_neg : γ * (γ - 1) * (n - 1) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (lt_of_le_of_ne hγ0 (Ne.symm hγ_ne))
        (by linarith)) hn1
    constructor
    · rintro ⟨_, hy⟩
      have hnum : 1 - 2 * γ ≤ 0 :=
        ((div_nonneg_iff.mp hy).resolve_left (fun h ↦ by linarith)).1
      linarith
    · intro hγ_half; exact ⟨le_of_lt hx_pos, by rw [hγ_half]; norm_num⟩
  · intro hl_ne hl_eq p hp hfix
    have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 fun h0 ↦ hl_ne (by rw [hl_eq, ← h0, mul_zero])
    have h1γ : 0 < 1 - γ := by linarith
    rw [(hfp2a hl_ne hl_eq p).mp ⟨hp, hfix⟩]
    exact ⟨div_nonneg zero_le_one (le_of_lt h1γ),
      div_nonneg (by linarith) (le_of_lt (mul_pos (mul_pos hγ_pos h1γ) hn1))⟩

/-- **Corollary 4.3** (`cor:GO_norm`): Necessary and sufficient condition for every non-zero fixed
point of `V_{γ₁,...,γₙ}` to be non-negative (with the sharp condition
`(γ 0 = 1 / 2 ∧ ∑ i ∈ Finset.univ.erase 0, γ i ≤ (n - 1) / 4) ∨`
`∑ i ∈ Finset.univ.erase 0, γ i = (n - 1) * γ 0`). -/
theorem genWoodLemmingOp_all_fixedPoints_nonneg_iff {n : ℕ} [NeZero n] (hn : 1 < n) (γ : Fin n → ℝ)
    (hγ : ∀ i : Fin n, 0 ≤ γ i ∧ γ i ≤ 1 / 2) (hpos : ∃ i : Fin n, γ i ≠ 0) :
    (∀ z : (Fin n → ℝ) × ℝ, z ≠ 0 → Function.IsFixedPt (genWoodLemmingOp γ) z →
      (∀ i : Fin n, 0 ≤ z.1 i) ∧ 0 ≤ z.2) ↔
      (γ 0 = 1 / 2 ∧ ∑ i ∈ Finset.univ.erase 0, γ i ≤ (n - 1) / 4) ∨
        ∑ i ∈ Finset.univ.erase 0, γ i = (n - 1) * γ 0 := by
  set l := ∑ i ∈ Finset.univ.erase 0, γ i
  have hl0 : 0 ≤ l := Finset.sum_nonneg fun i _ ↦ (hγ i).1
  have hne : (γ 0, l) ≠ (0, 0) := by
    intro h0; obtain ⟨i₀, hi₀⟩ := hpos
    by_cases hi0 : i₀ = 0
    · exact hi₀ (hi0 ▸ congr_arg Prod.fst h0)
    · exact hi₀ ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hγ i).1).mp
        (congr_arg Prod.snd h0) i₀ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩))
  obtain ⟨hp1, hp2a, _, hp2c⟩ :=
    simplified2DOp_nonneg_fixedPoints hn (hγ 0).1 (hγ 0).2 hl0 hne
  have hbridge :
      (∀ z : (Fin n → ℝ) × ℝ, z ≠ 0 → Function.IsFixedPt (genWoodLemmingOp γ) z →
        (∀ i : Fin n, 0 ≤ z.1 i) ∧ 0 ≤ z.2) ↔
      (∀ p : ℝ × ℝ, p ≠ 0 → Function.IsFixedPt (simplified2DOp n (γ 0) l) p →
        0 ≤ p.1 ∧ 0 ≤ p.2) := by
    constructor
    · intro hall p hp hfix
      have hz := (isFixedPt_genWoodLemmingOp_iff hn γ (embed2D n p)).mpr ⟨p, hp, hfix, rfl⟩
      exact (embed2D_nonneg_iff hn p).mp (hall (embed2D n p) hz.1 hz.2)
    · intro hall z hz hfix
      obtain ⟨p, hp, hpfix, rfl⟩ := (isFixedPt_genWoodLemmingOp_iff hn γ z).mp ⟨hz, hfix⟩
      exact (embed2D_nonneg_iff hn p).mpr (hall p hp hpfix)
  rw [hbridge]
  by_cases hl_eq : l = 0
  · have hγ_ne : γ 0 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 hl_eq)
    obtain ⟨hp_ne, hp_fix⟩ :=
      ((simplified2DOp_fixedPoints hn (hγ 0).2).1 hl_eq hγ_ne _).mpr rfl
    constructor
    · intro hall
      exact Or.inl ⟨(hp1 hl_eq _ hp_ne hp_fix).mp (hall _ hp_ne hp_fix),
        by linarith [cast_sub_one_pos hn]⟩
    · rintro (⟨hγ_half, _⟩ | hlin) p hp hfix
      · exact (hp1 hl_eq p hp hfix).mpr hγ_half
      · exfalso; rw [hl_eq] at hlin
        rcases mul_eq_zero.mp hlin.symm with h0 | h0
        · linarith [cast_sub_one_pos hn]
        · exact hγ_ne h0
  · rcases lt_trichotomy l ((n - 1) * γ 0) with hlt | hlin | hgt
    · rw [(hp2c hl_eq hlt).1]; exact ⟨Or.inl, fun h ↦ h.resolve_right (ne_of_lt hlt)⟩
    · exact ⟨fun _ ↦ Or.inr hlin, fun _ ↦ hp2a hl_eq hlin⟩
    · constructor
      · intro hall
        obtain ⟨p, hp, hp1_neg, hpfix⟩ :=
          simplified2DOp_exists_neg_fst_of_gt hn (hγ 0).2 hl_eq hgt
        linarith [(hall p hp hpfix).1]
      · rintro (⟨hγ_half, _⟩ | heq)
        · exfalso; rw [hγ_half] at hgt; linarith [(hγ 0).2]
        · exfalso; linarith

/-- Explicit counterexample showing that when `l > (n - 1) / 4` and `γ 0 = 1 / 2` (here `n = 5`,
`γ = ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0]`, so `l = 3 / 2 > 1`), the operator `V_{γ₁,...,γ₅}` admits
the non-zero fixed point `(4, -2/3, -2/3, -2/3, -2/3, 4)` with negative coordinates. -/
theorem genWoodLemmingOp_nonneg_fixedPoint_counterexample :
    let γ : Fin 5 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0]
    let z : (Fin 5 → ℝ) × ℝ := (![4, -2 / 3, -2 / 3, -2 / 3, -2 / 3], 4)
    (∀ i : Fin 5, 0 ≤ γ i ∧ γ i ≤ 1 / 2) ∧ (∃ i : Fin 5, γ i ≠ 0) ∧
      z ≠ 0 ∧ Function.IsFixedPt (genWoodLemmingOp γ) z ∧ ¬ (0 ≤ z.1 1) := by
  intro γ z
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [γ], ⟨0, by norm_num [γ]⟩,
    fun h0 ↦ by have : z.2 = 0 := congr_arg Prod.snd h0; norm_num [z] at this, ?_,
    by norm_num [z]⟩
  ext i
  · fin_cases i <;>
      simp only [genWoodLemmingOp_apply, Fin.sum_univ_five, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        γ, z] <;>
      norm_num
  · simp only [genWoodLemmingOp_apply, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      γ, z]
    norm_num

/-- Negation of the literal statement of Proposition 4.2(iii)(b): when `l ≠ 0` and
`l < (n - 1) * γ`, the condition `γ = 1 / 2` alone does not guarantee that every non-zero fixed
point of `SV_{n,γ,λ}` is non-negative (witnessed by `n = 5`, `γ = 1 / 2`, `l = 3 / 2`). -/
theorem simplified2DOp_nonneg_fixedPoints_literal_false :
    ¬ ∀ {n : ℕ}, 1 < n → ∀ {γ l : ℝ}, 0 ≤ γ → γ ≤ 1 / 2 →
      0 ≤ l → l ≤ (n - 1) / 2 → (γ, l) ≠ (0, 0) →
      l ≠ 0 → l < (n - 1) * γ →
        ((∀ p : ℝ × ℝ, p ≠ 0 → Function.IsFixedPt (simplified2DOp n γ l) p →
            0 ≤ p.1 ∧ 0 ≤ p.2) ↔ γ = 1 / 2) := by
  intro h
  have hall := (h (n := 5) (by omega) (γ := 1 / 2) (l := 3 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr rfl
  have hp_ne : ((4 : ℝ), (-2 / 3 : ℝ)) ≠ 0 := by norm_num
  have hp_fix : Function.IsFixedPt (simplified2DOp 5 (1 / 2) (3 / 2)) (4, -2 / 3) := by
    rw [Function.IsFixedPt, simplified2DOp_apply]; ext <;> norm_num
  linarith [(hall _ hp_ne hp_fix).2]

/-- Negation of the literal statement of Corollary 4.3: the condition
`γ 0 = 1 / 2 ∨ ∑ i ∈ Finset.univ.erase 0, γ i = (n - 1) * γ 0` does not suffice for every
non-zero fixed point of `V_{γ₁,...,γₙ}` to be non-negative (witnessed by `n = 5` and
`γ = ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0]`). -/
theorem genWoodLemmingOp_all_fixedPoints_nonneg_literal_false :
    ¬ ∀ {n : ℕ} [NeZero n], 1 < n → ∀ (γ : Fin n → ℝ),
      (∀ i : Fin n, 0 ≤ γ i ∧ γ i ≤ 1 / 2) → (∃ i : Fin n, γ i ≠ 0) →
      ((∀ z : (Fin n → ℝ) × ℝ, z ≠ 0 → Function.IsFixedPt (genWoodLemmingOp γ) z →
        (∀ i : Fin n, 0 ≤ z.1 i) ∧ 0 ≤ z.2) ↔
        γ 0 = 1 / 2 ∨ ∑ i ∈ Finset.univ.erase 0, γ i = (n - 1) * γ 0) := by
  intro h
  obtain ⟨hγ, hpos, hz_ne, hz_fix, hz_neg⟩ := genWoodLemmingOp_nonneg_fixedPoint_counterexample
  have hall := (h (n := 5) (by omega) ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0] hγ hpos).mpr
    (Or.inl (by norm_num))
  exact hz_neg ((hall _ hz_ne hz_fix).1 1)

end FixedPoints

end Papers.arxiv_2502_06299
