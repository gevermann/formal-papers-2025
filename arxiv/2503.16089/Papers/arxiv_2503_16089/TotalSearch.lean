module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Haslebacher, Jonas Lill, Patrick
   Schnider, Simon Weber, "Query-Efficient Fixpoints of $\ell_p$-Contractions",
   arXiv:2503.16089, https://arxiv.org/abs/2503.16089, DOI:
   https://doi.org/10.46298/theoretics.26.17. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.QueryComplexity.TotalSearch
public import Papers.arxiv_2503_16089.Defs

import Papers.arxiv_2503_16089.Centerpoint
import Papers.arxiv_2503_16089.CenterpointTightness
import Papers.arxiv_2503_16089.ContractionStep

/-!
# Total Search Problem and $\mathsf{FP}^{\mathrm{dt}}$ Membership for $\ell_1$-Contractions

Formalizes Definition 4.7 and Corollary 4.8 of *Query-Efficient Fixpoints of $\ell_p$-Contractions*
for the total black-box discrete $\ell_1$-contraction problem on $G^d_b$:

1. **Instance parameters (`TotalL1ContractionInst`)**: `d, b, b', kEps, kLam : ℕ`, `eps`, `lam`,
   computable syntactic well-formedness `IsWellFormed`, and `inputLen` logarithmic bounds.
2. **Grid indexing and bitstring encoding**: `finFunFinEquiv`, `natOfBits` / `bitsOfNat`,
   `gridPoint`, `decodeCoord` / `HasValidCoords` / `decodePoint`, and `encodeGridMap`.
3. **Total search problem (`totalL1ContractionSearch`)**: `TotalL1ContractionOutput` and
   `SearchProblem TotalL1ContractionInst`.
4. **Verifier, solver, and $\mathsf{FP}^{\mathrm{dt}}$ membership**: `totalL1Verifier`, $K$-step
   $\ell_1$-centerpoint cutting-plane solver `totalL1Solver`, polylogarithmic depth bounds, and
   `totalL1ContractionSearch_inFPdt`, `_mem_fpdt`, `_mem_tfnpdt`, `_isTotal`.
5. **Promise-completeness and non-vacuity**: `no_violation_of_isGridLpContraction`,
   `exists_fixpoint_eval_solver_of_isGridLpContraction`, and
   `totalL1Contraction_intended_domain_witness`.

## Main declarations

* `Papers.arxiv_2503_16089.TotalL1ContractionInst`,
  `Papers.arxiv_2503_16089.TotalL1ContractionInst.eps`,
  `Papers.arxiv_2503_16089.TotalL1ContractionInst.lam`,
  `Papers.arxiv_2503_16089.TotalL1ContractionInst.IsWellFormed`,
  `Papers.arxiv_2503_16089.TotalL1ContractionInst.inputLen`,
  `Papers.arxiv_2503_16089.finFunFinEquiv`,
  `Papers.arxiv_2503_16089.natOfBits`, `Papers.arxiv_2503_16089.bitsOfNat`,
  `Papers.arxiv_2503_16089.gridPoint`, `Papers.arxiv_2503_16089.decodeCoord`,
  `Papers.arxiv_2503_16089.HasValidCoords`, `Papers.arxiv_2503_16089.hasValidCoords_def`,
  `Papers.arxiv_2503_16089.hasValidCoords_iff`, `Papers.arxiv_2503_16089.decodePoint`,
  `Papers.arxiv_2503_16089.encodeGridMap`,
  `Papers.arxiv_2503_16089.TotalL1ContractionOutput`,
  `Papers.arxiv_2503_16089.totalL1ContractionSearch`,
  `Papers.arxiv_2503_16089.totalL1ContractionSearch_def`,
  `Papers.arxiv_2503_16089.totalL1Verifier`, `Papers.arxiv_2503_16089.totalL1Solver`,
  `Papers.arxiv_2503_16089.totalL1ContractionSearch_inFPdt`,
  `Papers.arxiv_2503_16089.totalL1ContractionSearch_mem_fpdt`,
  `Papers.arxiv_2503_16089.totalL1ContractionSearch_mem_tfnpdt`,
  `Papers.arxiv_2503_16089.totalL1ContractionSearch_isTotal`,
  `Papers.arxiv_2503_16089.no_violation_of_isGridLpContraction`,
  `Papers.arxiv_2503_16089.exists_fixpoint_eval_solver_of_isGridLpContraction`,
  `Papers.arxiv_2503_16089.totalL1Contraction_intended_domain_witness`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2503.16089`), Section 4.3: Definition 4.7
(`\label{def:total_search_problem}`, lines
645–654) and Corollary 4.8 (lines 657–659).
-/

public section

namespace Papers.arxiv_2503_16089

open PaperLib.QueryComplexity
open scoped ENNReal

/-! ### 1. Instance Parameters and Syntactic Guarantees -/

section InstanceParams

/-- Instance parameters for the total $\ell_1$-contraction search problem: dimension `d`,
domain/codomain precisions `b, b'`, and `kEps = \log_2(1/\epsilon)`,
`kLam = \log_2(1/(1-\lambda))`. -/
@[ext]
structure TotalL1ContractionInst where
  /-- Ambient dimension $d$. -/
  d : ℕ
  /-- Domain dyadic grid precision $b$ (defining $G^d_b$). -/
  b : ℕ
  /-- Codomain dyadic grid precision $b'$ (defining $G^d_{b'}$). -/
  b' : ℕ
  /-- Integral logarithm $k_\epsilon = \log_2(1/\epsilon)$ with $\epsilon = 2^{-k_\epsilon}$. -/
  kEps : ℕ
  /-- Integral logarithm $k_\lambda = \log_2(1/(1-\lambda))$ with
  $\lambda = 1 - 2^{-k_\lambda}$. -/
  kLam : ℕ
  deriving DecidableEq

/-- The approximation parameter $\epsilon = 2^{-k_\epsilon} \in (0, 1]$. -/
noncomputable def TotalL1ContractionInst.eps (i : TotalL1ContractionInst) : ℝ :=
  (2 : ℝ) ^ (-(i.kEps : ℤ))
lemma TotalL1ContractionInst.eps_def (i : TotalL1ContractionInst) :
    i.eps = (2 : ℝ) ^ (-(i.kEps : ℤ)) := by rfl
lemma TotalL1ContractionInst.eps_pos (i : TotalL1ContractionInst) : 0 < i.eps := by
  rw [eps_def]; positivity

/-- The contraction factor $\lambda = 1 - 2^{-k_\lambda} \in [0, 1)$. -/
noncomputable def TotalL1ContractionInst.lam (i : TotalL1ContractionInst) : ℝ :=
  1 - (2 : ℝ) ^ (-(i.kLam : ℤ))
lemma TotalL1ContractionInst.lam_def (i : TotalL1ContractionInst) :
    i.lam = 1 - (2 : ℝ) ^ (-(i.kLam : ℤ)) := by rfl
lemma TotalL1ContractionInst.lam_nonneg (i : TotalL1ContractionInst) : 0 ≤ i.lam := by
  rw [lam_def, sub_nonneg, zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
lemma TotalL1ContractionInst.lam_lt_one (i : TotalL1ContractionInst) : i.lam < 1 := by
  rw [lam_def, sub_lt_self_iff]; positivity

/-- Syntactic well-formedness predicate for instance `i` under polynomial degree `(C_b, e_b)`. -/
@[expose] def TotalL1ContractionInst.IsWellFormed (C_b e_b : ℕ) (i : TotalL1ContractionInst) :
    Prop :=
  0 < i.d ∧ i.b' ≤ C_b * (i.b + 1) ^ e_b ∧
    (2 * (i.d : ℝ) / i.eps) * ((1 + i.lam) / (1 - i.lam)) ≤ (2 ^ i.b : ℝ)

lemma TotalL1ContractionInst.isWellFormed_def (C_b e_b : ℕ) (i : TotalL1ContractionInst) :
    i.IsWellFormed C_b e_b = (0 < i.d ∧ i.b' ≤ C_b * (i.b + 1) ^ e_b ∧
      (2 * (i.d : ℝ) / i.eps) * ((1 + i.lam) / (1 - i.lam)) ≤ (2 ^ i.b : ℝ)) := by rfl

lemma TotalL1ContractionInst.isWellFormed_iff (C_b e_b : ℕ)
    (i : TotalL1ContractionInst) :
    i.IsWellFormed C_b e_b ↔ 0 < i.d ∧ i.b' ≤ C_b * (i.b + 1) ^ e_b ∧
      (2 * (i.d : ℝ) / i.eps) * ((1 + i.lam) / (1 - i.lam)) ≤ (2 ^ i.b : ℝ) := by rfl

/-- Exact natural-number equivalence for `TotalL1ContractionInst.IsWellFormed`. -/
theorem TotalL1ContractionInst.isWellFormed_iff_nat (C_b e_b : ℕ) (i : TotalL1ContractionInst) :
    i.IsWellFormed C_b e_b ↔ 0 < i.d ∧ i.b' ≤ C_b * (i.b + 1) ^ e_b ∧
      2 * i.d * 2 ^ i.kEps * (2 * 2 ^ i.kLam - 1) ≤ 2 ^ i.b := by
  have hmesh : (2 * (i.d : ℝ) / i.eps) * ((1 + i.lam) / (1 - i.lam)) =
      ((2 * i.d * 2 ^ i.kEps * (2 * 2 ^ i.kLam - 1) : ℕ) : ℝ) := by
    rw [i.eps_def, i.lam_def]
    have hkL : 1 ≤ 2 * 2 ^ i.kLam := by have := Nat.one_le_two_pow (n := i.kLam); omega
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hkL]; push_cast
    field_simp [show (2 : ℝ) ^ i.kEps ≠ 0 by positivity, show (2 : ℝ) ^ i.kLam ≠ 0 by positivity]
    ring
  rw [isWellFormed_iff, hmesh]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_; exact_mod_cast Iff.rfl

/-- Computable decidability instance for `TotalL1ContractionInst.IsWellFormed`. -/
instance TotalL1ContractionInst.instDecidableIsWellFormed (C_b e_b : ℕ)
    (i : TotalL1ContractionInst) : Decidable (i.IsWellFormed C_b e_b) :=
  decidable_of_iff _ (i.isWellFormed_iff_nat C_b e_b).symm

lemma TotalL1ContractionInst.logb_le_of_isWellFormed {C_b e_b : ℕ}
    {i : TotalL1ContractionInst} (hi : i.IsWellFormed C_b e_b) :
    Real.logb 2 ((2 * (i.d : ℝ) / i.eps) * ((1 + i.lam) / (1 - i.lam))) ≤ (i.b : ℝ) := by
  have hd_pos : (0 : ℝ) < i.d := Nat.cast_pos.mpr hi.1
  have heps_pos : 0 < i.eps := i.eps_pos
  have h1lam_pos : 0 < 1 + i.lam := by linarith [i.lam_nonneg]
  have h1msub_pos : 0 < 1 - i.lam := sub_pos.mpr i.lam_lt_one
  exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mpr
    (by simpa [Real.rpow_natCast] using hi.2.2)

/-- Input bitstring length $N_i = (2^b + 1)^d \cdot d(b' + 1)$. -/
@[expose] def TotalL1ContractionInst.inputLen (i : TotalL1ContractionInst) : ℕ :=
  (2 ^ i.b + 1) ^ i.d * (i.d * (i.b' + 1))

lemma TotalL1ContractionInst.inputLen_def (i : TotalL1ContractionInst) :
    i.inputLen = (2 ^ i.b + 1) ^ i.d * (i.d * (i.b' + 1)) := by rfl

private lemma TotalL1ContractionInst.d_le_log_inputLen {i : TotalL1ContractionInst}
    (hd : 0 < i.d) : i.d ≤ Nat.log 2 i.inputLen :=
  Nat.le_log_of_pow_le (by decide) <| by
    have hbase : 2 ≤ 2 ^ i.b + 1 := by have := Nat.one_le_two_pow (n := i.b); omega
    rw [i.inputLen_def]; exact (Nat.mul_one _).symm.trans_le <|
      Nat.mul_le_mul (Nat.pow_le_pow_left hbase i.d) (Nat.mul_pos hd (Nat.succ_pos i.b'))

lemma TotalL1ContractionInst.d_le_log_inputLen_add_one {i : TotalL1ContractionInst}
    (hd : 0 < i.d) : i.d ≤ Nat.log 2 i.inputLen + 1 :=
  (i.d_le_log_inputLen hd).trans (Nat.le_succ _)

private lemma TotalL1ContractionInst.d_mul_b_le_log_inputLen {i : TotalL1ContractionInst}
    (hd : 0 < i.d) : i.d * i.b ≤ Nat.log 2 i.inputLen :=
  Nat.le_log_of_pow_le (by decide) <| by
    rw [i.inputLen_def, mul_comm i.d i.b, pow_mul]; exact (Nat.mul_one _).symm.trans_le <|
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) i.d) (Nat.mul_pos hd (Nat.succ_pos _))

lemma TotalL1ContractionInst.d_mul_b_le_log_inputLen_add_one {i : TotalL1ContractionInst}
    (hd : 0 < i.d) : i.d * i.b ≤ Nat.log 2 i.inputLen + 1 :=
  (i.d_mul_b_le_log_inputLen hd).trans (Nat.le_succ _)

private lemma TotalL1ContractionInst.d_mul_b'_succ_le {C_b e_b : ℕ}
    {i : TotalL1ContractionInst} (hi : i.IsWellFormed C_b e_b) :
    i.d * (i.b' + 1) ≤ (C_b + 1) * (Nat.log 2 i.inputLen + 1) ^ (1 + e_b) := by
  set L := Nat.log 2 i.inputLen + 1
  have hb_le : i.b + 1 ≤ L := by
    have := (Nat.le_mul_of_pos_left i.b hi.1).trans (i.d_mul_b_le_log_inputLen hi.1); omega
  have hb'_le : i.b' + 1 ≤ (C_b + 1) * L ^ e_b := by
    calc i.b' + 1 ≤ C_b * L ^ e_b + L ^ e_b :=
          Nat.add_le_add (hi.2.1.trans (Nat.mul_le_mul_left C_b (Nat.pow_le_pow_left hb_le e_b)))
            (Nat.one_le_pow e_b L (Nat.succ_pos _))
      _ = (C_b + 1) * L ^ e_b := by rw [Nat.add_mul, Nat.one_mul]
  calc i.d * (i.b' + 1) ≤ L * ((C_b + 1) * L ^ e_b) :=
        Nat.mul_le_mul (i.d_le_log_inputLen_add_one hi.1) hb'_le
    _ = (C_b + 1) * L ^ (1 + e_b) := by rw [pow_add, pow_one]; ac_rfl

private lemma TotalL1ContractionInst.steps_bound_le {C_b e_b : ℕ}
    {i : TotalL1ContractionInst} (hi : i.IsWellFormed C_b e_b) :
    i.d * (i.d * (i.b + 1) + 1) ≤ 3 * (Nat.log 2 i.inputLen + 1) ^ 2 := by
  set L := Nat.log 2 i.inputLen + 1
  have h1 := i.d_mul_b_le_log_inputLen_add_one hi.1
  have h2 := i.d_le_log_inputLen_add_one hi.1
  have hdb : i.d * (i.b + 1) + 1 ≤ 3 * L := by rw [Nat.mul_add, Nat.mul_one]; omega
  calc i.d * (i.d * (i.b + 1) + 1) ≤ L * (3 * L) := Nat.mul_le_mul h2 hdb
    _ = 3 * L ^ 2 := by rw [pow_two]; ac_rfl

end InstanceParams

/-! ### 2. Grid Indexing and Bitstring Encoding -/

section GridEncoding

/-- Computable bijection between grid coordinate tuples `Fin d → Fin m` and `Fin (m ^ d)`. -/
def finFunFinEquiv (m : ℕ) : (d : ℕ) → (Fin d → Fin m) ≃ Fin (m ^ d)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun _ ↦ funext fun j ↦ j.elim0
      right_inv := fun k ↦ Fin.ext (Nat.lt_one_iff.mp (by simpa using k.isLt)).symm }
  | d + 1 =>
    (Fin.succFunEquiv (Fin m) d).trans
      (((finFunFinEquiv m d).prodCongr (Equiv.refl (Fin m))).trans
        (finProdFinEquiv.trans (finCongr (pow_succ m d).symm)))

/-- Decodes an `n`-bit vector `bits : Fin n → Bool` as a little-endian natural `< 2 ^ n`. -/
def natOfBits : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, bits => (if bits 0 then 1 else 0) + 2 * natOfBits (fun j ↦ bits j.succ)

lemma natOfBits_lt : {n : ℕ} → (bits : Fin n → Bool) → natOfBits bits < 2 ^ n
  | 0, _ => by simp [natOfBits]
  | n + 1, bits => by
    have ih := natOfBits_lt (fun j : Fin n ↦ bits j.succ)
    simp only [natOfBits, pow_succ']; split_ifs <;> omega

/-- Encodes a natural number `m` into its `n`-bit little-endian Boolean vector `Fin n → Bool`. -/
def bitsOfNat : (n : ℕ) → ℕ → Fin n → Bool
  | 0, _, _ => false
  | n + 1, m, i => Fin.cases (m % 2 == 1) (bitsOfNat n (m / 2)) i

lemma natOfBits_bitsOfNat : ∀ (n m : ℕ), m < 2 ^ n → natOfBits (bitsOfNat n m) = m
  | 0, m, hm => by have hm0 : m = 0 := Nat.lt_one_iff.mp (by simpa using hm); subst hm0; rfl
  | n + 1, m, hm => by
    have ih := natOfBits_bitsOfNat n (m / 2) (by rw [pow_succ'] at hm; omega)
    change (if m % 2 == 1 then 1 else 0) + 2 * natOfBits (bitsOfNat n (m / 2)) = m
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
    · rw [hmod]; change 0 + 2 * (m / 2) = m; omega
    · rw [hmod]; change 1 + 2 * (m / 2) = m; omega

/-- Embeds a discrete grid coordinate `x : Fin d → Fin (2 ^ b + 1)` into `dyadicGrid d b`. -/
noncomputable def gridPoint {d b : ℕ} (x : Fin d → Fin (2 ^ b + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ ((x j : ℕ) : ℝ) / (2 ^ b : ℝ)

lemma gridPoint_def {d b : ℕ} (x : Fin d → Fin (2 ^ b + 1)) :
    gridPoint x = WithLp.toLp 2 fun j ↦ ((x j : ℕ) : ℝ) / (2 ^ b : ℝ) := by rfl
lemma gridPoint_ofLp {d b : ℕ} (x : Fin d → Fin (2 ^ b + 1)) (j : Fin d) :
    (gridPoint x).ofLp j = ((x j : ℕ) : ℝ) / (2 ^ b : ℝ) := by rfl
lemma gridPoint_mem_dyadicGrid {d b : ℕ} (x : Fin d → Fin (2 ^ b + 1)) :
    gridPoint x ∈ dyadicGrid d b :=
  mem_dyadicGrid_iff.mpr fun j ↦ ⟨(x j : ℕ), Nat.lt_succ_iff.mp (x j).isLt, rfl⟩
lemma gridPoint_mem_unitCube {d b : ℕ} (x : Fin d → Fin (2 ^ b + 1)) :
    gridPoint x ∈ unitCube d :=
  dyadicGrid_subset_unitCube d b (gridPoint_mem_dyadicGrid x)

lemma gridPoint_injective {d b : ℕ} : Function.Injective (gridPoint (d := d) (b := b)) := by
  intro x₁ x₂ h; ext j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp j) h
  rw [gridPoint_ofLp, gridPoint_ofLp] at hj
  exact Nat.cast_injective ((div_left_inj₀ (by positivity : (2 ^ b : ℝ) ≠ 0)).mp hj)

lemma exists_gridPoint_eq_of_mem_dyadicGrid {d b : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ dyadicGrid d b) : ∃ x : Fin d → Fin (2 ^ b + 1), gridPoint x = y := by
  rw [mem_dyadicGrid_iff] at hy; choose k hk_le hk_eq using hy
  exact ⟨fun j ↦ ⟨k j, Nat.lt_succ_of_le (hk_le j)⟩, by ext j; exact (hk_eq j).symm⟩

/-- Linear bit index in `Fin i.inputLen` for bit `t` of coordinate `j` of `f(x)`. -/
private def bitIndex (i : TotalL1ContractionInst) (x : Fin i.d → Fin (2 ^ i.b + 1))
    (j : Fin i.d) (t : Fin (i.b' + 1)) : Fin i.inputLen :=
  finProdFinEquiv (finFunFinEquiv (2 ^ i.b + 1) i.d x, finProdFinEquiv (j, t))

/-- The `i.d * (i.b' + 1)` bit indices in `Fin i.inputLen` encoding `f(x)`. -/
def blockIndices (i : TotalL1ContractionInst) (x : Fin i.d → Fin (2 ^ i.b + 1)) :
    Fin (i.d * (i.b' + 1)) → Fin i.inputLen :=
  fun k ↦ finProdFinEquiv (finFunFinEquiv (2 ^ i.b + 1) i.d x, k)

lemma blockIndices_def (i : TotalL1ContractionInst) (x : Fin i.d → Fin (2 ^ i.b + 1)) :
    blockIndices i x = fun k ↦ finProdFinEquiv (finFunFinEquiv (2 ^ i.b + 1) i.d x, k) := by rfl

/-- Decodes coordinate `j` (`< 2 ^ (i.b' + 1)`) from an `i.d * (i.b' + 1)`-bit block. -/
def decodeCoordFromBlock (i : TotalL1ContractionInst)
    (block : Fin (i.d * (i.b' + 1)) → Bool) (j : Fin i.d) : ℕ :=
  natOfBits (fun t : Fin (i.b' + 1) ↦ block (finProdFinEquiv (j, t)))

lemma decodeCoordFromBlock_def (i : TotalL1ContractionInst)
    (block : Fin (i.d * (i.b' + 1)) → Bool) (j : Fin i.d) :
    decodeCoordFromBlock i block j =
      natOfBits (fun t : Fin (i.b' + 1) ↦ block (finProdFinEquiv (j, t))) := by rfl

/-- Decodes coordinate `j` (`< 2 ^ (i.b' + 1)`) of `f(x)` from oracle bitstring `w`. -/
def decodeCoord (i : TotalL1ContractionInst) (w : Fin i.inputLen → Bool)
    (x : Fin i.d → Fin (2 ^ i.b + 1)) (j : Fin i.d) : ℕ :=
  decodeCoordFromBlock i (fun k ↦ w (blockIndices i x k)) j

lemma decodeCoord_def (i : TotalL1ContractionInst) (w : Fin i.inputLen → Bool)
    (x : Fin i.d → Fin (2 ^ i.b + 1)) (j : Fin i.d) :
    decodeCoord i w x j = decodeCoordFromBlock i (fun k ↦ w (blockIndices i x k)) j := by rfl

/-- Syntactic validity of `f(x)` in bitstring `w`: all coordinates lie in `[0, 2 ^ i.b']`. -/
@[expose] def HasValidCoords (i : TotalL1ContractionInst) (w : Fin i.inputLen → Bool)
    (x : Fin i.d → Fin (2 ^ i.b + 1)) : Prop :=
  ∀ j : Fin i.d, decodeCoord i w x j ≤ 2 ^ i.b'

lemma hasValidCoords_def (i : TotalL1ContractionInst) (w : Fin i.inputLen → Bool)
    (x : Fin i.d → Fin (2 ^ i.b + 1)) :
    HasValidCoords i w x = (∀ j : Fin i.d, decodeCoord i w x j ≤ 2 ^ i.b') := by rfl

lemma hasValidCoords_iff (i : TotalL1ContractionInst) (w : Fin i.inputLen → Bool)
    (x : Fin i.d → Fin (2 ^ i.b + 1)) :
    HasValidCoords i w x ↔ ∀ j : Fin i.d, decodeCoord i w x j ≤ 2 ^ i.b' := by rfl

/-- Computable decidability of `HasValidCoords i w x`. -/
instance instDecidableHasValidCoords (i : TotalL1ContractionInst) (w : Fin i.inputLen → Bool)
    (x : Fin i.d → Fin (2 ^ i.b + 1)) : Decidable (HasValidCoords i w x) :=
  inferInstanceAs (Decidable (∀ j : Fin i.d, decodeCoord i w x j ≤ 2 ^ i.b'))

/-- Decodes an `i.d * (i.b' + 1)`-bit block as a point in `EuclideanSpace ℝ (Fin i.d)`. -/
private noncomputable def decodePointFromBlock (i : TotalL1ContractionInst)
    (block : Fin (i.d * (i.b' + 1)) → Bool) : EuclideanSpace ℝ (Fin i.d) :=
  WithLp.toLp 2 fun j ↦ (decodeCoordFromBlock i block j : ℝ) / (2 ^ i.b' : ℝ)

/-- Decodes `f(x)` from oracle bitstring `w` as a point in `EuclideanSpace ℝ (Fin i.d)`. -/
noncomputable def decodePoint (i : TotalL1ContractionInst) (w : Fin i.inputLen → Bool)
    (x : Fin i.d → Fin (2 ^ i.b + 1)) : EuclideanSpace ℝ (Fin i.d) :=
  WithLp.toLp 2 fun j ↦ (decodeCoord i w x j : ℝ) / (2 ^ i.b' : ℝ)

lemma decodePoint_def (i : TotalL1ContractionInst) (w : Fin i.inputLen → Bool)
    (x : Fin i.d → Fin (2 ^ i.b + 1)) :
    decodePoint i w x = WithLp.toLp 2 fun j ↦ (decodeCoord i w x j : ℝ) / (2 ^ i.b' : ℝ) := by rfl

private lemma decodePointFromBlock_eq_decodePoint (i : TotalL1ContractionInst)
    (w : Fin i.inputLen → Bool) (x : Fin i.d → Fin (2 ^ i.b + 1)) :
    decodePointFromBlock i (fun k ↦ w (blockIndices i x k)) = decodePoint i w x := by rfl

lemma decodePoint_mem_dyadicGrid {i : TotalL1ContractionInst} {w : Fin i.inputLen → Bool}
    {x : Fin i.d → Fin (2 ^ i.b + 1)} (hx : HasValidCoords i w x) :
    decodePoint i w x ∈ dyadicGrid i.d i.b' :=
  mem_dyadicGrid_iff.mpr fun j ↦ ⟨decodeCoord i w x j, hx j, rfl⟩

lemma decodePoint_mem_unitCube {i : TotalL1ContractionInst} {w : Fin i.inputLen → Bool}
    {x : Fin i.d → Fin (2 ^ i.b + 1)} (hx : HasValidCoords i w x) :
    decodePoint i w x ∈ unitCube i.d :=
  dyadicGrid_subset_unitCube i.d i.b' (decodePoint_mem_dyadicGrid hx)

/-- Encodes a grid map `g : (Fin i.d → Fin (2 ^ i.b + 1)) → (Fin i.d → Fin (2 ^ i.b' + 1))`
as an oracle bitstring `Fin i.inputLen → Bool`. -/
def encodeGridMap (i : TotalL1ContractionInst)
    (g : (Fin i.d → Fin (2 ^ i.b + 1)) → (Fin i.d → Fin (2 ^ i.b' + 1))) :
    Fin i.inputLen → Bool := fun idx ↦
  let p := finProdFinEquiv.symm idx
  let x := (finFunFinEquiv (2 ^ i.b + 1) i.d).symm p.1
  let jt := finProdFinEquiv.symm p.2
  bitsOfNat (i.b' + 1) (g x jt.1 : ℕ) jt.2

lemma decodeCoord_encodeGridMap (i : TotalL1ContractionInst)
    (g : (Fin i.d → Fin (2 ^ i.b + 1)) → (Fin i.d → Fin (2 ^ i.b' + 1)))
    (x : Fin i.d → Fin (2 ^ i.b + 1)) (j : Fin i.d) :
    decodeCoord i (encodeGridMap i g) x j = (g x j : ℕ) := by
  have hlt : (g x j : ℕ) < 2 ^ (i.b' + 1) := by
    have h1 : (g x j : ℕ) < 2 ^ i.b' + 1 := (g x j).isLt
    have := Nat.one_le_two_pow (n := i.b'); rw [pow_succ']; omega
  have hbits : (fun t : Fin (i.b' + 1) ↦ encodeGridMap i g (bitIndex i x j t)) =
      bitsOfNat (i.b' + 1) (g x j : ℕ) := funext fun t ↦ by simp [encodeGridMap, bitIndex]
  rw [decodeCoord_def, decodeCoordFromBlock_def]
  change natOfBits (fun t : Fin (i.b' + 1) ↦ encodeGridMap i g (bitIndex i x j t)) = _
  rw [hbits, natOfBits_bitsOfNat _ _ hlt]

lemma hasValidCoords_encodeGridMap (i : TotalL1ContractionInst)
    (g : (Fin i.d → Fin (2 ^ i.b + 1)) → (Fin i.d → Fin (2 ^ i.b' + 1)))
    (x : Fin i.d → Fin (2 ^ i.b + 1)) : HasValidCoords i (encodeGridMap i g) x := by
  rw [hasValidCoords_def]; intro j; rw [decodeCoord_encodeGridMap]
  exact Nat.lt_succ_iff.mp (g x j).isLt

lemma decodePoint_encodeGridMap (i : TotalL1ContractionInst)
    (g : (Fin i.d → Fin (2 ^ i.b + 1)) → (Fin i.d → Fin (2 ^ i.b' + 1)))
    (x : Fin i.d → Fin (2 ^ i.b + 1)) :
    decodePoint i (encodeGridMap i g) x = gridPoint (g x) := by
  ext j; rw [decodePoint_def, gridPoint_ofLp]
  change ((decodeCoord i (encodeGridMap i g) x j : ℕ) : ℝ) / (2 ^ i.b' : ℝ) = _
  rw [decodeCoord_encodeGridMap]

private lemma lpNorm_one_dyadic_sub_mul_pow {d : ℕ} (a : Fin d → ℕ) (b₁ : ℕ)
    (c : Fin d → ℕ) (b₂ : ℕ) :
    lpNorm 1 (WithLp.toLp 2 (fun j ↦ (a j : ℝ) / (2 ^ b₁ : ℝ)) -
        WithLp.toLp 2 (fun j ↦ (c j : ℝ) / (2 ^ b₂ : ℝ))) * ((2 : ℝ) ^ b₁ * (2 : ℝ) ^ b₂) =
      ((∑ j : Fin d, Int.natAbs ((a j : ℤ) * 2 ^ b₂ - (c j : ℤ) * 2 ^ b₁) : ℕ) : ℝ) := by
  have hb₁ : (0 : ℝ) < (2 : ℝ) ^ b₁ := by positivity
  have hb₂ : (0 : ℝ) < (2 : ℝ) ^ b₂ := by positivity
  rw [lpNorm_one_eq_sum_abs, Finset.sum_mul]; push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change |(a j : ℝ) / (2 ^ b₁ : ℝ) - (c j : ℝ) / (2 ^ b₂ : ℝ)| * ((2 : ℝ) ^ b₁ * (2 : ℝ) ^ b₂) = _
  rw [← abs_of_pos (mul_pos hb₁ hb₂), ← abs_mul, sub_mul]
  have h1 : ((a j : ℝ) / (2 ^ b₁ : ℝ)) * ((2 : ℝ) ^ b₁ * (2 : ℝ) ^ b₂) =
      (((a j : ℤ) * 2 ^ b₂ : ℤ) : ℝ) := by push_cast; field_simp [hb₁.ne']
  have h2 : ((c j : ℝ) / (2 ^ b₂ : ℝ)) * ((2 : ℝ) ^ b₁ * (2 : ℝ) ^ b₂) =
      (((c j : ℤ) * 2 ^ b₁ : ℤ) : ℝ) := by push_cast; field_simp [hb₂.ne']
  rw [h1, h2, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma lpNorm_one_grid_sub_block_mul_pow (i : TotalL1ContractionInst)
    (x : Fin i.d → Fin (2 ^ i.b + 1)) (block : Fin (i.d * (i.b' + 1)) → Bool) :
    lpNorm 1 (gridPoint x - decodePointFromBlock i block) * ((2 : ℝ) ^ i.b * (2 : ℝ) ^ i.b') =
      ((∑ j : Fin i.d, Int.natAbs (((x j : ℕ) : ℤ) * 2 ^ i.b' -
        (decodeCoordFromBlock i block j : ℤ) * 2 ^ i.b) : ℕ) : ℝ) := by
  rw [gridPoint_def]; unfold decodePointFromBlock
  exact lpNorm_one_dyadic_sub_mul_pow (fun j ↦ (x j : ℕ)) i.b (decodeCoordFromBlock i block) i.b'

/-- Computable Boolean check for `(S)`: valid coordinates and $\ell_1$-residual $\le \epsilon$. -/
private def isFixpointBlock (i : TotalL1ContractionInst) (x : Fin i.d → Fin (2 ^ i.b + 1))
    (block : Fin (i.d * (i.b' + 1)) → Bool) : Bool :=
  decide (∀ j : Fin i.d, decodeCoordFromBlock i block j ≤ 2 ^ i.b') &&
    decide ((∑ j : Fin i.d,
      Int.natAbs (((x j : ℕ) : ℤ) * 2 ^ i.b' - (decodeCoordFromBlock i block j : ℤ) * 2 ^ i.b)) *
        2 ^ i.kEps ≤ 2 ^ (i.b + i.b'))

private lemma isFixpointBlock_eq_true_iff (i : TotalL1ContractionInst)
    (x : Fin i.d → Fin (2 ^ i.b + 1)) (block : Fin (i.d * (i.b' + 1)) → Bool) :
    isFixpointBlock i x block = true ↔
      (∀ j : Fin i.d, decodeCoordFromBlock i block j ≤ 2 ^ i.b') ∧
        lpNorm 1 (gridPoint x - decodePointFromBlock i block) ≤ i.eps := by
  simp only [isFixpointBlock, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr Iff.rfl ?_
  have h2k : (0 : ℝ) < (2 : ℝ) ^ i.kEps := by positivity
  have hden : (0 : ℝ) < ((2 : ℝ) ^ i.b * (2 : ℝ) ^ i.b') * (2 : ℝ) ^ i.kEps := by positivity
  have heps : i.eps * (((2 : ℝ) ^ i.b * (2 : ℝ) ^ i.b') * (2 : ℝ) ^ i.kEps) =
      (2 : ℝ) ^ (i.b + i.b') := by
    rw [i.eps_def, zpow_neg, zpow_natCast, pow_add]; field_simp [h2k.ne']
  rw [← mul_le_mul_iff_left₀ hden, ← mul_assoc, lpNorm_one_grid_sub_block_mul_pow, heps]
  exact_mod_cast Iff.rfl

/-- Computable Boolean check for `gridPoint z ∈ bisectorHalfspace 1 (gridPoint x)
(decodePointFromBlock i block)`. -/
private def inBisectorBlock (i : TotalL1ContractionInst)
    (x z : Fin i.d → Fin (2 ^ i.b + 1)) (block : Fin (i.d * (i.b' + 1)) → Bool) : Bool :=
  decide ((∑ j : Fin i.d, Int.natAbs (((x j : ℕ) : ℤ) - ((z j : ℕ) : ℤ)) * 2 ^ i.b') ≤
    ∑ j : Fin i.d,
      Int.natAbs ((decodeCoordFromBlock i block j : ℤ) * 2 ^ i.b - ((z j : ℕ) : ℤ) * 2 ^ i.b'))

private lemma inBisectorBlock_eq_true_iff (i : TotalL1ContractionInst)
    (x z : Fin i.d → Fin (2 ^ i.b + 1)) (block : Fin (i.d * (i.b' + 1)) → Bool) :
    inBisectorBlock i x z block = true ↔
      gridPoint z ∈ bisectorHalfspace 1 (gridPoint x) (decodePointFromBlock i block) := by
  rw [mem_bisectorHalfspace_iff, inBisectorBlock, decide_eq_true_eq]
  have h2b : (0 : ℝ) < (2 : ℝ) ^ i.b := by positivity
  have hden : (0 : ℝ) < ((2 : ℝ) ^ i.b * (2 : ℝ) ^ i.b) * (2 : ℝ) ^ i.b' := by positivity
  have hl : lpNorm 1 (gridPoint x - gridPoint z) * ((2 : ℝ) ^ i.b * (2 : ℝ) ^ i.b) =
      ((∑ j : Fin i.d, Int.natAbs (((x j : ℕ) : ℤ) * 2 ^ i.b - ((z j : ℕ) : ℤ) * 2 ^ i.b) :
        ℕ) : ℝ) := by
    rw [gridPoint_def, gridPoint_def]
    exact lpNorm_one_dyadic_sub_mul_pow (fun j ↦ (x j : ℕ)) i.b (fun j ↦ (z j : ℕ)) i.b
  have hl_nat : (∑ j : Fin i.d, Int.natAbs (((x j : ℕ) : ℤ) * 2 ^ i.b -
      ((z j : ℕ) : ℤ) * 2 ^ i.b)) * 2 ^ i.b' =
      (∑ j : Fin i.d, Int.natAbs (((x j : ℕ) : ℤ) - ((z j : ℕ) : ℤ)) * 2 ^ i.b') * 2 ^ i.b := by
    simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ((x j : ℕ) : ℤ) * 2 ^ i.b - ((z j : ℕ) : ℤ) * 2 ^ i.b =
        (((x j : ℕ) : ℤ) - ((z j : ℕ) : ℤ)) * 2 ^ i.b by ring,
      Int.natAbs_mul, Int.natAbs_pow, show Int.natAbs (2 : ℤ) = 2 from rfl]
    ring
  have hl' : lpNorm 1 (gridPoint x - gridPoint z) * (((2 : ℝ) ^ i.b * (2 : ℝ) ^ i.b) *
      (2 : ℝ) ^ i.b') = ((∑ j : Fin i.d, Int.natAbs (((x j : ℕ) : ℤ) - ((z j : ℕ) : ℤ)) *
      2 ^ i.b' : ℕ) : ℝ) * (2 : ℝ) ^ i.b := by
    rw [← mul_assoc, hl]; exact_mod_cast hl_nat
  have hr' : lpNorm 1 (decodePointFromBlock i block - gridPoint z) *
      (((2 : ℝ) ^ i.b * (2 : ℝ) ^ i.b) * (2 : ℝ) ^ i.b') =
      ((∑ j : Fin i.d, Int.natAbs ((decodeCoordFromBlock i block j : ℤ) * 2 ^ i.b -
        ((z j : ℕ) : ℤ) * 2 ^ i.b') : ℕ) : ℝ) * (2 : ℝ) ^ i.b := by
    rw [lpNorm_sub_comm, show ((2 : ℝ) ^ i.b * (2 : ℝ) ^ i.b) * (2 : ℝ) ^ i.b' =
        ((2 : ℝ) ^ i.b * (2 : ℝ) ^ i.b') * (2 : ℝ) ^ i.b by ring, ← mul_assoc,
      lpNorm_one_grid_sub_block_mul_pow]
    congr 1; push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Int.natAbs_neg, neg_sub]
  rw [← mul_le_mul_iff_left₀ hden, hl', hr', mul_le_mul_iff_left₀ h2b]; exact_mod_cast Iff.rfl

end GridEncoding

/-! ### 3. Total Search Problem `totalL1ContractionSearch` -/

section SearchProblemDef

/-- Candidate outputs for the total $\ell_1$-contraction search problem on instance `i`. -/
inductive TotalL1ContractionOutput (i : TotalL1ContractionInst) where
  /-- Solution `(S)`: grid point `x` with valid `f(x)` encoding and `lpNorm 1 (x - f(x)) ≤ ε`. -/
  | fixpoint (x : Fin i.d → Fin (2 ^ i.b + 1)) : TotalL1ContractionOutput i
  /-- Violation `(V)`: set `P` of at most `d * (d * (b + 1) + 1)` grid points with valid `f`
  encodings whose bisector halfspaces cover all of $G^d_b$. -/
  | violation (P : Finset (Fin i.d → Fin (2 ^ i.b + 1))) : TotalL1ContractionOutput i
  /-- Syntactic bitstring violation: `f(x)` has a coordinate exceeding $2^{b'}$. -/
  | invalidCoord (x : Fin i.d → Fin (2 ^ i.b + 1)) : TotalL1ContractionOutput i
  /-- Syntactic parameter violation: `¬ i.IsWellFormed C_b e_b`. -/
  | invalidParams : TotalL1ContractionOutput i
  deriving DecidableEq

/-- The total $\ell_1$-contraction black-box search problem
$\ell_1\text{-\textsc{TotalContraction}}$ parameterized by `(C_b, e_b)`. -/
@[expose] noncomputable def totalL1ContractionSearch (C_b e_b : ℕ) :
    SearchProblem TotalL1ContractionInst where
  inputLen i := i.inputLen
  Output i := TotalL1ContractionOutput i
  solutions i :=
    {p | match p.2 with
      | .fixpoint x =>
        i.IsWellFormed C_b e_b ∧ HasValidCoords i p.1 x ∧
          lpNorm 1 (gridPoint x - decodePoint i p.1 x) ≤ i.eps
      | .violation P =>
        i.IsWellFormed C_b e_b ∧ P.card ≤ i.d * (i.d * (i.b + 1) + 1) ∧
          (∀ x ∈ P, HasValidCoords i p.1 x) ∧
          ∀ z : Fin i.d → Fin (2 ^ i.b + 1),
            ∃ x ∈ P, gridPoint z ∈ bisectorHalfspace 1 (gridPoint x) (decodePoint i p.1 x)
      | .invalidCoord x => i.IsWellFormed C_b e_b ∧ ¬ HasValidCoords i p.1 x
      | .invalidParams => ¬ i.IsWellFormed C_b e_b}

lemma totalL1ContractionSearch_def (C_b e_b : ℕ) :
    totalL1ContractionSearch C_b e_b =
      { inputLen := fun i ↦ i.inputLen
        Output := fun i ↦ TotalL1ContractionOutput i
        solutions := fun i ↦ {p | match p.2 with
          | .fixpoint x =>
            i.IsWellFormed C_b e_b ∧ HasValidCoords i p.1 x ∧
              lpNorm 1 (gridPoint x - decodePoint i p.1 x) ≤ i.eps
          | .violation P =>
            i.IsWellFormed C_b e_b ∧ P.card ≤ i.d * (i.d * (i.b + 1) + 1) ∧
              (∀ x ∈ P, HasValidCoords i p.1 x) ∧
              ∀ z : Fin i.d → Fin (2 ^ i.b + 1),
                ∃ x ∈ P, gridPoint z ∈ bisectorHalfspace 1 (gridPoint x) (decodePoint i p.1 x)
          | .invalidCoord x => i.IsWellFormed C_b e_b ∧ ¬ HasValidCoords i p.1 x
          | .invalidParams => ¬ i.IsWellFormed C_b e_b} } := by rfl

@[simp] lemma totalL1ContractionSearch_inputLen (C_b e_b : ℕ) (i : TotalL1ContractionInst) :
    (totalL1ContractionSearch C_b e_b).inputLen i = i.inputLen := by rfl
@[simp] lemma totalL1ContractionSearch_output (C_b e_b : ℕ) (i : TotalL1ContractionInst) :
    (totalL1ContractionSearch C_b e_b).Output i = TotalL1ContractionOutput i := by rfl

lemma totalL1ContractionSearch_rel_fixpoint (C_b e_b : ℕ) (i : TotalL1ContractionInst)
    (w : Fin i.inputLen → Bool) (x : Fin i.d → Fin (2 ^ i.b + 1)) :
    (totalL1ContractionSearch C_b e_b).Rel i w (.fixpoint x) ↔
      i.IsWellFormed C_b e_b ∧ HasValidCoords i w x ∧
        lpNorm 1 (gridPoint x - decodePoint i w x) ≤ i.eps := by rfl

lemma totalL1ContractionSearch_rel_violation (C_b e_b : ℕ) (i : TotalL1ContractionInst)
    (w : Fin i.inputLen → Bool) (P : Finset (Fin i.d → Fin (2 ^ i.b + 1))) :
    (totalL1ContractionSearch C_b e_b).Rel i w (.violation P) ↔
      i.IsWellFormed C_b e_b ∧ P.card ≤ i.d * (i.d * (i.b + 1) + 1) ∧
        (∀ x ∈ P, HasValidCoords i w x) ∧
        ∀ z : Fin i.d → Fin (2 ^ i.b + 1),
          ∃ x ∈ P, gridPoint z ∈ bisectorHalfspace 1 (gridPoint x) (decodePoint i w x) := by rfl

lemma totalL1ContractionSearch_rel_invalidCoord (C_b e_b : ℕ) (i : TotalL1ContractionInst)
    (w : Fin i.inputLen → Bool) (x : Fin i.d → Fin (2 ^ i.b + 1)) :
    (totalL1ContractionSearch C_b e_b).Rel i w (.invalidCoord x) ↔
      i.IsWellFormed C_b e_b ∧ ¬ HasValidCoords i w x := by rfl

lemma totalL1ContractionSearch_rel_invalidParams (C_b e_b : ℕ) (i : TotalL1ContractionInst)
    (w : Fin i.inputLen → Bool) :
    (totalL1ContractionSearch C_b e_b).Rel i w .invalidParams ↔
      ¬ i.IsWellFormed C_b e_b := by rfl

end SearchProblemDef

/-! ### 4. Polylogarithmic-Depth Verifier -/

section Verifier

/-- Computable total linear order on grid indices `(Fin d → Fin (2 ^ b + 1))`. -/
private def gridLe (d b : ℕ) (x y : Fin d → Fin (2 ^ b + 1)) : Prop :=
  (finFunFinEquiv (2 ^ b + 1) d x : ℕ) ≤ (finFunFinEquiv (2 ^ b + 1) d y : ℕ)

/-- Computable decidability of `gridLe d b`. -/
private instance instDecidableRelGridLe (d b : ℕ) : DecidableRel (gridLe d b) := fun x y ↦
  inferInstanceAs
    (Decidable ((finFunFinEquiv (2 ^ b + 1) d x : ℕ) ≤ (finFunFinEquiv (2 ^ b + 1) d y : ℕ)))
/-- Transitivity of `gridLe d b`. -/
private instance instIsTransGridLe (d b : ℕ) : IsTrans (Fin d → Fin (2 ^ b + 1)) (gridLe d b) :=
  ⟨fun _ _ _ h1 h2 ↦ Nat.le_trans h1 h2⟩
/-- Antisymmetry of `gridLe d b`. -/
private instance instAntisymmGridLe (d b : ℕ) : Std.Antisymm (gridLe d b) :=
  ⟨fun _ _ h1 h2 ↦ (finFunFinEquiv (2 ^ b + 1) d).injective (Fin.ext (Nat.le_antisymm h1 h2))⟩
/-- Totality of `gridLe d b`. -/
private instance instTotalGridLe (d b : ℕ) : Std.Total (gridLe d b) :=
  ⟨fun x y ↦ Nat.le_total (finFunFinEquiv (2 ^ b + 1) d x : ℕ)
    (finFunFinEquiv (2 ^ b + 1) d y : ℕ)⟩

/-- Canonical `p`-th element of a finite grid subset `P` under `gridLe d b`. -/
private def gridSortedGet {d b : ℕ} (P : Finset (Fin d → Fin (2 ^ b + 1))) (p : Fin P.card) :
    Fin d → Fin (2 ^ b + 1) :=
  (P.sort (gridLe d b)).get (p.cast (Finset.length_sort (gridLe d b)).symm)

private lemma gridSortedGet_mem {d b : ℕ} (P : Finset (Fin d → Fin (2 ^ b + 1)))
    (p : Fin P.card) : gridSortedGet P p ∈ P :=
  (Finset.mem_sort (gridLe d b)).mp (List.get_mem _ _)

private lemma exists_gridSortedGet_eq {d b : ℕ} {P : Finset (Fin d → Fin (2 ^ b + 1))}
    {x : Fin d → Fin (2 ^ b + 1)} (hx : x ∈ P) : ∃ p : Fin P.card, gridSortedGet P p = x := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((Finset.mem_sort (gridLe d b)).mpr hx)
  exact ⟨⟨k, hk.trans_eq (Finset.length_sort (gridLe d b))⟩, by simpa [gridSortedGet] using hget⟩

/-- Explicit deterministic decision-tree verifier for `totalL1ContractionSearch C_b e_b`. -/
def totalL1Verifier (C_b e_b : ℕ) (i : TotalL1ContractionInst)
    (o : TotalL1ContractionOutput i) : Cslib.DecisionTree (Fin i.inputLen) Bool :=
  if i.IsWellFormed C_b e_b then
    match o with
    | .invalidParams => .leaf false
    | .fixpoint x =>
      (queryVec (i.d * (i.b' + 1)) (blockIndices i x)).map (isFixpointBlock i x)
    | .invalidCoord x =>
      (queryVec (i.d * (i.b' + 1)) (blockIndices i x)).map
        fun block ↦ decide (¬ ∀ j : Fin i.d, decodeCoordFromBlock i block j ≤ 2 ^ i.b')
    | .violation P =>
      if P.card ≤ i.d * (i.d * (i.b + 1) + 1) then
        let idxs : Fin (P.card * (i.d * (i.b' + 1))) → Fin i.inputLen := fun idx ↦
          let pk := finProdFinEquiv.symm idx
          blockIndices i (gridSortedGet P pk.1) pk.2
        (queryVec (P.card * (i.d * (i.b' + 1))) idxs).map fun bits ↦
          let blockP : Fin P.card → Fin (i.d * (i.b' + 1)) → Bool :=
            fun p k ↦ bits (finProdFinEquiv (p, k))
          decide (∀ p : Fin P.card, ∀ j : Fin i.d, decodeCoordFromBlock i (blockP p) j ≤ 2 ^ i.b')
            && decide (∀ z : Fin i.d → Fin (2 ^ i.b + 1),
              ∃ p : Fin P.card, inBisectorBlock i (gridSortedGet P p) z (blockP p) = true)
      else .leaf false
  else match o with | .invalidParams => .leaf true | _ => .leaf false

/-- Exact soundness and completeness of `totalL1Verifier`. -/
theorem totalL1Verifier_eval_iff (C_b e_b : ℕ) (i : TotalL1ContractionInst)
    (o : TotalL1ContractionOutput i) (w : Fin i.inputLen → Bool) :
    (totalL1Verifier C_b e_b i o).eval w = true ↔
      (totalL1ContractionSearch C_b e_b).Rel i w o := by
  by_cases hi : i.IsWellFormed C_b e_b
  · unfold totalL1Verifier; rw [ite_eq_left hi]
    cases o <;> dsimp only
    · simp only [Cslib.DecisionTree.eval_map, eval_queryVec, isFixpointBlock_eq_true_iff,
        decodePointFromBlock_eq_decodePoint, totalL1ContractionSearch_rel_fixpoint]
      exact ⟨fun h ↦ ⟨hi, h⟩, fun h ↦ h.2⟩
    · rename_i P
      by_cases hcard : P.card ≤ i.d * (i.d * (i.b + 1) + 1)
      · rw [ite_eq_left hcard]
        simp only [Cslib.DecisionTree.eval_map, eval_queryVec, Bool.and_eq_true, decide_eq_true_eq,
          totalL1ContractionSearch_rel_violation]
        let blk : Fin P.card → Fin (i.d * (i.b' + 1)) → Bool := fun p k ↦ w (blockIndices i
          (gridSortedGet P (finProdFinEquiv.symm (finProdFinEquiv (p, k))).1)
          (finProdFinEquiv.symm (finProdFinEquiv (p, k))).2)
        have hblock : ∀ p : Fin P.card,
            blk p = fun k ↦ w (blockIndices i (gridSortedGet P p) k) := fun p ↦ funext fun k ↦ by
          simp [blk, Equiv.symm_apply_apply]
        have hvalid_iff :
            (∀ p j, decodeCoordFromBlock i (blk p) j ≤ 2 ^ i.b') ↔
              ∀ x ∈ P, HasValidCoords i w x := by
          refine ⟨fun h x hx ↦ ?_, fun h p ↦ ?_⟩
          · obtain ⟨p, rfl⟩ := exists_gridSortedGet_eq hx
            have hp := h p; rw [hblock p] at hp; exact hp
          · rw [hblock p]; exact h (gridSortedGet P p) (gridSortedGet_mem P p)
        have hcover_iff :
            (∀ z, ∃ p, inBisectorBlock i (gridSortedGet P p) z (blk p) = true) ↔
              ∀ z : Fin i.d → Fin (2 ^ i.b + 1), ∃ x ∈ P,
                gridPoint z ∈ bisectorHalfspace 1 (gridPoint x) (decodePoint i w x) := by
          refine forall_congr' fun z ↦ ⟨?_, ?_⟩
          · rintro ⟨p, hp⟩
            rw [hblock p, inBisectorBlock_eq_true_iff, decodePointFromBlock_eq_decodePoint] at hp
            exact ⟨gridSortedGet P p, gridSortedGet_mem P p, hp⟩
          · rintro ⟨x, hx, hxz⟩; obtain ⟨p, rfl⟩ := exists_gridSortedGet_eq hx
            refine ⟨p, ?_⟩
            rwa [hblock p, inBisectorBlock_eq_true_iff, decodePointFromBlock_eq_decodePoint]
        change (∀ p j, decodeCoordFromBlock i (blk p) j ≤ 2 ^ i.b') ∧
            (∀ z, ∃ p, inBisectorBlock i (gridSortedGet P p) z (blk p) = true) ↔ _
        rw [hvalid_iff, hcover_iff]; exact ⟨fun h ↦ ⟨hi, hcard, h⟩, fun h ↦ h.2.2⟩
      · rw [ite_eq_right hcard, totalL1ContractionSearch_rel_violation]
        simp [hcard]
    · simp only [Cslib.DecisionTree.eval_map, eval_queryVec, decide_eq_true_eq,
        totalL1ContractionSearch_rel_invalidCoord]
      exact ⟨fun h ↦ ⟨hi, h⟩, fun h ↦ h.2⟩
    · simp only [Cslib.DecisionTree.eval_leaf, Bool.false_eq_true,
        totalL1ContractionSearch_rel_invalidParams]
      exact ⟨fun h ↦ False.elim h, fun h ↦ h hi⟩
  · unfold totalL1Verifier; rw [ite_eq_right hi]
    cases o <;> dsimp only <;> simp only [Cslib.DecisionTree.eval_leaf, Bool.false_eq_true,
      totalL1ContractionSearch_rel_fixpoint, totalL1ContractionSearch_rel_violation,
      totalL1ContractionSearch_rel_invalidCoord, totalL1ContractionSearch_rel_invalidParams, hi,
      false_and, not_false_eq_true]

/-- Worst-case polylogarithmic depth bound for `totalL1Verifier`. -/
theorem totalL1Verifier_depth_le (C_b e_b : ℕ) (i : TotalL1ContractionInst)
    (o : TotalL1ContractionOutput i) :
    (totalL1Verifier C_b e_b i o).depth ≤
      3 * (C_b + 1) * (Nat.log 2 i.inputLen + 1) ^ (3 + e_b) := by
  by_cases hi : i.IsWellFormed C_b e_b
  · unfold totalL1Verifier; rw [ite_eq_left hi]
    set L := Nat.log 2 i.inputLen + 1
    have hblock := TotalL1ContractionInst.d_mul_b'_succ_le hi
    have hsteps := TotalL1ContractionInst.steps_bound_le hi
    have hsingle : i.d * (i.b' + 1) ≤ 3 * (C_b + 1) * L ^ (3 + e_b) := by
      calc i.d * (i.b' + 1) ≤ (C_b + 1) * L ^ (1 + e_b) := hblock
        _ ≤ (C_b + 1) * L ^ (3 + e_b) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
        _ ≤ 3 * ((C_b + 1) * L ^ (3 + e_b)) := Nat.le_mul_of_pos_left _ (by decide)
        _ = 3 * (C_b + 1) * L ^ (3 + e_b) := by ac_rfl
    cases o <;> dsimp only
    · rw [Cslib.DecisionTree.depth_map]; exact (depth_queryVec_le _ _).trans hsingle
    · rename_i P
      by_cases hcard : P.card ≤ i.d * (i.d * (i.b + 1) + 1)
      · rw [ite_eq_left hcard, Cslib.DecisionTree.depth_map]
        refine (depth_queryVec_le _ _).trans ?_
        calc P.card * (i.d * (i.b' + 1))
            ≤ (i.d * (i.d * (i.b + 1) + 1)) * (i.d * (i.b' + 1)) := Nat.mul_le_mul_right _ hcard
          _ ≤ (3 * L ^ 2) * ((C_b + 1) * L ^ (1 + e_b)) := Nat.mul_le_mul hsteps hblock
          _ = 3 * (C_b + 1) * L ^ (3 + e_b) := by
              rw [show 3 * (C_b + 1) * L ^ (3 + e_b) =
                (3 * L ^ 2) * ((C_b + 1) * L ^ (1 + e_b)) by
                rw [show 3 + e_b = 2 + (1 + e_b) by omega, pow_add]; ac_rfl]
      · rw [ite_eq_right hcard]; simp
    · rw [Cslib.DecisionTree.depth_map]; exact (depth_queryVec_le _ _).trans hsingle
    · simp
  · unfold totalL1Verifier; rw [ite_eq_right hi]
    cases o <;> dsimp only <;> simp

end Verifier

/-! ### 5. Centerpoint Cutting-Plane Solver and $\mathsf{FP}^{\mathrm{dt}}$ Membership -/

private lemma exists_gridCenterpoint (i : TotalL1ContractionInst)
    (M : Finset (Fin i.d → Fin (2 ^ i.b + 1))) :
    ∃ c : Fin i.d → Fin (2 ^ i.b + 1),
      IsDiscreteCenterpoint 1 (M.image gridPoint) (gridPoint c) := by
  have hsub : ((M.image gridPoint : Finset (EuclideanSpace ℝ (Fin i.d))) :
      Set (EuclideanSpace ℝ (Fin i.d))) ⊆ dyadicGrid i.d i.b := by
    intro y hy; rw [Finset.mem_coe, Finset.mem_image] at hy
    rcases hy with ⟨x, _, rfl⟩; exact gridPoint_mem_dyadicGrid x
  obtain ⟨c_pt, hc_mem, hc_center⟩ := exists_mem_dyadicGrid_isDiscreteCenterpoint_one hsub
  obtain ⟨c, rfl⟩ := exists_gridPoint_eq_of_mem_dyadicGrid hc_mem; exact ⟨c, hc_center⟩

private noncomputable def gridCenterpoint (i : TotalL1ContractionInst)
    (M : Finset (Fin i.d → Fin (2 ^ i.b + 1))) : Fin i.d → Fin (2 ^ i.b + 1) :=
  Classical.choose (exists_gridCenterpoint i M)

private lemma gridCenterpoint_spec (i : TotalL1ContractionInst)
    (M : Finset (Fin i.d → Fin (2 ^ i.b + 1))) :
    IsDiscreteCenterpoint 1 (M.image gridPoint) (gridPoint (gridCenterpoint i M)) :=
  Classical.choose_spec (exists_gridCenterpoint i M)

private structure SolverState (i : TotalL1ContractionInst) where
  rem : Finset (Fin i.d → Fin (2 ^ i.b + 1))
  queried : Finset (Fin i.d → Fin (2 ^ i.b + 1))
  done : Option (TotalL1ContractionOutput i)

private noncomputable def solverStep (i : TotalL1ContractionInst) (st : SolverState i) :
    Cslib.DecisionTree (Fin i.inputLen) (SolverState i) :=
  match st.done with
  | some _ => .leaf st
  | none =>
    let c := gridCenterpoint i st.rem
    (queryVec (i.d * (i.b' + 1)) (blockIndices i c)).map fun block ↦
      if ∀ j : Fin i.d, decodeCoordFromBlock i block j ≤ 2 ^ i.b' then
        if isFixpointBlock i c block then { st with done := some (.fixpoint c) }
        else { rem := st.rem.filter (fun z ↦ !(inBisectorBlock i c z block))
               queried := insert c st.queried, done := none }
      else { st with done := some (.invalidCoord c) }

private noncomputable def solverLoop (i : TotalL1ContractionInst) :
    ℕ → SolverState i → Cslib.DecisionTree (Fin i.inputLen) (SolverState i)
  | 0, st => .leaf st
  | k + 1, st => (solverStep i st).bind (solverLoop i k)

/-- Explicit polylogarithmic-depth deterministic decision-tree solver for
`totalL1ContractionSearch C_b e_b`. -/
noncomputable def totalL1Solver (C_b e_b : ℕ) (i : TotalL1ContractionInst) :
    Cslib.DecisionTree (Fin i.inputLen) (TotalL1ContractionOutput i) :=
  if i.IsWellFormed C_b e_b then
    (solverLoop i (i.d * (i.d * (i.b + 1) + 1)) ⟨Finset.univ, ∅, none⟩).map
      fun st ↦ st.done.getD (.violation st.queried)
  else .leaf .invalidParams

section SolverTheorems

private lemma solverStep_depth_le (i : TotalL1ContractionInst) (st : SolverState i) :
    (solverStep i st).depth ≤ i.d * (i.b' + 1) := by
  cases h : st.done with
  | some _ => simp [solverStep, h]
  | none =>
    simp only [solverStep, h, Cslib.DecisionTree.depth_map]
    exact depth_queryVec_le _ _

private lemma solverLoop_depth_le (i : TotalL1ContractionInst) (k : ℕ) (st : SolverState i) :
    (solverLoop i k st).depth ≤ k * (i.d * (i.b' + 1)) := by
  induction k generalizing st with
  | zero => simp [solverLoop]
  | succ k ih =>
    simp only [solverLoop]
    refine (Cslib.DecisionTree.depth_bind_le _ _ fun st' ↦ ih st').trans ?_
    calc (solverStep i st).depth + k * (i.d * (i.b' + 1))
        ≤ i.d * (i.b' + 1) + k * (i.d * (i.b' + 1)) :=
          Nat.add_le_add_right (solverStep_depth_le i st) _
      _ = (k + 1) * (i.d * (i.b' + 1)) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Worst-case polylogarithmic depth bound for `totalL1Solver`. -/
theorem totalL1Solver_depth_le (C_b e_b : ℕ) (i : TotalL1ContractionInst) :
    (totalL1Solver C_b e_b i).depth ≤
      3 * (C_b + 1) * (Nat.log 2 i.inputLen + 1) ^ (3 + e_b) := by
  by_cases hi : i.IsWellFormed C_b e_b
  · unfold totalL1Solver
    rw [ite_eq_left hi, Cslib.DecisionTree.depth_map]
    set L := Nat.log 2 i.inputLen + 1
    refine (solverLoop_depth_le i _ _).trans ?_
    calc (i.d * (i.d * (i.b + 1) + 1)) * (i.d * (i.b' + 1))
        ≤ (3 * L ^ 2) * ((C_b + 1) * L ^ (1 + e_b)) :=
          Nat.mul_le_mul (TotalL1ContractionInst.steps_bound_le hi)
            (TotalL1ContractionInst.d_mul_b'_succ_le hi)
      _ = 3 * (C_b + 1) * L ^ (3 + e_b) := by
          rw [show 3 * (C_b + 1) * L ^ (3 + e_b) =
            (3 * L ^ 2) * ((C_b + 1) * L ^ (1 + e_b)) by
            rw [show 3 + e_b = 2 + (1 + e_b) by omega, pow_add]; ac_rfl]
  · unfold totalL1Solver; rw [ite_eq_right hi]; simp

private lemma two_mul_pow_le_succ_pow {d : ℕ} (hd : 0 < d) : 2 * d ^ d ≤ (d + 1) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hbern : 1 + (d : ℝ) * (1 / (d : ℝ)) ≤ (1 + 1 / (d : ℝ)) ^ d :=
    one_add_mul_le_pow (by linarith [div_nonneg zero_le_one hd_pos.le]) d
  have h1d : 1 + 1 / (d : ℝ) = ((d : ℝ) + 1) / (d : ℝ) := by field_simp [hd_pos.ne']
  rw [mul_one_div_cancel hd_pos.ne', h1d, div_pow] at hbern
  have hreal : (2 : ℝ) * (d : ℝ) ^ d ≤ ((d : ℝ) + 1) ^ d :=
    (le_div_iff₀ (pow_pos hd_pos d)).mp (by linarith)
  exact_mod_cast hreal

private lemma pow_mul_gridCard_lt_succ_pow {d b : ℕ} (hd : 0 < d) :
    d ^ (d * (d * (b + 1) + 1)) * (2 ^ b + 1) ^ d <
      (d + 1) ^ (d * (d * (b + 1) + 1)) := by
  set m := d * (b + 1) + 1
  have hgrid : (2 ^ b + 1) ^ d ≤ 2 ^ (d * (b + 1)) := by
    have h1 : 2 ^ b + 1 ≤ 2 ^ (b + 1) := by
      have := Nat.one_le_two_pow (n := b); rw [pow_succ']; omega
    calc (2 ^ b + 1) ^ d ≤ (2 ^ (b + 1)) ^ d := Nat.pow_le_pow_left h1 d
      _ = 2 ^ (d * (b + 1)) := by rw [← pow_mul, mul_comm]
  have hlt_pow : (2 ^ b + 1) ^ d < 2 ^ m :=
    lt_of_le_of_lt hgrid (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have h2d : 2 ^ m * d ^ (d * m) ≤ (d + 1) ^ (d * m) := by
    calc 2 ^ m * d ^ (d * m) = (2 * d ^ d) ^ m := by rw [pow_mul, Nat.mul_pow]
      _ ≤ ((d + 1) ^ d) ^ m := Nat.pow_le_pow_left (two_mul_pow_le_succ_pow hd) m
      _ = (d + 1) ^ (d * m) := (pow_mul (d + 1) d m).symm
  calc d ^ (d * m) * (2 ^ b + 1) ^ d
      < d ^ (d * m) * 2 ^ m := Nat.mul_lt_mul_of_pos_left hlt_pow (Nat.pow_pos hd)
    _ = 2 ^ m * d ^ (d * m) := Nat.mul_comm _ _
    _ ≤ (d + 1) ^ (d * m) := h2d

private def SolverInvariant (C_b e_b : ℕ) (i : TotalL1ContractionInst)
    (t : ℕ) (w : Fin i.inputLen → Bool) (st : SolverState i) : Prop :=
  match st.done with
  | some out => (totalL1ContractionSearch C_b e_b).Rel i w out ∧ ∀ P, out ≠ .violation P
  | none =>
    st.queried.card ≤ t ∧ (∀ x ∈ st.queried, HasValidCoords i w x) ∧
      (∀ x ∈ st.queried, i.eps < lpNorm 1 (gridPoint x - decodePoint i w x)) ∧
      (∀ z : Fin i.d → Fin (2 ^ i.b + 1), z ∉ st.rem →
        ∃ x ∈ st.queried, gridPoint z ∈ bisectorHalfspace 1 (gridPoint x) (decodePoint i w x)) ∧
      (i.d + 1) ^ t * st.rem.card ≤ i.d ^ t * (2 ^ i.b + 1) ^ i.d

private lemma solverStep_card_rem_le (i : TotalL1ContractionInst)
    (M : Finset (Fin i.d → Fin (2 ^ i.b + 1))) (block : Fin (i.d * (i.b' + 1)) → Bool)
    (hne : gridPoint (gridCenterpoint i M) ≠ decodePointFromBlock i block) :
    (i.d + 1) * (M.filter (fun z ↦ !(inBisectorBlock i (gridCenterpoint i M) z block))).card ≤
      i.d * M.card := by
  classical
  let c := gridCenterpoint i M; let c_pt := gridPoint c; let y := decodePointFromBlock i block
  have hr_pos : 0 < ‖c_pt - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let r : ℝ := ‖c_pt - y‖; let v : EuclideanSpace ℝ (Fin i.d) := r⁻¹ • (c_pt - y)
  have hv_sph : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin i.d)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    exact inv_mul_cancel₀ hr_pos.ne'
  have hcrv : c_pt - r • v = y := by
    have hrv : r • v = c_pt - y := by
      dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    rw [hrv, sub_sub_cancel]
  have hsub_half : limitHalfspace 1 c_pt v ⊆ bisectorHalfspace 1 c_pt y := by
    rw [← hcrv]; exact limitHalfspace_subset_bisectorHalfspace 1 c_pt v hr_pos
  have hc_center := isDiscreteCenterpoint_iff_mul_le.mp (gridCenterpoint_spec i M) v hv_sph
  let Pin := M.filter (fun z ↦ inBisectorBlock i c z block = true)
  let Pout := M.filter (fun z ↦ !(inBisectorBlock i c z block))
  have hfilt_le : (@Finset.filter _ (· ∈ limitHalfspace 1 c_pt v) (Classical.decPred _)
      (M.image gridPoint)).card ≤ Pin.card := by
    have hsub_img : @Finset.filter _ (· ∈ limitHalfspace 1 c_pt v) (Classical.decPred _)
        (M.image gridPoint) ⊆ Pin.image gridPoint := by
      intro w hw; rw [Finset.mem_filter, Finset.mem_image] at hw
      rcases hw with ⟨⟨z, hzM, rfl⟩, hzH⟩
      exact Finset.mem_image_of_mem gridPoint (Finset.mem_filter.mpr
        ⟨hzM, (inBisectorBlock_eq_true_iff i c z block).mpr (hsub_half hzH)⟩)
    exact (Finset.card_le_card hsub_img).trans_eq
      (Finset.card_image_of_injective Pin gridPoint_injective)
  have hM_le : M.card ≤ (i.d + 1) * Pin.card := by
    calc M.card = (M.image gridPoint).card :=
          (Finset.card_image_of_injective M gridPoint_injective).symm
      _ ≤ (i.d + 1) * (@Finset.filter _ (· ∈ limitHalfspace 1 c_pt v) (Classical.decPred _)
            (M.image gridPoint)).card := hc_center
      _ ≤ (i.d + 1) * Pin.card := Nat.mul_le_mul_left _ hfilt_le
  have hsum : Pin.card + Pout.card = M.card := by
    simpa [Pin, Pout] using Finset.card_filter_add_card_filter_not (s := M)
      (fun z ↦ inBisectorBlock i c z block = true)
  have hmul : (i.d + 1) * Pin.card + (i.d + 1) * Pout.card = (i.d + 1) * M.card := by
    rw [← Nat.mul_add, hsum]
  have hmul_eq : (i.d + 1) * M.card = M.card + i.d * M.card := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  change (i.d + 1) * Pout.card ≤ i.d * M.card; omega

private lemma solverStep_preserves_invariant (C_b e_b : ℕ) {i : TotalL1ContractionInst}
    (hi : i.IsWellFormed C_b e_b) (t : ℕ) (w : Fin i.inputLen → Bool) (st : SolverState i)
    (hst : SolverInvariant C_b e_b i t w st) :
    SolverInvariant C_b e_b i (t + 1) w ((solverStep i st).eval w) := by
  cases hdone : st.done with
  | some _ => simpa [SolverInvariant, solverStep, hdone] using hst
  | none =>
    simp only [SolverInvariant, hdone] at hst
    rcases hst with ⟨hcard, hvalid_P, hno_fix_P, hcover, hrem⟩
    set c := gridCenterpoint i st.rem
    set block : Fin (i.d * (i.b' + 1)) → Bool := fun k ↦ w (blockIndices i c k)
    have hstep_eval : (solverStep i st).eval w =
        if ∀ j : Fin i.d, decodeCoordFromBlock i block j ≤ 2 ^ i.b' then
          if isFixpointBlock i c block then { st with done := some (.fixpoint c) }
          else { rem := st.rem.filter (fun z ↦ !(inBisectorBlock i c z block))
                 queried := insert c st.queried, done := none }
        else { st with done := some (.invalidCoord c) } := by
      simp [solverStep, hdone, c, block]
    rw [hstep_eval]
    by_cases hvalid : ∀ j : Fin i.d, decodeCoordFromBlock i block j ≤ 2 ^ i.b'
    · rw [ite_eq_left hvalid]
      have hvalid_c : HasValidCoords i w c := hvalid
      by_cases hfix : isFixpointBlock i c block = true
      · rw [ite_eq_left hfix]
        have hfix_spec := (isFixpointBlock_eq_true_iff i c block).mp hfix
        rw [decodePointFromBlock_eq_decodePoint] at hfix_spec
        dsimp only [SolverInvariant]; refine ⟨?_, fun P hP ↦ by cases hP⟩
        rw [totalL1ContractionSearch_rel_fixpoint]; exact ⟨hi, hvalid_c, hfix_spec.2⟩
      · rw [ite_eq_right hfix]
        simp only [SolverInvariant]
        have hgt_eps : i.eps < lpNorm 1 (gridPoint c - decodePoint i w c) := by
          by_contra hle; push Not at hle; apply hfix
          rw [isFixpointBlock_eq_true_iff, decodePointFromBlock_eq_decodePoint]
          exact ⟨hvalid, hle⟩
        have hne : gridPoint c ≠ decodePointFromBlock i block := by
          intro heq
          have h0 : lpNorm 1 (gridPoint c - decodePoint i w c) = 0 := by
            rw [← decodePointFromBlock_eq_decodePoint i w c, heq, sub_self, lpNorm_zero]
          linarith [i.eps_pos]
        refine ⟨(Finset.card_insert_le c st.queried).trans (Nat.add_le_add_right hcard 1),
          ?_, ?_, ?_, ?_⟩
        · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx_old <;>
            [exact hvalid_c; exact hvalid_P x hx_old]
        · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx_old <;>
            [exact hgt_eps; exact hno_fix_P x hx_old]
        · intro z hz; rw [Finset.mem_filter] at hz
          by_cases hz_rem : z ∈ st.rem
          · have hzb : inBisectorBlock i c z block = true := by
              by_contra hnot; exact hz ⟨hz_rem, by simp [hnot]⟩
            rw [inBisectorBlock_eq_true_iff, decodePointFromBlock_eq_decodePoint] at hzb
            exact ⟨c, Finset.mem_insert_self c st.queried, hzb⟩
          · obtain ⟨x, hxP, hxz⟩ := hcover z hz_rem
            exact ⟨x, Finset.mem_insert_of_mem hxP, hxz⟩
        · have hstep_card := solverStep_card_rem_le i st.rem block hne
          calc (i.d + 1) ^ (t + 1) *
                  (st.rem.filter (fun z ↦ !(inBisectorBlock i c z block))).card
              = (i.d + 1) ^ t * ((i.d + 1) *
                  (st.rem.filter (fun z ↦ !(inBisectorBlock i c z block))).card) := by
                rw [pow_succ, mul_assoc]
            _ ≤ (i.d + 1) ^ t * (i.d * st.rem.card) := Nat.mul_le_mul_left _ hstep_card
            _ = i.d * ((i.d + 1) ^ t * st.rem.card) := by ac_rfl
            _ ≤ i.d * (i.d ^ t * (2 ^ i.b + 1) ^ i.d) := Nat.mul_le_mul_left _ hrem
            _ = i.d ^ (t + 1) * (2 ^ i.b + 1) ^ i.d := by rw [pow_succ', mul_assoc]
    · rw [ite_eq_right hvalid]
      dsimp only [SolverInvariant]; refine ⟨?_, fun P hP ↦ by cases hP⟩
      rw [totalL1ContractionSearch_rel_invalidCoord]; exact ⟨hi, hvalid⟩

private lemma solverLoop_preserves_invariant (C_b e_b : ℕ) {i : TotalL1ContractionInst}
    (hi : i.IsWellFormed C_b e_b) (k t : ℕ) (w : Fin i.inputLen → Bool) (st : SolverState i)
    (hst : SolverInvariant C_b e_b i t w st) :
    SolverInvariant C_b e_b i (t + k) w ((solverLoop i k st).eval w) := by
  induction k generalizing t st with
  | zero => simpa [solverLoop] using hst
  | succ k ih =>
    rw [solverLoop, Cslib.DecisionTree.eval_bind]
    have h1 := solverStep_preserves_invariant C_b e_b hi t w st hst
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih (t + 1) ((solverStep i st).eval w) h1

private lemma solverLoop_final_invariant (C_b e_b : ℕ) {i : TotalL1ContractionInst}
    (hi : i.IsWellFormed C_b e_b) (w : Fin i.inputLen → Bool) :
    let K := i.d * (i.d * (i.b + 1) + 1)
    let stK := (solverLoop i K ⟨Finset.univ, ∅, none⟩).eval w
    (totalL1ContractionSearch C_b e_b).Rel i w (stK.done.getD (.violation stK.queried)) ∧
      (∀ P, stK.done.getD (.violation stK.queried) = .violation P →
        ∀ x ∈ P, i.eps < lpNorm 1 (gridPoint x - decodePoint i w x)) := by
  dsimp only; set K := i.d * (i.d * (i.b + 1) + 1)
  have hinit : SolverInvariant C_b e_b i 0 w ⟨Finset.univ, ∅, none⟩ :=
    ⟨by simp, fun _ hx ↦ by simp at hx, fun _ hx ↦ by simp at hx,
      fun _ hz ↦ by simp at hz, by simp⟩
  have hfin := solverLoop_preserves_invariant C_b e_b hi K 0 w ⟨Finset.univ, ∅, none⟩ hinit
  rw [Nat.zero_add] at hfin
  set stK := (solverLoop i K ⟨Finset.univ, ∅, none⟩).eval w
  dsimp only [SolverInvariant] at hfin
  cases hdone : stK.done with
  | some _ =>
    rw [hdone] at hfin
    refine ⟨by rw [Option.getD_some]; exact hfin.1, fun P hP _ _ ↦ ?_⟩
    rw [Option.getD_some] at hP; exact absurd hP (hfin.2 P)
  | none =>
    rw [hdone] at hfin
    rcases hfin with ⟨hcard, hvalid_P, hno_fix_P, hcover, hrem⟩
    have hlt : (i.d + 1) ^ K * stK.rem.card < (i.d + 1) ^ K :=
      lt_of_le_of_lt hrem (pow_mul_gridCard_lt_succ_pow hi.1)
    have hrem_zero : stK.rem.card = 0 := by
      by_contra hne
      have hle : (i.d + 1) ^ K ≤ (i.d + 1) ^ K * stK.rem.card :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
      omega
    have hrem_empty : stK.rem = ∅ := Finset.card_eq_zero.mp hrem_zero
    refine ⟨?_, fun P hP x hx ↦ ?_⟩
    · rw [Option.getD_none, totalL1ContractionSearch_rel_violation]
      exact ⟨hi, hcard, hvalid_P, fun z ↦ hcover z (by rw [hrem_empty]; simp)⟩
    · rw [Option.getD_none] at hP; cases hP; exact hno_fix_P x hx

/-- Correctness of `totalL1Solver`: on every instance `i` and bitstring `w`,
`(totalL1Solver C_b e_b i).eval w` satisfies `(totalL1ContractionSearch C_b e_b).Rel i w`. -/
theorem totalL1Solver_spec (C_b e_b : ℕ) (i : TotalL1ContractionInst)
    (w : Fin i.inputLen → Bool) :
    (totalL1ContractionSearch C_b e_b).Rel i w ((totalL1Solver C_b e_b i).eval w) := by
  by_cases hi : i.IsWellFormed C_b e_b
  · unfold totalL1Solver
    rw [ite_eq_left hi, Cslib.DecisionTree.eval_map]
    exact (solverLoop_final_invariant C_b e_b hi w).1
  · unfold totalL1Solver
    rw [ite_eq_right hi, Cslib.DecisionTree.eval_leaf,
      totalL1ContractionSearch_rel_invalidParams]; exact hi

/-- `totalL1ContractionSearch C_b e_b` belongs to $\mathsf{FP}^{\mathrm{dt}}$ for every
polynomial codomain precision bound `(C_b, e_b)`. -/
theorem totalL1ContractionSearch_inFPdt (C_b e_b : ℕ) :
    (totalL1ContractionSearch C_b e_b).InFPdt :=
  SearchProblem.inFPdt_of_verifier_of_solver
    ⟨3 * (C_b + 1), 3 + e_b, fun i o ↦
      ⟨totalL1Verifier C_b e_b i o, totalL1Verifier_depth_le C_b e_b i o,
        totalL1Verifier_eval_iff C_b e_b i o⟩⟩
    ⟨3 * (C_b + 1), 3 + e_b, fun i ↦
      ⟨totalL1Solver C_b e_b i, totalL1Solver_depth_le C_b e_b i,
        totalL1Solver_spec C_b e_b i⟩⟩

/-- `totalL1ContractionSearch C_b e_b` lies in `PaperLib.QueryComplexity.FPdt`. -/
theorem totalL1ContractionSearch_mem_fpdt (C_b e_b : ℕ) :
    totalL1ContractionSearch C_b e_b ∈ FPdt TotalL1ContractionInst :=
  (mem_fpdt_iff).mpr (totalL1ContractionSearch_inFPdt C_b e_b)

/-- `totalL1ContractionSearch C_b e_b` lies in `PaperLib.QueryComplexity.TFNPdt`. -/
theorem totalL1ContractionSearch_mem_tfnpdt (C_b e_b : ℕ) :
    totalL1ContractionSearch C_b e_b ∈ TFNPdt TotalL1ContractionInst :=
  fpdt_subset_tfnpdt TotalL1ContractionInst (totalL1ContractionSearch_mem_fpdt C_b e_b)

/-- `totalL1ContractionSearch C_b e_b` is a total black-box search problem. -/
theorem totalL1ContractionSearch_isTotal (C_b e_b : ℕ) :
    (totalL1ContractionSearch C_b e_b).IsTotal :=
  (totalL1ContractionSearch_inFPdt C_b e_b).isTotal

end SolverTheorems

/-! ### 6. Promise-Completeness and Intended-Domain Non-Vacuity Witnesses -/

section PromiseAndWitnesses

/-- Under `i.IsWellFormed C_b e_b`, if bitstring `w` validly encodes an $\ell_1$-contraction grid
map `f` with factor `i.lam`, then no set `P` of non-$\epsilon$-approximate fixpoints can be a valid
`(V)`-violation. -/
theorem no_violation_of_isGridLpContraction {C_b e_b : ℕ} {i : TotalL1ContractionInst}
    (hi : i.IsWellFormed C_b e_b) {w : Fin i.inputLen → Bool}
    {f : dyadicGrid i.d i.b → unitCube i.d}
    (henc : ∀ x : Fin i.d → Fin (2 ^ i.b + 1),
      HasValidCoords i w x ∧ (f ⟨gridPoint x, gridPoint_mem_dyadicGrid x⟩).1 = decodePoint i w x)
    (hf : IsGridLpContraction 1 i.lam f)
    {P : Finset (Fin i.d → Fin (2 ^ i.b + 1))}
    (hno_fix : ∀ x ∈ P, i.eps < lpNorm 1 (gridPoint x - decodePoint i w x)) :
    ¬ (totalL1ContractionSearch C_b e_b).Rel i w (.violation P) := by
  intro hrel; rw [totalL1ContractionSearch_rel_violation] at hrel
  rcases hrel with ⟨_, _, _, hcover⟩
  rw [isGridLpContraction_iff] at hf; obtain ⟨f', hf', hagree⟩ := hf
  let xStar : unitCube i.d := cubeFixedPoint (le_rfl : (1 : ℝ≥0∞) ≤ 1) hf'
  have hne : (dyadicGrid i.d i.b ∩
      lpClosedBall 1 xStar.1 (fixpointBallRadius i.eps i.lam)).Nonempty :=
    exists_mem_dyadicGrid_inter_lpClosedBall_fixpointBallRadius (le_rfl : (1 : ℝ≥0∞) ≤ 1)
      hi.1 xStar.2 i.eps_pos i.lam_nonneg i.lam_lt_one
      (TotalL1ContractionInst.logb_le_of_isWellFormed hi)
  obtain ⟨z_pt, hz_grid, hz_ball⟩ := hne
  obtain ⟨z, rfl⟩ := exists_gridPoint_eq_of_mem_dyadicGrid hz_grid
  obtain ⟨x, hxP, hz_bisec⟩ := hcover z
  let xGrid : dyadicGrid i.d i.b := ⟨gridPoint x, gridPoint_mem_dyadicGrid x⟩
  have hx_not_approx : ¬ IsGridLpApproxFixpoint 1 i.eps f xGrid := by
    rw [isGridLpApproxFixpoint_iff, (henc x).2]; exact not_le_of_gt (hno_fix x hxP)
  have hdisj := dyadicGrid_inter_lpClosedBall_disjoint_bisectorHalfspace
    (le_rfl : (1 : ℝ≥0∞) ≤ 1) hf' hagree hx_not_approx
  rw [(henc x).2] at hdisj; exact Set.disjoint_left.mp hdisj hz_ball hz_bisec

/-- Under `i.IsWellFormed C_b e_b`, if bitstring `w` validly encodes a `i.lam`-contraction grid
map `f`, then `totalL1Solver C_b e_b i` evaluated on `w` outputs a verified `.fixpoint x`
satisfying `IsGridLpApproxFixpoint 1 i.eps f`. -/
theorem exists_fixpoint_eval_solver_of_isGridLpContraction {C_b e_b : ℕ}
    {i : TotalL1ContractionInst} (hi : i.IsWellFormed C_b e_b)
    {w : Fin i.inputLen → Bool} {f : dyadicGrid i.d i.b → unitCube i.d}
    (henc : ∀ x : Fin i.d → Fin (2 ^ i.b + 1),
      HasValidCoords i w x ∧ (f ⟨gridPoint x, gridPoint_mem_dyadicGrid x⟩).1 = decodePoint i w x)
    (hf : IsGridLpContraction 1 i.lam f) :
    ∃ x : Fin i.d → Fin (2 ^ i.b + 1),
      (totalL1Solver C_b e_b i).eval w = .fixpoint x ∧
        IsGridLpApproxFixpoint 1 i.eps f ⟨gridPoint x, gridPoint_mem_dyadicGrid x⟩ := by
  have hfin := solverLoop_final_invariant C_b e_b hi w
  have heval : (totalL1Solver C_b e_b i).eval w =
      ((solverLoop i (i.d * (i.d * (i.b + 1) + 1)) ⟨Finset.univ, ∅, none⟩).eval w).done.getD
        (.violation ((solverLoop i (i.d * (i.d * (i.b + 1) + 1))
          ⟨Finset.univ, ∅, none⟩).eval w).queried) := by
    unfold totalL1Solver; rw [ite_eq_left hi, Cslib.DecisionTree.eval_map]
  cases hout : (totalL1Solver C_b e_b i).eval w with
  | fixpoint x =>
    have hrel := heval ▸ hfin.1; rw [hout, totalL1ContractionSearch_rel_fixpoint] at hrel
    exact ⟨x, rfl, by rw [isGridLpApproxFixpoint_iff, (henc x).2]; exact hrel.2.2⟩
  | invalidCoord x =>
    have hrel := heval ▸ hfin.1; rw [hout, totalL1ContractionSearch_rel_invalidCoord] at hrel
    exact False.elim (hrel.2 (henc x).1)
  | invalidParams =>
    have hrel := heval ▸ hfin.1; rw [hout, totalL1ContractionSearch_rel_invalidParams] at hrel
    exact False.elim (hrel hi)
  | violation P =>
    exact False.elim (no_violation_of_isGridLpContraction hi henc hf
      (hfin.2 P (heval.symm.trans hout)) (hout ▸ heval ▸ hfin.1))

private lemma witness_sol_of_const {i : TotalL1ContractionInst} (hi : i.IsWellFormed 1 1)
    (c₀_pt : Fin i.d → Fin (2 ^ i.b' + 1)) :
    let w_sol := encodeGridMap i (fun _ ↦ c₀_pt)
    ∃ x, (totalL1Solver 1 1 i).eval w_sol = .fixpoint x ∧
      (totalL1ContractionSearch 1 1).Rel i w_sol (.fixpoint x) ∧
      (totalL1Verifier 1 1 i (.fixpoint x)).eval w_sol = true := by
  dsimp only; let w_sol := encodeGridMap i (fun _ ↦ c₀_pt)
  let c₀ : unitCube i.d := ⟨gridPoint c₀_pt, gridPoint_mem_unitCube c₀_pt⟩
  let f_sol : dyadicGrid i.d i.b → unitCube i.d := fun _ ↦ c₀
  have hf_sol : IsGridLpContraction 1 i.lam f_sol := by
    refine ⟨fun _ ↦ c₀, ⟨i.lam_nonneg, i.lam_lt_one, fun _ _ ↦ ?_⟩, fun _ ↦ rfl⟩
    rw [sub_self, lpNorm_zero]; exact mul_nonneg i.lam_nonneg (lpNorm_nonneg 1 _)
  have henc : ∀ x : Fin i.d → Fin (2 ^ i.b + 1),
      HasValidCoords i w_sol x ∧
        (f_sol ⟨gridPoint x, gridPoint_mem_dyadicGrid x⟩).1 = decodePoint i w_sol x :=
    fun x ↦ ⟨hasValidCoords_encodeGridMap i (fun _ ↦ c₀_pt) x,
      (decodePoint_encodeGridMap i (fun _ ↦ c₀_pt) x).symm⟩
  obtain ⟨x, hx_eval, hx_fix⟩ := exists_fixpoint_eval_solver_of_isGridLpContraction hi henc hf_sol
  rw [isGridLpApproxFixpoint_iff, (henc x).2] at hx_fix
  have hrel : (totalL1ContractionSearch 1 1).Rel i w_sol (.fixpoint x) :=
    (totalL1ContractionSearch_rel_fixpoint 1 1 i w_sol x).mpr ⟨hi, (henc x).1, hx_fix⟩
  exact ⟨x, hx_eval, hrel, (totalL1Verifier_eval_iff 1 1 i (.fixpoint x) w_sol).mpr hrel⟩

private lemma witness_viol_of_no_fix {i : TotalL1ContractionInst} (hi : i.IsWellFormed 1 1)
    (g_viol : (Fin i.d → Fin (2 ^ i.b + 1)) → (Fin i.d → Fin (2 ^ i.b' + 1)))
    (hno_fix : ∀ x, i.eps < lpNorm 1 (gridPoint x - gridPoint (g_viol x))) :
    let w_viol := encodeGridMap i g_viol
    ∃ P, (totalL1Solver 1 1 i).eval w_viol = .violation P ∧
      (totalL1ContractionSearch 1 1).Rel i w_viol (.violation P) ∧
      (totalL1Verifier 1 1 i (.violation P)).eval w_viol = true := by
  dsimp only; let w_viol := encodeGridMap i g_viol
  have hrel := totalL1Solver_spec 1 1 i w_viol
  cases hout : (totalL1Solver 1 1 i).eval w_viol with
  | violation P =>
    rw [hout] at hrel
    exact ⟨P, rfl, hrel, (totalL1Verifier_eval_iff 1 1 i (.violation P) w_viol).mpr hrel⟩
  | fixpoint x =>
    rw [hout, totalL1ContractionSearch_rel_fixpoint, decodePoint_encodeGridMap] at hrel
    exact False.elim (not_le_of_gt (hno_fix x) hrel.2.2)
  | invalidCoord x =>
    rw [hout, totalL1ContractionSearch_rel_invalidCoord] at hrel
    exact False.elim (hrel.2 (hasValidCoords_encodeGridMap i g_viol x))
  | invalidParams =>
    rw [hout, totalL1ContractionSearch_rel_invalidParams] at hrel
    exact False.elim (hrel hi)

/-- Intended-domain non-vacuity witness for `totalL1ContractionSearch 1 1` at
`i₀ = ⟨2, 6, 6, 1, 1⟩`: `i₀.IsWellFormed 1 1` holds, the solver produces a verified
`(S)`-fixpoint on the contracting bitstring `w_sol`, and produces a verified `(V)`-violation on
the non-contracting bitstring `w_viol`. -/
theorem totalL1Contraction_intended_domain_witness :
    let i₀ : TotalL1ContractionInst := ⟨2, 6, 6, 1, 1⟩
    i₀.IsWellFormed 1 1 ∧
      ∃ w_sol w_viol : Fin i₀.inputLen → Bool,
        (∃ x, (totalL1Solver 1 1 i₀).eval w_sol = .fixpoint x ∧
          (totalL1ContractionSearch 1 1).Rel i₀ w_sol (.fixpoint x) ∧
          (totalL1Verifier 1 1 i₀ (.fixpoint x)).eval w_sol = true) ∧
        (∃ P, (totalL1Solver 1 1 i₀).eval w_viol = .violation P ∧
          (totalL1ContractionSearch 1 1).Rel i₀ w_viol (.violation P) ∧
          (totalL1Verifier 1 1 i₀ (.violation P)).eval w_viol = true) := by
  let i₀ : TotalL1ContractionInst := ⟨2, 6, 6, 1, 1⟩
  have hi₀ : i₀.IsWellFormed 1 1 := (i₀.isWellFormed_iff_nat 1 1).mpr (by decide)
  let c₀_pt : Fin i₀.d → Fin (2 ^ i₀.b' + 1) := fun _ ↦ ⟨32, by decide⟩
  let g_viol : (Fin i₀.d → Fin (2 ^ i₀.b + 1)) → (Fin i₀.d → Fin (2 ^ i₀.b' + 1)) :=
    fun x j ↦ if (x j : ℕ) ≤ 32 then ⟨64, by decide⟩ else ⟨0, by decide⟩
  have hno_fix : ∀ x, i₀.eps < lpNorm 1 (gridPoint x - gridPoint (g_viol x)) := fun x ↦ by
    rw [lpNorm_one_eq_sum_abs]
    have hcoord : ∀ j : Fin i₀.d,
        (1 / 2 : ℝ) ≤ |(gridPoint x - gridPoint (g_viol x)).ofLp j| := fun j ↦ by
      rw [PiLp.sub_apply, gridPoint_ofLp, gridPoint_ofLp]; dsimp only [g_viol, i₀]
      split_ifs with hle
      · have hxle : ((x j : ℕ) : ℝ) ≤ 32 := by exact_mod_cast hle
        rw [Fin.val_mk, abs_sub_comm, abs_of_nonneg (by push_cast; linarith)]
        push_cast; linarith
      · have hxgt : (33 : ℝ) ≤ ((x j : ℕ) : ℝ) := by exact_mod_cast (by omega : 33 ≤ (x j : ℕ))
        rw [Fin.val_mk, Nat.cast_zero, zero_div, sub_zero, abs_of_nonneg (by positivity)]
        push_cast; linarith
    have hsum : (1 : ℝ) ≤ ∑ j : Fin 2, |(gridPoint x - gridPoint (g_viol x)).ofLp j| := by
      rw [Fin.sum_univ_two]; linarith [hcoord 0, hcoord 1]
    have heps : i₀.eps = (1 / 2 : ℝ) := by rw [TotalL1ContractionInst.eps_def]; norm_num [i₀]
    linarith
  exact ⟨hi₀, encodeGridMap i₀ (fun _ ↦ c₀_pt), encodeGridMap i₀ g_viol,
    witness_sol_of_const hi₀ c₀_pt, witness_viol_of_no_fix hi₀ g_viol hno_fix⟩

end PromiseAndWitnesses

end Papers.arxiv_2503_16089
