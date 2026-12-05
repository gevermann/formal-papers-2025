module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Singh Kang, Landon Butler, Abhineet
   Agarwal, Yigit Efe Erginbas, Ramtin Pedarsani, Kannan Ramchandran, Bin Yu, "SPEX: Scaling
   Feature Interaction Explanations for LLMs", arXiv:2502.13870 (v1),
   https://arxiv.org/abs/2502.13870v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.InformationTheory.LocallyRepairableCode.CyclicBCH
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2502_13870.FourierMasking
public import TauCeti.InformationTheory.Coding.Puncture.Basic

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.Finite

/-!
# SPEX Systematic BCH Codes, Hard and Chase Soft Decoding, and Iterative Message Passing

Narrow-sense binary BCH generator polynomials and parity-check redundancy bounds, systematic
binary linear and BCH code constructions, code shortening, normalized factor-node ratio
decompositions, nearest-neighbor BCH hard decoding, Gaussian log-likelihood ratios and Chase soft
decoding, factor-to-variable correlation messages, iterative peeling residual invariants, and
$[7, 4, 3]$ and shortened $[6, 3, 3]$ binary BCH non-vacuity witnesses from `arXiv:2502.13870v1`
(*SPEX: Scaling Feature Interaction Explanations for LLMs*, Appendix A.3--A.4) under standard Lean
axioms.

## Main declarations

- `narrowSenseBchGenPoly`, `narrowSenseBchGenPoly_dvd_X_pow_sub_one`,
  `bch_redundancy_eq_and_le_mul_clog`, `narrowSenseBchGenPoly_two_mul_add_one_le_hammingMinDist`,
  `systematicGenMatrix`, `systematicColMatrix`, `systematicCode`, `systematicCodeword`,
  `checkedBy_fromCols_eq_systematicCode`, `shortenedParityMatrix`,
  `map_shorten_systematicCode_eq`, `le_hammingMinDist_shortenedParityMatrix`: narrow-sense BCH
  redundancy and minimum distance, systematic codes, shortening, and distance preservation.
- `factorNodeObs_eq_signal_add_interference`, `ratioScale`, `ratioInterference`,
  `factorNodeObs_div_unmodulatedObs_eq_ratio`: signal-plus-interference decompositions.
- `hardDecisionParity`, `hardDecisionNoise`, `bchHardReceived`, `boundedDistDecode`,
  `unique_systematicCodeword_of_noise_add_weight_le`, `bch_hard_decode_recovery`,
  `bch_hard_decode_singleton_recovery`: hard-decision parity estimation and recovery.
- `gaussianLLR`, `gaussianLLR_eq_two_div_var_mul`, `abs_gaussianLLR_le_iff`, `bchChaseDecode`,
  `bchChaseDecode_eq_some_imp`, `bchChaseDecode_eq_some_iff`, `bchChaseDecode_recovery`: Gaussian
  LLR and Chase soft decoding.
- `factorToVarMsg`, `factorToVarMsg_factorNodeObs_eq`, `peelFourierEst`, `peelFactorObs`,
  `peelFactorObs_eq_residual_factorNodeObs`, `peel_average_singleton_exact`: message passing.
- `bch74Parity`, `three_le_hammingMinDist_bch74`, `varNodeSum_overshoot_counterexample`,
  `bch63_chase_beyond_hard_radius_nonvacuity`, `bch74_genPoly_dvd`, `finrank_bch74_cyclicCode`,
  `bch74_hard_decode_nonvacuity`: $[7, 4, 3]$ and shortened $[6, 3, 3]$ binary BCH witnesses.

## Source correspondence

- `arXiv:2502.13870v1`, `\label{eq:sys-form}` (`algorithm_apdx.tex`, L38--52, L76):
  `narrow_sense_bch_two_mul_add_one_le_hammingMinDist`, `narrowSenseBchGenPoly`,
  `narrowSenseBchGenPoly_dvd_X_pow_sub_one`, `natDegree_narrowSenseBchGenPoly_le`,
  `bch_redundancy_eq_and_le_mul_clog`, `aeval_narrowSenseBchGenPoly_pow_eq_zero`,
  `narrowSenseBchGenPoly_two_mul_add_one_le_hammingMinDist`, `systematicGenMatrix`,
  `systematicColMatrix`, `systematicCode`, `systematicCodeword`, `vecMul_systematicGenMatrix`,
  `mulVec_systematicColMatrix`, `systematicCodeword_mem_systematicCode`, `mem_systematicCode_iff`,
  `systematicCodeword_injective`, `finrank_systematicCode`,
  `checkedBy_fromCols_eq_systematicCode`, `shortenedParityMatrix`, `shortenedRetainedSet`,
  `shortenedCoordEquiv`, `zeroPadMsg`, `map_shorten_systematicCode_eq`,
  `le_hammingMinDist_shortenedParityMatrix`.
- `arXiv:2502.13870v1`, `\label{eq:ratio}` (`algorithm_apdx.tex`, L105--112):
  `factorNodeObs_eq_signal_add_interference`, `ratioScale`, `ratioInterference`,
  `ratioScale_eq_div`, `factorNodeObs_div_unmodulatedObs_eq_ratio`.
- `arXiv:2502.13870v1`, `\label{lem:decoding}` (`algorithm_apdx.tex`,
  L113--150): `hardDecisionParity`, `hardDecisionNoise`, `mulVec_add_hardDecisionNoise`,
  `hardDecisionNoise_apply_eq_zero_of_abs_lt`, `hardDecisionNoise_eq_zero_of_singleton`,
  `hardReceivedWord`, `bchHardReceived`, `hammingDist_systematicCodeword_bchHardReceived`,
  `boundedDistDecode`, `unique_systematicCodeword_of_noise_add_weight_le`,
  `bch_hard_decode_recovery`, `bch_hard_decode_singleton_recovery`.
- `arXiv:2502.13870v1`, `\label{alg:bch-soft}` (`algorithm_apdx.tex`, L152--173):
  `gaussianLLR`, `gaussianLLR_eq_two_div_var_mul`, `abs_gaussianLLR_le_iff`,
  `gaussianLLR_eq_self_iff`, `gaussianLLR_one_one_ne_self`, `bchChaseDecode`,
  `bchChaseDecode_eq_some_imp`, `bchChaseDecode_eq_some_iff`, `bchChaseDecode_recovery`,
  `bch63_chase_beyond_hard_radius_nonvacuity`.
- `arXiv:2502.13870v1`, `\label{alg:message-pass}` (`algorithm_apdx.tex`,
  L175--228): `factorToVarMsg`, `factorToVarMsg_factorNodeObs_eq`,
  `factorToVarMsg_factorNodeObs_eq_of_singleton`, `peelFourierEst`, `peelFactorObs`,
  `peelFactorObs_eq_residual_factorNodeObs`, `varNodeAvgMsg`, `peel_average_singleton_exact`,
  `varNodeSum_overshoot_counterexample`.

## Formalization Notes

- In `arXiv:2502.13870v1`, Appendix A.4 (`appendix/algorithm_apdx.tex`, line 152) remarks that
  for $A(j) = 1$ and $w(j)_i \sim \mathcal{N}(0, \sigma^2)$ in `\eqref{eq:ratio}`, the normalized
  ratio $y = U_{c,i}(j) / U_{c,0}(j)$ equals
  $\log(\Pr(\langle p_i, k^* \rangle = 0) / \Pr(\langle p_i, k^* \rangle = 1))$. Under uniform
  prior on $\langle p_i, k^* \rangle \in \{0, 1\}$, `gaussianLLR_eq_two_div_var_mul` shows that
  this log-likelihood ratio is $(2 / \sigma^2) y$ (`gaussianLLR_eq_self_iff`,
  `gaussianLLR_one_one_ne_self`), while `abs_gaussianLLR_le_iff` confirms $|(2 / \sigma^2) y|$
  induces the exact same coordinate reliability ordering as $|y|$ in Chase decoding.
- In `arXiv:2502.13870v1`, Algorithm 4 line 25 (`appendix/algorithm_apdx.tex`, line 214) writes
  $\mu_{k \to \mathrm{all}} \gets \sum_{(k, c, j) \in
  \mathcal{S}_k} \mu_{(c, j) \to k}$ without dividing by $|\mathcal{S}_k|$, whereas Section 5.2
  (`sections/method.tex`, line 184) and Appendix A.4.2 (`appendix/algorithm_apdx.tex`, line 227)
  specify averaging the received messages (`varNodeAvgMsg`, `peel_average_singleton_exact`);
  `varNodeSum_overshoot_counterexample` shows on the $[7, 4, 3]$ BCH code that an unnormalized sum
  over $C = 3$ decoded noiseless singleton bins yields $3 F(k^*) \ne F(k^*)$.
-/

@[expose] public section

namespace Papers.arxiv_2502_13870

open scoped BigOperators Matrix
local notation "F2[" n "]" => (Fin n → ZMod 2)
local notation "Mat2[" r ", " c "]" => Matrix (Fin r) (Fin c) (ZMod 2)

/-! ### Systematic Generator and Parity-Check Matrices and Code Shortening -/
private lemma zmod2_eq_zero_or_one_bch : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
private lemma neg_eq_self_zmod2_matrix {m n : ℕ} (A : Mat2[m, n]) : -A = A := by
  ext i j; rcases zmod2_eq_zero_or_one_bch (A i j) with h | h <;> simp [h]
private lemma hammingDist_sumElim {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (x₁ y₁ : α → γ) (x₂ y₂ : β → γ) :
    hammingDist (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) = hammingDist x₁ y₁ + hammingDist x₂ y₂ := by
  simp only [hammingDist, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl
private lemma hammingNorm_sumElim {α β γ : Type*} [Fintype α] [Fintype β] [Zero γ] [DecidableEq γ]
    (x₁ : α → γ) (x₂ : β → γ) :
    hammingNorm (Sum.elim x₁ x₂) = hammingNorm x₁ + hammingNorm x₂ := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl
private lemma hammingDist_eq_hammingNorm_sub_bch {ι α : Type*} [Fintype ι] [AddGroup α]
    [DecidableEq α] (x y : ι → α) : hammingDist x y = hammingNorm (x - y) := by
  simp [hammingDist, hammingNorm, sub_eq_zero]
/-- Narrow-sense binary BCH consecutive-root bound $2 t + 1 \le d_{\mathrm{H}}(\langle g \rangle)$
when $\beta^1, \dots, \beta^{2t}$ are roots of $g \in \mathbb{F}_2[X]$. -/
theorem narrow_sense_bch_two_mul_add_one_le_hammingMinDist {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {nc t : ℕ} [NeZero nc] {g : Polynomial (ZMod 2)}
    (hne_bot : TauCeti.cyclicCodeOfGenPoly nc g ≠ ⊥) {β : K} (hβ : IsPrimitiveRoot β nc)
    (hroots : ∀ j : ℕ, j < 2 * t → Polynomial.aeval (β ^ (1 + (j : ℤ))) g = 0) :
    2 * t + 1 ≤ (TauCeti.cyclicCodeOfGenPoly nc g : Set (Fin nc → ZMod 2)).hammingMinDist :=
  TauCeti.bch_le_hammingMinDist_cyclicCodeOfGenPoly hne_bot hβ 1 (Nat.succ_pos (2 * t)) hroots
/-- Generator polynomial $\mathrm{lcm}_{0 \le i < t} \mathrm{minpoly}_{\mathbb{F}_2}(\beta^{2i+1})$
of a binary narrow-sense BCH code with error-correcting parameter $t$. -/
noncomputable def narrowSenseBchGenPoly {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (β : K) (t : ℕ) : Polynomial (ZMod 2) :=
  (Finset.range t).lcm fun i ↦ minpoly (ZMod 2) (β ^ (2 * i + 1))
lemma narrowSenseBchGenPoly_def {K : Type*} [Field K] [Algebra (ZMod 2) K] (β : K) (t : ℕ) :
    narrowSenseBchGenPoly β t =
      (Finset.range t).lcm fun i ↦ minpoly (ZMod 2) (β ^ (2 * i + 1)) := rfl
private lemma finset_lcm_ne_zero_and_natDegree_le {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (ZMod 2)) (hf : ∀ i ∈ s, f i ≠ 0) :
    s.lcm f ≠ 0 ∧ (s.lcm f).natDegree ≤ ∑ i ∈ s, (f i).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hls, hdeg⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hprod : f a * s.lcm f ≠ 0 := mul_ne_zero hfa hls
    have hdvd : GCDMonoid.lcm (f a) (s.lcm f) ∣ f a * s.lcm f :=
      lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    rw [Finset.lcm_insert, Finset.sum_insert ha]
    refine ⟨fun h0 ↦ hprod (zero_dvd_iff.mp (h0 ▸ hdvd)), ?_⟩
    exact (Polynomial.natDegree_le_of_dvd hdvd hprod).trans
      ((Polynomial.natDegree_mul hfa hls).trans_le (Nat.add_le_add_left hdeg _))
/-- For a primitive $(2^m - 1)$-th root of unity $\beta \in K$, `narrowSenseBchGenPoly β t`
divides $X^{2^m - 1} - 1$ over $\mathbb{F}_2$. -/
theorem narrowSenseBchGenPoly_dvd_X_pow_sub_one {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {m : ℕ} {β : K} (hβ : IsPrimitiveRoot β (2 ^ m - 1)) (t : ℕ) :
    narrowSenseBchGenPoly β t ∣ Polynomial.X ^ (2 ^ m - 1) - 1 := by
  rw [narrowSenseBchGenPoly_def, Finset.lcm_dvd_iff]; intro i _
  refine minpoly.dvd (ZMod 2) (β ^ (2 * i + 1)) ?_
  rw [map_sub, map_pow, Polynomial.aeval_X, map_one, ← pow_mul, mul_comm, pow_mul,
    hβ.pow_eq_one, one_pow, sub_self]
/-- Over a finite field extension $K / \mathbb{F}_2$, the degree of `narrowSenseBchGenPoly β t`
is at most $(\dim_{\mathbb{F}_2} K) \cdot t$. -/
theorem natDegree_narrowSenseBchGenPoly_le {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (β : K) (t : ℕ) :
    (narrowSenseBchGenPoly β t).natDegree ≤ Module.finrank (ZMod 2) K * t := by
  rw [narrowSenseBchGenPoly_def]
  have hle := (finset_lcm_ne_zero_and_natDegree_le (Finset.range t)
    (fun i ↦ minpoly (ZMod 2) (β ^ (2 * i + 1)))
    (fun i _ ↦ minpoly.ne_zero_of_finite (ZMod 2) _)).2
  calc ((Finset.range t).lcm fun i ↦ minpoly (ZMod 2) (β ^ (2 * i + 1))).natDegree
      ≤ ∑ i ∈ Finset.range t, (minpoly (ZMod 2) (β ^ (2 * i + 1))).natDegree := hle
    _ ≤ ∑ _i ∈ Finset.range t, Module.finrank (ZMod 2) K :=
        Finset.sum_le_sum fun i _ ↦ minpoly.natDegree_le (β ^ (2 * i + 1))
    _ = Module.finrank (ZMod 2) K * t := by simp [Nat.mul_comm]
/-- Primitive narrow-sense binary BCH parity-check redundancy theorem on
`TauCeti.cyclicCodeOfGenPoly`: for $K / \mathbb{F}_2$ of degree $m \ge 2$ and primitive root
$\beta \in K$ of order $n_c = 2^m - 1$, the redundancy $p = n_c - \dim_{\mathbb{F}_2} C$ equals
$\deg(g)$ and satisfies $p \le m t$ and $p \le t \lceil \log_2(n_c) \rceil$. -/
theorem bch_redundancy_eq_and_le_mul_clog {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {m : ℕ} (hm : 2 ≤ m)
    (hrank : Module.finrank (ZMod 2) K = m) {β : K} (hβ : IsPrimitiveRoot β (2 ^ m - 1))
    (t : ℕ) :
    let nc := 2 ^ m - 1
    let g := narrowSenseBchGenPoly β t
    let C := TauCeti.cyclicCodeOfGenPoly nc g
    nc - Module.finrank (ZMod 2) C = g.natDegree ∧
      nc - Module.finrank (ZMod 2) C ≤ m * t ∧
      nc - Module.finrank (ZMod 2) C ≤ t * Nat.clog 2 nc := by
  intro nc g C
  have hpow : 4 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hnc_pos : 0 < nc := by dsimp only [nc]; omega
  have : NeZero nc := ⟨hnc_pos.ne'⟩
  have hdvd : g ∣ Polynomial.X ^ nc - 1 := narrowSenseBchGenPoly_dvd_X_pow_sub_one hβ t
  have hg_le : g.natDegree ≤ nc := TauCeti.natDegree_le_of_dvd_X_pow_sub_one hdvd
  have hcodim : nc - Module.finrank (ZMod 2) C = g.natDegree := by
    dsimp only [C]; rw [TauCeti.finrank_cyclicCodeOfGenPoly hdvd]; omega
  have hmt : g.natDegree ≤ m * t := hrank ▸ natDegree_narrowSenseBchGenPoly_le β t
  refine ⟨hcodim, hcodim ▸ hmt, ?_⟩
  rw [hcodim, show Nat.clog 2 nc = m from clog_two_pow_sub_one hm, Nat.mul_comm]
  exact hmt
private def zmod2FrobeniusAlgHom (K : Type*) [Field K] [Algebra (ZMod 2) K] :
    K →ₐ[ZMod 2] K where
  toFun x := x ^ 2
  map_one' := one_pow 2
  map_mul' x y := mul_pow x y 2
  map_zero' := zero_pow (by decide)
  map_add' x y := by
    have h2 : (2 : K) = 0 := by
      rw [← Nat.cast_two, ← map_natCast (algebraMap (ZMod 2) K),
        show ((2 : ℕ) : ZMod 2) = 0 by decide, map_zero]
    calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
      _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]
  commutes' c := by rcases zmod2_eq_zero_or_one_bch c with rfl | rfl <;> simp
/-- Every consecutive power $\beta^r$ ($1 \le r \le 2 t$) is a root of `narrowSenseBchGenPoly β t`
via odd minimal-polynomial factors and Frobenius squaring over $\mathbb{F}_2$. -/
theorem aeval_narrowSenseBchGenPoly_pow_eq_zero {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (β : K) (t : ℕ) :
    ∀ r : ℕ, 1 ≤ r → r ≤ 2 * t → Polynomial.aeval (β ^ r) (narrowSenseBchGenPoly β t) = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr1 hr2t
    by_cases hodd : Odd r
    · obtain ⟨i, rfl⟩ := hodd
      have hi : i ∈ Finset.range t := Finset.mem_range.mpr (by omega)
      obtain ⟨q, hq⟩ := Finset.dvd_lcm (f := fun j ↦ minpoly (ZMod 2) (β ^ (2 * j + 1))) hi
      rw [narrowSenseBchGenPoly_def, hq, map_mul, minpoly.aeval, zero_mul]
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
      have hr_eq : r = 2 * k := by omega
      have hsq : β ^ r = zmod2FrobeniusAlgHom K (β ^ k) := by
        change β ^ r = (β ^ k) ^ 2; rw [← pow_mul, mul_comm, ← hr_eq]
      rw [hsq, Polynomial.aeval_algHom_apply, ih k (by omega) (by omega) (by omega), map_zero]
/-- Narrow-sense binary BCH minimum-distance bound $2 t + 1 \le d_{\mathrm{H}}(C)$ for
`TauCeti.cyclicCodeOfGenPoly nc (narrowSenseBchGenPoly β t)`. -/
theorem narrowSenseBchGenPoly_two_mul_add_one_le_hammingMinDist {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {nc t : ℕ} [NeZero nc] {β : K} (hβ : IsPrimitiveRoot β nc)
    (hne_bot : TauCeti.cyclicCodeOfGenPoly nc (narrowSenseBchGenPoly β t) ≠ ⊥) :
    2 * t + 1 ≤ (TauCeti.cyclicCodeOfGenPoly nc (narrowSenseBchGenPoly β t) :
      Set (Fin nc → ZMod 2)).hammingMinDist := by
  refine narrow_sense_bch_two_mul_add_one_le_hammingMinDist hne_bot hβ fun j hj ↦ ?_
  have hexp : β ^ (1 + (j : ℤ)) = β ^ (j + 1) := by
    rw [show (1 + (j : ℤ)) = ((j + 1 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [hexp]
  exact aeval_narrowSenseBchGenPoly_pow_eq_zero β t (j + 1) (by omega) (by omega)
/-- Row-oriented systematic generator matrix $[I_n \mid P^\top]$. -/
def systematicGenMatrix {p n : ℕ} (P : Mat2[p, n]) : Matrix (Fin n) (Fin n ⊕ Fin p) (ZMod 2) :=
  Matrix.fromCols (1 : Mat2[n, n]) P.transpose
/-- Column-oriented systematic generator matrix $\begin{bmatrix} I_n \\ P \end{bmatrix}$. -/
def systematicColMatrix {p n : ℕ} (P : Mat2[p, n]) : Matrix (Fin n ⊕ Fin p) (Fin n) (ZMod 2) :=
  Matrix.fromRows (1 : Mat2[n, n]) P
/-- Binary linear code on $\mathrm{Fin}\,n \oplus \mathrm{Fin}\,p$ generated by
`systematicGenMatrix P`. -/
def systematicCode {p n : ℕ} (P : Mat2[p, n]) : TauCeti.LinearCode (ZMod 2) (Fin n ⊕ Fin p) :=
  (systematicGenMatrix P).generatedBy
/-- Systematic codeword $(k, P k) \in \mathbb{F}_2^{n \oplus p}$ for $k \in \mathbb{F}_2^n$. -/
def systematicCodeword {p n : ℕ} (P : Mat2[p, n]) (k : F2[n]) : Fin n ⊕ Fin p → ZMod 2 :=
  Sum.elim k (P.mulVec k)
@[simp, grind =] lemma systematicCodeword_inl {p n : ℕ} (P : Mat2[p, n]) (k : F2[n]) (i : Fin n) :
    systematicCodeword P k (Sum.inl i) = k i := rfl
@[simp, grind =] lemma systematicCodeword_inr {p n : ℕ} (P : Mat2[p, n]) (k : F2[n]) (i : Fin p) :
    systematicCodeword P k (Sum.inr i) = P.mulVec k i := rfl
@[simp, grind =] lemma systematicCodeword_zero {p n : ℕ} (P : Mat2[p, n]) :
    systematicCodeword P 0 = 0 := by ext (i | i) <;> simp
/-- Row-vector encoding $k \cdot [I_n \mid P^\top]$ equals `systematicCodeword P k`. -/
@[simp, grind =] theorem vecMul_systematicGenMatrix {p n : ℕ} (P : Mat2[p, n]) (k : F2[n]) :
    k ᵥ* systematicGenMatrix P = systematicCodeword P k := by
  rw [systematicGenMatrix, systematicCodeword, Matrix.vecMul_fromCols, Matrix.vecMul_one,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
/-- Column-vector encoding $\begin{bmatrix} I_n \\ P \end{bmatrix} k$ equals
`systematicCodeword P k`. -/
@[simp, grind =] theorem mulVec_systematicColMatrix {p n : ℕ} (P : Mat2[p, n]) (k : F2[n]) :
    (systematicColMatrix P).mulVec k = systematicCodeword P k := by
  rw [systematicColMatrix, systematicCodeword, Matrix.fromRows_mulVec, Matrix.one_mulVec]
/-- Every `systematicCodeword P k` belongs to `systematicCode P`. -/
theorem systematicCodeword_mem_systematicCode {p n : ℕ} (P : Mat2[p, n]) (k : F2[n]) :
    systematicCodeword P k ∈ systematicCode P :=
  Matrix.mem_generatedBy_iff.mpr ⟨k, vecMul_systematicGenMatrix P k⟩
/-- Membership characterization of `systematicCode P` as the image of `systematicCodeword P`. -/
theorem mem_systematicCode_iff {p n : ℕ} (P : Mat2[p, n]) {c : Fin n ⊕ Fin p → ZMod 2} :
    c ∈ systematicCode P ↔ ∃ k : F2[n], systematicCodeword P k = c := by
  rw [systematicCode, Matrix.mem_generatedBy_iff]; simp_rw [vecMul_systematicGenMatrix]
/-- Systematic encoding `systematicCodeword P` is injective on $\mathbb{F}_2^n$. -/
theorem systematicCodeword_injective {p n : ℕ} (P : Mat2[p, n]) :
    Function.Injective (systematicCodeword P) := fun _ _ h ↦
  funext fun i ↦ by simpa using congrFun h (Sum.inl i)
private lemma linearIndependent_row_systematicGenMatrix {p n : ℕ} (P : Mat2[p, n]) :
    LinearIndependent (ZMod 2) (systematicGenMatrix P).row := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hvec : g ᵥ* systematicGenMatrix P = 0 :=
    funext fun idx ↦ by simpa [Matrix.vecMul, dotProduct, Matrix.row_apply] using congrFun hg idx
  rw [vecMul_systematicGenMatrix] at hvec
  exact fun i ↦
    congrFun (systematicCodeword_injective P (hvec.trans (systematicCodeword_zero P).symm)) i
/-- The $\mathbb{F}_2$-dimension of `systematicCode P` equals $n$. -/
@[simp] theorem finrank_systematicCode {p n : ℕ} (P : Mat2[p, n]) :
    Module.finrank (ZMod 2) (systematicCode P) = n := by
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy (systematicGenMatrix P))
    (linearIndependent_row_systematicGenMatrix P)
  rw [systematicCode, ← hcard, Fintype.card_fin]
private lemma toAddSubgroup_systematicCode_ne_bot {p n : ℕ} (hn : 0 < n) (P : Mat2[p, n]) :
    (systematicCode P).toAddSubgroup ≠ ⊥ := fun hbot ↦ by
  have hbot' : systematicCode P = ⊥ := SetLike.ext fun x ↦ SetLike.ext_iff.mp hbot x
  have hfr := finrank_systematicCode P; rw [hbot', finrank_bot] at hfr; omega
/-- Over $\mathbb{F}_2$, the parity-check matrix $[P \mid I_p]$ checks `systematicCode P`. -/
theorem checkedBy_fromCols_eq_systematicCode {p n : ℕ} (P : Mat2[p, n]) :
    (Matrix.fromCols P (1 : Mat2[p, p])).checkedBy = systematicCode P := by
  have h := Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one P.transpose
  rw [Matrix.transpose_transpose, neg_eq_self_zmod2_matrix] at h; exact h.symm
/-- Shortened parity matrix retaining the first $n \le k_c$ message columns of $P$. -/
def shortenedParityMatrix {p n kc : ℕ} (hn : n ≤ kc) (P : Mat2[p, kc]) : Mat2[p, n] :=
  P.submatrix id (Fin.castLE hn)
/-- Retained coordinate set in $\mathrm{Fin}\,k_c \oplus \mathrm{Fin}\,p$ under shortening. -/
def shortenedRetainedSet {n kc : ℕ} (hn : n ≤ kc) (p : ℕ) : Set (Fin kc ⊕ Fin p) :=
  Set.range (Sum.inl ∘ Fin.castLE hn) ∪ Set.range Sum.inr
/-- Coordinate bijection between $\mathrm{Fin}\,n \oplus \mathrm{Fin}\,p$ and
`shortenedRetainedSet hn p`. -/
def shortenedCoordEquiv {n kc : ℕ} (hn : n ≤ kc) (p : ℕ) :
    (Fin n ⊕ Fin p) ≃ shortenedRetainedSet hn p where
  toFun
    | Sum.inl m => ⟨Sum.inl (Fin.castLE hn m), Or.inl ⟨m, rfl⟩⟩
    | Sum.inr i => ⟨Sum.inr i, Or.inr ⟨i, rfl⟩⟩
  invFun s := match hs : s.1 with
    | Sum.inl j => Sum.inl ⟨j.1, by
        rcases s.2 with ⟨m, hm⟩ | ⟨_, hi⟩
        · rw [hs] at hm; exact (Sum.inl.inj hm) ▸ m.isLt
        · rw [hs] at hi; cases hi⟩
    | Sum.inr i => Sum.inr i
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with ⟨j | i, hs⟩ <;> rfl
/-- Zero-padded embedding of $k \in \mathbb{F}_2^n$ into $\mathbb{F}_2^{k_c}$. -/
def zeroPadMsg {n kc : ℕ} (k : F2[n]) (j : Fin kc) : ZMod 2 :=
  if hj : (j : ℕ) < n then k ⟨j, hj⟩ else 0
private lemma zeroPadMsg_castLE {n kc : ℕ} (hn : n ≤ kc) (k : F2[n]) (m : Fin n) :
    zeroPadMsg k (Fin.castLE hn m) = k m := by simp [zeroPadMsg, m.isLt]
private lemma zeroPadMsg_of_le {n kc : ℕ} (k : F2[n]) {j : Fin kc} (hj : n ≤ (j : ℕ)) :
    zeroPadMsg k j = 0 := by simp [zeroPadMsg, Nat.not_lt.mpr hj]
private lemma mulVec_zeroPadMsg {p n kc : ℕ} (hn : n ≤ kc) (P : Mat2[p, kc]) (k : F2[n]) :
    P.mulVec (zeroPadMsg k) = (shortenedParityMatrix hn P).mulVec k := by
  ext i
  simp only [Matrix.mulVec, dotProduct, shortenedParityMatrix, Matrix.submatrix_apply, id_eq]
  have hsub : ∑ j : Fin kc, P i j * zeroPadMsg k j =
      ∑ j ∈ Finset.univ.map (Fin.castLEEmb hn), P i j * zeroPadMsg k j :=
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ by
      rw [zeroPadMsg_of_le k (by_contra fun hlt ↦ hjnot (Finset.mem_map.mpr
        ⟨⟨j.1, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, rfl⟩)), mul_zero]).symm
  rw [hsub, Finset.sum_map]; exact Finset.sum_congr rfl fun m _ ↦ by
    change P i (Fin.castLE hn m) * zeroPadMsg k (Fin.castLE hn m) = _; rw [zeroPadMsg_castLE]
private lemma hammingNorm_zeroPadMsg {n kc : ℕ} (hn : n ≤ kc) (k : F2[n]) :
    hammingNorm (zeroPadMsg (kc := kc) k) = hammingNorm k := by
  have hmap : (Finset.univ.filter fun j : Fin kc ↦ zeroPadMsg k j ≠ 0) =
      (Finset.univ.filter fun m : Fin n ↦ k m ≠ 0).map (Fin.castLEEmb hn) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    refine ⟨fun hne ↦ ?_, fun ⟨m, hm, hmj⟩ ↦ hmj ▸ by simpa [zeroPadMsg, m.isLt] using hm⟩
    by_cases hj : (j : ℕ) < n
    · exact ⟨⟨j.1, hj⟩, by simpa [zeroPadMsg, hj] using hne, rfl⟩
    · exact absurd (by simp [zeroPadMsg, hj]) hne
  change (Finset.univ.filter fun j : Fin kc ↦ zeroPadMsg k j ≠ 0).card = _
  rw [hmap, Finset.card_map]; rfl
/-- Shortening `systematicCode P` to `shortenedRetainedSet hn p` via `TauCeti.shorten` and
reindexing via `shortenedCoordEquiv hn p` yields `systematicCode (shortenedParityMatrix hn P)`. -/
theorem map_shorten_systematicCode_eq {p n kc : ℕ} (hn : n ≤ kc) (P : Mat2[p, kc]) :
    (TauCeti.shorten (systematicCode P) (shortenedRetainedSet hn p)).map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (shortenedCoordEquiv hn p)).toLinearMap =
      systematicCode (shortenedParityMatrix hn P) := by
  ext c; simp only [Submodule.mem_map, TauCeti.mem_shorten, mem_systematicCode_iff]; constructor
  · rintro ⟨y, ⟨x, ⟨kBig, rfl⟩, hx0, hxy⟩, rfl⟩
    let k : F2[n] := fun m ↦ kBig (Fin.castLE hn m)
    have hkBig : kBig = zeroPadMsg k := funext fun j ↦ by
      by_cases hj : (j : ℕ) < n
      · simp only [zeroPadMsg, hj, ↓reduceDIte]; rfl
      · simpa [zeroPadMsg, hj] using hx0 (Sum.inl j) fun hmem ↦ by
          rcases hmem with ⟨m, hm⟩ | ⟨_, hi⟩; · exact hj ((Sum.inl.inj hm) ▸ m.isLt)
          · cases hi
    refine ⟨k, ?_⟩; ext (m | i)
    · simpa [LinearEquiv.funCongrLeft_apply, hkBig, shortenedCoordEquiv, zeroPadMsg_castLE] using
        hxy (shortenedCoordEquiv hn p (Sum.inl m))
    · change (shortenedParityMatrix hn P).mulVec k i = y (shortenedCoordEquiv hn p (Sum.inr i))
      rw [← mulVec_zeroPadMsg hn P k, ← hkBig]; exact hxy (shortenedCoordEquiv hn p (Sum.inr i))
  · rintro ⟨k, rfl⟩
    let x := systematicCodeword P (zeroPadMsg k)
    refine ⟨fun s ↦ x s.1, ⟨x, ⟨zeroPadMsg k, rfl⟩, fun idx hnot ↦ ?_, fun _ ↦ rfl⟩, ?_⟩
    · rcases idx with j | i
      · exact zeroPadMsg_of_le k (by_contra fun hlt ↦
          hnot (Or.inl ⟨⟨j.1, Nat.lt_of_not_ge hlt⟩, rfl⟩))
      · exact absurd (Or.inr ⟨i, rfl⟩) hnot
    · ext (m | i)
      · simp [x, LinearEquiv.funCongrLeft_apply, shortenedCoordEquiv, zeroPadMsg_castLE]
      · simpa [x, LinearEquiv.funCongrLeft_apply, shortenedCoordEquiv] using
          congrFun (mulVec_zeroPadMsg hn P k) i
/-- Shortening a systematic code to $n > 0$ message coordinates preserves any lower bound $d$ on
its minimum Hamming distance. -/
theorem le_hammingMinDist_shortenedParityMatrix {p n kc d : ℕ} (hn_pos : 0 < n) (hn : n ≤ kc)
    (P : Mat2[p, kc])
    (hd : d ≤ (systematicCode P : Set (Fin kc ⊕ Fin p → ZMod 2)).hammingMinDist) :
    d ≤ (systematicCode (shortenedParityMatrix hn P) :
      Set (Fin n ⊕ Fin p → ZMod 2)).hammingMinDist := by
  refine (Set.le_hammingMinDist_iff_hammingNorm
    (E := (systematicCode (shortenedParityMatrix hn P)).toAddSubgroup)
    (toAddSubgroup_systematicCode_ne_bot hn_pos _)).mpr fun c hc hc0 ↦ ?_
  obtain ⟨k, rfl⟩ := (mem_systematicCode_iff (shortenedParityMatrix hn P)).mp hc
  obtain ⟨m, hm⟩ := Function.ne_iff.mp (fun hk : k = 0 ↦ hc0 (by simp [hk]))
  let cBig := systematicCodeword P (zeroPadMsg k)
  have hcBig_ne : cBig ≠ 0 :=
    fun h0 ↦ hm (by simpa [cBig, zeroPadMsg_castLE] using congrFun h0 (Sum.inl (Fin.castLE hn m)))
  have hd_le := (Set.le_hammingMinDist_iff_hammingNorm (E := (systematicCode P).toAddSubgroup)
    (toAddSubgroup_systematicCode_ne_bot (lt_of_lt_of_le hn_pos hn) P)).mp hd cBig
    (systematicCodeword_mem_systematicCode P _) hcBig_ne
  have hwt : hammingNorm cBig =
      hammingNorm (systematicCodeword (shortenedParityMatrix hn P) k) := by
    dsimp only [cBig]; rw [systematicCodeword, systematicCodeword, hammingNorm_sumElim,
      hammingNorm_sumElim, hammingNorm_zeroPadMsg hn, mulVec_zeroPadMsg hn]
  exact hwt ▸ hd_le

/-! ### Normalized Factor-Node Ratio Signal-Plus-Interference Decomposition -/
/-- Unnormalized separation of $U_c(j)_i$ into signal and interference over
$\mathcal{A}_c(j) \setminus \{k^*\}$. -/
theorem factorNodeObs_eq_signal_add_interference {b p n : ℕ} (M : Mat2[b, n]) (P : Mat2[p, n])
    (f : F2[n] → ℝ) (j : F2[b]) (i : Fin p) {kStar : F2[n]} (hkStar : kStar ∈ aliasBin M j) :
    factorNodeObs M P f j i = spexFourier f kStar * bchSignature P kStar i +
      ∑ k ∈ (aliasBin M j).erase kStar, bchSignature P k i * spexFourier f k := by
  rw [factorNodeObs_eq_sum, ← Finset.add_sum_erase _ _ hkStar,
    mul_comm (bchSignature P kStar i) (spexFourier f kStar)]
/-- Multiplicative signal scale
$A(j) = (1 + \sum_{k \in \mathcal{A}_c(j) \setminus \{k^*\}} F(k) / F(k^*))^{-1}$. -/
noncomputable def ratioScale {b n : ℕ} (M : Mat2[b, n]) (f : F2[n] → ℝ) (j : F2[b])
    (kStar : F2[n]) : ℝ :=
  (1 + ∑ k ∈ (aliasBin M j).erase kStar, spexFourier f k / spexFourier f kStar)⁻¹
/-- Additive interference vector $w(j)_i$ in the normalized factor-node ratio. -/
noncomputable def ratioInterference {b p n : ℕ} (M : Mat2[b, n]) (P : Mat2[p, n])
    (f : F2[n] → ℝ) (j : F2[b]) (kStar : F2[n]) (i : Fin p) : ℝ :=
  (∑ k ∈ (aliasBin M j).erase kStar, bchSignature P k i * spexFourier f k) /
    (spexFourier f kStar + ∑ k ∈ (aliasBin M j).erase kStar, spexFourier f k)
/-- For $k^* \in \mathcal{A}_c(j)$ with $F(k^*) \ne 0$ and $U_{c,0}(j) \ne 0$,
`ratioScale` equals $F(k^*) / U_{c,0}(j)$. -/
theorem ratioScale_eq_div {b n : ℕ} {M : Mat2[b, n]} {f : F2[n] → ℝ} {j : F2[b]}
    {kStar : F2[n]} (hkStar : kStar ∈ aliasBin M j) (hFk : spexFourier f kStar ≠ 0)
    (hU0 : unmodulatedObs M f j ≠ 0) :
    ratioScale M f j kStar = spexFourier f kStar / unmodulatedObs M f j := by
  have hsum : spexFourier f kStar + ∑ k ∈ (aliasBin M j).erase kStar, spexFourier f k =
      unmodulatedObs M f j := by rw [unmodulatedObs_eq_sum, ← Finset.add_sum_erase _ _ hkStar]
  rw [ratioScale, ← Finset.sum_div]; refine inv_eq_of_mul_eq_one_right ?_
  rw [one_add_div hFk, hsum, div_mul_div_cancel₀ hFk, div_self hU0]
/-- Normalized factor-node ratio identity
$U_{c,i}(j) / U_{c,0}(j) = A(j) (-1)^{(P k^*)_i} + w(j)_i$. -/
theorem factorNodeObs_div_unmodulatedObs_eq_ratio {b p n : ℕ} {M : Mat2[b, n]} {P : Mat2[p, n]}
    {f : F2[n] → ℝ} {j : F2[b]} (i : Fin p) {kStar : F2[n]} (hkStar : kStar ∈ aliasBin M j)
    (hFk : spexFourier f kStar ≠ 0) (hU0 : unmodulatedObs M f j ≠ 0) :
    factorNodeObs M P f j i / unmodulatedObs M f j =
      ratioScale M f j kStar * bchSignature P kStar i + ratioInterference M P f j kStar i := by
  have hsum : unmodulatedObs M f j =
      spexFourier f kStar + ∑ k ∈ (aliasBin M j).erase kStar, spexFourier f k := by
    rw [unmodulatedObs_eq_sum, ← Finset.add_sum_erase _ _ hkStar]
  rw [factorNodeObs_eq_signal_add_interference M P f j i hkStar, add_div, mul_div_right_comm,
    ← ratioScale_eq_div hkStar hFk hU0, ratioInterference, ← hsum]

/-! ### BCH Hard Decoding and Bounded-Distance Recovery -/
/-- Hard-decision parity bit estimator $\mathbf{1}\{U_i / U_0 < 0\} \in \mathbb{F}_2$. -/
noncomputable def hardDecisionParity {p : ℕ} (U : Fin p → ℝ) (U0 : ℝ) (i : Fin p) : ZMod 2 :=
  if U i / U0 < 0 then 1 else 0
/-- Effective binary parity noise vector $n = \mathrm{hardDecisionParity}(U, U_0) - P k^*$. -/
noncomputable def hardDecisionNoise {p n : ℕ} (P : Mat2[p, n]) (kStar : F2[n]) (U : Fin p → ℝ)
    (U0 : ℝ) : Fin p → ZMod 2 := hardDecisionParity U U0 - P.mulVec kStar
/-- Additive parity decomposition $P k^* + n = \mathrm{hardDecisionParity}(U, U_0)$. -/
@[simp, grind =] theorem mulVec_add_hardDecisionNoise {p n : ℕ} (P : Mat2[p, n]) (kStar : F2[n])
    (U : Fin p → ℝ) (U0 : ℝ) :
    P.mulVec kStar + hardDecisionNoise P kStar U U0 = hardDecisionParity U U0 :=
  add_sub_cancel _ _
/-- Margin condition for zero hard-decision bit error: if $|w(j)_i| < A(j)$, bit $i$ is exact. -/
theorem hardDecisionNoise_apply_eq_zero_of_abs_lt {b p n : ℕ} {M : Mat2[b, n]} {P : Mat2[p, n]}
    {f : F2[n] → ℝ} {j : F2[b]} {kStar : F2[n]} {i : Fin p} (hkStar : kStar ∈ aliasBin M j)
    (hFk : spexFourier f kStar ≠ 0) (hU0 : unmodulatedObs M f j ≠ 0)
    (hw : |ratioInterference M P f j kStar i| < ratioScale M f j kStar) :
    hardDecisionNoise P kStar (factorNodeObs M P f j) (unmodulatedObs M f j) i = 0 := by
  obtain ⟨hw_neg, hw_pos⟩ := abs_lt.mp hw
  rw [hardDecisionNoise, Pi.sub_apply, sub_eq_zero, hardDecisionParity,
    factorNodeObs_div_unmodulatedObs_eq_ratio i hkStar hFk hU0, bchSignature_def]
  rcases zmod2_eq_zero_or_one_bch (P.mulVec kStar i) with hb | hb
  · simp [hb, not_lt.mpr (by linarith : 0 ≤ ratioScale M f j kStar + _)]
  · simp [hb, show -ratioScale M f j kStar + ratioInterference M P f j kStar i < 0 by linarith]
/-- In a noiseless singleton bin for $k^*$ with $F(k^*) \ne 0$, `hardDecisionNoise` vanishes. -/
theorem hardDecisionNoise_eq_zero_of_singleton {b p n : ℕ} {M : Mat2[b, n]} {P : Mat2[p, n]}
    {f : F2[n] → ℝ} {j : F2[b]} {kStar : F2[n]} (hkStar : kStar ∈ aliasBin M j)
    (hFk : spexFourier f kStar ≠ 0)
    (hsingle : ∀ k ∈ aliasBin M j, k ≠ kStar → spexFourier f k = 0) :
    hardDecisionNoise P kStar (factorNodeObs M P f j) (unmodulatedObs M f j) = 0 := by
  have hU0 : unmodulatedObs M f j ≠ 0 := by
    rw [unmodulatedObs_eq_of_singleton M f j hkStar hsingle]; exact hFk
  have hA : ratioScale M f j kStar = 1 := by
    rw [ratioScale_eq_div hkStar hFk hU0, unmodulatedObs_eq_of_singleton M f j hkStar hsingle,
      div_self hFk]
  ext i; refine hardDecisionNoise_apply_eq_zero_of_abs_lt hkStar hFk hU0 ?_
  rw [ratioInterference, Finset.sum_eq_zero fun k hk ↦ by
    rw [hsingle k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk), mul_zero],
    zero_div, abs_zero, hA]; norm_num
/-- Zero-padded received word $(0, r_{\mathrm{parity}}) \in \mathbb{F}_2^{n \oplus p}$. -/
def hardReceivedWord {p n : ℕ} (rParity : Fin p → ZMod 2) : Fin n ⊕ Fin p → ZMod 2 :=
  Sum.elim (0 : F2[n]) rParity
/-- Hard-input received word $(0, \mathrm{hardDecisionParity}(U, U_0))$ from observations. -/
noncomputable def bchHardReceived {p n : ℕ} (U : Fin p → ℝ) (U0 : ℝ) : Fin n ⊕ Fin p → ZMod 2 :=
  hardReceivedWord (hardDecisionParity U U0)
/-- Hamming distance from `systematicCodeword P kStar` to `hardReceivedWord rParity`. -/
theorem hammingDist_systematicCodeword_hardReceivedWord {p n : ℕ} (P : Mat2[p, n]) (kStar : F2[n])
    (rParity : Fin p → ZMod 2) :
    hammingDist (systematicCodeword P kStar) (hardReceivedWord rParity) =
      hammingDist rParity (P.mulVec kStar) + hammingNorm kStar := by
  rw [systematicCodeword, hardReceivedWord, hammingDist_sumElim, hammingDist_zero_right,
    hammingDist_comm (P.mulVec kStar) rParity, Nat.add_comm]
/-- Exact Hamming distance identity $d_{\mathrm{H}}(c, r) = |n| + |k^*|$. -/
theorem hammingDist_systematicCodeword_bchHardReceived {p n : ℕ} (P : Mat2[p, n]) (kStar : F2[n])
    (U : Fin p → ℝ) (U0 : ℝ) :
    hammingDist (systematicCodeword P kStar) (bchHardReceived U U0) =
      hammingNorm (hardDecisionNoise P kStar U U0) + hammingNorm kStar := by
  rw [bchHardReceived, hammingDist_systematicCodeword_hardReceivedWord,
    hammingDist_eq_hammingNorm_sub_bch, hardDecisionNoise]
/-- Bounded-distance systematic decoder returning `some k` when
$r \in B_{\mathrm{H}}(\mathrm{systematicCodeword}\,P\,k, t)$ and `none` otherwise. -/
noncomputable def boundedDistDecode {p n : ℕ} (P : Mat2[p, n]) (t : ℕ)
    (r : Fin n ⊕ Fin p → ZMod 2) : Option F2[n] := by
  classical
  exact if h : ∃ k : F2[n], r ∈ TauCeti.hammingBall (systematicCodeword P k) t
    then some (Classical.choose h) else none
lemma mem_hammingBall_of_boundedDistDecode_eq_some {p n t : ℕ} {P : Mat2[p, n]}
    {r : Fin n ⊕ Fin p → ZMod 2} {k : F2[n]} (hdec : boundedDistDecode P t r = some k) :
    r ∈ TauCeti.hammingBall (systematicCodeword P k) t := by
  classical
  by_cases hex : ∃ k' : F2[n], r ∈ TauCeti.hammingBall (systematicCodeword P k') t
  · rw [boundedDistDecode, dite_eq_left_of_eq_true (eq_true hex)] at hdec
    exact (Option.some.inj hdec) ▸ Classical.choose_spec hex
  · rw [boundedDistDecode, dite_eq_right_of_eq_false (eq_false hex)] at hdec; cases hdec
lemma boundedDistDecode_eq_some_of_mem_hammingBall {p n t : ℕ} {P : Mat2[p, n]}
    (hd : 2 * t + 1 ≤ (systematicCode P : Set (Fin n ⊕ Fin p → ZMod 2)).hammingMinDist)
    {r : Fin n ⊕ Fin p → ZMod 2} {kStar : F2[n]}
    (hr : r ∈ TauCeti.hammingBall (systematicCodeword P kStar) t) :
    boundedDistDecode P t r = some kStar := by
  classical
  have hex : ∃ k : F2[n], r ∈ TauCeti.hammingBall (systematicCodeword P k) t := ⟨kStar, hr⟩
  have hdec : boundedDistDecode P t r = some (Classical.choose hex) := by
    rw [boundedDistDecode, dite_eq_left_of_eq_true (eq_true hex)]
  rw [hdec, systematicCodeword_injective P
    (TauCeti.eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist hd
      (systematicCodeword_mem_systematicCode P _) (systematicCodeword_mem_systematicCode P kStar)
      (Classical.choose_spec hex) hr)]
/-- Unique codeword recovery in the radius-$t$ ball around `bchHardReceived U U0` when
$2 t + 1 \le d_{\mathrm{H}}(\mathrm{systematicCode}\,P)$ and $|n| + |k^*| \le t$. -/
theorem unique_systematicCodeword_of_noise_add_weight_le {p n t : ℕ} {P : Mat2[p, n]}
    {kStar : F2[n]} {U : Fin p → ℝ} {U0 : ℝ}
    (hd : 2 * t + 1 ≤ (systematicCode P : Set (Fin n ⊕ Fin p → ZMod 2)).hammingMinDist)
    (hwt : hammingNorm (hardDecisionNoise P kStar U U0) + hammingNorm kStar ≤ t) :
    systematicCodeword P kStar ∈ TauCeti.hammingBall (bchHardReceived (n := n) U U0) t ∧
      ∀ c ∈ systematicCode P, c ∈ TauCeti.hammingBall (bchHardReceived (n := n) U U0) t →
        c = systematicCodeword P kStar := by
  have hr_ball : bchHardReceived (n := n) U U0 ∈
      TauCeti.hammingBall (systematicCodeword P kStar) t := by
    rw [TauCeti.mem_hammingBall, hammingDist_systematicCodeword_bchHardReceived]; exact hwt
  refine ⟨TauCeti.mem_hammingBall.mpr
    ((hammingDist_comm _ _).trans_le (TauCeti.mem_hammingBall.mp hr_ball)), fun c hc hc_ball ↦ ?_⟩
  exact TauCeti.eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist hd hc
    (systematicCodeword_mem_systematicCode P kStar)
    (TauCeti.mem_hammingBall.mpr
      ((hammingDist_comm _ _).trans_le (TauCeti.mem_hammingBall.mp hc_ball))) hr_ball
/-- BCH hard-decoding recovery when $2 t + 1 \le d_{\mathrm{H}}(\mathrm{systematicCode}\,P)$ and
$|n| + |k^*| \le t$. -/
theorem bch_hard_decode_recovery {p n t : ℕ} {P : Mat2[p, n]} {kStar : F2[n]} {U : Fin p → ℝ}
    {U0 : ℝ} (hd : 2 * t + 1 ≤ (systematicCode P : Set (Fin n ⊕ Fin p → ZMod 2)).hammingMinDist)
    (hwt : hammingNorm (hardDecisionNoise P kStar U U0) + hammingNorm kStar ≤ t) :
    boundedDistDecode P t (bchHardReceived U U0) = some kStar :=
  boundedDistDecode_eq_some_of_mem_hammingBall hd <| by
    rw [TauCeti.mem_hammingBall, hammingDist_systematicCodeword_bchHardReceived]; exact hwt
/-- Singleton-bin BCH hard-decoding recovery when $k^*$ is the sole active frequency in
$\mathcal{A}_c(j)$ with $F(k^*) \ne 0$, $|k^*| \le t$, and $2 t + 1 \le d_{\mathrm{H}}(C)$. -/
theorem bch_hard_decode_singleton_recovery {b p n t : ℕ} {M : Mat2[b, n]} {P : Mat2[p, n]}
    {f : F2[n] → ℝ} {j : F2[b]} {kStar : F2[n]}
    (hd : 2 * t + 1 ≤ (systematicCode P : Set (Fin n ⊕ Fin p → ZMod 2)).hammingMinDist)
    (hkStar : kStar ∈ aliasBin M j) (hFk : spexFourier f kStar ≠ 0)
    (hsingle : ∀ k ∈ aliasBin M j, k ≠ kStar → spexFourier f k = 0)
    (hwt : hammingNorm kStar ≤ t) :
    boundedDistDecode P t
      (bchHardReceived (factorNodeObs M P f j) (unmodulatedObs M f j)) = some kStar := by
  refine bch_hard_decode_recovery hd ?_
  rw [hardDecisionNoise_eq_zero_of_singleton hkStar hFk hsingle, hammingNorm_zero, zero_add]
  exact hwt

/-! ### BCH Soft Decoding (Chase Decoder) and Gaussian Log-Likelihood Ratio -/
/-- Gaussian BPSK log-likelihood ratio
$\mathrm{LLR}_v(y) = \log(p_{\mathcal{N}(1, v)}(y) / p_{\mathcal{N}(-1, v)}(y))$. -/
noncomputable def gaussianLLR (v : NNReal) (y : ℝ) : ℝ :=
  Real.log (ProbabilityTheory.gaussianPDFReal 1 v y / ProbabilityTheory.gaussianPDFReal (-1) v y)
/-- For nonzero noise variance $v \ne 0$, `gaussianLLR v y` equals $(2 / v) y$. -/
theorem gaussianLLR_eq_two_div_var_mul {v : NNReal} (hv : v ≠ 0) (y : ℝ) :
    gaussianLLR v y = (2 / (v : ℝ)) * y := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpref : (√(2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [gaussianLLR, ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
  dsimp only; rw [mul_div_mul_left _ _ hpref, ← Real.exp_sub, Real.log_exp]
  field_simp [hv_pos.ne']; ring
/-- For $v \ne 0$, $|\mathrm{LLR}_v(y_1)| \le |\mathrm{LLR}_v(y_2)| \iff |y_1| \le |y_2|$. -/
theorem abs_gaussianLLR_le_iff {v : NNReal} (hv : v ≠ 0) (y₁ y₂ : ℝ) :
    |gaussianLLR v y₁| ≤ |gaussianLLR v y₂| ↔ |y₁| ≤ |y₂| := by
  have hv_pos : (0 : ℝ) < 2 / (v : ℝ) :=
    div_pos zero_lt_two (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  rw [gaussianLLR_eq_two_div_var_mul hv, gaussianLLR_eq_two_div_var_mul hv, abs_mul, abs_mul,
    abs_of_pos hv_pos]
  exact mul_le_mul_iff_right₀ hv_pos
/-- For $v \ne 0$, `gaussianLLR v y = y` holds if and only if $y = 0$ or $v = 2$. -/
theorem gaussianLLR_eq_self_iff {v : NNReal} (hv : v ≠ 0) (y : ℝ) :
    gaussianLLR v y = y ↔ y = 0 ∨ v = 2 := by
  have hv_ne : (v : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)).ne'
  rw [gaussianLLR_eq_two_div_var_mul hv]; refine ⟨fun h ↦ ?_, ?_⟩
  · rcases mul_eq_zero.mp (show (2 / (v : ℝ) - 1) * y = 0 by linarith) with hcoef | hy0
    · refine Or.inr (Subtype.ext ?_)
      have hdiv : 2 / (v : ℝ) = 1 := sub_eq_zero.mp hcoef
      field_simp [hv_ne] at hdiv; exact hdiv.symm
    · exact Or.inl hy0
  · rintro (rfl | rfl) <;> norm_num
/-- Concrete witness at unit variance $v = 1$ and $y = 1$: `gaussianLLR 1 1 = 2 ≠ 1`. -/
theorem gaussianLLR_one_one_ne_self : gaussianLLR 1 1 ≠ 1 := by
  rw [gaussianLLR_eq_two_div_var_mul one_ne_zero 1]; norm_num
/-- Chase soft decoder scanning up to $d_{\mathrm{chase}} + 1$ candidate hard parity vectors. -/
noncomputable def bchChaseDecode {p n : ℕ} (P : Mat2[p, n]) (t dChase : ℕ)
    (candidates : List (Fin p → ZMod 2)) : Option F2[n] :=
  (candidates.take (dChase + 1)).findSome?
    fun cand ↦ boundedDistDecode P t (hardReceivedWord cand)
private lemma findSome_boundedDistDecode_eq_some_imp {p n t : ℕ} {P : Mat2[p, n]}
    {l : List (Fin p → ZMod 2)} {k : F2[n]}
    (h : (l.findSome? fun cand ↦ boundedDistDecode P t (hardReceivedWord cand)) = some k) :
    ∃ cand ∈ l, hardReceivedWord (n := n) cand ∈
      TauCeti.hammingBall (systematicCodeword P k) t := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    rw [List.findSome?_cons] at h; cases hhd : boundedDistDecode P t (hardReceivedWord hd) with
    | some _ =>
      rw [hhd] at h; cases Option.some.inj h
      exact ⟨hd, List.mem_cons_self, mem_hammingBall_of_boundedDistDecode_eq_some hhd⟩
    | none =>
      rw [hhd] at h; obtain ⟨cand, hmem, hball⟩ := ih h
      exact ⟨cand, List.mem_cons_of_mem hd hmem, hball⟩
private lemma findSome_eq_some_iff_first {α β : Type*} {g : α → Option β} {l : List α} {b : β} :
    l.findSome? g = some b ↔
      ∃ (idx : ℕ) (hidx : idx < l.length),
        g (l[idx]'hidx) = some b ∧ ∀ (j : ℕ) (hj : j < idx), g (l[j]'(hj.trans hidx)) = none := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.findSome?_cons]; cases hhd : g hd with
    | some b' =>
      simp only [Option.some.injEq]
      refine ⟨fun h ↦ ⟨0, Nat.succ_pos _, by simpa [hhd] using congrArg some h,
        fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩, ?_⟩
      rintro ⟨idx, hidx, hget, hprev⟩
      cases idx with
      | zero => exact Option.some.inj (hhd.symm.trans hget)
      | succ idx' =>
        have h0 := hprev 0 (Nat.succ_pos _)
        simp [hhd] at h0
    | none =>
      rw [ih]; refine ⟨?_, ?_⟩
      · rintro ⟨idx, hidx, hget, hprev⟩
        refine ⟨idx + 1, Nat.succ_lt_succ hidx, hget, fun j hj ↦ ?_⟩
        cases j with
        | zero => exact hhd
        | succ j' => exact hprev j' (Nat.lt_of_succ_lt_succ hj)
      · rintro ⟨idx, hidx, hget, hprev⟩
        cases idx with
        | zero => simp [hhd] at hget
        | succ idx' =>
          exact ⟨idx', Nat.lt_of_succ_lt_succ hidx, hget,
            fun j hj ↦ hprev (j + 1) (Nat.succ_lt_succ hj)⟩
private lemma findSome_eq_some_iff_prefix {α β : Type*} {g : α → Option β} {l : List α} {b : β} :
    l.findSome? g = some b ↔
      ∃ (idx : ℕ) (hidx : idx < l.length),
        g (l[idx]'hidx) = some b ∧
        ∀ (j : ℕ) (hj : j < idx), g (l[j]'(hj.trans hidx)) = none ∨
          g (l[j]'(hj.trans hidx)) = some b := by
  rw [findSome_eq_some_iff_first]
  refine ⟨fun ⟨idx, hidx, hget, hprev⟩ ↦ ⟨idx, hidx, hget, fun j hj ↦ Or.inl (hprev j hj)⟩, ?_⟩
  rintro ⟨idx, hidx, hget, hprev⟩
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    by_cases hex : ∃ (j : ℕ) (hj : j < idx), g (l[j]'(hj.trans hidx)) = some b
    · obtain ⟨j, hj, hgb⟩ := hex
      exact ih j hj (hj.trans hidx) hgb fun m hm ↦ hprev m (hm.trans hj)
    · refine ⟨idx, hidx, hget, fun j hj ↦ ?_⟩
      rcases hprev j hj with hnone | hsome
      · exact hnone
      · exact absurd ⟨j, hj, hsome⟩ hex
private lemma boundedDistDecode_hardReceivedWord_eq_none_iff {p n t : ℕ} {P : Mat2[p, n]}
    {cand : Fin p → ZMod 2} :
    boundedDistDecode P t (hardReceivedWord cand) = none ↔
      ∀ k : F2[n], t < hammingDist cand (P.mulVec k) + hammingNorm k := by
  classical
  refine ⟨fun hnone k ↦ not_le.mp fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · have hex : ∃ k' : F2[n],
        hardReceivedWord cand ∈ TauCeti.hammingBall (systematicCodeword P k') t :=
      ⟨k, by rwa [TauCeti.mem_hammingBall, hammingDist_systematicCodeword_hardReceivedWord]⟩
    rw [boundedDistDecode, dite_eq_left_of_eq_true (eq_true hex)] at hnone; cases hnone
  · have hnot : ¬ ∃ k : F2[n],
        hardReceivedWord cand ∈ TauCeti.hammingBall (systematicCodeword P k) t := by
      rintro ⟨k, hk⟩
      rw [TauCeti.mem_hammingBall, hammingDist_systematicCodeword_hardReceivedWord] at hk
      exact not_lt_of_ge hk (hgt k)
    rw [boundedDistDecode, dite_eq_right_of_eq_false (eq_false hnot)]
private lemma boundedDistDecode_hardReceivedWord_eq_some_iff {p n t : ℕ} {P : Mat2[p, n]}
    (hd : 2 * t + 1 ≤ (systematicCode P : Set (Fin n ⊕ Fin p → ZMod 2)).hammingMinDist)
    {cand : Fin p → ZMod 2} {kStar : F2[n]} :
    boundedDistDecode P t (hardReceivedWord cand) = some kStar ↔
      hammingDist cand (P.mulVec kStar) + hammingNorm kStar ≤ t := by
  refine ⟨fun h ↦ ?_, fun hle ↦ boundedDistDecode_eq_some_of_mem_hammingBall hd ?_⟩
  · have hb := mem_hammingBall_of_boundedDistDecode_eq_some h
    rwa [TauCeti.mem_hammingBall, hammingDist_systematicCodeword_hardReceivedWord] at hb
  · rwa [TauCeti.mem_hammingBall, hammingDist_systematicCodeword_hardReceivedWord]
private lemma boundedDistDecode_hardReceivedWord_eq_none_or_some_iff {p n t : ℕ} {P : Mat2[p, n]}
    (hd : 2 * t + 1 ≤ (systematicCode P : Set (Fin n ⊕ Fin p → ZMod 2)).hammingMinDist)
    {cand : Fin p → ZMod 2} {kStar : F2[n]} :
    (boundedDistDecode P t (hardReceivedWord cand) = none ∨
        boundedDistDecode P t (hardReceivedWord cand) = some kStar) ↔
      ∀ k : F2[n], k ≠ kStar → t < hammingDist cand (P.mulVec k) + hammingNorm k := by
  refine ⟨fun hor k hne ↦ not_le.mp fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · have hsome := (boundedDistDecode_hardReceivedWord_eq_some_iff hd).mpr hle
    rcases hor with hnone | hkStar
    · rw [hsome] at hnone; cases hnone
    · exact hne (Option.some.inj (hsome.symm.trans hkStar))
  · cases hdec : boundedDistDecode P t (hardReceivedWord cand) with
    | none => exact Or.inl rfl
    | some k =>
      by_cases hkk : k = kStar
      · exact Or.inr (congrArg some hkk)
      · exact absurd ((boundedDistDecode_hardReceivedWord_eq_some_iff hd).mp hdec)
          (not_le_of_gt (hgt k hkk))
/-- Soundness of `bchChaseDecode`: any returned `some k` comes from a candidate in
`candidates.take (dChase + 1)` within distance $t$ of `systematicCodeword P k`. -/
theorem bchChaseDecode_eq_some_imp {p n t dChase : ℕ} {P : Mat2[p, n]}
    {candidates : List (Fin p → ZMod 2)} {k : F2[n]}
    (h : bchChaseDecode P t dChase candidates = some k) :
    ∃ cand ∈ candidates.take (dChase + 1),
      hardReceivedWord (n := n) cand ∈ TauCeti.hammingBall (systematicCodeword P k) t :=
  findSome_boundedDistDecode_eq_some_imp h
/-- Exact characterization of Chase soft decoding under $2 t + 1 \le d_{\mathrm{H}}(C)$:
`bchChaseDecode` returns `some kStar` iff some candidate at index `idx` within
`candidates.take (dChase + 1)` lies within distance $t$ of `systematicCodeword P kStar` and no
earlier candidate (`j < idx`) lies within distance $t$ of any distinct codeword ($k \ne k^*$). -/
theorem bchChaseDecode_eq_some_iff {p n t dChase : ℕ} {P : Mat2[p, n]}
    {candidates : List (Fin p → ZMod 2)} {kStar : F2[n]}
    (hd : 2 * t + 1 ≤ (systematicCode P : Set (Fin n ⊕ Fin p → ZMod 2)).hammingMinDist) :
    bchChaseDecode P t dChase candidates = some kStar ↔
      ∃ (idx : ℕ) (hidx : idx < (candidates.take (dChase + 1)).length),
        hammingDist ((candidates.take (dChase + 1))[idx]'hidx) (P.mulVec kStar) +
          hammingNorm kStar ≤ t ∧
        ∀ (j : ℕ) (hj : j < idx) (k : F2[n]), k ≠ kStar →
          t < hammingDist ((candidates.take (dChase + 1))[j]'(hj.trans hidx)) (P.mulVec k) +
            hammingNorm k := by
  rw [bchChaseDecode, findSome_eq_some_iff_prefix]
  refine ⟨?_, ?_⟩ <;> rintro ⟨idx, hidx, hcur, hprev⟩
  · exact ⟨idx, hidx, (boundedDistDecode_hardReceivedWord_eq_some_iff hd).mp hcur,
      fun j hj ↦ (boundedDistDecode_hardReceivedWord_eq_none_or_some_iff hd).mp (hprev j hj)⟩
  · exact ⟨idx, hidx, (boundedDistDecode_hardReceivedWord_eq_some_iff hd).mpr hcur,
      fun j hj ↦ (boundedDistDecode_hardReceivedWord_eq_none_or_some_iff hd).mpr (hprev j hj)⟩
/-- Exact Chase soft-decoding recovery under $2 t + 1 \le d_{\mathrm{H}}(C)$ when candidate `idx`
in `candidates.take (dChase + 1)` satisfies $d_{\mathrm{H}}(\mathrm{cand}, P k^*) + |k^*| \le t$
and every earlier candidate (`j < idx`) either fails bounded-distance decoding (`none`) or also
lies within distance $t$ of `systematicCodeword P kStar`. -/
theorem bchChaseDecode_recovery {p n t dChase : ℕ} {P : Mat2[p, n]} {kStar : F2[n]}
    {candidates : List (Fin p → ZMod 2)}
    (hd : 2 * t + 1 ≤ (systematicCode P : Set (Fin n ⊕ Fin p → ZMod 2)).hammingMinDist)
    {idx : ℕ} (hidx : idx < (candidates.take (dChase + 1)).length)
    (hdist : hammingDist ((candidates.take (dChase + 1))[idx]'hidx) (P.mulVec kStar) +
      hammingNorm kStar ≤ t)
    (hprev : ∀ (j : ℕ) (hj : j < idx),
      boundedDistDecode P t
        (hardReceivedWord ((candidates.take (dChase + 1))[j]'(hj.trans hidx))) = none ∨
      hammingDist ((candidates.take (dChase + 1))[j]'(hj.trans hidx)) (P.mulVec kStar) +
        hammingNorm kStar ≤ t) :
    bchChaseDecode P t dChase candidates = some kStar := by
  rw [bchChaseDecode, findSome_eq_some_iff_prefix]
  refine ⟨idx, hidx, (boundedDistDecode_hardReceivedWord_eq_some_iff hd).mpr hdist, fun j hj ↦ ?_⟩
  rcases hprev j hj with hnone | hle
  · exact Or.inl hnone
  · exact Or.inr ((boundedDistDecode_hardReceivedWord_eq_some_iff hd).mpr hle)

/-! ### Factor-to-Variable Message and Iterative Peeling Message Passing -/
/-- Factor-to-variable correlation message
$\mu_{(c, j) \to k} = \frac{1}{p} \sum_{i=1}^p (-1)^{(P k)_i} U_i$. -/
noncomputable def factorToVarMsg {p n : ℕ} (P : Mat2[p, n]) (U : Fin p → ℝ) (k : F2[n]) : ℝ :=
  (p : ℝ)⁻¹ * ∑ i : Fin p, bchSignature P k i * U i
/-- Signal-plus-cross-correlation expansion of `factorToVarMsg` for $k^* \in \mathcal{A}_c(j)$
when $p > 0$. -/
theorem factorToVarMsg_factorNodeObs_eq {b p n : ℕ} (hp : 0 < p) (M : Mat2[b, n]) (P : Mat2[p, n])
    (f : F2[n] → ℝ) (j : F2[b]) {kStar : F2[n]} (hkStar : kStar ∈ aliasBin M j) :
    factorToVarMsg P (factorNodeObs M P f j) kStar = spexFourier f kStar +
      ∑ k ∈ (aliasBin M j).erase kStar,
        ((p : ℝ)⁻¹ * ∑ i : Fin p, bchSignature P k i * bchSignature P kStar i) *
          spexFourier f k := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hswap : (∑ i : Fin p, bchSignature P kStar i * factorNodeObs M P f j i) =
      ∑ k ∈ aliasBin M j,
        (∑ i : Fin p, bchSignature P k i * bchSignature P kStar i) * spexFourier f k := by
    simp_rw [factorNodeObs_eq_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [factorToVarMsg, hswap, Finset.mul_sum, ← Finset.add_sum_erase _ _ hkStar]
  have hself : (p : ℝ)⁻¹ *
      ((∑ i : Fin p, bchSignature P kStar i * bchSignature P kStar i) * spexFourier f kStar) =
      spexFourier f kStar := by
    simp_rw [bchSignature_mul_self, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    rw [← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]
  rw [hself]; exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm)
/-- In a singleton bin for $k^*$ with $p > 0$, `factorToVarMsg` equals $F(k^*)$. -/
theorem factorToVarMsg_factorNodeObs_eq_of_singleton {b p n : ℕ} (hp : 0 < p) (M : Mat2[b, n])
    (P : Mat2[p, n]) (f : F2[n] → ℝ) (j : F2[b]) {kStar : F2[n]} (hkStar : kStar ∈ aliasBin M j)
    (hsingle : ∀ k ∈ aliasBin M j, k ≠ kStar → spexFourier f k = 0) :
    factorToVarMsg P (factorNodeObs M P f j) kStar = spexFourier f kStar := by
  rw [factorToVarMsg_factorNodeObs_eq hp M P f j hkStar, Finset.sum_eq_zero fun k hk ↦ by
    rw [hsingle k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk), mul_zero], add_zero]
/-- Variable-node Fourier estimate peeling update incrementing $\hat{F}(k^*)$ by `delta`. -/
def peelFourierEst {n : ℕ} (Fhat : F2[n] → ℝ) (kStar : F2[n]) (delta : ℝ) (k : F2[n]) : ℝ :=
  if k = kStar then Fhat k + delta else Fhat k
@[simp, grind =] lemma peelFourierEst_self {n : ℕ} (Fhat : F2[n] → ℝ) (kStar : F2[n])
    (delta : ℝ) : peelFourierEst Fhat kStar delta kStar = Fhat kStar + delta := by
  simp [peelFourierEst]
@[simp, grind =] lemma peelFourierEst_of_ne {n : ℕ} (Fhat : F2[n] → ℝ) {kStar k : F2[n]}
    (delta : ℝ) (hne : k ≠ kStar) : peelFourierEst Fhat kStar delta k = Fhat k := by
  simp [peelFourierEst, hne]
/-- Factor-node residual peeling update subtracting $\delta \cdot (-1)^{P k^*}$ at $M_c k^*$. -/
def peelFactorObs {C b p n : ℕ} (M : Fin C → Mat2[b, n]) (P : Mat2[p, n])
    (U : Fin C → F2[b] → Fin p → ℝ) (kStar : F2[n]) (delta : ℝ) (c : Fin C) (j : F2[b])
    (i : Fin p) : ℝ :=
  if j = (M c).mulVec kStar then U c j i - delta * bchSignature P kStar i else U c j i
/-- Iterative peeling invariant preserving
$U_c(j) = \mathrm{factorNodeObs}_{M_c, P}(f - \mathrm{spexInverseFourier}(\hat{F}))(j)$. -/
theorem peelFactorObs_eq_residual_factorNodeObs {C b p n : ℕ} (M : Fin C → Mat2[b, n])
    (P : Mat2[p, n]) (f Fhat : F2[n] → ℝ) (U : Fin C → F2[b] → Fin p → ℝ) (kStar : F2[n])
    (delta : ℝ) (hU : ∀ c j i, U c j i = factorNodeObs (M c) P (f - spexInverseFourier Fhat) j i)
    (c : Fin C) (j : F2[b]) (i : Fin p) :
    peelFactorObs M P U kStar delta c j i =
      factorNodeObs (M c) P (f - spexInverseFourier (peelFourierEst Fhat kStar delta)) j i := by
  rw [peelFactorObs, hU c j i, factorNodeObs_eq_sum, factorNodeObs_eq_sum]
  simp_rw [spexFourier_sub, spexFourier_spexInverseFourier]; split_ifs with hj
  · have hkStar : kStar ∈ aliasBin (M c) j := (mem_aliasBin_iff (M c) j kStar).mpr hj.symm
    rw [← Finset.add_sum_erase _ _ hkStar]; conv_rhs => rw [← Finset.add_sum_erase _ _ hkStar]
    have hrest : ∑ k ∈ (aliasBin (M c) j).erase kStar,
        bchSignature P k i * (spexFourier f k - peelFourierEst Fhat kStar delta k) =
        ∑ k ∈ (aliasBin (M c) j).erase kStar, bchSignature P k i * (spexFourier f k - Fhat k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [peelFourierEst_of_ne Fhat delta (Finset.ne_of_mem_erase hk)]
    rw [hrest, peelFourierEst_self]; ring
  · exact Finset.sum_congr rfl fun k hk ↦ by
      rw [peelFourierEst_of_ne Fhat delta
        (fun heq ↦ by subst heq; exact hj ((mem_aliasBin_iff (M c) j k).mp hk).symm)]
/-- Variable-node averaged message $\frac{1}{|S|} \sum_{(c, j) \in S} \mu_{(c, j) \to k^*}$. -/
noncomputable def varNodeAvgMsg {C b p n : ℕ} (P : Mat2[p, n]) (U : Fin C → F2[b] → Fin p → ℝ)
    (S : Finset (Fin C × F2[b])) (kStar : F2[n]) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ cj ∈ S, factorToVarMsg P (U cj.1 cj.2) kStar
/-- Exact single-variable recovery under averaged singleton peeling over a nonempty set $S$ of
residual singleton bins for $k^*$ when $p > 0$. -/
theorem peel_average_singleton_exact {C b p n : ℕ} (hp : 0 < p) (M : Fin C → Mat2[b, n])
    (P : Mat2[p, n]) (f Fhat : F2[n] → ℝ) (U : Fin C → F2[b] → Fin p → ℝ)
    {S : Finset (Fin C × F2[b])} (hS : S.Nonempty) {kStar : F2[n]}
    (hU : ∀ cj ∈ S, U cj.1 cj.2 = factorNodeObs (M cj.1) P (f - spexInverseFourier Fhat) cj.2)
    (hmem : ∀ cj ∈ S, kStar ∈ aliasBin (M cj.1) cj.2)
    (hsingle : ∀ cj ∈ S, ∀ k ∈ aliasBin (M cj.1) cj.2, k ≠ kStar →
      spexFourier (f - spexInverseFourier Fhat) k = 0) :
    let Fhat' := peelFourierEst Fhat kStar (varNodeAvgMsg P U S kStar)
    Fhat' kStar = spexFourier f kStar ∧
      spexFourier (f - spexInverseFourier Fhat') kStar = 0 := by
  intro Fhat'
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hmsg : varNodeAvgMsg P U S kStar = spexFourier f kStar - Fhat kStar := by
    rw [varNodeAvgMsg, Finset.sum_congr rfl fun cj hcj ↦ by
      rw [hU cj hcj, factorToVarMsg_factorNodeObs_eq_of_singleton hp (M cj.1) P _ cj.2
        (hmem cj hcj) (hsingle cj hcj), spexFourier_sub, spexFourier_spexInverseFourier]]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  have hFhat' : Fhat' kStar = spexFourier f kStar := by
    dsimp only [Fhat']; rw [peelFourierEst_self, hmsg, add_sub_cancel]
  exact ⟨hFhat', by rw [spexFourier_sub, spexFourier_spexInverseFourier, hFhat', sub_self]⟩
/-! ### Intended-Domain Non-Vacuity on $[7, 4, 3]$ and Shortened $[6, 3, 3]$ Binary BCH Codes -/
/-- Parity submatrix $P \in \mathbb{F}_2^{3 \times 4}$ of the systematic $[7, 4, 3]$ binary BCH
code with rows $(1, 1, 0, 1)$, $(1, 0, 1, 1)$, and $(0, 1, 1, 1)$. -/
def bch74Parity : Mat2[3, 4] := Matrix.of ![![1, 1, 0, 1], ![1, 0, 1, 1], ![0, 1, 1, 1]]
private lemma three_le_hammingNorm_bch74_of_ne_zero :
    ∀ k : F2[4], k ≠ 0 → 3 ≤ hammingNorm (systematicCodeword bch74Parity k) := by decide
/-- The systematic $[7, 4, 3]$ binary BCH code generated by `bch74Parity` has minimum Hamming
distance at least $3 = 2 \cdot 1 + 1$. -/
theorem three_le_hammingMinDist_bch74 :
    3 ≤ (systematicCode bch74Parity : Set (Fin 4 ⊕ Fin 3 → ZMod 2)).hammingMinDist := by
  refine (Set.le_hammingMinDist_iff_hammingNorm
    (E := (systematicCode bch74Parity).toAddSubgroup)
    (toAddSubgroup_systematicCode_ne_bot (by decide) _)).mpr fun c hc hc0 ↦ ?_
  obtain ⟨k, rfl⟩ := (mem_systematicCode_iff bch74Parity).mp hc
  exact three_le_hammingNorm_bch74_of_ne_zero k fun hk ↦ hc0 (by simp [hk])
/-- Across $C = 3$ noiseless singleton bins on the $[7, 4, 3]$ binary BCH code (`bch74Parity`,
$t = 1$) for $f = \chi_{e_0}$ ($e_0 = (1, 0, 0, 0) \in \mathbb{F}_2^4$), every bin passes
bounded-distance BCH hard decoding (`some e₀`) and `varNodeAvgMsg` recovers
`spexFourier f e₀ = 1`, whereas the unnormalized message sum yields `3 ≠ spexFourier f e₀`. -/
theorem varNodeSum_overshoot_counterexample :
    let e₀ : F2[4] := ![1, 0, 0, 0]
    let f : F2[4] → ℝ := parityBasis e₀
    let M : Fin 3 → Mat2[4, 4] := fun _ ↦ 1
    let U : Fin 3 → F2[4] → Fin 3 → ℝ := fun c j ↦ factorNodeObs (M c) bch74Parity f j
    let S : Finset (Fin 3 × F2[4]) := Finset.univ.image (fun c : Fin 3 ↦ (c, e₀))
    let sumMsg : ℝ := ∑ cj ∈ S, factorToVarMsg bch74Parity (U cj.1 cj.2) e₀
    (∀ c : Fin 3, boundedDistDecode bch74Parity 1
        (bchHardReceived (U c e₀) (unmodulatedObs (M c) f e₀)) = some e₀) ∧
      peelFourierEst 0 e₀ (varNodeAvgMsg bch74Parity U S e₀) e₀ = spexFourier f e₀ ∧
      peelFourierEst 0 e₀ sumMsg e₀ = 3 ∧
      peelFourierEst 0 e₀ sumMsg e₀ ≠ spexFourier f e₀ := by
  intro e₀ f M U S sumMsg
  have hbin : ∀ c : Fin 3, aliasBin (M c) e₀ = {e₀} := fun c ↦ by
    ext k; simp [M, mem_aliasBin_iff]
  have hfe : spexFourier f e₀ = 1 := by simp [f, spexFourier_parityBasis]
  have hwt : hammingNorm e₀ ≤ 1 := by
    change (Finset.univ.filter fun i : Fin 4 ↦ (![1, 0, 0, 0] : F2[4]) i ≠ 0).card ≤ 1; decide
  have hdec : ∀ c : Fin 3, boundedDistDecode bch74Parity 1
      (bchHardReceived (U c e₀) (unmodulatedObs (M c) f e₀)) = some e₀ := fun c ↦
    bch_hard_decode_singleton_recovery three_le_hammingMinDist_bch74
      (by rw [hbin c]; simp) (by rw [hfe]; norm_num)
      (fun k hk hne ↦ absurd (Finset.mem_singleton.mp (by rwa [hbin c] at hk)) hne) hwt
  have hmsg_one : ∀ cj ∈ S, factorToVarMsg bch74Parity (U cj.1 cj.2) e₀ = 1 := fun cj hcj ↦ by
    rcases Finset.mem_image.mp hcj with ⟨c, _, rfl⟩
    rw [factorToVarMsg_factorNodeObs_eq_of_singleton (by decide) (M c) bch74Parity f e₀
      (by rw [hbin c]; simp)
      (fun k hk hne ↦ absurd (Finset.mem_singleton.mp (by rwa [hbin c] at hk)) hne), hfe]
  have hcard : S.card = 3 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
  have hsum : sumMsg = 3 := by
    dsimp only [sumMsg]; rw [Finset.sum_congr rfl hmsg_one, Finset.sum_const, hcard]; norm_num
  have havg : varNodeAvgMsg bch74Parity U S e₀ = 1 := by
    rw [varNodeAvgMsg, hcard]; change (3 : ℝ)⁻¹ * sumMsg = 1; rw [hsum]; norm_num
  exact ⟨hdec, by simp [havg, hfe], by simp [hsum], by simp [hsum, hfe]⟩
/-- Beyond-hard-radius Chase soft-decoding witness on the shortened $[6, 3, 3]$ binary BCH code
(`P63 = shortenedParityMatrix _ bch74Parity`, $t = 1$, $d_{\mathrm{H}} \ge 3$): for
$k^* = (1, 0, 0)$ and soft observation $U = (-1, -1, -1/10)$ ($U_0 = 1$), coordinate $2$ has
strictly smallest magnitude, $|n| + |k^*| = 2 > t = 1$ so `boundedDistDecode` returns `none`, and
flipping coordinate $2$ (`dChase = 1`) recovers `some kStar` via `bchChaseDecode_recovery`. -/
theorem bch63_chase_beyond_hard_radius_nonvacuity :
    let P63 : Mat2[3, 3] := shortenedParityMatrix (by decide : 3 ≤ 4) bch74Parity
    let kStar : F2[3] := ![1, 0, 0]
    let U : Fin 3 → ℝ := ![-1, -1, -(1 / 10 : ℝ)]
    let cand0 : Fin 3 → ZMod 2 := hardDecisionParity U 1
    let cand1 : Fin 3 → ZMod 2 := ![1, 1, 0]
    3 ≤ (systematicCode P63 : Set (Fin 3 ⊕ Fin 3 → ZMod 2)).hammingMinDist ∧
      |U 2| < |U 0| ∧ |U 2| < |U 1| ∧
      hammingNorm (hardDecisionNoise P63 kStar U 1) + hammingNorm kStar = 2 ∧
      boundedDistDecode P63 1 (bchHardReceived U 1) = none ∧
      bchChaseDecode P63 1 1 [cand0, cand1] = some kStar := by
  intro P63 kStar U cand0 cand1
  have hd : 3 ≤ (systematicCode P63 : Set (Fin 3 ⊕ Fin 3 → ZMod 2)).hammingMinDist :=
    le_hammingMinDist_shortenedParityMatrix (by decide) (by decide : 3 ≤ 4) bch74Parity
      three_le_hammingMinDist_bch74
  have hcand0 : cand0 = ![1, 1, 1] := by
    ext i; fin_cases i <;> simp [cand0, hardDecisionParity, U]
  have hwt2 : hammingNorm (hardDecisionNoise P63 kStar U 1) + hammingNorm kStar = 2 := by
    rw [← hammingDist_systematicCodeword_bchHardReceived, bchHardReceived,
      hammingDist_systematicCodeword_hardReceivedWord]
    change hammingDist cand0 (P63.mulVec kStar) + hammingNorm kStar = 2
    rw [hcand0]; decide
  have hfail : boundedDistDecode P63 1 (bchHardReceived U 1) = none := by
    rw [bchHardReceived]; change boundedDistDecode P63 1 (hardReceivedWord cand0) = none
    rw [hcand0, boundedDistDecode_hardReceivedWord_eq_none_iff]
    decide
  have hchase : bchChaseDecode P63 1 1 [cand0, cand1] = some kStar := by
    refine bchChaseDecode_recovery hd (idx := 1) (by simp) ?_ fun j hj ↦ ?_
    · change hammingDist cand1 (P63.mulVec kStar) + hammingNorm kStar ≤ 1; decide
    · have hj0 : j = 0 := by omega
      subst hj0; refine Or.inl ?_
      simpa [bchHardReceived] using hfail
  exact ⟨hd, by simp [U]; norm_num, by simp [U]; norm_num, hwt2, hfail, hchase⟩
/-- Over $\mathbb{F}_2[X]$, the $[7, 4, 3]$ BCH generator polynomial $X^3 + X + 1$ divides
$X^7 - 1$. -/
theorem bch74_genPoly_dvd :
    (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 2)) ∣ Polynomial.X ^ 7 - 1 := by
  refine ⟨Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1, ?_⟩
  have h11 : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
    rw [← map_one Polynomial.C, ← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := one_add_one_eq_two.symm.trans h11
  calc (Polynomial.X ^ 7 - 1 : Polynomial (ZMod 2))
      = Polynomial.X ^ 7 + 1 := by rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr h11]
    _ = (Polynomial.X ^ 3 + Polynomial.X + 1) *
          (Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1) -
        2 * (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 +
          Polynomial.X) := by ring
    _ = (Polynomial.X ^ 3 + Polynomial.X + 1) *
          (Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1) := by rw [h2]; ring
/-- The cyclic $[7, 4, 3]$ binary BCH code generated by $X^3 + X + 1 \in \mathbb{F}_2[X]$ has
$\mathbb{F}_2$-dimension $4$. -/
theorem finrank_bch74_cyclicCode :
    Module.finrank (ZMod 2) (TauCeti.cyclicCodeOfGenPoly 7
      (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 2))) = 4 := by
  rw [TauCeti.finrank_cyclicCodeOfGenPoly bch74_genPoly_dvd]
  have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 1 :=
    Polynomial.natDegree_X_add_C 1
  have h3 : (Polynomial.X ^ 3 : Polynomial (ZMod 2)).natDegree = 3 :=
    Polynomial.natDegree_X_pow 3
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h3]
/-- Joint non-vacuity witness on the $[7, 4, 3]$ binary BCH code ($n = 4$, $p = 3$, $b = 2$,
$t = 1$): colliding interactions $k^* = (1, 0, 0, 0)$ and $k_{\mathrm{int}} = (0, 1, 0, 1)$ with
$w(0)_0 \ne 0$ and a $1$-bit noisy observation are recovered by `bch_hard_decode_recovery`. -/
theorem bch74_hard_decode_nonvacuity :
    let M : Mat2[2, 4] := Matrix.of ![![0, 1, 0, 1], ![0, 0, 1, 0]]
    let kStar : F2[4] := ![1, 0, 0, 0]
    let kInt : F2[4] := ![0, 1, 0, 1]
    let f : F2[4] → ℝ := fun m ↦ 4 * parityBasis kStar m + parityBasis kInt m
    let U1 : Fin 3 → ℝ := ![-1, 1, 1]
    kStar ∈ aliasBin M 0 ∧ kInt ∈ aliasBin M 0 ∧ kInt ≠ kStar ∧
      ratioInterference M bch74Parity f 0 kStar 0 ≠ 0 ∧
      boundedDistDecode bch74Parity 1
        (bchHardReceived (factorNodeObs M bch74Parity f 0) (unmodulatedObs M f 0)) =
          some kStar ∧
      hammingNorm (hardDecisionNoise bch74Parity 0 U1 1) = 1 ∧
      boundedDistDecode bch74Parity 1 (bchHardReceived U1 1) = some 0 := by
  intro M kStar kInt f U1
  have hkStar_bin : kStar ∈ aliasBin M 0 := by rw [mem_aliasBin_iff]; decide
  have hkInt_bin : kInt ∈ aliasBin M 0 := by rw [mem_aliasBin_iff]; decide
  have hne : kInt ≠ kStar := by decide
  have hFk : ∀ k : F2[4], spexFourier f k =
      (if k = kStar then 4 else 0) + (if k = kInt then 1 else 0) := fun k ↦ by
    change spexFourier ((4 : ℝ) • parityBasis kStar + parityBasis kInt) k = _
    rw [spexFourier_add, spexFourier_smul, spexFourier_parityBasis, spexFourier_parityBasis]
    split_ifs <;> ring
  have herase_sum : ∀ g : F2[4] → ℝ,
      ∑ k ∈ (aliasBin M 0).erase kStar, g k * spexFourier f k = g kInt := fun g ↦ by
    rw [Finset.sum_eq_single kInt]
    · simp [hFk kInt, hne]
    · intro k hk hki; simp [hFk k, Finset.ne_of_mem_erase hk, hki]
    · exact fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hne, hkInt_bin⟩) hnot
  have hFkStar : spexFourier f kStar = 4 := by simp [hFk kStar, hne.symm]
  have hU0_eq : unmodulatedObs M f 0 = 5 := by
    rw [unmodulatedObs_eq_sum, ← Finset.add_sum_erase _ _ hkStar_bin]
    have hrest := herase_sum (fun _ ↦ 1)
    simp only [one_mul] at hrest; rw [hrest, hFkStar]; norm_num
  have hA_eq : ratioScale M f 0 kStar = 4 / 5 := by
    rw [ratioScale_eq_div hkStar_bin (by linarith) (by linarith), hFkStar, hU0_eq]
  have hw_eq : ∀ i : Fin 3,
      ratioInterference M bch74Parity f 0 kStar i = bchSignature bch74Parity kInt i / 5 :=
    fun i ↦ by
      rw [ratioInterference, herase_sum (fun k ↦ bchSignature bch74Parity k i),
        (Finset.add_sum_erase _ _ hkStar_bin).trans
          ((unmodulatedObs_eq_sum M f 0).symm.trans hU0_eq)]
  have hw0_ne : ratioInterference M bch74Parity f 0 kStar 0 ≠ 0 := by
    rw [hw_eq 0, bchSignature_def, show (bch74Parity.mulVec kInt) 0 = 0 by decide]; norm_num
  have hnoise0 : hardDecisionNoise bch74Parity kStar
      (factorNodeObs M bch74Parity f 0) (unmodulatedObs M f 0) = 0 := by
    ext i
    refine hardDecisionNoise_apply_eq_zero_of_abs_lt hkStar_bin (by linarith) (by linarith) ?_
    rw [hw_eq i, hA_eq, abs_div, bchSignature_def, BooleanFunction.abs_zmod2Sign]; norm_num
  have hkStar_wt : hammingNorm kStar = 1 := by
    change (Finset.univ.filter fun i : Fin 4 ↦ (![1, 0, 0, 0] : F2[4]) i ≠ 0).card = 1; decide
  have hrec1 := bch_hard_decode_recovery (P := bch74Parity) (t := 1) three_le_hammingMinDist_bch74
    (U := factorNodeObs M bch74Parity f 0) (U0 := unmodulatedObs M f 0) (kStar := kStar)
    (by rw [hnoise0, hammingNorm_zero, hkStar_wt])
  have hU1_par : hardDecisionParity U1 1 = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [hardDecisionParity, U1]
  have hnoise1 : hammingNorm (hardDecisionNoise bch74Parity 0 U1 1) = 1 := by
    rw [hardDecisionNoise, Matrix.mulVec_zero, sub_zero, hU1_par]
    change (Finset.univ.filter fun i : Fin 3 ↦ (![1, 0, 0] : Fin 3 → ZMod 2) i ≠ 0).card = 1
    decide
  have hrec2 := bch_hard_decode_recovery (P := bch74Parity) (t := 1) three_le_hammingMinDist_bch74
    (U := U1) (U0 := 1) (kStar := 0) (by rw [hnoise1, hammingNorm_zero])
  exact ⟨hkStar_bin, hkInt_bin, hne, hw0_ne, hrec1, hnoise1, hrec2⟩

end Papers.arxiv_2502_13870
