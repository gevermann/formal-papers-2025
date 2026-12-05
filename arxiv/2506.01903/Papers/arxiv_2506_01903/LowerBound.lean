module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han-Hsuan Lin, Ronald de Wolf, "Getting
   almost all the bits from a quantum random access code", arXiv:2506.01903,
   https://arxiv.org/abs/2506.01903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01903.Defs
import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Nat.Choose.Sum
import Papers.arxiv_2506_01903.PGM

/-!
# Qubit Lower Bound for Quantum Random Access Codes

This module formalizes Section 5 (`main.tex:590-617`) of Han-Hsuan Lin and
Ronald de Wolf, *Getting almost all the bits from a quantum random access code*
(`arXiv:2506.01903`), combining Theorem 2 (`PGM.lean`), Shannon conditional entropy inequalities
(`CslibFrontier.Probability.Entropy`), Jensen's inequality for binary entropy, and Holevo's
unassisted qubit bound (`Cslib.Quantum.mutualInfo_measureDensity_qubits_le`).

## Main results

* `Papers.arxiv_2506_01903.logb_choose_le_mul_binaryEntropyBits`: the binomial entropy bound
  `log₂ (n.choose d) ≤ n * H(d / n)`.
* `Papers.arxiv_2506_01903.qrac_qubit_lower_bound`: Theorem 4 (`\label{th:lowerboundonm}`,
  `main.tex:596-617`), proving `m ≥ (1 - H(2 p (1 - p))) n - log₂ (n + 1)` for every
  `(n, m, p)`-QRAC with `1/2 ≤ p`.
-/

public section

namespace Papers.arxiv_2506_01903

open Finset
open Cslib.Quantum
open Cslib.Probability.PMF

/-! ### Binomial coefficient and Hamming sphere cardinality bounds -/

/-- The binomial entropy bound `log₂ (n.choose d) ≤ n * H(d / n)` (`main.tex:606`). -/
theorem logb_choose_le_mul_binaryEntropyBits {n d : ℕ} (hn : 0 < n) (hd : d ≤ n) :
    Real.logb 2 (Nat.choose n d : ℝ) ≤ (n : ℝ) * binaryEntropyBits ((d : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
  · simp
  rcases eq_or_lt_of_le hd with rfl | hd_lt
  · simp [div_self hn_pos.ne']
  set q : ℝ := (d : ℝ) / n
  have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr hd_pos) hn_pos
  have hq1 : q < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hd_lt)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hbinom : (Nat.choose n d : ℝ) * q ^ d * (1 - q) ^ (n - d) ≤ 1 := by
    have hsum : (q + (1 - q)) ^ n =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * q ^ k * (1 - q) ^ (n - k) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hmem : d ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hd)
    have hle := Finset.single_le_sum (f := fun k ↦ (Nat.choose n k : ℝ) * q ^ k * (1 - q) ^ (n - k))
      (fun k _ ↦ by positivity) hmem
    rw [← hsum, add_sub_cancel, one_pow] at hle
    exact hle
  have hch_pos : (0 : ℝ) < Nat.choose n d := Nat.cast_pos.mpr (Nat.choose_pos hd)
  have hprod_pos : 0 < (Nat.choose n d : ℝ) * q ^ d * (1 - q) ^ (n - d) := by positivity
  have hlog := Real.log_le_log hprod_pos hbinom
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity),
    Real.log_mul hch_pos.ne' (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hd_eq : (d : ℝ) = n * q := by
    dsimp only [q]
    field_simp [hn_pos.ne']
  have hnd_eq : ((n - d : ℕ) : ℝ) = n * (1 - q) := by
    rw [Nat.cast_sub hd, hd_eq]
    ring
  have hbin_eq : (n : ℝ) * Real.binEntropy q =
      -((d : ℝ) * Real.log q + ((n - d : ℕ) : ℝ) * Real.log (1 - q)) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      hd_eq, hnd_eq]
    ring
  have hlog_le : Real.log (Nat.choose n d : ℝ) ≤ (n : ℝ) * Real.binEntropy q := by
    linarith
  rw [Real.logb, binaryEntropyBits_eq_div_log, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hlog_le hlog2_pos.le

/-- The number of `n`-bit strings at Hamming distance exactly `d` from a fixed `y` is `n.choose d`
(`main.tex:606`). -/
theorem card_filter_hammingDist_eq (n d : ℕ) (y : Fin n → Bool) :
    (Finset.univ.filter fun x : Fin n → Bool ↦ hammingDist x y = d).card = Nat.choose n d := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ y i
      invFun := fun s i ↦ if i ∈ s then !(y i) else y i
      left_inv := fun x ↦ by
        funext i
        by_cases h : x i = y i
        · simp [h]
        · have hne : x i ≠ y i := h
          cases hx : x i <;> cases hy : y i <;> simp_all
      right_inv := fun s ↦ by
        ext i
        by_cases h : i ∈ s
        · simp [h]
        · simp [h] }
  have hcard :
      (Finset.univ.filter fun x : Fin n → Bool ↦ hammingDist x y = d).card =
        (Finset.powersetCard d (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      simpa [e, hammingDist] using hx.2
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hhe : hammingDist (e.symm s) y = (e (e.symm s)).card := rfl
      rw [hhe, e.apply_symm_apply, hs.2]
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Section 5: Theorem 4 (`\label{th:lowerboundonm}`, `main.tex:596-617`) -/

/-- **Theorem 4** (`\label{th:lowerboundonm}`, `main.tex:596-617`): for any `(n, m, p)`-QRAC with
`1/2 ≤ p`, the number of qubits satisfies `m ≥ (1 - H(2 p (1 - p))) n - log₂ (n + 1)`. -/
theorem qrac_qubit_lower_bound {n m : ℕ} {p : ℝ} (hp : 1 / 2 ≤ p) (C : QRAC n m p) :
    (1 - binaryEntropyBits (2 * p * (1 - p))) * (n : ℝ) - Real.logb 2 ((n : ℝ) + 1) ≤ m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp1 : p ≤ 1 := C.prob_le_one hn
  -- Uniform prior X and PGM outcome Y.
  let PX : PMF (Fin n → Bool) := Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)
  let Q := pgmPOVM PX C.encode C.isDensityMatrix
  let joint : PMF ((Fin n → Bool) × (Fin n → Bool)) :=
    PX.bind fun x ↦ (Q.measureDensity (C.encode x) (C.isDensityMatrix x)).map (x, ·)
  -- Upper bound from Holevo's bound on m qubits (`mutualInfo_measureDensity_qubits_le`).
  have hHolevo : mutualInfo joint ≤ m := by
    simpa [Fintype.card_fin] using
      Cslib.Quantum.mutualInfo_measureDensity_qubits_le PX C.isDensityMatrix Q
  -- Express I(X : Y) = H(X) - H(X | Y) with H(X) = n.
  have hHX : entropy (joint.map Prod.fst) = n := by
    have hfst : joint.map Prod.fst = PX := by
      simp only [joint, PMF.map_bind, PMF.map_comp]
      have hconst (a : Fin n → Bool) :
          (Q.measureDensity (C.encode a) (C.isDensityMatrix a)).map (Prod.fst ∘ (a, ·)) =
            PMF.pure a :=
        PMF.map_const (Q.measureDensity (C.encode a) (C.isDensityMatrix a)) a
      simp_rw [hconst, PMF.bind_pure]
    rw [hfst, entropy_uniform, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hMI_eq : mutualInfo joint = n - conditionalEntropy (joint.map Prod.swap) := by
    have hmut : mutualInfo joint =
        entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
      have hid : joint.map (fun ab : (Fin n → Bool) × (Fin n → Bool) ↦ (ab.1, ab.2)) = joint :=
        PMF.map_id joint
      simpa only [hid] using mutualInfo_map joint Prod.fst Prod.snd
    rw [hmut, conditionalEntropy]
    have hswap_ent : entropy (joint.map Prod.swap) = entropy joint :=
      entropy_map_of_injective joint Prod.swap_injective
    have hswap_fst : (joint.map Prod.swap).map Prod.fst = joint.map Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [hHX, hswap_ent, hswap_fst]
    ring
  -- Let D = d_H(X, Y) ∈ Fin (n + 1).
  let D : (Fin n → Bool) × (Fin n → Bool) → Fin (n + 1) := fun xy ↦
    ⟨hammingDist xy.1 xy.2, Nat.lt_succ_of_le (by
      have h := hammingDist_le_card_fintype (x := xy.1) (y := xy.2)
      simpa using h)⟩
  -- H(X | Y) ≤ H(D | Y) + H(X | Y, D).
  have hchain :
      conditionalEntropy (joint.map Prod.swap) ≤
        conditionalEntropy (joint.map fun xy ↦ (xy.2, D xy)) +
        conditionalEntropy (joint.map fun xy ↦ ((xy.2, D xy), xy.1)) := by
    have hswap_eq : (joint.map fun ω ↦ (ω.2, ω.1)) = joint.map Prod.swap := rfl
    rw [← hswap_eq]
    exact conditionalEntropy_le_add_conditionalEntropy joint Prod.snd D Prod.fst
  -- H(D | Y) ≤ log₂ (n + 1).
  have hHDY : conditionalEntropy (joint.map fun xy ↦ (xy.2, D xy)) ≤ Real.logb 2 ((n : ℝ) + 1) := by
    have h := conditionalEntropy_le_log_card (joint.map fun xy ↦ (xy.2, D xy))
    simpa [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using h
  -- Bound H(X | Y, D) ≤ E[H(D / n)] * n ≤ H(E[D] / n) * n ≤ H(2 p (1 - p)) * n.
  let YD_X := joint.map fun xy ↦ ((xy.2, D xy), xy.1)
  have hHXYD_le_exp :
      conditionalEntropy YD_X ≤
        ∑ yd : (Fin n → Bool) × Fin (n + 1),
          ((YD_X.map Prod.fst) yd).toReal * ((n : ℝ) * binaryEntropyBits ((yd.2.val : ℝ) / n)) := by
    rw [conditionalEntropy_eq_sum]
    refine Finset.sum_le_sum fun yd _ ↦ ?_
    by_cases hyd : yd ∈ (YD_X.map Prod.fst).support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      let S : Finset (Fin n → Bool) :=
        Finset.univ.filter fun x : Fin n → Bool ↦ hammingDist x yd.1 = yd.2.val
      have hsupp : (conditionalSnd YD_X yd).support ⊆ S := by
        intro x hx
        have hmem := (mem_support_conditionalSnd_iff YD_X yd hyd x).mp hx
        obtain ⟨⟨x', y'⟩, _, hpair⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
        have hx' : x' = x := congrArg Prod.snd hpair
        have hy' : y' = yd.1 := congrArg (Prod.fst ∘ Prod.fst) hpair
        have hd' : D (x', y') = yd.2 := congrArg (Prod.snd ∘ Prod.fst) hpair
        subst hx'
        subst hy'
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        exact congrArg Fin.val hd'
      have hent := entropy_le_logb_card_of_support_subset (conditionalSnd YD_X yd) hsupp
      have hcard : S.card = Nat.choose n yd.2.val := card_filter_hammingDist_eq n yd.2.val yd.1
      rw [hcard] at hent
      exact hent.trans (logb_choose_le_mul_binaryEntropyBits hn (Nat.le_of_lt_succ yd.2.isLt))
    · simp [(PMF.apply_eq_zero_iff (YD_X.map Prod.fst) yd).mpr hyd]
  -- Jensen's inequality on binaryEntropyBits.
  have hJensen :
      (∑ yd : (Fin n → Bool) × Fin (n + 1),
          ((YD_X.map Prod.fst) yd).toReal * binaryEntropyBits ((yd.2.val : ℝ) / n)) ≤
        binaryEntropyBits
          (∑ yd : (Fin n → Bool) × Fin (n + 1),
            ((YD_X.map Prod.fst) yd).toReal * ((yd.2.val : ℝ) / n)) := by
    have hw : ∀ yd ∈ (Finset.univ : Finset ((Fin n → Bool) × Fin (n + 1))),
        0 ≤ ((YD_X.map Prod.fst) yd).toReal := fun _ _ ↦ ENNReal.toReal_nonneg
    have hsum : ∑ yd : (Fin n → Bool) × Fin (n + 1), ((YD_X.map Prod.fst) yd).toReal = 1 :=
      Cslib.Probability.PMF.sum_toReal _
    have hmem : ∀ yd ∈ (Finset.univ : Finset ((Fin n → Bool) × Fin (n + 1))),
        ((yd.2.val : ℝ) / n) ∈ Set.Icc (0 : ℝ) 1 := fun yd _ ↦ by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hn_pos]
      exact_mod_cast Nat.le_of_lt_succ yd.2.isLt
    simpa [smul_eq_mul] using concaveOn_binaryEntropyBits.le_map_sum hw hsum hmem
  -- Identify E[D / n] = expectedHammingDist C PX Q / n.
  have hExpD :
      (∑ yd : (Fin n → Bool) × Fin (n + 1),
          ((YD_X.map Prod.fst) yd).toReal * ((yd.2.val : ℝ) / n)) =
        expectedHammingDist C PX Q / n := by
    have hmap : YD_X.map Prod.fst = joint.map fun xy ↦ (xy.2, D xy) := by
      simp [YD_X, PMF.map_comp, Function.comp_def]
    rw [hmap, sum_map_mul]
    simp only [D, expectedHammingDist_eq_sum, expectedHammingDistAt_eq_sum, Finset.sum_div,
      Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hjoint_xy :
        (joint (x, y)).toReal = (PX x).toReal * Q.densityProb (C.encode x) y := by
      rw [show joint (x, y) = PX x * Q.measureDensity (C.encode x) (C.isDensityMatrix x) y from
        bind_map_prodMk_apply PX
          (fun a ↦ Q.measureDensity (C.encode a) (C.isDensityMatrix a)) (x, y)]
      rw [ENNReal.toReal_mul, POVM.measureDensity_apply,
        ENNReal.toReal_ofReal (Q.densityProb_nonneg (C.isDensityMatrix x).posSemidef y)]
    rw [hjoint_xy]
    ring
  -- Monotonicity of binaryEntropyBits on [0, 1/2]: E[D]/n ≤ 2 p (1 - p) ≤ 1/2.
  have hED_nonneg : 0 ≤ expectedHammingDist C PX Q / n := by
    refine div_nonneg ?_ hn_pos.le
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    exact Finset.sum_nonneg fun y _ ↦ mul_nonneg
      (Q.densityProb_nonneg (C.isDensityMatrix x).posSemidef y) (Nat.cast_nonneg _)
  have hED_le : expectedHammingDist C PX Q / n ≤ 2 * p * (1 - p) := by
    rw [div_le_iff₀ hn_pos]
    exact qrac_pgm_expected_hamming_dist_le hp C PX
  have h2p_le_half : 2 * p * (1 - p) ≤ 1 / 2 := by nlinarith
  have h2p_nonneg : 0 ≤ 2 * p * (1 - p) := by nlinarith
  have hmono : binaryEntropyBits (expectedHammingDist C PX Q / n) ≤
      binaryEntropyBits (2 * p * (1 - p)) :=
    binaryEntropyBits_monoOn ⟨hED_nonneg, hED_le.trans h2p_le_half⟩
      ⟨h2p_nonneg, h2p_le_half⟩ hED_le
  have hHXYD_le : conditionalEntropy YD_X ≤ binaryEntropyBits (2 * p * (1 - p)) * n := by
    calc
      conditionalEntropy YD_X
          ≤ ∑ yd : (Fin n → Bool) × Fin (n + 1),
              ((YD_X.map Prod.fst) yd).toReal *
                ((n : ℝ) * binaryEntropyBits ((yd.2.val : ℝ) / n)) :=
            hHXYD_le_exp
      _ = (n : ℝ) * ∑ yd : (Fin n → Bool) × Fin (n + 1),
            ((YD_X.map Prod.fst) yd).toReal * binaryEntropyBits ((yd.2.val : ℝ) / n) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun yd _ ↦ by ring
      _ ≤ (n : ℝ) * binaryEntropyBits (expectedHammingDist C PX Q / n) := by
            rw [← hExpD]
            exact mul_le_mul_of_nonneg_left hJensen hn_pos.le
      _ ≤ (n : ℝ) * binaryEntropyBits (2 * p * (1 - p)) :=
            mul_le_mul_of_nonneg_left hmono hn_pos.le
      _ = binaryEntropyBits (2 * p * (1 - p)) * n := mul_comm _ _
  -- Combine all bounds!
  linarith

end Papers.arxiv_2506_01903
