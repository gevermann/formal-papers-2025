module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xun Tang, Yuehaw Khoo, and Lexing Ying, "Initialization and training of matrix product state
probabilistic models", arXiv:2505.06419 (v1), https://arxiv.org/abs/2505.06419.
Original paper copyright (c) 2025 Xun Tang, Yuehaw Khoo, and Lexing Ying, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.SketchEstimation
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.SketchStability
public import Papers.arxiv_2505_06419.DirectMPSHierarchy
public import Papers.arxiv_2505_06419.IsingCausalityTrap

import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# TTNS-Sketch Sample Complexity for Born Machines and Locally Purified States

Formalization of Proposition 2 (`\label{prop: informal sample complexity TTNS-Sketch}`),
Appendix E (`\label{appendix: BM is MPS}`), and the TTNS-Sketch consistency input to Algorithm 3
(`\label{alg: TT-cross fitting}`) of Xun Tang, Yuehaw Khoo, and Lexing Ying, *Initialization and
training of matrix product state probabilistic models* (`arXiv:2505.06419v1`), proved under
standard Lean axioms:
1. **Direct MPS rank bounds (`\label{lem: Direct MPS covers BM}`)**: real Born machines of
   internal rank `≤ rmax` have prefix unfolding ranks `≤ rmax^2`, and complex locally purified
   states (LPS) admit explicit real direct MPS realizations (`realifyCplxMPS`) with internal bond
   ranks `≤ 2 * rmax^2`.
2. **Proposition 2 (`\label{prop: informal sample complexity TTNS-Sketch}`)**: finite-sample
   `B ≥ Õ((n^2 + ε n) / ε^2)` Bernstein recovery in `ℓ_∞` for both Born machines and LPS
   models, proved both for arbitrary admissible bounded full-rank sketches and via universal
   existence of `{0, 1}`-valued rank-revealing coordinate sketches with polynomial moment count.
3. **Algorithm 3 warm-start consistency**: positive-part square-root truncation
   `ttCrossTarget pTS` preserves `ℓ_∞` accuracy `|(ttCrossTarget pTS z)^2 - pStar z| < ε` and
   controls amplitude error by `√ε`.
4. **Domain non-vacuity**: joint satisfaction of all sample-complexity hypotheses on the
   periodic 1D Ising Born machine (`periodicIsingDist 3 1`) over an i.i.d. product measure.

## Main declarations

* `rank_prefixUnfolding_le_sq_of_isBornMachineRepresentable`,
  `lpsNormConst`, `lpsDist`, `IsLPSRepresentable`, `IsLPSRepresentable.isProbDist`,
  `realifyBondRank`, `realifyCplxMPS`, `eval_realifyCplxMPS`,
  `rank_prefixUnfolding_le_two_mul_sq_of_isLPSRepresentable`.
* `prop_ttns_sketch_sample_complexity_of_isBornMachineRepresentable`,
  `prop_ttns_sketch_sample_complexity_of_bornMachine_all_eps`,
  `exists_ttns_sketch_sample_complexity_of_bornMachine`,
  `prop_ttns_sketch_sample_complexity_of_lps`,
  `exists_ttns_sketch_sample_complexity_of_lps`.
* `abs_ttCrossTarget_sq_sub_lt_of_sup_lt`,
  `measureReal_ttCrossTarget_sup_lt_ge_of_bornMachine`.
* `periodicIsingThreeOne_ttns_sketch_nonvacuous`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2505.06419v1`):
* Section V (`\label{sec: TTNS initialization}`,
  `\label{prop: informal sample complexity TTNS-Sketch}`, lines 445–450) and Appendix E
  (`\label{appendix: BM is MPS}`, lines 681–692):
  `rank_prefixUnfolding_le_sq_of_isBornMachineRepresentable`,
  `rank_prefixUnfolding_le_two_mul_sq_of_isLPSRepresentable`,
  `prop_ttns_sketch_sample_complexity_of_isBornMachineRepresentable`,
  `exists_ttns_sketch_sample_complexity_of_bornMachine`,
  `prop_ttns_sketch_sample_complexity_of_lps`,
  `exists_ttns_sketch_sample_complexity_of_lps`.
* Section V.A (`\label{alg: TT-cross fitting}`, lines 453–474):
  `abs_ttCrossTarget_sq_sub_lt_of_sup_lt`,
  `measureReal_ttCrossTarget_sup_lt_ge_of_bornMachine`.
-/

public section

namespace Papers.arxiv_2505_06419

open scoped BigOperators
open MeasureTheory ProbabilityTheory TensorTrain

/-! ### 1. Rank Bounds for Real Born Machines and Realification of Complex LPS Models -/

section RankBounds

/-- Every `n`-site distribution representable by a real Born machine of maximal internal bond
dimension `rmax` has interior prefix unfolding ranks at most `rmax^2` and boundary unfolding
ranks equal to `1`. -/
theorem rank_prefixUnfolding_le_sq_of_isBornMachineRepresentable {n rmax : ℕ}
    {pStar : (Fin n → Fin 2) → ℝ} (hbm : IsBornMachineRepresentable n rmax pStar) :
    pStar ≠ 0 ∧ (prefixUnfolding pStar 0).rank = 1 ∧ (prefixUnfolding pStar n).rank = 1 ∧
      ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → (prefixUnfolding pStar k.1).rank ≤ rmax ^ 2 := by
  have hp : IsProbDist pStar := hbm.isProbDist
  have hne : pStar ≠ 0 := fun h ↦ by have hs := hp.sum_eq_one; simp [h] at hs
  refine ⟨hne, rank_prefixUnfolding_zero_of_ne_zero hne,
    rank_prefixUnfolding_last_of_ne_zero hne, fun k hk0 hkn ↦ ?_⟩
  rcases hbm with ⟨r, _, _, T, _, _, hrmax, _, hpEq⟩
  by_cases hn_pos : n = 0
  · subst hn_pos; omega
  · have h_eval : ((bornToDirectMPS T).smul (bornNormConst T)⁻¹).eval = pStar := by
      ext x
      have hsm := (bornToDirectMPS T).eval_smul (bornNormConst T)⁻¹ (Nat.pos_of_ne_zero hn_pos)
      rw [congr_fun hsm x, Pi.smul_apply, smul_eq_mul, eval_bornToDirectMPS, ← hpEq,
        bornMachineDist_def, inv_mul_eq_div]
    rw [← h_eval]
    refine (rank_prefixUnfolding_eval_le ((bornToDirectMPS T).smul (bornNormConst T)⁻¹)
      k.1 (Nat.lt_succ_iff.mp k.2)).trans ?_
    have hle := (le_maxInternalRank r hk0 hkn).trans hrmax
    rw [sq]; exact Nat.mul_le_mul hle hle

private lemma cplx_sq_rank_step {n rmax : ℕ} (r : Fin (n + 1) → ℕ)
    (hrmax : maxInternalRank r ≤ rmax)
    {k : Fin (n + 1)} (hk0 : 0 < k.1) (hkn : k.1 < n) : r k * r k ≤ rmax ^ 2 := by
  have hle := (le_maxInternalRank r hk0 hkn).trans hrmax
  rw [sq]; exact Nat.mul_le_mul hle hle

private def cplxRealBlock (z : ℂ) : Fin 2 → Fin 2 → ℝ
  | 0, 0 => z.re
  | 0, 1 => z.im
  | 1, 0 => -z.im
  | 1, 1 => z.re

/-- Bond rank profile `k ↦ if 0 < k < n then 2 * R k else 1` of `realifyCplxMPS`. -/
@[expose] def realifyBondRank (n : ℕ) (R : Fin (n + 1) → ℕ) (k : Fin (n + 1)) : ℕ :=
  if 0 < k.1 ∧ k.1 < n then R k * 2 else 1

private lemma realifyBondRank_zero (n : ℕ) (R : Fin (n + 1) → ℕ) :
    realifyBondRank n R ⟨0, Nat.zero_lt_succ n⟩ = 1 := by simp [realifyBondRank]

private lemma realifyBondRank_last (n : ℕ) (R : Fin (n + 1) → ℕ) :
    realifyBondRank n R (Fin.last n) = 1 := by simp [realifyBondRank]

/-- Real tensor train of interior bond ranks `2 * R k` whose exact contraction equals
`Complex.re ∘ C.eval` whenever `C` has open-boundary ranks `R 0 = R (Fin.last n) = 1`. -/
noncomputable def realifyCplxMPS {n : ℕ} {m : Fin n → ℕ} {R : Fin (n + 1) → ℕ}
    (hR0 : R 0 = 1) (hRn : R (Fin.last n) = 1) (C : TTDecomposition n m R ℂ) :
    TTDecomposition n m (realifyBondRank n R) ℝ where
  cores p α s β :=
    let a : Fin (R p.castSucc) × Fin 2 :=
      if hp0 : 0 < p.1 then
        finProdFinEquiv.symm (Fin.cast (by simp [realifyBondRank, hp0, p.2]) α)
      else ((0 : Fin 1).cast (by
        rw [show p.castSucc = 0 from Fin.ext (by simp; omega), hR0]), 0)
    let b : Fin (R p.succ) × Fin 2 :=
      if hpn : p.1 + 1 < n then
        finProdFinEquiv.symm (Fin.cast (by simp [realifyBondRank, hpn]) β)
      else ((0 : Fin 1).cast (by
        have hlast : p.1 + 1 = n := by have := p.2; omega
        rw [show p.succ = Fin.last n from Fin.ext (by simp [hlast]), hRn]), 0)
    cplxRealBlock (C.cores p a.1 s b.1) a.2 b.2

private lemma fin_zero_eq_mk {n : ℕ} : (0 : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ :=
  Fin.ext (Nat.zero_mod (n + 1))

private lemma prefixMat_realifyCplxMPS {n : ℕ} {m : Fin n → ℕ} {R : Fin (n + 1) → ℕ}
    (hR0 : R 0 = 1) (hRn : R (Fin.last n) = 1) (C : TTDecomposition n m R ℂ)
    (k : ℕ) (hk0 : 0 < k) (hkn : k < n) (x : (q : Fin n) → Fin (m q))
    (a₀ : Fin (realifyBondRank n R ⟨0, Nat.zero_lt_succ n⟩))
    (aC : Fin (R ⟨0, Nat.zero_lt_succ n⟩))
    (b : Fin (R ⟨k, Nat.lt_succ_of_le hkn.le⟩)) (t : Fin 2) :
    (realifyCplxMPS hR0 hRn C).prefixMat k hkn.le x a₀
        ((finProdFinEquiv (b, t)).cast (by simp [realifyBondRank, hk0, hkn])) =
      if t = 0 then (C.prefixMat k hkn.le x aC b).re
      else (C.prefixMat k hkn.le x aC b).im := by
  have hR0' : R ⟨0, Nat.zero_lt_succ n⟩ = 1 := by rw [← fin_zero_eq_mk, hR0]
  have haC_0 : aC.1 = 0 := by have := lt_of_lt_of_eq aC.2 hR0'; omega
  induction k generalizing t with
  | zero => exact absurd hk0 (Nat.lt_irrefl 0)
  | succ k ih =>
    rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hr0_1 : realifyBondRank n R ⟨0, Nat.zero_lt_succ n⟩ = 1 := realifyBondRank_zero n R
      rw [Finset.sum_eq_single a₀
          (fun a _ ha ↦ absurd (Fin.ext (by
            have ha_0 := lt_of_lt_of_eq a.2 hr0_1
            have ha0_0 := lt_of_lt_of_eq a₀.2 hr0_1; omega)) ha)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [TTDecomposition.prefixMat_zero, Matrix.one_apply_eq, one_mul,
        TTDecomposition.slice_apply]
      dsimp only [realifyCplxMPS]
      simp only [lt_self_iff_false, ↓reduceDIte, hkn, Fin.cast_cast, Fin.cast_eq_self,
        Equiv.symm_apply_apply]
      have hC1 : C.prefixMat 1 hkn.le x aC b =
          C.cores ⟨0, Nat.zero_lt_of_lt hkn⟩ aC (x ⟨0, Nat.zero_lt_of_lt hkn⟩) b := by
        rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
          TTDecomposition.slice_apply]
      have haC_cast : ∀ h : 1 = R (⟨0, Nat.zero_lt_of_lt hkn⟩ : Fin n).castSucc,
          (0 : Fin 1).cast h = aC := fun _ ↦ Fin.ext (by change (0 : Fin 1).1 = aC.1; simp [haC_0])
      rw [hC1, haC_cast]; fin_cases t <;> rfl
    · have hkn' : k < n := Nat.lt_of_succ_lt hkn
      have hrk : realifyBondRank n R ⟨k, Nat.lt_succ_of_le hkn'.le⟩ =
          R ⟨k, Nat.lt_succ_of_le hkn'.le⟩ * 2 := by simp [realifyBondRank, hk_pos, hkn']
      let e : (Fin (R ⟨k, Nat.lt_succ_of_le hkn'.le⟩) × Fin 2) ≃
          Fin (realifyBondRank n R ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hkn.le)⟩) :=
        finProdFinEquiv.trans (finCongr hrk.symm)
      rw [(Fintype.sum_equiv e
          (fun p ↦ (realifyCplxMPS hR0 hRn C).prefixMat k (Nat.le_of_succ_le hkn.le) x a₀ (e p) *
            (realifyCplxMPS hR0 hRn C).slice ⟨k, hkn'⟩ (x ⟨k, hkn'⟩) (e p)
              ((finProdFinEquiv (b, t)).cast (by simp [realifyBondRank, hk0, hkn])))
          (fun j ↦ (realifyCplxMPS hR0 hRn C).prefixMat k (Nat.le_of_succ_le hkn.le) x a₀ j *
            (realifyCplxMPS hR0 hRn C).slice ⟨k, hkn'⟩ (x ⟨k, hkn'⟩) j
              ((finProdFinEquiv (b, t)).cast (by simp [realifyBondRank, hk0, hkn])))
          fun _ ↦ rfl).symm, Fintype.sum_prod_type]
      have hslice : ∀ (a : Fin (R ⟨k, Nat.lt_succ_of_le hkn'.le⟩)) (s : Fin 2),
          (realifyCplxMPS hR0 hRn C).slice ⟨k, hkn'⟩ (x ⟨k, hkn'⟩) (e (a, s))
              ((finProdFinEquiv (b, t)).cast (by simp [realifyBondRank, hk0, hkn])) =
            cplxRealBlock (C.cores ⟨k, hkn'⟩ a (x ⟨k, hkn'⟩) b) s t := fun a s ↦ by
        simp only [e, Equiv.trans_apply, finCongr_apply, TTDecomposition.slice_apply]
        dsimp only [realifyCplxMPS]
        simp only [hk_pos, ↓reduceDIte, hkn, Fin.cast_cast, Fin.cast_eq_self,
          Equiv.symm_apply_apply]
      have hpref : ∀ (a : Fin (R ⟨k, Nat.lt_succ_of_le hkn'.le⟩)) (s : Fin 2),
          (realifyCplxMPS hR0 hRn C).prefixMat k (Nat.le_of_succ_le hkn.le) x a₀ (e (a, s)) =
            if s = 0 then (C.prefixMat k hkn'.le x aC a).re
            else (C.prefixMat k hkn'.le x aC a).im := fun a s ↦ by
        simpa only [e, Equiv.trans_apply, finCongr_apply] using ih hk_pos hkn' a s
      simp only [hslice, hpref, Fin.sum_univ_two, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
      simp only [TTDecomposition.slice_apply]
      fin_cases t <;>
        [simp only [Complex.re_sum, Complex.mul_re, cplxRealBlock];
         simp only [Complex.im_sum, Complex.mul_im, cplxRealBlock]] <;>
        refine Finset.sum_congr rfl fun a _ ↦ ?_ <;> ring

/-- **Realification Identity (`realifyCplxMPS`)**: `(realifyCplxMPS hR0 hRn C).eval x` equals
`(C.eval x).re` for every `n ≥ 1`. -/
theorem eval_realifyCplxMPS {n : ℕ} (hn : 1 ≤ n) {m : Fin n → ℕ} {R : Fin (n + 1) → ℕ}
    (hR0 : R 0 = 1) (hRn : R (Fin.last n) = 1) (C : TTDecomposition n m R ℂ)
    (x : (q : Fin n) → Fin (m q)) :
    have : NeZero (realifyBondRank n R 0) :=
      ⟨by rw [show (0 : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ from rfl,
        realifyBondRank_zero]; exact Nat.one_ne_zero⟩
    have : NeZero (realifyBondRank n R (Fin.last n)) :=
      ⟨by rw [realifyBondRank_last]; exact Nat.one_ne_zero⟩
    have : NeZero (R 0) := ⟨by rw [hR0]; exact Nat.one_ne_zero⟩
    have : NeZero (R (Fin.last n)) := ⟨by rw [hRn]; exact Nat.one_ne_zero⟩
    (realifyCplxMPS hR0 hRn C).eval x = (C.eval x).re := by
  intro _ _ _ _
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  subst hk
  rw [TTDecomposition.eval_eq_last_core, TTDecomposition.eval_eq_last_core]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hr0_1 : realifyBondRank 1 R ⟨0, Nat.zero_lt_succ 1⟩ = 1 := realifyBondRank_zero 1 R
    have hR0_1 : R ⟨0, Nat.zero_lt_succ 1⟩ = 1 := hR0
    let a0r : Fin (realifyBondRank 1 R ⟨0, Nat.zero_lt_succ 1⟩) :=
      ⟨0, NeZero.pos (realifyBondRank 1 R 0)⟩
    let a0c : Fin (R ⟨0, Nat.zero_lt_succ 1⟩) := ⟨0, NeZero.pos (R 0)⟩
    rw [Finset.sum_eq_single a0r
        (fun a _ ha ↦ absurd (Fin.ext (by
          have ha0 := lt_of_lt_of_eq a.2 hr0_1; omega)) ha)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single a0c
        (fun a _ ha ↦ absurd (Fin.ext (by
          have ha0 := lt_of_lt_of_eq a.2 hR0_1; omega)) ha)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [TTDecomposition.prefixMat_zero, Matrix.one_apply_eq, one_mul,
      TTDecomposition.prefixMat_zero, Matrix.one_apply_eq, one_mul]
    dsimp only [realifyCplxMPS]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, cplxRealBlock]
    congr 2
  · have hkn : k < k + 1 := Nat.lt_succ_self k
    have hrk : realifyBondRank (k + 1) R ⟨k, Nat.lt_succ_of_le (Nat.le_succ k)⟩ =
        R ⟨k, Nat.lt_succ_of_le (Nat.le_succ k)⟩ * 2 := by
      simp [realifyBondRank, hk_pos, hkn]
    let e : (Fin (R ⟨k, Nat.lt_succ_of_le (Nat.le_succ k)⟩) × Fin 2) ≃
        Fin (realifyBondRank (k + 1) R ⟨k, Nat.lt_succ_of_le (Nat.le_succ k)⟩) :=
      finProdFinEquiv.trans (finCongr hrk.symm)
    rw [(Fintype.sum_equiv e
        (fun p ↦ (realifyCplxMPS hR0 hRn C).prefixMat k (Nat.le_succ k) x
            ⟨0, NeZero.pos (realifyBondRank (k + 1) R 0)⟩ (e p) *
          (realifyCplxMPS hR0 hRn C).cores (Fin.last k) (e p) (x (Fin.last k))
            ⟨0, NeZero.pos (realifyBondRank (k + 1) R (Fin.last (k + 1)))⟩)
        (fun a ↦ (realifyCplxMPS hR0 hRn C).prefixMat k (Nat.le_succ k) x
            ⟨0, NeZero.pos (realifyBondRank (k + 1) R 0)⟩ a *
          (realifyCplxMPS hR0 hRn C).cores (Fin.last k) a (x (Fin.last k))
            ⟨0, NeZero.pos (realifyBondRank (k + 1) R (Fin.last (k + 1)))⟩)
        fun _ ↦ rfl).symm, Fintype.sum_prod_type]
    have hpref : ∀ a : Fin (R ⟨k, Nat.lt_succ_of_le (Nat.le_succ k)⟩), ∀ s : Fin 2,
        (realifyCplxMPS hR0 hRn C).prefixMat k (Nat.le_succ k) x
          ⟨0, NeZero.pos (realifyBondRank (k + 1) R 0)⟩
          ((finProdFinEquiv (a, s)).cast hrk.symm) =
        if s = 0 then (C.prefixMat k (Nat.le_succ k) x ⟨0, NeZero.pos (R 0)⟩ a).re
        else (C.prefixMat k (Nat.le_succ k) x ⟨0, NeZero.pos (R 0)⟩ a).im :=
      fun a s ↦ prefixMat_realifyCplxMPS hR0 hRn C k hk_pos hkn x
        ⟨0, NeZero.pos (realifyBondRank (k + 1) R 0)⟩ ⟨0, NeZero.pos (R 0)⟩ a s
    simp only [e, Equiv.trans_apply, finCongr_apply, hpref]
    dsimp only [realifyCplxMPS]
    simp only [Fin.val_last, hk_pos, ↓reduceDIte, lt_self_iff_false, Fin.cast_cast,
      Fin.cast_eq_self, Equiv.symm_apply_apply, Fin.sum_univ_two, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, cplxRealBlock, Complex.re_sum, Complex.mul_re]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hfin : ∀ h : 1 = R (Fin.last k : Fin (k + 1)).succ,
        ((0 : Fin 1).cast h : Fin (R (Fin.last k : Fin (k + 1)).succ)) =
          ⟨0, NeZero.pos (R (Fin.last (k + 1)))⟩ := fun _ ↦ Fin.ext rfl
    rw [hfin]; ring

/-- Normalization constant `Z_LPS = ∑_{x} p_LPS(x)` of a locally purified state (`lpsProb`). -/
@[expose] noncomputable def lpsNormConst {n dPur : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r 0)]
    [NeZero (r (Fin.last n))] (L : LPSDecomposition n dPur r) : ℝ :=
  ∑ z : Fin n → Fin 2, lpsProb L z

theorem lpsNormConst_def {n dPur : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r 0)]
    [NeZero (r (Fin.last n))] (L : LPSDecomposition n dPur r) :
    lpsNormConst L = ∑ z : Fin n → Fin 2, lpsProb L z := rfl

/-- Normalized probability distribution of a locally purified state (`Appendix E, line 691`). -/
@[expose] noncomputable def lpsDist {n dPur : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r 0)]
    [NeZero (r (Fin.last n))] (L : LPSDecomposition n dPur r) (x : Fin n → Fin 2) : ℝ :=
  lpsProb L x / lpsNormConst L

theorem lpsDist_def {n dPur : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (L : LPSDecomposition n dPur r) (x : Fin n → Fin 2) :
    lpsDist L x = lpsProb L x / lpsNormConst L := rfl

theorem lpsProb_nonneg {n dPur : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (L : LPSDecomposition n dPur r) (x : Fin n → Fin 2) :
    0 ≤ lpsProb L x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem isProbDist_lpsDist {n dPur : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r 0)]
    [NeZero (r (Fin.last n))] {L : LPSDecomposition n dPur r} (hZ : lpsNormConst L ≠ 0) :
    IsProbDist (lpsDist L) := by
  have hZpos : 0 < lpsNormConst L :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ lpsProb_nonneg L _) hZ.symm
  refine ⟨fun x ↦ div_nonneg (lpsProb_nonneg L x) hZpos.le, ?_⟩
  simp only [lpsDist_def, ← Finset.sum_div, ← lpsNormConst_def]; exact div_self hZ

/-- Representability of a discrete probability distribution `p` by a locally purified state (LPS)
of maximal internal bond dimension at most `rmax` (`\label{appendix: BM is MPS}`, line 691). -/
@[expose] def IsLPSRepresentable {n : ℕ} (p : (Fin n → Fin 2) → ℝ) (rmax : ℕ) : Prop :=
  ∃ (dPur : ℕ) (_ : NeZero dPur) (r : Fin (n + 1) → ℕ) (hr : IsOpenBoundaryRank r)
    (_ : maxInternalRank r ≤ rmax) (L : LPSDecomposition n dPur r),
    have : NeZero (r 0) := hr.neZero_zero
    have : NeZero (r (Fin.last n)) := hr.neZero_last
    lpsNormConst L ≠ 0 ∧ lpsDist L = p

theorem isLPSRepresentable_def {n : ℕ} (p : (Fin n → Fin 2) → ℝ) (rmax : ℕ) :
    IsLPSRepresentable p rmax ↔
      ∃ (dPur : ℕ) (_ : NeZero dPur) (r : Fin (n + 1) → ℕ) (hr : IsOpenBoundaryRank r)
        (_ : maxInternalRank r ≤ rmax) (L : LPSDecomposition n dPur r),
        have : NeZero (r 0) := hr.neZero_zero
        have : NeZero (r (Fin.last n)) := hr.neZero_last
        lpsNormConst L ≠ 0 ∧ lpsDist L = p := Iff.rfl

theorem IsLPSRepresentable.isProbDist {n rmax : ℕ} {p : (Fin n → Fin 2) → ℝ}
    (hlps : IsLPSRepresentable p rmax) : IsProbDist p := by
  rcases hlps with ⟨dPur, _, r, hr, _, L, hZ, hp⟩
  have : NeZero (r 0) := hr.neZero_zero
  have : NeZero (r (Fin.last n)) := hr.neZero_last
  rw [← hp]; exact isProbDist_lpsDist hZ

/-- **Lemma 3 (`\label{lem: Direct MPS covers BM}`, LPS Real Unfolding Rank Bound)**: every
normalized locally purified state of maximal internal bond dimension `rmax` (`1 ≤ n`) is a
non-zero `IsProbDist` with interior prefix unfolding ranks at most `2 * rmax^2`. -/
theorem rank_prefixUnfolding_le_two_mul_sq_of_isLPSRepresentable {n rmax : ℕ} (hn : 1 ≤ n)
    {pStar : (Fin n → Fin 2) → ℝ} (hlps : IsLPSRepresentable pStar rmax) :
    pStar ≠ 0 ∧ (prefixUnfolding pStar 0).rank = 1 ∧ (prefixUnfolding pStar n).rank = 1 ∧
      ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → (prefixUnfolding pStar k.1).rank ≤ 2 * rmax ^ 2 := by
  have hp : IsProbDist pStar := hlps.isProbDist
  have hne : pStar ≠ 0 := fun h ↦ by have hs := hp.sum_eq_one; simp [h] at hs
  refine ⟨hne, rank_prefixUnfolding_zero_of_ne_zero hne,
    rank_prefixUnfolding_last_of_ne_zero hne, fun k hk0 hkn ↦ ?_⟩
  rcases hlps with ⟨dPur, hdPur, r, hr, hrmax, L, hZ, hpEq⟩
  have hR0 : (fun k ↦ r k * r k) 0 = 1 := by simp [hr.1]
  have hRn : (fun k ↦ r k * r k) (Fin.last n) = 1 := by simp [hr.2]
  have h0r : NeZero (realifyBondRank n (fun k ↦ r k * r k) 0) :=
    ⟨by rw [show (0 : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ from rfl,
      realifyBondRank_zero]; exact Nat.one_ne_zero⟩
  have hnr : NeZero (realifyBondRank n (fun k ↦ r k * r k) (Fin.last n)) :=
    ⟨by rw [realifyBondRank_last]; exact Nat.one_ne_zero⟩
  have hr0 : NeZero (r 0) := hr.neZero_zero
  have hrn : NeZero (r (Fin.last n)) := hr.neZero_last
  let T_real := (realifyCplxMPS hR0 hRn (lpsToDirectCplxMPS L)).smul (lpsNormConst L)⁻¹
  have heval : T_real.eval = pStar := by
    ext x
    rw [congr_fun ((realifyCplxMPS hR0 hRn (lpsToDirectCplxMPS L)).eval_smul
        (lpsNormConst L)⁻¹ hn) x, Pi.smul_apply, smul_eq_mul,
      eval_realifyCplxMPS hn hR0 hRn (lpsToDirectCplxMPS L) x, eval_lpsToDirectCplxMPS L x,
      Complex.ofReal_re, ← hpEq, lpsDist_def, inv_mul_eq_div]
  rw [← heval]
  refine (rank_prefixUnfolding_eval_le T_real k.1 (Nat.lt_succ_iff.mp k.2)).trans ?_
  simpa only [realifyBondRank, hk0, hkn, and_self, ↓reduceIte, mul_comm _ 2] using
    Nat.mul_le_mul_left 2 (cplx_sq_rank_step r hrmax hk0 hkn)

end RankBounds

/-! ### 2. Proposition 2 (`\label{prop: informal sample complexity TTNS-Sketch}`) -/

section SampleComplexity

private lemma ttSketchMomentCount_le_of_rank_le {n S_max : ℕ} {r : Fin (n + 1) → ℕ}
    (hr_le : ∀ k, r k ≤ S_max) :
    ttSketchMomentCount n (fun _ ↦ 2) r r ≤ (3 * n + 1) * S_max ^ 2 := by
  rw [ttSketchMomentCount_def]
  have h1 : ∑ k : Fin (n + 1), r k * r k ≤ (n + 1) * S_max ^ 2 := by
    refine (Finset.sum_le_sum fun k _ ↦ (by rw [sq]; exact Nat.mul_le_mul (hr_le k) (hr_le k) :
      r k * r k ≤ S_max ^ 2)).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h2 : ∑ p : Fin n, 2 * r p.castSucc * r p.succ ≤ 2 * n * S_max ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ ↦ 2 * S_max ^ 2) fun p _ ↦ ?_).trans ?_
    · calc 2 * r p.castSucc * r p.succ = 2 * (r p.castSucc * r p.succ) := by ring
        _ ≤ 2 * (S_max * S_max) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (hr_le _) (hr_le _))
        _ = 2 * S_max ^ 2 := by ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring_nf; exact le_rfl
  calc (∑ k : Fin (n + 1), r k * r k) + ∑ p : Fin n, 2 * r p.castSucc * r p.succ
      ≤ (n + 1) * S_max ^ 2 + 2 * n * S_max ^ 2 := Nat.add_le_add h1 h2
    _ = (3 * n + 1) * S_max ^ 2 := by ring

/-- **Proposition 2 (`\label{prop: informal sample complexity TTNS-Sketch}`, General Admissible
Sketch Form for Born Machines)**: for any `1 ≤ n`, any Born machine distribution `pStar` of
maximal internal bond dimension `rmax`, and any bounded full-rank sketches `(Φ, Ψ)` with
`L, R ≤ S_max`, `|Φ|, |Ψ| ≤ M_sk`, and interior singular values `≥ σ_min > 0`, the interior
unfolding ranks satisfy `r k ≤ rmax^2` and `B ≥ Õ(((n^2 + ε n) / ε^2) log (2 N_mom / δ))`
i.i.d. samples guarantee `‖pStar - p_TS‖_∞ < ε` with probability at least `1 - δ` for all
`0 < ε ≤ 1`. -/
theorem prop_ttns_sketch_sample_complexity_of_isBornMachineRepresentable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {n B rmax : ℕ} {L R : Fin (n + 1) → ℕ}
    (r : Fin (n + 1) → ℕ) [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (hrL : ∀ k : Fin (n + 1), r k ≤ L k) (hL0 : L 0 = 1) (hRn : R (Fin.last n) = 1) (hn : 1 ≤ n)
    {pStar : (Fin n → Fin 2) → ℝ} (hbm : IsBornMachineRepresentable n rmax pStar)
    {Φ : (k : Fin (n + 1)) → Matrix (Fin (L k)) (PrefixIdx (fun _ ↦ 2) k.1) ℝ}
    {Ψ : (k : Fin (n + 1)) → Matrix (SuffixIdx (fun _ ↦ 2) k.1) (Fin (R k)) ℝ}
    (hΦ0 : ∀ a u, Φ 0 a u = 1) (hΨn : ∀ v b, Ψ (Fin.last n) v b = 1)
    {M_sk : ℝ} (hΦ_le : ∀ k a u, |Φ k a u| ≤ M_sk) (hΨ_le : ∀ k v b, |Ψ k v b| ≤ M_sk)
    {S_max : ℕ} (hL_le : ∀ k, L k ≤ S_max) (hR_le : ∀ k, R k ≤ S_max)
    {σ_min : ℝ} (hσ_pos : 0 < σ_min)
    (h_rk : ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → r k = (prefixUnfolding pStar k.1).rank)
    (h_bond_rk : ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → (ttSketchPopBond pStar Φ Ψ k).rank = r k)
    (h_sigma : ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n →
      σ_min ≤ (ttSketchPopBond pStar Φ Ψ k).singularValue (r k - 1))
    {samples : Fin B → Ω → (Fin n → Fin 2)}
    (hmeas : ∀ i, Measurable (samples i)) (hindep : iIndepFun samples μ)
    (hlaw : ∀ i x, μ.real (samples i ⁻¹' {x}) = pStar x)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hB_bound : (B : ℝ) ≥ ttSketchSampleConst M_sk S_max σ_min *
      (((n : ℝ) ^ 2 + ε * n) / ε ^ 2) *
      Real.log (2 * (ttSketchMomentCount n (fun _ ↦ 2) L R : ℝ) / δ)) :
    (∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → r k ≤ rmax ^ 2) ∧
      1 - δ ≤ μ.real {ω | ∀ x, |pStar x - (ttSketchEstimator r hrL Φ Ψ samples ω).eval x| < ε} :=
  ⟨fun k hk0 hkn ↦ (h_rk k hk0 hkn) ▸
      (rank_prefixUnfolding_le_sq_of_isBornMachineRepresentable hbm).2.2.2 k hk0 hkn,
   measureReal_ttSketchEstimator_sup_lt_ge_of_le_one r hrL hL0 hRn hn hbm.isProbDist
     hΦ0 hΨn hΦ_le hΨ_le hL_le hR_le hσ_pos h_rk h_bond_rk h_sigma hmeas hindep hlaw
     hε hε1 hδ hδ1 hB_bound⟩

/-- Unconditional-`ε > 0` extension of the Born-machine TTNS-Sketch sample complexity theorem
using `max (n^2 + n) ((n^2 + ε n) / ε^2)`. -/
theorem prop_ttns_sketch_sample_complexity_of_bornMachine_all_eps {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {n B rmax : ℕ} {L R : Fin (n + 1) → ℕ}
    (r : Fin (n + 1) → ℕ) [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (hrL : ∀ k : Fin (n + 1), r k ≤ L k) (hL0 : L 0 = 1) (hRn : R (Fin.last n) = 1) (hn : 1 ≤ n)
    {pStar : (Fin n → Fin 2) → ℝ} (hbm : IsBornMachineRepresentable n rmax pStar)
    {Φ : (k : Fin (n + 1)) → Matrix (Fin (L k)) (PrefixIdx (fun _ ↦ 2) k.1) ℝ}
    {Ψ : (k : Fin (n + 1)) → Matrix (SuffixIdx (fun _ ↦ 2) k.1) (Fin (R k)) ℝ}
    (hΦ0 : ∀ a u, Φ 0 a u = 1) (hΨn : ∀ v b, Ψ (Fin.last n) v b = 1)
    {M_sk : ℝ} (hΦ_le : ∀ k a u, |Φ k a u| ≤ M_sk) (hΨ_le : ∀ k v b, |Ψ k v b| ≤ M_sk)
    {S_max : ℕ} (hL_le : ∀ k, L k ≤ S_max) (hR_le : ∀ k, R k ≤ S_max)
    {σ_min : ℝ} (hσ_pos : 0 < σ_min)
    (h_rk : ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → r k = (prefixUnfolding pStar k.1).rank)
    (h_bond_rk : ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → (ttSketchPopBond pStar Φ Ψ k).rank = r k)
    (h_sigma : ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n →
      σ_min ≤ (ttSketchPopBond pStar Φ Ψ k).singularValue (r k - 1))
    {samples : Fin B → Ω → (Fin n → Fin 2)}
    (hmeas : ∀ i, Measurable (samples i)) (hindep : iIndepFun samples μ)
    (hlaw : ∀ i x, μ.real (samples i ⁻¹' {x}) = pStar x)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hB_bound : (B : ℝ) ≥ ttSketchSampleConst M_sk S_max σ_min *
      max ((n : ℝ) ^ 2 + n) (((n : ℝ) ^ 2 + ε * n) / ε ^ 2) *
      Real.log (2 * (ttSketchMomentCount n (fun _ ↦ 2) L R : ℝ) / δ)) :
    (∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → r k ≤ rmax ^ 2) ∧
      1 - δ ≤ μ.real {ω | ∀ x, |pStar x - (ttSketchEstimator r hrL Φ Ψ samples ω).eval x| < ε} :=
  ⟨fun k hk0 hkn ↦ (h_rk k hk0 hkn) ▸
      (rank_prefixUnfolding_le_sq_of_isBornMachineRepresentable hbm).2.2.2 k hk0 hkn,
   measureReal_ttSketchEstimator_sup_lt_ge r hrL hL0 hRn hn hbm.isProbDist
     hΦ0 hΨn hΦ_le hΨ_le hL_le hR_le hσ_pos h_rk h_bond_rk h_sigma hmeas hindep hlaw
     hε hδ hδ1 hB_bound⟩

private lemma exists_min_interior_sv {n : ℕ} {L R r : Fin (n + 1) → ℕ}
    {pStar : (Fin n → Fin 2) → ℝ}
    {Φ : (k : Fin (n + 1)) → Matrix (Fin (L k)) (PrefixIdx (fun _ ↦ 2) k.1) ℝ}
    {Ψ : (k : Fin (n + 1)) → Matrix (SuffixIdx (fun _ ↦ 2) k.1) (Fin (R k)) ℝ}
    (hpos : ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n →
      0 < (ttSketchPopBond pStar Φ Ψ k).singularValue (r k - 1)) :
    ∃ σ_min : ℝ, 0 < σ_min ∧ ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n →
      σ_min ≤ (ttSketchPopBond pStar Φ Ψ k).singularValue (r k - 1) := by
  let s : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ 0 < k.1 ∧ k.1 < n
  by_cases hs : s.Nonempty
  · refine ⟨s.inf' hs fun k ↦ (ttSketchPopBond pStar Φ Ψ k).singularValue (r k - 1), ?_,
      fun k hk0 hkn ↦ Finset.inf'_le
        (fun k ↦ (ttSketchPopBond pStar Φ Ψ k).singularValue (r k - 1))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0, hkn⟩)⟩
    rw [Finset.lt_inf'_iff]; intro k hk; obtain ⟨hk0, hkn⟩ := (Finset.mem_filter.mp hk).2
    exact hpos k hk0 hkn
  · exact ⟨1, zero_lt_one, fun k hk0 hkn ↦
      False.elim (hs ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0, hkn⟩⟩)⟩

/-- **Proposition 2 (`\label{prop: informal sample complexity TTNS-Sketch}`, Constructive
Existence Form for Born Machines)**: for EVERY `1 ≤ n` and EVERY Born machine distribution
`pStar` of maximal internal bond dimension `rmax`, there exist `{0, 1}`-valued sketches `Φ, Ψ`
(`M_sk = 1`), bond ranks `r k = (prefixUnfolding pStar k).rank ≤ max 1 (rmax^2)`, moment count
`N_mom ≤ (3 n + 1) (max 1 (rmax^2))^2`, and `σ_min > 0` such that across ANY sample space
`(Ω, μ)` with i.i.d. draws from `pStar` and ANY `0 < ε ≤ 1`, `0 < δ ≤ 1`,
`B ≥ ttSketchSampleConst 1 (max 1 (rmax^2)) σ_min * ((n^2 + ε n)/ε^2) * log (2 N_mom / δ)`
samples suffice for `‖pStar - p_TS‖_∞ < ε` with probability at least `1 - δ`. -/
theorem exists_ttns_sketch_sample_complexity_of_bornMachine {n rmax : ℕ} (hn : 1 ≤ n)
    {pStar : (Fin n → Fin 2) → ℝ} (hbm : IsBornMachineRepresentable n rmax pStar) :
    let r : Fin (n + 1) → ℕ := fun k ↦ (prefixUnfolding pStar k.1).rank
    ∃ (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last n)))
      (Φ : (k : Fin (n + 1)) → Matrix (Fin (r k)) (PrefixIdx (fun _ ↦ 2) k.1) ℝ)
      (Ψ : (k : Fin (n + 1)) → Matrix (SuffixIdx (fun _ ↦ 2) k.1) (Fin (r k)) ℝ)
      (σ_min : ℝ),
      0 < σ_min ∧
      (∀ k, r k ≤ max 1 (rmax ^ 2)) ∧
      ttSketchMomentCount n (fun _ ↦ 2) r r ≤ (3 * n + 1) * (max 1 (rmax ^ 2)) ^ 2 ∧
      (∀ a u, Φ 0 a u = 1) ∧ (∀ v b, Ψ (Fin.last n) v b = 1) ∧
      (∀ k a u, |Φ k a u| ≤ 1) ∧ (∀ k v b, |Ψ k v b| ≤ 1) ∧
      (ttSketchFromMoments r (fun _ ↦ le_rfl)
        (ttSketchPopBond pStar Φ Ψ) (ttSketchPopCoreSlice pStar Φ Ψ)).eval = pStar ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℕ}
        {samples : Fin B → Ω → (Fin n → Fin 2)}
        (_ : ∀ i, Measurable (samples i)) (_ : iIndepFun samples μ)
        (_ : ∀ i x, μ.real (samples i ⁻¹' {x}) = pStar x)
        {ε δ : ℝ} (_ : 0 < ε) (_ : ε ≤ 1) (_ : 0 < δ) (_ : δ ≤ 1)
        (_ : (B : ℝ) ≥ ttSketchSampleConst 1 (max 1 (rmax ^ 2)) σ_min *
          (((n : ℝ) ^ 2 + ε * n) / ε ^ 2) *
          Real.log (2 * (ttSketchMomentCount n (fun _ ↦ 2) r r : ℝ) / δ)),
        1 - δ ≤ μ.real {ω | ∀ x,
          |pStar x - (ttSketchEstimator r (fun _ ↦ le_rfl) Φ Ψ samples ω).eval x| < ε} := by
  intro r
  obtain ⟨hne, hr0_eq, hrn_eq, hr_int⟩ :=
    rank_prefixUnfolding_le_sq_of_isBornMachineRepresentable hbm
  have hr0_ne : NeZero (r 0) :=
    ⟨by dsimp only [r]; rw [Fin.val_zero, hr0_eq]; exact Nat.one_ne_zero⟩
  have hrn_ne : NeZero (r (Fin.last n)) :=
    ⟨by dsimp only [r]; rw [Fin.val_last, hrn_eq]; exact Nat.one_ne_zero⟩
  have hr_le : ∀ k, r k ≤ max 1 (rmax ^ 2) := fun k ↦ by
    by_cases hk0 : k.1 = 0
    · rw [show k = 0 from Fin.ext hk0]; dsimp only [r]; rw [Fin.val_zero, hr0_eq]
      exact le_max_left _ _
    · by_cases hkn : k.1 = n
      · rw [show k = Fin.last n from Fin.ext hkn]; dsimp only [r]; rw [Fin.val_last, hrn_eq]
        exact le_max_left _ _
      · exact (hr_int k (Nat.pos_of_ne_zero hk0)
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) hkn)).trans (le_max_right _ _)
  obtain ⟨Φ, Ψ, hΦ01, hΨ01, hΦ0, hΨn, hint⟩ := exists_indicator_ttSketch_of_ne_zero hne
  obtain ⟨σ_min, hσ_pos, h_sigma⟩ :=
    exists_min_interior_sv fun k hk0 hkn ↦ (hint k hk0 hkn).2.2
  have hΦ_le : ∀ k a u, |Φ k a u| ≤ 1 := fun k a u ↦ by
    rcases hΦ01 k a u with h | h <;> simp [h]
  have hΨ_le : ∀ k v b, |Ψ k v b| ≤ 1 := fun k v b ↦ by
    rcases hΨ01 k v b with h | h <;> simp [h]
  refine ⟨hr0_ne, hrn_ne, Φ, Ψ, σ_min, hσ_pos, hr_le, ttSketchMomentCount_le_of_rank_le hr_le,
    hΦ0, hΨn, hΦ_le, hΨ_le, ?_, ?_⟩
  · exact ttSketchFromMoments_pop_eval_eq r (fun _ ↦ le_rfl) hr0_eq hrn_eq hn pStar Φ Ψ hΦ0 hΨn
      (fun _ _ _ ↦ rfl) (fun k hk0 hkn ↦ (hint k hk0 hkn).2.1)
  · intro Ω _ μ B samples hmeas hindep hlaw ε δ hε hε1 hδ hδ1 hB
    exact (prop_ttns_sketch_sample_complexity_of_isBornMachineRepresentable r (fun _ ↦ le_rfl)
      hr0_eq hrn_eq hn hbm hΦ0 hΨn hΦ_le hΨ_le hr_le hr_le hσ_pos (fun _ _ _ ↦ rfl)
      (fun k hk0 hkn ↦ (hint k hk0 hkn).2.1) h_sigma hmeas hindep hlaw
      hε hε1 hδ hδ1 hB).2

/-- **Proposition 2, Locally Purified State (LPS) Case (`Appendix E, line 691`)**: for any
`1 ≤ n` and any normalized LPS distribution `pStar` of maximal internal bond dimension `rmax`,
the interior unfolding ranks satisfy `r k ≤ 2 * rmax^2` and any admissible bounded full-rank
sketches achieve `‖pStar - p_TS‖_∞ < ε` with probability at least `1 - δ` for
`B ≥ ttSketchSampleConst M_sk S_max σ_min * ((n^2 + ε n)/ε^2) * log (2 N_mom / δ)`. -/
theorem prop_ttns_sketch_sample_complexity_of_lps {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n B rmax : ℕ} {L R : Fin (n + 1) → ℕ}
    (r : Fin (n + 1) → ℕ) [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (hrL : ∀ k : Fin (n + 1), r k ≤ L k) (hL0 : L 0 = 1) (hRn : R (Fin.last n) = 1) (hn : 1 ≤ n)
    {pStar : (Fin n → Fin 2) → ℝ} (hlps : IsLPSRepresentable pStar rmax)
    {Φ : (k : Fin (n + 1)) → Matrix (Fin (L k)) (PrefixIdx (fun _ ↦ 2) k.1) ℝ}
    {Ψ : (k : Fin (n + 1)) → Matrix (SuffixIdx (fun _ ↦ 2) k.1) (Fin (R k)) ℝ}
    (hΦ0 : ∀ a u, Φ 0 a u = 1) (hΨn : ∀ v b, Ψ (Fin.last n) v b = 1)
    {M_sk : ℝ} (hΦ_le : ∀ k a u, |Φ k a u| ≤ M_sk) (hΨ_le : ∀ k v b, |Ψ k v b| ≤ M_sk)
    {S_max : ℕ} (hL_le : ∀ k, L k ≤ S_max) (hR_le : ∀ k, R k ≤ S_max)
    {σ_min : ℝ} (hσ_pos : 0 < σ_min)
    (h_rk : ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → r k = (prefixUnfolding pStar k.1).rank)
    (h_bond_rk : ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → (ttSketchPopBond pStar Φ Ψ k).rank = r k)
    (h_sigma : ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n →
      σ_min ≤ (ttSketchPopBond pStar Φ Ψ k).singularValue (r k - 1))
    {samples : Fin B → Ω → (Fin n → Fin 2)}
    (hmeas : ∀ i, Measurable (samples i)) (hindep : iIndepFun samples μ)
    (hlaw : ∀ i x, μ.real (samples i ⁻¹' {x}) = pStar x)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hB_bound : (B : ℝ) ≥ ttSketchSampleConst M_sk S_max σ_min *
      (((n : ℝ) ^ 2 + ε * n) / ε ^ 2) *
      Real.log (2 * (ttSketchMomentCount n (fun _ ↦ 2) L R : ℝ) / δ)) :
    (∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → r k ≤ 2 * rmax ^ 2) ∧
      1 - δ ≤ μ.real {ω | ∀ x, |pStar x - (ttSketchEstimator r hrL Φ Ψ samples ω).eval x| < ε} :=
  ⟨fun k hk0 hkn ↦ (h_rk k hk0 hkn) ▸
      (rank_prefixUnfolding_le_two_mul_sq_of_isLPSRepresentable hn hlps).2.2.2 k hk0 hkn,
   measureReal_ttSketchEstimator_sup_lt_ge_of_le_one r hrL hL0 hRn hn hlps.isProbDist
     hΦ0 hΨn hΦ_le hΨ_le hL_le hR_le hσ_pos h_rk h_bond_rk h_sigma hmeas hindep hlaw
     hε hε1 hδ hδ1 hB_bound⟩

/-- **Constructive Existence Form for Locally Purified States (`Appendix E, line 691`)**: for
any `1 ≤ n` and any normalized LPS distribution `pStar` of internal bond dimension `≤ rmax`,
there exist `{0, 1}`-valued sketches of bond dimension `≤ max 1 (2 * rmax^2)` and polynomial
moment count achieving `‖pStar - p_TS‖_∞ < ε` with probability at least `1 - δ` under
`B ≥ ttSketchSampleConst 1 (max 1 (2 * rmax^2)) σ_min * ((n^2 + ε n)/ε^2) * log (2 N_mom / δ)`. -/
theorem exists_ttns_sketch_sample_complexity_of_lps {n rmax : ℕ} (hn : 1 ≤ n)
    {pStar : (Fin n → Fin 2) → ℝ} (hlps : IsLPSRepresentable pStar rmax) :
    let r : Fin (n + 1) → ℕ := fun k ↦ (prefixUnfolding pStar k.1).rank
    ∃ (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last n)))
      (Φ : (k : Fin (n + 1)) → Matrix (Fin (r k)) (PrefixIdx (fun _ ↦ 2) k.1) ℝ)
      (Ψ : (k : Fin (n + 1)) → Matrix (SuffixIdx (fun _ ↦ 2) k.1) (Fin (r k)) ℝ)
      (σ_min : ℝ),
      0 < σ_min ∧
      (∀ k, r k ≤ max 1 (2 * rmax ^ 2)) ∧
      ttSketchMomentCount n (fun _ ↦ 2) r r ≤ (3 * n + 1) * (max 1 (2 * rmax ^ 2)) ^ 2 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℕ}
        {samples : Fin B → Ω → (Fin n → Fin 2)}
        (_ : ∀ i, Measurable (samples i)) (_ : iIndepFun samples μ)
        (_ : ∀ i x, μ.real (samples i ⁻¹' {x}) = pStar x)
        {ε δ : ℝ} (_ : 0 < ε) (_ : ε ≤ 1) (_ : 0 < δ) (_ : δ ≤ 1)
        (_ : (B : ℝ) ≥ ttSketchSampleConst 1 (max 1 (2 * rmax ^ 2)) σ_min *
          (((n : ℝ) ^ 2 + ε * n) / ε ^ 2) *
          Real.log (2 * (ttSketchMomentCount n (fun _ ↦ 2) r r : ℝ) / δ)),
        1 - δ ≤ μ.real {ω | ∀ x,
          |pStar x - (ttSketchEstimator r (fun _ ↦ le_rfl) Φ Ψ samples ω).eval x| < ε} := by
  intro r
  obtain ⟨hne, hr0_eq, hrn_eq, hr_int⟩ :=
    rank_prefixUnfolding_le_two_mul_sq_of_isLPSRepresentable hn hlps
  have hr0_ne : NeZero (r 0) :=
    ⟨by dsimp only [r]; rw [Fin.val_zero, hr0_eq]; exact Nat.one_ne_zero⟩
  have hrn_ne : NeZero (r (Fin.last n)) :=
    ⟨by dsimp only [r]; rw [Fin.val_last, hrn_eq]; exact Nat.one_ne_zero⟩
  have hr_le : ∀ k, r k ≤ max 1 (2 * rmax ^ 2) := fun k ↦ by
    by_cases hk0 : k.1 = 0
    · rw [show k = 0 from Fin.ext hk0]; dsimp only [r]; rw [Fin.val_zero, hr0_eq]
      exact le_max_left _ _
    · by_cases hkn : k.1 = n
      · rw [show k = Fin.last n from Fin.ext hkn]; dsimp only [r]; rw [Fin.val_last, hrn_eq]
        exact le_max_left _ _
      · exact (hr_int k (Nat.pos_of_ne_zero hk0)
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) hkn)).trans (le_max_right _ _)
  obtain ⟨Φ, Ψ, hΦ01, hΨ01, hΦ0, hΨn, hint⟩ := exists_indicator_ttSketch_of_ne_zero hne
  obtain ⟨σ_min, hσ_pos, h_sigma⟩ :=
    exists_min_interior_sv fun k hk0 hkn ↦ (hint k hk0 hkn).2.2
  have hΦ_le : ∀ k a u, |Φ k a u| ≤ 1 := fun k a u ↦ by
    rcases hΦ01 k a u with h | h <;> simp [h]
  have hΨ_le : ∀ k v b, |Ψ k v b| ≤ 1 := fun k v b ↦ by
    rcases hΨ01 k v b with h | h <;> simp [h]
  refine ⟨hr0_ne, hrn_ne, Φ, Ψ, σ_min, hσ_pos, hr_le, ttSketchMomentCount_le_of_rank_le hr_le, ?_⟩
  intro Ω _ μ B samples hmeas hindep hlaw ε δ hε hε1 hδ hδ1 hB
  exact (prop_ttns_sketch_sample_complexity_of_lps r (fun _ ↦ le_rfl) hr0_eq hrn_eq hn hlps
    hΦ0 hΨn hΦ_le hΨ_le hr_le hr_le hσ_pos (fun _ _ _ ↦ rfl)
    (fun k hk0 hkn ↦ (hint k hk0 hkn).2.1) h_sigma hmeas hindep hlaw hε hε1 hδ hδ1 hB).2

end SampleComplexity

/-! ### 3. Algorithm 3 Warm-Start Accuracy and Ising Non-Vacuity -/

section WarmStartAndNonVacuity

/-- Positive-part square-root truncation (`ttCrossTarget`) in Algorithm 3 preserves `ℓ_∞` density
approximation `|(ttCrossTarget pTS z)^2 - pStar z| < ε` and guarantees `√ε` uniform amplitude
accuracy against `√(pStar z)` whenever `pStar ≥ 0`. -/
theorem abs_ttCrossTarget_sq_sub_lt_of_sup_lt {n : ℕ} {pStar pTS : (Fin n → Fin 2) → ℝ}
    (hp : ∀ z, 0 ≤ pStar z) {ε : ℝ} (hsup : ∀ z, |pStar z - pTS z| < ε) (z : Fin n → Fin 2) :
    |(ttCrossTarget pTS z) ^ 2 - pStar z| < ε ∧
      |ttCrossTarget pTS z - Real.sqrt (pStar z)| < Real.sqrt ε := by
  have hmax : |max 0 (pTS z) - pStar z| ≤ |pTS z - pStar z| := by
    rcases le_or_gt 0 (pTS z) with h0 | h0
    · rw [max_eq_right h0]
    · rw [max_eq_left h0.le, zero_sub, abs_neg, abs_of_nonneg (hp z)]
      linarith [neg_abs_le (pTS z - pStar z)]
  have hsq : |(ttCrossTarget pTS z) ^ 2 - pStar z| < ε := by
    rw [sq_ttCrossTarget_eq_max]; exact hmax.trans_lt (by simpa only [abs_sub_comm] using hsup z)
  refine ⟨hsq, ?_⟩
  rw [← Real.sqrt_sq (ttCrossTarget_nonneg pTS z), sq_ttCrossTarget_eq_max]
  exact (Real.abs_sqrt_sub_sqrt_le (max 0 (pTS z)) (pStar z)).trans_lt
    (Real.sqrt_lt_sqrt (abs_nonneg _) (by simpa only [sq_ttCrossTarget_eq_max] using hsq))

/-- High-probability warm-start guarantee for Algorithm 3 (`\label{alg: TT-cross fitting}`): on
the sample-complexity event of Proposition 2, `ttCrossTarget` approximates `pStar` within `ε`
(density) and `√ε` (Born-machine amplitude) uniformly over `{0, 1}^n` with
probability `≥ 1 - δ`. -/
theorem measureReal_ttCrossTarget_sup_lt_ge_of_bornMachine {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n B rmax : ℕ} {L R : Fin (n + 1) → ℕ}
    (r : Fin (n + 1) → ℕ) [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (hrL : ∀ k : Fin (n + 1), r k ≤ L k) (hL0 : L 0 = 1) (hRn : R (Fin.last n) = 1) (hn : 1 ≤ n)
    {pStar : (Fin n → Fin 2) → ℝ} (hbm : IsBornMachineRepresentable n rmax pStar)
    {Φ : (k : Fin (n + 1)) → Matrix (Fin (L k)) (PrefixIdx (fun _ ↦ 2) k.1) ℝ}
    {Ψ : (k : Fin (n + 1)) → Matrix (SuffixIdx (fun _ ↦ 2) k.1) (Fin (R k)) ℝ}
    (hΦ0 : ∀ a u, Φ 0 a u = 1) (hΨn : ∀ v b, Ψ (Fin.last n) v b = 1)
    {M_sk : ℝ} (hΦ_le : ∀ k a u, |Φ k a u| ≤ M_sk) (hΨ_le : ∀ k v b, |Ψ k v b| ≤ M_sk)
    {S_max : ℕ} (hL_le : ∀ k, L k ≤ S_max) (hR_le : ∀ k, R k ≤ S_max)
    {σ_min : ℝ} (hσ_pos : 0 < σ_min)
    (h_rk : ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → r k = (prefixUnfolding pStar k.1).rank)
    (h_bond_rk : ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → (ttSketchPopBond pStar Φ Ψ k).rank = r k)
    (h_sigma : ∀ k : Fin (n + 1), 0 < k.1 → k.1 < n →
      σ_min ≤ (ttSketchPopBond pStar Φ Ψ k).singularValue (r k - 1))
    {samples : Fin B → Ω → (Fin n → Fin 2)}
    (hmeas : ∀ i, Measurable (samples i)) (hindep : iIndepFun samples μ)
    (hlaw : ∀ i x, μ.real (samples i ⁻¹' {x}) = pStar x)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hB_bound : (B : ℝ) ≥ ttSketchSampleConst M_sk S_max σ_min *
      (((n : ℝ) ^ 2 + ε * n) / ε ^ 2) *
      Real.log (2 * (ttSketchMomentCount n (fun _ ↦ 2) L R : ℝ) / δ)) :
    1 - δ ≤ μ.real {ω | ∀ z,
      |(ttCrossTarget (ttSketchEstimator r hrL Φ Ψ samples ω).eval z) ^ 2 - pStar z| < ε ∧
      |ttCrossTarget (ttSketchEstimator r hrL Φ Ψ samples ω).eval z - Real.sqrt (pStar z)| <
        Real.sqrt ε} := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  refine (prop_ttns_sketch_sample_complexity_of_isBornMachineRepresentable r hrL hL0 hRn hn hbm
    hΦ0 hΨn hΦ_le hΨ_le hL_le hR_le hσ_pos h_rk h_bond_rk h_sigma hmeas hindep hlaw
    hε hε1 hδ hδ1 hB_bound).2.trans (measureReal_mono fun ω hω z ↦ ?_)
  exact abs_ttCrossTarget_sq_sub_lt_of_sup_lt hbm.isProbDist.nonneg hω z

/-- **Joint Domain Non-Vacuity Witness**: the 3-site periodic 1D Ising distribution
`pStar = periodicIsingDist 3 1` satisfies every hypothesis of Proposition 2 simultaneously—it is a
Born machine of bond rank `≤ 4` (`Direct MPS` rank `≤ 16`), admits `{0, 1}`-bounded full-rank
sketches with strictly positive singular value margin `σ_min > 0` and exact recovery, and
yields an explicit i.i.d. product probability space `(Ω_B, μ_B)` on which the finite-sample `ℓ_∞`
recovery bound holds for all `0 < ε ≤ 1`, `0 < δ ≤ 1`. -/
theorem periodicIsingThreeOne_ttns_sketch_nonvacuous :
    let pStar := periodicIsingDist 3 1
    let r : Fin 4 → ℕ := fun k ↦ (prefixUnfolding pStar k.1).rank
    ∃ (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last 3)))
      (Φ : (k : Fin 4) → Matrix (Fin (r k)) (PrefixIdx (fun _ ↦ 2) k.1) ℝ)
      (Ψ : (k : Fin 4) → Matrix (SuffixIdx (fun _ ↦ 2) k.1) (Fin (r k)) ℝ)
      (σ_min : ℝ),
      0 < σ_min ∧ (∀ k, r k ≤ 16) ∧ 0 < ttSketchSampleConst 1 16 σ_min ∧
      (ttSketchFromMoments r (fun _ ↦ le_rfl)
        (ttSketchPopBond pStar Φ Ψ) (ttSketchPopCoreSlice pStar Φ Ψ)).eval = pStar ∧
      ∀ {B : ℕ} {ε δ : ℝ}, 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
        (B : ℝ) ≥ ttSketchSampleConst 1 16 σ_min * ((9 + 3 * ε) / ε ^ 2) *
          Real.log (2 * (ttSketchMomentCount 3 (fun _ ↦ 2) r r : ℝ) / δ) →
        let ν := (isProbDist_periodicIsingDist 3 1).toPMF.toMeasure
        let μB : Measure (Fin B → Fin 3 → Fin 2) := Measure.pi fun _ ↦ ν
        1 - δ ≤ μB.real {ω | ∀ x,
          |pStar x - (ttSketchEstimator r (fun _ ↦ le_rfl) Φ Ψ (fun i ω ↦ ω i) ω).eval x| <
            ε} := by
  intro pStar r
  have hbm : IsBornMachineRepresentable 3 4 pStar :=
    isBornMachineRepresentable_periodicIsingDist 3 1
  obtain ⟨hr0, hr3, Φ, Ψ, σ_min, hσ_pos, hr_le, _, _, _, _, _, heval, hprob⟩ :=
    exists_ttns_sketch_sample_complexity_of_bornMachine (by decide : 1 ≤ 3) hbm
  have hr16 : ∀ k, r k ≤ 16 := fun k ↦ by simpa using hr_le k
  refine ⟨hr0, hr3, Φ, Ψ, σ_min, hσ_pos, hr16, ttSketchSampleConst_pos 1 16 hσ_pos, heval, ?_⟩
  intro B ε δ hε hε1 hδ hδ1 hB
  let ν := (isProbDist_periodicIsingDist 3 1).toPMF.toMeasure
  let μB : Measure (Fin B → Fin 3 → Fin 2) := Measure.pi fun _ ↦ ν
  have hindep : iIndepFun (fun (i : Fin B) (ω : Fin B → Fin 3 → Fin 2) ↦ ω i) μB :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw : ∀ (i : Fin B) (x : Fin 3 → Fin 2),
      μB.real ((fun ω : Fin B → Fin 3 → Fin 2 ↦ ω i) ⁻¹' {x}) = pStar x := fun i x ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin B ↦ ν) i
    rw [measureReal_def, hmp.measure_preimage (MeasurableSet.singleton x).nullMeasurableSet,
      PMF.toMeasure_apply_singleton _ x (MeasurableSet.singleton x),
      (isProbDist_periodicIsingDist 3 1).toPMF_apply x,
      ENNReal.toReal_ofReal (periodicIsingDist_pos 3 1 x).le]
  exact hprob (fun i ↦ measurable_pi_apply i) hindep hlaw hε hε1 hδ hδ1
    (by
      have hmax : max 1 (4 ^ 2) = 16 := by decide
      have h9 : (((3 : ℕ) : ℝ) ^ 2 + ε * ((3 : ℕ) : ℝ)) = 9 + 3 * ε := by norm_num; ring
      rwa [hmax, h9])

end WarmStartAndNonVacuity

end Papers.arxiv_2505_06419
