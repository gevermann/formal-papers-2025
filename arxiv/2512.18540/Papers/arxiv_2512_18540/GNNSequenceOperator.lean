module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cao, Luca Furieri, "Distributed
   Control of Network Systems in the Space of Stabilizing Graph Neural Network Policies",
   arXiv:2512.18540 (v2), https://arxiv.org/abs/2512.18540. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2512_18540.SequenceOperators
public import Papers.arxiv_2512_18540.GNNPerturbation

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix `L^p` Bridge and Pointwise-in-Time GNN Sequence Operator

Formalizes the isometric bridge `MatLp p m n` between real matrices `Matrix m n ℝ` with
element-wise $p$-norm and `PiLp (ENNReal.ofReal p)`, the isometric flattening operator
`flattenMatSeq`, and the causal pointwise-in-time $L$-layer Graph Neural Network sequence operator
`gnnSeqOp` with its $\mathcal{L}_p$-gain and perturbation bounds from `arXiv:2512.18540v2`
(Sections 2.3 and 3.1–3.2).

## Main declarations

- **Matrix `L^p` bridge and flattening**: `MatLp`, `matToLp`, `matToLp_def`, `matToLp_apply`,
  `lpToMat`, `lpToMat_def`, `lpToMat_apply`, `lpToMat_matToLp`, `matToLp_lpToMat`,
  `matPiLpEquiv`, `matPiLpEquiv_apply`, `matPiLpEquiv_symm_apply`, `piLp_norm_eq_sum_ofReal`,
  `norm_matToLp`, `elemNorm_lpToMat`, `flattenMatEquiv`, `flattenMatSeq`, `flattenMatSeq_def`,
  `flattenMatSeq_apply`, `isCausal_flattenMatSeq`, `hasIncrementalLpGain_flattenMatSeq`,
  `hasLpGain_flattenMatSeq`.
- **Sequence `L^p` domination helpers**: `memℓp_and_lpNorm_le_of_pointwise`,
  `memℓp_and_lpNorm_le_of_dom`, `lpNorm_add_const_smul_le`.
- **GNN sequence operator**: `gnnSeqOp`, `gnnSeqOp_def`, `gnnSeqOp_apply`, `isCausal_gnnSeqOp`,
  `norm_gnnSeqOp_sub_le`, `gnnSeqOp_sub_lpNorm_le`, `gnnSeqOp_lpNorm_le`, `hasLpGain_gnnSeqOp`.

## Source correspondence

- `arXiv:2512.18540v2`, Section 2.3 (*The Benefits of GNNs for Distributed Control*), Section 3.1
  (*Separating Magnitude and Direction*, eq. (16)), and Section 3.2 (*Lemma 1*): `MatLp`,
  `flattenMatSeq`, `gnnSeqOp`, `gnnSeqOp_sub_lpNorm_le`, `gnnSeqOp_lpNorm_le`,
  `hasLpGain_gnnSeqOp`.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2512_18540

section MatLpBridge

/-- Real `m × n` matrices equipped with the entrywise `L^p` norm via `PiLp`. -/
abbrev MatLp (p : ℝ) (m n : Type*) : Type _ :=
  PiLp (ENNReal.ofReal p) (fun _ : m × n ↦ ℝ)

/-- Embed a real `m × n` matrix into `MatLp p m n`. -/
def matToLp (p : ℝ) {m n : Type*} (A : Matrix m n ℝ) : MatLp p m n :=
  WithLp.toLp (ENNReal.ofReal p) (fun ij : m × n ↦ A ij.1 ij.2)

/-- Definitional equation for `matToLp`. -/
theorem matToLp_def (p : ℝ) {m n : Type*} (A : Matrix m n ℝ) :
    matToLp p A = WithLp.toLp (ENNReal.ofReal p) (fun ij : m × n ↦ A ij.1 ij.2) := rfl

/-- Entrywise evaluation of `matToLp`. -/
@[simp, grind =]
lemma matToLp_apply (p : ℝ) {m n : Type*} (A : Matrix m n ℝ) (ij : m × n) :
    matToLp p A ij = A ij.1 ij.2 := rfl

/-- Extract a real `m × n` matrix from an element of `MatLp p m n`. -/
def lpToMat (p : ℝ) {m n : Type*} (v : MatLp p m n) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ v (i, j)

/-- Definitional equation for `lpToMat`. -/
theorem lpToMat_def (p : ℝ) {m n : Type*} (v : MatLp p m n) :
    lpToMat p v = Matrix.of fun i j ↦ v (i, j) := rfl

/-- Entrywise evaluation of `lpToMat`. -/
@[simp, grind =]
lemma lpToMat_apply (p : ℝ) {m n : Type*} (v : MatLp p m n) (i : m) (j : n) :
    lpToMat p v i j = v (i, j) := rfl

/-- Left-inverse identity `lpToMat p (matToLp p A) = A`. -/
@[simp]
theorem lpToMat_matToLp (p : ℝ) {m n : Type*} (A : Matrix m n ℝ) :
    lpToMat p (matToLp p A) = A := rfl

/-- Right-inverse identity `matToLp p (lpToMat p v) = v`. -/
@[simp]
theorem matToLp_lpToMat (p : ℝ) {m n : Type*} (v : MatLp p m n) :
    matToLp p (lpToMat p v) = v := rfl

/-- Canonical `ℝ`-linear equivalence between `Matrix m n ℝ` and `MatLp p m n`. -/
def matPiLpEquiv (p : ℝ) (m n : Type*) : Matrix m n ℝ ≃ₗ[ℝ] MatLp p m n where
  toFun := matToLp p
  invFun := lpToMat p
  left_inv := lpToMat_matToLp p
  right_inv := matToLp_lpToMat p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward application of `matPiLpEquiv`. -/
@[simp]
theorem matPiLpEquiv_apply (p : ℝ) (m n : Type*) (A : Matrix m n ℝ) :
    matPiLpEquiv p m n A = matToLp p A := rfl

/-- Inverse application of `matPiLpEquiv`. -/
@[simp]
theorem matPiLpEquiv_symm_apply (p : ℝ) (m n : Type*) (v : MatLp p m n) :
    (matPiLpEquiv p m n).symm v = lpToMat p v := rfl

/-- Finite-sum norm formula on `PiLp (ENNReal.ofReal p)` for `0 < p`. -/
theorem piLp_norm_eq_sum_ofReal {p : ℝ} (hp : 0 < p) {ι : Type*} [Fintype ι]
    (f : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ)) :
    ‖f‖ = (∑ i, ‖f i‖ ^ p) ^ (1 / p) := by
  have hpos : 0 < (ENNReal.ofReal p).toReal :=
    ENNReal.toReal_pos (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [PiLp.norm_eq_sum hpos, ENNReal.toReal_ofReal hp.le]

/-- For `1 ≤ p`, the `MatLp p m n` norm of `matToLp p A` equals `elemNorm p A`. -/
theorem norm_matToLp {m n : Type*} [Fintype m] [Fintype n]
    {p : ℝ} (hp : 1 ≤ p) (A : Matrix m n ℝ) :
    ‖matToLp p A‖ = elemNorm p A := by
  rw [piLp_norm_eq_sum_ofReal (zero_lt_one.trans_le hp), elemNorm_def]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [matToLp_apply, Real.norm_eq_abs]

/-- For `1 ≤ p`, `elemNorm p (lpToMat p v)` equals the `MatLp p m n` norm `‖v‖`. -/
theorem elemNorm_lpToMat {m n : Type*} [Fintype m] [Fintype n]
    {p : ℝ} (hp : 1 ≤ p) (v : MatLp p m n) :
    elemNorm p (lpToMat p v) = ‖v‖ := by
  rw [← norm_matToLp hp (lpToMat p v), matToLp_lpToMat]

/-- Index equivalence flattening `V × Fin m` into `Fin d` when `Fintype.card V * m = d`. -/
noncomputable def flattenMatEquiv (V : Type*) [Fintype V] {m d : ℕ}
    (hdim : Fintype.card V * m = d) : (V × Fin m) ≃ Fin d :=
  ((Fintype.equivFin V).prodCongr (Equiv.refl (Fin m))).trans
    (finProdFinEquiv.trans (finCongr hdim))

/-- Pointwise isometric flattening operator from `ℕ → MatLp p V (Fin m)` to
`ℕ → PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)`. -/
noncomputable def flattenMatSeq (p : ℝ) (V : Type*) [Fintype V] {m d : ℕ}
    (hdim : Fintype.card V * m = d) (Z : ℕ → MatLp p V (Fin m)) (t : ℕ) :
    PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal p) fun k ↦ (Z t) ((flattenMatEquiv V hdim).symm k)

/-- Definitional equation for `flattenMatSeq`. -/
theorem flattenMatSeq_def (p : ℝ) (V : Type*) [Fintype V] {m d : ℕ}
    (hdim : Fintype.card V * m = d) (Z : ℕ → MatLp p V (Fin m)) :
    flattenMatSeq p V hdim Z =
      fun t ↦ WithLp.toLp (ENNReal.ofReal p) fun k ↦ (Z t) ((flattenMatEquiv V hdim).symm k) :=
  rfl

/-- Coordinatewise evaluation of `flattenMatSeq`. -/
@[simp, grind =]
lemma flattenMatSeq_apply (p : ℝ) (V : Type*) [Fintype V] {m d : ℕ}
    (hdim : Fintype.card V * m = d) (Z : ℕ → MatLp p V (Fin m)) (t : ℕ) (k : Fin d) :
    flattenMatSeq p V hdim Z t k = (Z t) ((flattenMatEquiv V hdim).symm k) := rfl

/-- `flattenMatSeq` is causal. -/
theorem isCausal_flattenMatSeq (p : ℝ) (V : Type*) [Fintype V] {m d : ℕ}
    (hdim : Fintype.card V * m = d) :
    IsCausal (flattenMatSeq p V hdim) := by
  rw [isCausal_iff]
  intro Z₁ Z₂ t hZ
  ext k
  simp only [flattenMatSeq_apply, hZ t le_rfl]

private lemma norm_flattenMatSeq_eq {p : ℝ} (hp1 : 1 ≤ p) (V : Type*) [Fintype V] {m d : ℕ}
    (hdim : Fintype.card V * m = d) (Z : ℕ → MatLp p V (Fin m)) (t : ℕ) :
    ‖flattenMatSeq p V hdim Z t‖ = ‖Z t‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  rw [piLp_norm_eq_sum_ofReal hp_pos, piLp_norm_eq_sum_ofReal hp_pos]
  congr 1
  exact Fintype.sum_equiv (flattenMatEquiv V hdim).symm _ _ fun _ ↦ rfl

/-- `flattenMatSeq` has incremental `L^p`-gain `1` for `1 ≤ p`. -/
theorem hasIncrementalLpGain_flattenMatSeq (p : ℝ) [hpFact : Fact (1 ≤ ENNReal.ofReal p)]
    (V : Type*) [Fintype V] {m d : ℕ} (hdim : Fintype.card V * m = d) :
    HasIncrementalLpGain p (flattenMatSeq p V hdim) 1 := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hpFact.out
  rw [hasIncrementalLpGain_iff]
  refine ⟨isCausal_flattenMatSeq p V hdim, zero_le_one, fun Z₁ Z₂ hZ₁ hZ₂ ↦ ?_⟩
  have hsub : ∀ t, flattenMatSeq p V hdim Z₁ t - flattenMatSeq p V hdim Z₂ t =
      flattenMatSeq p V hdim (fun s ↦ Z₁ s - Z₂ s) t := fun t ↦ by ext k; rfl
  have hnorm : ∀ t, ‖flattenMatSeq p V hdim Z₁ t - flattenMatSeq p V hdim Z₂ t‖ =
      ‖Z₁ t - Z₂ t‖ := fun t ↦ by rw [hsub t, norm_flattenMatSeq_eq hp1 V hdim]
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hsum : Summable (fun t : ℕ ↦ ‖Z₁ t - Z₂ t‖ ^ p) :=
    (memℓp_iff_summable_rpow hp_pos (fun t ↦ Z₁ t - Z₂ t)).mp (hZ₁.sub hZ₂)
  have hmem : Memℓp (fun t ↦ flattenMatSeq p V hdim Z₁ t - flattenMatSeq p V hdim Z₂ t)
      (ENNReal.ofReal p) :=
    (memℓp_iff_summable_rpow hp_pos _).mpr (by simpa only [hnorm] using hsum)
  refine ⟨hmem, ?_⟩
  rw [one_mul, lpNorm_def, lpNorm_def]
  simp only [hnorm, le_rfl]

/-- `flattenMatSeq` has `L^p`-gain `1` for `1 ≤ p`. -/
theorem hasLpGain_flattenMatSeq (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (V : Type*) [Fintype V] {m d : ℕ} (hdim : Fintype.card V * m = d) :
    HasLpGain p (flattenMatSeq p V hdim) 1 :=
  (hasIncrementalLpGain_flattenMatSeq p V hdim).hasLpGain_of_map_zero
    (funext fun t ↦ by ext k; simp only [flattenMatSeq_apply, Pi.zero_apply, PiLp.zero_apply])

/-- Pointwise-in-time `L`-layer GNN operator mapping sequences in `MatLp p V (Fin (F 0))`
to sequences in `MatLp p V (Fin (F (Fin.last L)))`. -/
def gnnSeqOp {V : Type*} [Fintype V] {p : ℝ} (σ : ℝ → ℝ) (S : Matrix V V ℝ)
    {L : ℕ} {F : Fin (L + 1) → ℕ} (θ : GNNParams L F)
    (W : ℕ → MatLp p V (Fin (F 0))) (t : ℕ) :
    MatLp p V (Fin (F (Fin.last L))) :=
  matToLp p (gnnForward σ S θ (lpToMat p (W t)))

/-- Definitional equation for `gnnSeqOp`. -/
theorem gnnSeqOp_def {V : Type*} [Fintype V] {p : ℝ} (σ : ℝ → ℝ) (S : Matrix V V ℝ)
    {L : ℕ} {F : Fin (L + 1) → ℕ} (θ : GNNParams L F)
    (W : ℕ → MatLp p V (Fin (F 0))) :
    gnnSeqOp σ S θ W = fun t ↦ matToLp p (gnnForward σ S θ (lpToMat p (W t))) := rfl

/-- Pointwise evaluation of `gnnSeqOp`. -/
@[simp, grind =]
lemma gnnSeqOp_apply {V : Type*} [Fintype V] {p : ℝ} (σ : ℝ → ℝ) (S : Matrix V V ℝ)
    {L : ℕ} {F : Fin (L + 1) → ℕ} (θ : GNNParams L F)
    (W : ℕ → MatLp p V (Fin (F 0))) (t : ℕ) :
    gnnSeqOp σ S θ W t = matToLp p (gnnForward σ S θ (lpToMat p (W t))) := rfl

/-- `gnnSeqOp σ S θ` is a causal sequence operator. -/
theorem isCausal_gnnSeqOp {V : Type*} [Fintype V] {p : ℝ} (σ : ℝ → ℝ) (S : Matrix V V ℝ)
    {L : ℕ} {F : Fin (L + 1) → ℕ} (θ : GNNParams L F) :
    IsCausal (gnnSeqOp (p := p) σ S θ) := by
  rw [isCausal_iff]
  intro W₁ W₂ t hW
  simp only [gnnSeqOp_apply, hW t le_rfl]

/-- Pointwise norm domination `‖y t‖ ≤ C * ‖x t‖` preserves `Memℓp` and scales `lpNorm` by `C`. -/
theorem memℓp_and_lpNorm_le_of_pointwise {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {p : ℝ} (hp : 0 < p) {C : ℝ} (hC : 0 ≤ C) {x : ℕ → E} (y : ℕ → F)
    (hx : Memℓp x (ENNReal.ofReal p)) (hle : ∀ t, ‖y t‖ ≤ C * ‖x t‖) :
    Memℓp y (ENNReal.ofReal p) ∧ lpNorm p y ≤ C * lpNorm p x := by
  have hxSum : Summable (fun t : ℕ ↦ ‖x t‖ ^ p) := (memℓp_iff_summable_rpow hp x).mp hx
  have hCxSum : Summable (fun t : ℕ ↦ C ^ p * ‖x t‖ ^ p) := hxSum.mul_left (C ^ p)
  have hpow_pt : ∀ t, ‖y t‖ ^ p ≤ C ^ p * ‖x t‖ ^ p := fun t ↦
    (Real.rpow_le_rpow (norm_nonneg _) (hle t) hp.le).trans_eq (Real.mul_rpow hC (norm_nonneg _))
  have hySum : Summable (fun t : ℕ ↦ ‖y t‖ ^ p) :=
    hCxSum.of_nonneg_of_le (fun t ↦ Real.rpow_nonneg (norm_nonneg (y t)) p) hpow_pt
  refine ⟨(memℓp_iff_summable_rpow hp y).mpr hySum, ?_⟩
  have htsum : ∑' t : ℕ, ‖y t‖ ^ p ≤ C ^ p * ∑' t : ℕ, ‖x t‖ ^ p :=
    (hySum.tsum_le_tsum hpow_pt hCxSum).trans_eq (hxSum.tsum_mul_left (C ^ p))
  rw [lpNorm_def, lpNorm_def]
  calc
    (∑' t : ℕ, ‖y t‖ ^ p) ^ (1 / p) ≤ (C ^ p * ∑' t : ℕ, ‖x t‖ ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        htsum (one_div_nonneg.mpr hp.le)
    _ = (C ^ p) ^ (1 / p) * (∑' t : ℕ, ‖x t‖ ^ p) ^ (1 / p) :=
      Real.mul_rpow (Real.rpow_nonneg hC p)
        (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    _ = C * (∑' t : ℕ, ‖x t‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul hC, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Pointwise norm domination `‖y t‖ ≤ bd t` by an `ℓ_p` scalar sequence implies `y ∈ ℓ_p` and
`lpNorm p y ≤ lpNorm p bd`. -/
theorem memℓp_and_lpNorm_le_of_dom {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) (y : ℕ → E) {bd : ℕ → ℝ}
    (hbd : Memℓp bd (ENNReal.ofReal p)) (hpt : ∀ t, ‖y t‖ ≤ bd t) :
    Memℓp y (ENNReal.ofReal p) ∧ lpNorm p y ≤ lpNorm p bd := by
  have hsum_bd : Summable (fun t : ℕ ↦ ‖bd t‖ ^ p) := (memℓp_iff_summable_rpow hp bd).mp hbd
  have hpow : ∀ t, ‖y t‖ ^ p ≤ ‖bd t‖ ^ p := fun t ↦
    Real.rpow_le_rpow (norm_nonneg _) ((hpt t).trans (le_abs_self (bd t))) hp.le
  have hsum_y : Summable (fun t : ℕ ↦ ‖y t‖ ^ p) :=
    hsum_bd.of_nonneg_of_le (fun t ↦ Real.rpow_nonneg (norm_nonneg (y t)) p) hpow
  refine ⟨(memℓp_iff_summable_rpow hp y).mpr hsum_y, ?_⟩
  rw [lpNorm_def, lpNorm_def]
  exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (hsum_y.tsum_le_tsum hpow hsum_bd) (one_div_nonneg.mpr hp.le)

/-- Nonnegative linear combination bound `lpNorm p (c₁ * a + c₂ * b) ≤ c₁ * lpNorm p a +
c₂ * lpNorm p b` for `1 ≤ p`. -/
theorem lpNorm_add_const_smul_le {p : ℝ} (hp1 : 1 ≤ p) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {a b : ℕ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) (hb : Memℓp b (ENNReal.ofReal p)) :
    Memℓp (fun t ↦ c₁ * a t + c₂ * b t) (ENNReal.ofReal p) ∧
      lpNorm p (fun t ↦ c₁ * a t + c₂ * b t) ≤ c₁ * lpNorm p a + c₂ * lpNorm p b := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hFact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  refine ⟨(ha.const_smul c₁).add (hb.const_smul c₂), ?_⟩
  have hadd := lpNorm_add_le hp1 (ha.const_smul c₁) (hb.const_smul c₂)
  have h1 : lpNorm p (c₁ • a) = c₁ * lpNorm p a := by
    rw [lpNorm_smul hp_pos, Real.norm_eq_abs, abs_of_nonneg hc₁]
  have h2 : lpNorm p (c₂ • b) = c₂ * lpNorm p b := by
    rw [lpNorm_smul hp_pos, Real.norm_eq_abs, abs_of_nonneg hc₂]
  rw [h1, h2] at hadd
  exact hadd

/-- Pointwise perturbation bound for `gnnSeqOp` when `1 ≤ p ≤ 2` and `σ 0 = 0`. -/
theorem norm_gnnSeqOp_sub_le {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (σ : ℝ → ℝ) {L_σ p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hL : 0 ≤ L_σ)
    (hσ0 : σ 0 = 0) (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|)
    (S ΔS S_hat : Matrix V V ℝ) (hS : S_hat = S + ΔS)
    (θ θ_hat : GNNParams L F)
    (ΔW : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (ΔB : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (hW : ∀ i, θ_hat.weights i = θ.weights i + ΔW i)
    (hB : ∀ i, θ_hat.biases i = θ.biases i + ΔB i)
    (W : ℕ → MatLp p V (Fin (F 0))) (t : ℕ) :
    ‖gnnSeqOp σ S θ W t - gnnSeqOp σ S_hat θ_hat W t‖ ≤
      L_σ ^ L * gnnPerturbSum p S ΔS S_hat θ θ_hat ΔW ΔB * ‖W t‖ := by
  have hsub : gnnSeqOp σ S θ W t - gnnSeqOp σ S_hat θ_hat W t =
      matToLp p (gnnForward σ S θ (lpToMat p (W t)) -
        gnnForward σ S_hat θ_hat (lpToMat p (W t))) := rfl
  rw [hsub, norm_matToLp hp1]
  have hlem := lemma_1_repaired σ hp1 hp2 hL hσ0 hσ S ΔS S_hat hS θ θ_hat ΔW ΔB hW hB
    (lpToMat p (W t))
  rw [elemNorm_lpToMat hp1] at hlem
  exact hlem.trans_eq (by ring)

/-- Sequence `L^p` perturbation bound for `gnnSeqOp` when `1 ≤ p ≤ 2` and `σ 0 = 0`, lifting
`lemma_1_repaired` across all `t : ℕ`. -/
theorem gnnSeqOp_sub_lpNorm_le {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (σ : ℝ → ℝ) {L_σ p : ℝ} [hpFact : Fact (1 ≤ ENNReal.ofReal p)]
    (hp2 : p ≤ 2) (hL : 0 ≤ L_σ)
    (hσ0 : σ 0 = 0) (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|)
    (S ΔS S_hat : Matrix V V ℝ) (hS : S_hat = S + ΔS)
    (θ θ_hat : GNNParams L F)
    (ΔW : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (ΔB : (i : Fin L) → Matrix (Fin (F i.castSucc)) (Fin (F i.succ)) ℝ)
    (hW : ∀ i, θ_hat.weights i = θ.weights i + ΔW i)
    (hB : ∀ i, θ_hat.biases i = θ.biases i + ΔB i)
    (W : ℕ → MatLp p V (Fin (F 0))) (hW_mem : Memℓp W (ENNReal.ofReal p)) :
    Memℓp (fun t ↦ gnnSeqOp σ S θ W t - gnnSeqOp σ S_hat θ_hat W t) (ENNReal.ofReal p) ∧
      lpNorm p (fun t ↦ gnnSeqOp σ S θ W t - gnnSeqOp σ S_hat θ_hat W t) ≤
        L_σ ^ L * gnnPerturbSum p S ΔS S_hat θ θ_hat ΔW ΔB * lpNorm p W := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hpFact.out
  have hC : 0 ≤ L_σ ^ L * gnnPerturbSum p S ΔS S_hat θ θ_hat ΔW ΔB :=
    mul_nonneg (pow_nonneg hL L) (gnnPerturbSum_nonneg p S ΔS S_hat θ θ_hat ΔW ΔB)
  exact memℓp_and_lpNorm_le_of_pointwise (zero_lt_one.trans_le hp1) hC _ hW_mem
    (norm_gnnSeqOp_sub_le σ hp1 hp2 hL hσ0 hσ S ΔS S_hat hS θ θ_hat ΔW ΔB hW hB W)

/-- Sequence `L^p`-norm growth bound for `gnnSeqOp` when `1 ≤ p ≤ 2` and `σ 0 = 0`, lifting
`elemNorm_gnnForward_le` across all `t : ℕ`. -/
theorem gnnSeqOp_lpNorm_le {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (σ : ℝ → ℝ) {L_σ p : ℝ} [hpFact : Fact (1 ≤ ENNReal.ofReal p)]
    (hp2 : p ≤ 2) (hL : 0 ≤ L_σ)
    (hσ0 : σ 0 = 0) (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|)
    (S_hat : Matrix V V ℝ) (θ_hat : GNNParams L F)
    (W : ℕ → MatLp p V (Fin (F 0))) (hW_mem : Memℓp W (ENNReal.ofReal p)) :
    Memℓp (gnnSeqOp σ S_hat θ_hat W) (ENNReal.ofReal p) ∧
      lpNorm p (gnnSeqOp σ S_hat θ_hat W) ≤
        L_σ ^ L * gnnZetaProd p S_hat θ_hat * lpNorm p W := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hpFact.out
  have hC : 0 ≤ L_σ ^ L * gnnZetaProd p S_hat θ_hat :=
    mul_nonneg (pow_nonneg hL L) (gnnZetaProd_nonneg p S_hat θ_hat)
  refine memℓp_and_lpNorm_le_of_pointwise (zero_lt_one.trans_le hp1) hC _ hW_mem fun t ↦ ?_
  rw [gnnSeqOp_apply, norm_matToLp hp1]
  have hfwd := elemNorm_gnnForward_le σ hp1 hp2 hL hσ0 hσ S_hat θ_hat (lpToMat p (W t))
  rw [elemNorm_lpToMat hp1] at hfwd
  exact hfwd.trans_eq (by rw [gnnZetaProd_def]; ring)

/-- Every `L`-layer GNN sequence operator `gnnSeqOp σ S θ` with `1 ≤ p ≤ 2`, `σ 0 = 0`, and
`L_σ`-Lipschitz `σ` has finite `L^p`-gain `L_σ ^ L * gnnRhoProd p S θ`. -/
theorem hasLpGain_gnnSeqOp {V : Type*} [Fintype V] {L : ℕ} {F : Fin (L + 1) → ℕ}
    (σ : ℝ → ℝ) (S : Matrix V V ℝ) (θ : GNNParams L F)
    {L_σ p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp2 : p ≤ 2) (hL : 0 ≤ L_σ)
    (hσ0 : σ 0 = 0) (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|) :
    HasLpGain p (gnnSeqOp (p := p) σ S θ) (L_σ ^ L * gnnRhoProd p S θ) := by
  rw [hasLpGain_iff]
  have hC : 0 ≤ L_σ ^ L * gnnRhoProd p S θ :=
    mul_nonneg (pow_nonneg hL L) (gnnRhoProd_nonneg p S θ)
  refine ⟨isCausal_gnnSeqOp σ S θ, hC, fun W hW ↦ ?_⟩
  simpa only [gnnZetaProd_eq_gnnRhoProd] using gnnSeqOp_lpNorm_le σ hp2 hL hσ0 hσ S θ W hW

end MatLpBridge

end Papers.arxiv_2512_18540
