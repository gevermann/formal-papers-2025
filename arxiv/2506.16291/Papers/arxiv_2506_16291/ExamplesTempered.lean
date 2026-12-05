module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16291.ClassicalSpectrumDefs
public import Papers.arxiv_2506_16291.CodingDistribution
public import Papers.arxiv_2506_16291.Cylinders
public import Papers.arxiv_2506_16291.Defs
public import Papers.arxiv_2506_16291.Examples

import PaperLib.MeasureTheory.Geometric.CantorGap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Tempered Distortion and Zero-Lyapunov Dimension Lower Bound

Proves `HasTemperedDistortion` for `gaussMap` and `renyiMap`, and constructs a Cantor tree in
`renyiMap.lyapunovLevelSet 0` giving `ENNReal.ofReal (1 / 4) ≤ renyiMap.lyapunovSpectrum 0`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-! ### Section 1: Tempered distortion sequence `2 log (n + 2) / n` -/

private lemma log_le_four_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 4 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x ^ 2) ≤ 4 * Real.sqrt x := by
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hs]
  rwa [Real.sq_sqrt hx.le] at h1

private noncomputable def temperedSeq (n : ℕ) : ℝ :=
  if n = 0 then 2 * Real.log 3 else 2 * Real.log ((n : ℝ) + 2) / (n : ℝ)

private lemma temperedSeq_pos (n : ℕ) : 0 < temperedSeq n := by
  by_cases hn : n = 0
  · subst hn; simp only [temperedSeq, ↓reduceIte]
    exact mul_pos zero_lt_two (Real.log_pos (by norm_num))
  · simp only [temperedSeq, hn, ↓reduceIte]
    exact div_pos (mul_pos zero_lt_two (Real.log_pos (by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    rw [show (1 / 6 : ℝ) = -(-1 / 6) by ring, Real.exp_neg]
    exact (inv_le_comm₀ (by positivity) (Real.exp_pos _)).mp
      (by norm_num; linarith [Real.add_one_le_exp (-1 / 6 : ℝ)])
  refine (Real.lt_log_iff_exp_lt (by norm_num)).mpr ?_
  calc Real.exp 1 = Real.exp (1 / 6 : ℝ) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le h2 6
    _ < 3 := by norm_num

private lemma temperedSeq_antitone : Antitone temperedSeq := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  cases n with
  | zero => simp [temperedSeq]; norm_num
  | succ k =>
    set m : ℝ := (k : ℝ) + 1
    have hm1 : (1 : ℝ) ≤ m := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
    have hlog_div : Real.log (m + 3) - Real.log (m + 2) ≤ 1 / (m + 2) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (m + 3) / (m + 2))
      have heq : (m + 3) / (m + 2) - 1 = 1 / (m + 2) := by
        field_simp [(by positivity : m + 2 ≠ 0)]; ring
      linarith
    have hlog_ge : (1 : ℝ) ≤ Real.log (m + 2) :=
      one_lt_log_three.le.trans (Real.log_le_log (by norm_num) (by linarith))
    have hm_div : m * (1 / (m + 2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    have hmul : m * Real.log (m + 3) ≤ (m + 1) * Real.log (m + 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hlog_div (by positivity : 0 ≤ m)]
    simp only [temperedSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    push_cast
    rw [show (k : ℝ) + 1 + 1 + 2 = m + 3 by ring, show (k : ℝ) + 1 + 2 = m + 2 by ring,
      show (k : ℝ) + 1 + 1 = m + 1 by ring, show (k : ℝ) + 1 = m by rfl,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

private lemma temperedSeq_tendsto : Tendsto temperedSeq atTop (𝓝 0) := by
  have hsqrt_tend :
      Tendsto (fun n : ℕ ↦ 8 * Real.sqrt 3 * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (8 * Real.sqrt 3)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ (temperedSeq_pos n).le) ?_ hsqrt_tend
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqrt_le : Real.sqrt ((n : ℝ) + 2) ≤ Real.sqrt 3 * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  have hdiv_eq : Real.sqrt (n : ℝ) / (n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [← one_div, div_eq_div_iff hn_pos.ne' hs.ne', one_mul, Real.mul_self_sqrt hn_pos.le]
  simp only [temperedSeq, show n ≠ 0 by omega, ↓reduceIte]
  calc 2 * Real.log ((n : ℝ) + 2) / (n : ℝ)
      ≤ 2 * (4 * Real.sqrt ((n : ℝ) + 2)) / (n : ℝ) := by
          gcongr; exact log_le_four_sqrt (by linarith)
    _ ≤ 2 * (4 * (Real.sqrt 3 * Real.sqrt (n : ℝ))) / (n : ℝ) := by gcongr
    _ = 8 * Real.sqrt 3 * (Real.sqrt (n : ℝ))⁻¹ := by rw [← hdiv_eq]; ring

private lemma sq_add_two_eq_exp_mul_temperedSeq {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 2) ^ 2 = Real.exp ((n : ℝ) * temperedSeq n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2 : (2 : ℝ) * Real.log ((n : ℝ) + 2) = Real.log (((n : ℝ) + 2) ^ 2) := by
    rw [Real.log_pow]; norm_num
  simp only [temperedSeq, show n ≠ 0 by omega, ↓reduceIte, mul_div_cancel₀ _ hn_pos.ne']
  rw [h2, Real.exp_log (by positivity)]

/-! ### Section 2: Möbius distortion bounds for `gaussMap` and `renyiMap` -/

private def extendWord {n : ℕ} (w : Fin n → ℕ+) (i : ℕ) : ℕ+ :=
  if h : i < n then w ⟨i, h⟩ else 1

private lemma extendWord_snoc_lt {n : ℕ} (w : Fin n → ℕ+) (k : ℕ+) {i : ℕ} (hi : i < n) :
    extendWord (Fin.snoc w k) i = extendWord w i := by
  simp only [extendWord, hi, Nat.lt_succ_of_lt hi, ↓reduceDIte]
  exact Fin.snoc_castSucc (α := fun _ ↦ ℕ+) k w ⟨i, hi⟩

private lemma extendWord_snoc_self {n : ℕ} (w : Fin n → ℕ+) (k : ℕ+) :
    extendWord (Fin.snoc w k) n = k := by
  simp only [extendWord, Nat.lt_succ_self, ↓reduceDIte]
  exact Fin.snoc_last (α := fun _ ↦ ℕ+) k w

private def MobiusRep (M : MarkovRenyiMap) {n : ℕ} (w : Fin n → ℕ+) (α β s : ℝ) : Prop :=
  ∃ a b c d : ℝ, a * d - b * c = s ∧ s ^ 2 = 1 ∧
    ∀ x ∈ M.cylinder w, 0 < c * x + d ∧
      M.branchComp w x = (a * x + b) / (c * x + d) ∧
      (c * x + d)⁻¹ = α * (1 - M.branchComp w x) + β * M.branchComp w x

private lemma mobiusRep_zero (M : MarkovRenyiMap) (w : Fin 0 → ℕ+) :
    MobiusRep M w 1 1 1 := by
  refine ⟨1, 0, 0, 1, by norm_num, by norm_num, fun x _ ↦ ?_⟩
  rw [M.branchComp_zero]
  simp only [zero_mul, zero_add, one_mul, add_zero, div_one, inv_one, id_eq]
  exact ⟨zero_lt_one, trivial, by ring⟩

private lemma deriv_bounds_of_mobiusRep {M : MarkovRenyiMap} {n : ℕ} (hn : 1 ≤ n)
    {w : Fin n → ℕ+} {α β s : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hmob : MobiusRep M w α β s) {x : ℝ} (hx : x ∈ M.cylinder w) :
    α ^ 2 ≤ |deriv (M.toFun^[n]) x| ∧ |deriv (M.toFun^[n]) x| ≤ β ^ 2 := by
  obtain ⟨a, b, c, d, hdet, hs, hpts⟩ := hmob
  obtain ⟨hq_pos, _, hinv_eq⟩ := hpts x hx
  have hev1 : M.toFun^[n] =ᶠ[𝓝 x] M.branchComp w :=
    Filter.eventuallyEq_of_mem ((M.isOpen_cylinder w).mem_nhds hx) (M.iterate_eqOn_branchComp w)
  have hev2 : M.branchComp w =ᶠ[𝓝 x] fun t : ℝ ↦ (a * t + b) / (c * t + d) :=
    Filter.eventuallyEq_of_mem ((M.isOpen_cylinder w).mem_nhds hx) fun t ht ↦ (hpts t ht).2.1
  have hd_num : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
    convert ((hasDerivAt_id x).const_mul a).add (hasDerivAt_const x b) using 1
    · ext t; simp
    · ring
  have hd_den : HasDerivAt (fun t : ℝ ↦ c * t + d) c x := by
    convert ((hasDerivAt_id x).const_mul c).add (hasDerivAt_const x d) using 1
    · ext t; simp
    · ring
  have hd_quot : HasDerivAt (fun t : ℝ ↦ (a * t + b) / (c * t + d)) (s / (c * x + d) ^ 2) x := by
    convert hd_num.div hd_den hq_pos.ne' using 1
    rw [← hdet]; ring
  have hderiv_val : deriv (M.toFun^[n]) x = s / (c * x + d) ^ 2 :=
    (hd_quot.congr_of_eventuallyEq (hev1.trans hev2)).deriv
  have hs_abs : |s| = 1 :=
    (sq_eq_sq₀ (abs_nonneg s) zero_le_one).mp (by rw [sq_abs, one_pow, hs])
  have habs_val : |deriv (M.toFun^[n]) x| = ((c * x + d)⁻¹) ^ 2 := by
    rw [hderiv_val, abs_div, hs_abs, abs_of_pos (sq_pos_of_pos hq_pos), one_div, inv_pow]
  have hy_mem : M.branchComp w x ∈ Ioo (0 : ℝ) 1 := by
    rw [← M.image_branchComp_Ioo hn w]
    exact mem_image_of_mem _ (M.cylinder_eq_Ioo hn w ▸ hx)
  set y := M.branchComp w x
  have hlow : α ≤ (c * x + d)⁻¹ := by
    rw [hinv_eq]; nlinarith [mul_le_mul_of_nonneg_right hαβ hy_mem.1.le]
  have hhi : (c * x + d)⁻¹ ≤ β := by
    rw [hinv_eq]; nlinarith [mul_le_mul_of_nonneg_right hαβ (by linarith [hy_mem.2] : 0 ≤ 1 - y)]
  rw [habs_val]
  exact ⟨pow_le_pow_left₀ hα.le hlow 2, pow_le_pow_left₀ (inv_pos.mpr hq_pos).le hhi 2⟩

private lemma hasTemperedDistortion_of_mobius (M : MarkovRenyiMap)
    (hmob : ∀ (n : ℕ) (w : Fin n → ℕ+), ∃ α β s : ℝ,
      0 < α ∧ α ≤ β ∧ β ≤ ((n : ℝ) + 1) * α ∧ MobiusRep M w α β s) :
    M.HasTemperedDistortion := by
  refine ⟨temperedSeq, temperedSeq_pos, temperedSeq_antitone, temperedSeq_tendsto,
    fun n w x y hx hy ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨α, β, s, hα, hαβ, hratio, hrep⟩ := hmob n w
    obtain ⟨_, hx_hi⟩ := deriv_bounds_of_mobiusRep hn hα hαβ hrep hx
    obtain ⟨hy_lo, _⟩ := deriv_bounds_of_mobiusRep hn hα hαβ hrep hy
    calc |deriv (M.toFun^[n]) x| / |deriv (M.toFun^[n]) y|
        ≤ β ^ 2 / α ^ 2 := div_le_div₀ (sq_nonneg β) hx_hi (sq_pos_of_pos hα) hy_lo
      _ = (β / α) ^ 2 := (div_pow β α 2).symm
      _ ≤ ((n : ℝ) + 1) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (hα.le.trans hαβ) hα.le)
            ((div_le_iff₀ hα).mpr (by linarith)) 2
      _ ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
      _ = Real.exp ((n : ℝ) * temperedSeq n) := sq_add_two_eq_exp_mul_temperedSeq hn

private def mobiusAB (isRenyi : Bool) : ℕ → (ℕ → ℕ+) → ℝ × ℝ
  | 0, _ => (1, 1)
  | n + 1, η =>
    let p := mobiusAB isRenyi n η
    let k : ℝ := ((η n : ℕ) : ℝ)
    if isRenyi then (p.1 + (k - 1) * p.2, p.1 + k * p.2)
    else ((k - 1) * p.1 + p.2, k * p.1 + p.2)

private lemma mobiusAB_congr (isRenyi : Bool) {n : ℕ} {η₁ η₂ : ℕ → ℕ+}
    (h : ∀ i < n, η₁ i = η₂ i) : mobiusAB isRenyi n η₁ = mobiusAB isRenyi n η₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mobiusAB, ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

private lemma mobiusAB_bounds (isRenyi : Bool) (n : ℕ) (η : ℕ → ℕ+) :
    1 ≤ (mobiusAB isRenyi n η).1 ∧ (mobiusAB isRenyi n η).1 ≤ (mobiusAB isRenyi n η).2 ∧
      (mobiusAB isRenyi n η).2 ≤ ((n : ℝ) + 1) * (mobiusAB isRenyi n η).1 := by
  induction n with
  | zero => simp [mobiusAB]
  | succ n ih =>
    obtain ⟨h1, h12, h21⟩ := ih
    set α := (mobiusAB isRenyi n η).1
    set β := (mobiusAB isRenyi n η).2
    have hk_nat : 1 ≤ (η n : ℕ) := (η n).pos
    have hk1 : (1 : ℝ) ≤ ((η n : ℕ) : ℝ) := by exact_mod_cast hk_nat
    have hkm1 : 0 ≤ ((η n : ℕ) : ℝ) - 1 := by linarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rcases eq_or_lt_of_le hk_nat with hk_eq | hk_gt
    · have hkr : ((η n : ℕ) : ℝ) = 1 := by simp [← hk_eq]
      (cases isRenyi <;> simp only [mobiusAB, ↓reduceIte, Bool.false_eq_true]) <;>
        rw [hkr] <;> refine ⟨by nlinarith, by nlinarith, by push_cast; nlinarith⟩
    · have hk2 : (2 : ℝ) ≤ ((η n : ℕ) : ℝ) := by exact_mod_cast hk_gt
      have hkm : ((η n : ℕ) : ℝ) ≤ ((n : ℝ) + 2) * (((η n : ℕ) : ℝ) - 1) := by nlinarith
      (cases isRenyi <;> simp only [mobiusAB, ↓reduceIte, Bool.false_eq_true]) <;>
        refine ⟨by nlinarith, by nlinarith, by push_cast; nlinarith⟩

private lemma mobiusAB_snd_mono (isRenyi : Bool) {m n : ℕ} (hmn : m ≤ n) (η : ℕ → ℕ+) :
    (mobiusAB isRenyi m η).2 ≤ (mobiusAB isRenyi n η).2 := by
  refine monotone_nat_of_le_succ (f := fun k ↦ (mobiusAB isRenyi k η).2) (fun k ↦ ?_) hmn
  have h1 := (mobiusAB_bounds isRenyi k η).1
  have h2 := (mobiusAB_bounds isRenyi k η).2.1
  have h2_nn : 0 ≤ (mobiusAB isRenyi k η).2 := by linarith
  have hk_nat : 1 ≤ (η k : ℕ) := (η k).pos
  have hk1 : (1 : ℝ) ≤ ((η k : ℕ) : ℝ) := by exact_mod_cast hk_nat
  cases isRenyi <;> simp only [mobiusAB, ↓reduceIte, Bool.false_eq_true] <;> nlinarith

private lemma gaussMap_mobius (n : ℕ) (w : Fin n → ℕ+) :
    MobiusRep gaussMap w (mobiusAB false n (extendWord w)).1
      (mobiusAB false n (extendWord w)).2 ((-1 : ℝ) ^ n) := by
  induction n with
  | zero => exact mobiusRep_zero gaussMap w
  | succ n ih =>
    set w' := Fin.init w
    set k := w (Fin.last n)
    have hw : w = Fin.snoc w' k := (Fin.snoc_init_self w).symm
    obtain ⟨a, b, c, d, hdet, _, hpts⟩ := ih w'
    set α := (mobiusAB false n (extendWord w')).1
    set β := (mobiusAB false n (extendWord w')).2
    have hab_eq : mobiusAB false (n + 1) (extendWord w) =
        ((((k : ℕ) : ℝ) - 1) * α + β, ((k : ℕ) : ℝ) * α + β) := by
      rw [hw]; simp only [mobiusAB, Bool.false_eq_true, ↓reduceIte,
        mobiusAB_congr false fun i hi ↦ extendWord_snoc_lt w' k hi, extendWord_snoc_self w' k]; rfl
    rw [hab_eq]
    set kr : ℝ := ((k : ℕ) : ℝ)
    refine ⟨c - kr * a, d - kr * b, a, b, ?_, ?_, fun x hx ↦ ?_⟩
    · rw [pow_succ, ← hdet]; ring
    · rw [← pow_mul, mul_comm, pow_mul]; norm_num
    · rw [hw, gaussMap.cylinder_snoc_eq_preimage_branchComp w' k] at hx
      obtain ⟨hxw', hyk⟩ := hx
      obtain ⟨hq_pos, hy_eq, hinv⟩ := hpts x hxw'
      set p := a * x + b
      set q := c * x + d
      have hp_pos : 0 < p := (div_pos_iff_of_pos_right hq_pos).mp
        (hy_eq ▸ lt_of_le_of_lt (gaussMap.l_nonneg k) hyk.1)
      have hbr : gaussMap.branchExt k (gaussMap.branchComp w' x) =
          1 / gaussMap.branchComp w' x - kr := rfl
      have hcomp_pq : gaussMap.branchComp w x = (q - kr * p) / p := by
        rw [hw, gaussMap.branchComp_snoc, Function.comp_apply, hbr, hy_eq]
        field_simp [hq_pos.ne', hp_pos.ne']
      refine ⟨hp_pos, by rw [hcomp_pq]; ring, ?_⟩
      have hinv_pq : p⁻¹ = (q / p) * (α * (1 - p / q) + β * (p / q)) := by
        rw [← hy_eq, ← hinv]; field_simp [hp_pos.ne', hq_pos.ne']
      rw [hcomp_pq, hinv_pq]; field_simp [hp_pos.ne', hq_pos.ne']; ring

/-- The Gauss map has tempered distortion. -/
theorem gaussMap_hasTemperedDistortion : gaussMap.HasTemperedDistortion :=
  hasTemperedDistortion_of_mobius gaussMap fun n w ↦
    ⟨(mobiusAB false n (extendWord w)).1, (mobiusAB false n (extendWord w)).2, (-1 : ℝ) ^ n,
      lt_of_lt_of_le zero_lt_one (mobiusAB_bounds false n (extendWord w)).1,
      (mobiusAB_bounds false n (extendWord w)).2.1,
      (mobiusAB_bounds false n (extendWord w)).2.2, gaussMap_mobius n w⟩

private lemma renyiMap_mobius (n : ℕ) (w : Fin n → ℕ+) :
    MobiusRep renyiMap w (mobiusAB true n (extendWord w)).1
      (mobiusAB true n (extendWord w)).2 1 := by
  induction n with
  | zero => exact mobiusRep_zero renyiMap w
  | succ n ih =>
    set w' := Fin.init w
    set k := w (Fin.last n)
    have hw : w = Fin.snoc w' k := (Fin.snoc_init_self w).symm
    obtain ⟨a, b, c, d, hdet, _, hpts⟩ := ih w'
    set α := (mobiusAB true n (extendWord w')).1
    set β := (mobiusAB true n (extendWord w')).2
    have hab_eq : mobiusAB true (n + 1) (extendWord w) =
        (α + (((k : ℕ) : ℝ) - 1) * β, α + ((k : ℕ) : ℝ) * β) := by
      rw [hw]; simp only [mobiusAB, ↓reduceIte,
        mobiusAB_congr true fun i hi ↦ extendWord_snoc_lt w' k hi, extendWord_snoc_self w' k]; rfl
    rw [hab_eq]
    set kr : ℝ := ((k : ℕ) : ℝ)
    refine ⟨(1 - kr) * c + kr * a, (1 - kr) * d + kr * b, c - a, d - b, ?_, one_pow 2,
      fun x hx ↦ ?_⟩
    · calc ((1 - kr) * c + kr * a) * (d - b) - ((1 - kr) * d + kr * b) * (c - a)
          = a * d - b * c := by ring
        _ = 1 := hdet
    · rw [hw, renyiMap.cylinder_snoc_eq_preimage_branchComp w' k] at hx
      obtain ⟨hxw', hyk⟩ := hx
      obtain ⟨hq_pos, hy_eq, hinv⟩ := hpts x hxw'
      set p := a * x + b
      set q := c * x + d
      have h1y_pos : 0 < 1 - renyiMap.branchComp w' x :=
        sub_pos.mpr (lt_of_lt_of_le hyk.2 (renyiMap.r_le_one k))
      have hqp_sub : (c - a) * x + (d - b) = q - p := by dsimp only [p, q]; ring
      have hqp_eq : (c - a) * x + (d - b) = (1 - renyiMap.branchComp w' x) * q := by
        rw [hqp_sub, hy_eq]; field_simp [hq_pos.ne']
      have hqp_pos : 0 < (c - a) * x + (d - b) := hqp_eq ▸ mul_pos h1y_pos hq_pos
      have hqp_ne : q - p ≠ 0 := sub_ne_zero.mpr (by linarith)
      have hbr : renyiMap.branchExt k (renyiMap.branchComp w' x) =
          1 / (1 - renyiMap.branchComp w' x) - kr := rfl
      have hcomp_pq : renyiMap.branchComp w x = ((1 - kr) * q + kr * p) / (q - p) := by
        rw [hw, renyiMap.branchComp_snoc, Function.comp_apply, hbr, hy_eq]
        field_simp [hq_pos.ne', hqp_ne]; ring
      refine ⟨hqp_pos, by rw [hcomp_pq]; dsimp only [p, q]; ring, ?_⟩
      rw [hqp_sub]
      have hqp_eq' : q - p = (1 - renyiMap.branchComp w' x) * q := hqp_sub ▸ hqp_eq
      have hinv_pq : (q - p)⁻¹ = (q / (q - p)) * (α * (1 - p / q) + β * (p / q)) := by
        rw [← hy_eq, ← hinv, hqp_eq']; field_simp [hqp_pos.ne', hq_pos.ne']
      rw [hcomp_pq, hinv_pq]; field_simp [hqp_ne, hq_pos.ne']; ring

/-- The Rényi map has tempered distortion. -/
theorem renyiMap_hasTemperedDistortion : renyiMap.HasTemperedDistortion :=
  hasTemperedDistortion_of_mobius renyiMap fun n w ↦
    ⟨(mobiusAB true n (extendWord w)).1, (mobiusAB true n (extendWord w)).2, 1,
      lt_of_lt_of_le zero_lt_one (mobiusAB_bounds true n (extendWord w)).1,
      (mobiusAB_bounds true n (extendWord w)).2.1,
      (mobiusAB_bounds true n (extendWord w)).2.2, renyiMap_mobius n w⟩

/-! ### Section 3: Cantor tree construction in `renyiMap.lyapunovLevelSet 0` -/

private lemma abs_branchComp_cylRight_sub_cylLeft {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    |renyiMap.branchComp w (renyiMap.cylRight w) -
      renyiMap.branchComp w (renyiMap.cylLeft w)| = 1 := by
  set f := renyiMap.branchComp w
  set a := renyiMap.cylLeft w
  set b := renyiMap.cylRight w
  have himg := renyiMap.image_branchComp_Icc hn w
  have hioo := renyiMap.image_branchComp_Ioo hn w
  have hend : ∀ z ∈ Icc (0 : ℝ) 1, z ∉ Ioo (0 : ℝ) 1 → f a = z ∨ f b = z := fun z hz hnot ↦ by
    obtain ⟨u, hu, rfl⟩ := himg.symm ▸ hz
    rcases eq_or_lt_of_le hu.1 with rfl | hau
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hu.2 with rfl | hub
      · exact Or.inr rfl
      · exact absurd (hioo ▸ mem_image_of_mem f ⟨hau, hub⟩) hnot
  rcases hend 0 (left_mem_Icc.mpr zero_le_one) (fun h ↦ lt_irrefl (0 : ℝ) h.1) with ha0 | hb0 <;>
    rcases hend 1 (right_mem_Icc.mpr zero_le_one) (fun h ↦ lt_irrefl (1 : ℝ) h.2) with ha1 | hb1
  · linarith
  · rw [hb1, ha0]; norm_num
  · rw [hb0, ha1]; norm_num
  · linarith

private lemma Icc_cyl_snoc_two_subset_cylinder {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    Icc (renyiMap.cylLeft (Fin.snoc w 2)) (renyiMap.cylRight (Fin.snoc w 2)) ⊆
      renyiMap.cylinder w := by
  intro x hx
  have hx_icc : x ∈ Icc (renyiMap.cylLeft w) (renyiMap.cylRight w) := by
    have hsub := renyiMap.closure_cylinder_snoc_subset w 2
    rw [renyiMap.closure_cylinder_eq_Icc (by omega), renyiMap.closure_cylinder_eq_Icc hn] at hsub
    exact hsub hx
  have hy_icc : renyiMap.branchComp w x ∈ Icc (renyiMap.l 2) (renyiMap.r 2) := by
    rw [← renyiMap.image_branchComp_snoc_Icc hn w 2]; exact mem_image_of_mem _ hx
  have hl2 : (0 : ℝ) < renyiMap.l 2 := by
    change 0 < ((((2 : ℕ+) : ℕ) : ℝ) - 1) / (((2 : ℕ+) : ℕ) : ℝ); norm_num
  have hr2 : renyiMap.r 2 < 1 := by
    change (((2 : ℕ+) : ℕ) : ℝ) / ((((2 : ℕ+) : ℕ) : ℝ) + 1) < 1; norm_num
  have hy_ioo : renyiMap.branchComp w x ∈
      renyiMap.branchComp w '' Ioo (renyiMap.cylLeft w) (renyiMap.cylRight w) := by
    rw [renyiMap.image_branchComp_Ioo hn w]
    exact ⟨lt_of_lt_of_le hl2 hy_icc.1, lt_of_le_of_lt hy_icc.2 hr2⟩
  obtain ⟨y, hy, hy_eq⟩ := hy_ioo
  rw [renyiMap.cylinder_eq_Ioo hn w,
    (renyiMap.branchComp_bijOn_Icc hn w).injOn hx_icc (Ioo_subset_Icc_self hy) hy_eq.symm]
  exact hy

private def digitChoice (j : ℕ) (i : Fin (2 ^ (j + 1))) (t : Fin (j + 1)) : ℕ+ :=
  if (i.1 / 2 ^ t.1) % 2 = 0 then 1 else 3

private lemma digitChoice_le_three (j : ℕ) (i : Fin (2 ^ (j + 1))) (t : Fin (j + 1)) :
    (digitChoice j i t : ℕ) ≤ 3 := by dsimp [digitChoice]; split_ifs <;> norm_num

private lemma digitChoice_one_or_three (j : ℕ) (i : Fin (2 ^ (j + 1))) (t : Fin (j + 1)) :
    digitChoice j i t = 1 ∨ digitChoice j i t = 3 := by dsimp [digitChoice]; split_ifs <;> simp

private lemma nat_eq_of_div_two_pow_mod_two :
    ∀ (k a b : ℕ), a < 2 ^ k → b < 2 ^ k →
      (∀ t < k, (a / 2 ^ t) % 2 = (b / 2 ^ t) % 2) → a = b := by
  intro k
  induction k with
  | zero => intro a b ha hb _; omega
  | succ k ih =>
    intro a b ha hb hmod
    have h0 : a % 2 = b % 2 := by simpa using hmod 0 (Nat.zero_lt_succ k)
    have hdiv : a / 2 = b / 2 := by
      refine ih (a / 2) (b / 2) (Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact ha))
        (Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact hb)) fun t ht ↦ ?_
      have h1 := hmod (t + 1) (Nat.add_lt_add_right ht 1)
      simp_rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact h1
    omega

private lemma exists_ne_digitChoice {j : ℕ} {i₁ i₂ : Fin (2 ^ (j + 1))} (hne : i₁ ≠ i₂) :
    ∃ t : ℕ, ∃ ht : t < j + 1, digitChoice j i₁ ⟨t, ht⟩ ≠ digitChoice j i₂ ⟨t, ht⟩ := by
  by_contra hall; push Not at hall; apply hne; ext
  refine nat_eq_of_div_two_pow_mod_two (j + 1) i₁.1 i₂.1 i₁.2 i₂.2 fun t ht ↦ ?_
  have h := hall t ht; dsimp [digitChoice] at h
  split_ifs at h with h1 h2
  · rw [h1, h2]
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · omega

private def stageLen (j : ℕ) : ℕ := (j + 1) + (j + 1) ^ 2 + 2

private def stageWord (j : ℕ) (i : Fin (2 ^ (j + 1))) (r : Fin (stageLen j)) : ℕ+ :=
  if h1 : r.1 < j + 1 then digitChoice j i ⟨r.1, h1⟩
  else if r.1 < (j + 1) + (j + 1) ^ 2 then 1
  else 2

private def stageStart : ℕ → ℕ
  | 0 => 0
  | j + 1 => stageStart j + stageLen j

private lemma four_mul_le_stageStart (k : ℕ) : 4 * k ≤ stageStart k := by
  induction k with
  | zero => simp [stageStart]
  | succ k ih => have hL : 4 ≤ stageLen k := by dsimp [stageLen]; nlinarith
                 rw [stageStart]; omega

private lemma cube_le_six_mul_stageStart (k : ℕ) : k ^ 3 ≤ 6 * stageStart k := by
  induction k with
  | zero => simp [stageStart]
  | succ k ih => rw [stageStart]; have : (k + 1) ^ 2 + (k + 1) + 2 = stageLen k := by
                   dsimp [stageLen]; ring
                 nlinarith

private lemma stageStart_le_four_mul_cube (k : ℕ) : stageStart k ≤ 4 * k ^ 3 := by
  induction k with
  | zero => simp [stageStart]
  | succ k ih => rw [stageStart]; have : stageLen k = (k + 1) + (k + 1) ^ 2 + 2 := rfl; nlinarith

private def treeSeqAux : ℕ → (∀ m : ℕ, Fin (2 ^ (m + 1))) → ℕ → ℕ+
  | j, η, n =>
    if h : n < stageLen j then stageWord j (η j) ⟨n, h⟩
    else treeSeqAux (j + 1) η (n - stageLen j)
termination_by _ _ n => n
decreasing_by
  have hL : 0 < stageLen j := by dsimp [stageLen]; positivity
  omega

private def treeSeq (η : ∀ m : ℕ, Fin (2 ^ (m + 1))) (n : ℕ) : ℕ+ := treeSeqAux 0 η n

private lemma treeSeq_stageStart_add (k : ℕ) (η : ∀ m : ℕ, Fin (2 ^ (m + 1))) (r : ℕ) :
    treeSeq η (stageStart k + r) = treeSeqAux k η r := by
  induction k generalizing r with
  | zero => simp [treeSeq, stageStart]
  | succ k ih =>
    rw [stageStart, add_assoc, ih (stageLen k + r), treeSeqAux, dite_eq_right (by omega),
      Nat.add_sub_cancel_left]

private lemma treeSeq_stage (k : ℕ) (η : ∀ m : ℕ, Fin (2 ^ (m + 1))) {r : ℕ}
    (hr : r < stageLen k) : treeSeq η (stageStart k + r) = stageWord k (η k) ⟨r, hr⟩ := by
  rw [treeSeq_stageStart_add, treeSeqAux, dite_eq_left hr]

private lemma treeSeq_congr {k : ℕ} {η₁ η₂ : ∀ m : ℕ, Fin (2 ^ (m + 1))}
    (h : ∀ j < k, η₁ j = η₂ j) {n : ℕ} (hn : n < stageStart k) :
    treeSeq η₁ n = treeSeq η₂ n := by
  induction k generalizing n with
  | zero => simp [stageStart] at hn
  | succ k ih =>
    rw [stageStart] at hn
    rcases lt_or_ge n (stageStart k) with hlt | hge
    · exact ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)) hlt
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [treeSeq_stage k η₁ (by omega), treeSeq_stage k η₂ (by omega), h k (Nat.lt_succ_self k)]

private noncomputable def polyFactor (j : ℕ) : ℝ := (((j + 1 : ℕ) : ℝ) ^ 2 + 1) * 9

private noncomputable def stageBound (j : ℕ) : ℝ := (2 : ℝ) ^ (2 * (j + 1)) * polyFactor j

private lemma renyiAB_step_le (m : ℕ) (η : ℕ → ℕ+) (c : ℕ) (hc : (η m : ℕ) ≤ c) :
    (mobiusAB true (m + 1) η).2 ≤ ((c : ℝ) + 1) * (mobiusAB true m η).2 := by
  simp only [mobiusAB, ↓reduceIte]
  have h12 := (mobiusAB_bounds true m η).2.1
  have h2_nn : 0 ≤ (mobiusAB true m η).2 := by linarith [(mobiusAB_bounds true m η).1]
  have hkr : ((η m : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  nlinarith

private lemma renyiAB_block_le_three {m : ℕ} (r : ℕ) {η : ℕ → ℕ+}
    (h : ∀ i < r, (η (m + i) : ℕ) ≤ 3) :
    (mobiusAB true (m + r) η).2 ≤ (4 : ℝ) ^ r * (mobiusAB true m η).2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := renyiAB_step_le (m + r) η 3 (h r (Nat.lt_succ_self r))
    norm_num at hstep
    rw [← add_assoc, pow_succ']
    nlinarith [ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]

private lemma renyiAB_block_one_le (m r : ℕ) {η : ℕ → ℕ+} (h : ∀ i < r, η (m + i) = 1) :
    (mobiusAB true (m + r) η).2 ≤ ((r : ℝ) + 1) * (mobiusAB true m η).2 := by
  have hpair : mobiusAB true (m + r) η =
      ((mobiusAB true m η).1, (mobiusAB true m η).2 + (r : ℝ) * (mobiusAB true m η).1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← add_assoc]
      simp only [mobiusAB, ↓reduceIte, ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi),
        h r (Nat.lt_succ_self r), PNat.val_ofNat, Nat.cast_one, sub_self, zero_mul, add_zero,
        one_mul, Nat.cast_add]
      ext <;> ring
  rw [hpair]
  have h12 := (mobiusAB_bounds true m η).2.1
  nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))]

private lemma renyiAB_stage_step (k : ℕ) (η : ∀ m : ℕ, Fin (2 ^ (m + 1))) :
    (mobiusAB true (stageStart (k + 1)) (treeSeq η)).2 ≤
      stageBound k * (mobiusAB true (stageStart k) (treeSeq η)).2 := by
  set s₀ := stageStart k
  set s₁ := s₀ + (k + 1)
  set s₂ := s₁ + (k + 1) ^ 2
  have hs₃ : s₂ + 2 = stageStart (k + 1) := by
    rw [stageStart]; dsimp [s₂, s₁, s₀, stageLen]; ring
  have hb1 : (mobiusAB true s₁ (treeSeq η)).2 ≤
      (4 : ℝ) ^ (k + 1) * (mobiusAB true s₀ (treeSeq η)).2 := by
    refine renyiAB_block_le_three (k + 1) fun i hi ↦ ?_
    rw [treeSeq_stage k η (by dsimp [stageLen]; omega), stageWord, dite_eq_left hi]
    exact digitChoice_le_three k (η k) ⟨i, hi⟩
  have hb2 : (mobiusAB true s₂ (treeSeq η)).2 ≤
      (((k + 1 : ℕ) : ℝ) ^ 2 + 1) * (mobiusAB true s₁ (treeSeq η)).2 := by
    have h := renyiAB_block_one_le s₁ ((k + 1) ^ 2) (η := treeSeq η) fun i hi ↦ ?_
    · simpa only [Nat.cast_pow] using h
    · rw [add_assoc, treeSeq_stage k η (by dsimp [stageLen]; omega)]
      dsimp only [stageWord]; rw [dite_eq_right (by omega), ite_eq_left (by omega)]
  have hb3_val : ∀ t < 2, treeSeq η (s₂ + t) = 2 := fun t ht ↦ by
    rw [show s₂ + t = s₀ + ((k + 1) + (k + 1) ^ 2 + t) by ring,
      treeSeq_stage k η (by dsimp [stageLen]; omega)]
    dsimp only [stageWord]; rw [dite_eq_right (by omega), ite_eq_right (by omega)]
  have hs3_a : (mobiusAB true (s₂ + 1) (treeSeq η)).2 ≤ 3 * (mobiusAB true s₂ (treeSeq η)).2 := by
    have h := renyiAB_step_le s₂ (treeSeq η) 2
      (by rw [show s₂ = s₂ + 0 by rfl, hb3_val 0 (by omega)]; norm_num)
    norm_num at h; exact h
  have hs3_b : (mobiusAB true (s₂ + 2) (treeSeq η)).2 ≤
      3 * (mobiusAB true (s₂ + 1) (treeSeq η)).2 := by
    have h := renyiAB_step_le (s₂ + 1) (treeSeq η) 2 (by rw [hb3_val 1 (by omega)]; norm_num)
    norm_num at h; exact h
  rw [← hs₃]
  have h4_eq : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (2 * (k + 1)) := by rw [pow_mul]; norm_num
  have hpoly_nn : 0 ≤ polyFactor k := by dsimp [polyFactor]; positivity
  calc (mobiusAB true (s₂ + 2) (treeSeq η)).2
      ≤ 3 * (mobiusAB true (s₂ + 1) (treeSeq η)).2 := hs3_b
    _ ≤ 3 * (3 * (mobiusAB true s₂ (treeSeq η)).2) := by gcongr
    _ ≤ 3 * (3 * ((((k + 1 : ℕ) : ℝ) ^ 2 + 1) * (mobiusAB true s₁ (treeSeq η)).2)) := by gcongr
    _ = polyFactor k * (mobiusAB true s₁ (treeSeq η)).2 := by dsimp [polyFactor]; ring
    _ ≤ polyFactor k * ((2 : ℝ) ^ (2 * (k + 1)) * (mobiusAB true s₀ (treeSeq η)).2) := by
        rw [← h4_eq]; exact mul_le_mul_of_nonneg_left hb1 hpoly_nn
    _ = stageBound k * (mobiusAB true s₀ (treeSeq η)).2 := by dsimp [stageBound]; ring

private lemma renyiAB_stageStart_le (k : ℕ) (η : ∀ m : ℕ, Fin (2 ^ (m + 1))) :
    (mobiusAB true (stageStart k) (treeSeq η)).2 ≤ ∏ j ∈ Finset.range k, stageBound j := by
  induction k with
  | zero => simp [stageStart, mobiusAB]
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_comm]
    exact (renyiAB_stage_step k η).trans
      (mul_le_mul_of_nonneg_left ih (by dsimp [stageBound, polyFactor]; positivity))

private def prefixWord (n : ℕ) (σ : ℕ → ℕ+) : Fin n → ℕ+ := fun j ↦ σ j.1

private lemma prefixWord_succ (n : ℕ) (σ : ℕ → ℕ+) :
    prefixWord (n + 1) σ = Fin.snoc (prefixWord n σ) (σ n) := by
  ext j; cases j using Fin.lastCases <;> simp [prefixWord]

private lemma snoc_lt {n : ℕ} (w : Fin n → ℕ+) (a : ℕ+) {i : ℕ} (hi : i < n) :
    Fin.snoc (α := fun _ ↦ ℕ+) w a ⟨i, Nat.lt_succ_of_lt hi⟩ = w ⟨i, hi⟩ :=
  Fin.snoc_castSucc (α := fun _ ↦ ℕ+) a w ⟨i, hi⟩

private lemma cylinder_prefix_subset (M : MarkovRenyiMap) {m n : ℕ} (hmn : m ≤ n) (σ : ℕ → ℕ+) :
    M.cylinder (prefixWord n σ) ⊆ M.cylinder (prefixWord m σ) := fun _ hx ↦
  (M.mem_cylinder_iff).mpr fun j ↦ (M.mem_cylinder_iff).mp hx ⟨j.1, lt_of_lt_of_le j.2 hmn⟩

private noncomputable def treeA (k : ℕ) (η : ∀ j : ℕ, Fin (2 ^ (j + 1))) : ℝ :=
  if k = 0 then 0 else renyiMap.cylLeft (prefixWord (stageStart k) (treeSeq η))

private noncomputable def treeB (k : ℕ) (η : ∀ j : ℕ, Fin (2 ^ (j + 1))) : ℝ :=
  if k = 0 then 1 else renyiMap.cylRight (prefixWord (stageStart k) (treeSeq η))

private lemma treeA_le_treeB (k : ℕ) (η : ∀ j : ℕ, Fin (2 ^ (j + 1))) :
    treeA k η ≤ treeB k η := by
  cases k with
  | zero => simp [treeA, treeB]
  | succ k =>
    exact (renyiMap.cylLeft_lt_cylRight (by have := four_mul_le_stageStart (k + 1); omega) _).le

private lemma treeIcc_succ_subset (k : ℕ) (η : ∀ j : ℕ, Fin (2 ^ (j + 1))) :
    Icc (treeA (k + 1) η) (treeB (k + 1) η) ⊆ Icc (treeA k η) (treeB k η) := by
  cases k with
  | zero =>
    have hs : 1 ≤ stageStart 1 := by have := four_mul_le_stageStart 1; omega
    exact fun x hx ↦
      ⟨(renyiMap.cylLeft_nonneg hs _).trans hx.1, hx.2.trans (renyiMap.cylRight_le_one hs _)⟩
  | succ k =>
    have hs1 : 1 ≤ stageStart (k + 1) := by have := four_mul_le_stageStart (k + 1); omega
    have hs2 : 1 ≤ stageStart (k + 2) := by have := four_mul_le_stageStart (k + 2); omega
    simp only [treeA, treeB, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [← renyiMap.closure_cylinder_eq_Icc hs2, ← renyiMap.closure_cylinder_eq_Icc hs1]
    exact closure_mono (cylinder_prefix_subset renyiMap
      (by rw [stageStart]; exact Nat.le_add_right _ _) (treeSeq η))

private lemma treeA_mono (k : ℕ) (η : ∀ j : ℕ, Fin (2 ^ (j + 1))) :
    treeA k η ≤ treeA (k + 1) η :=
  (treeIcc_succ_subset k η (left_mem_Icc.mpr (treeA_le_treeB (k + 1) η))).1

private lemma treeB_anti (k : ℕ) (η : ∀ j : ℕ, Fin (2 ^ (j + 1))) :
    treeB (k + 1) η ≤ treeB k η :=
  (treeIcc_succ_subset k η (right_mem_Icc.mpr (treeA_le_treeB (k + 1) η))).2

private lemma treeA_dep (k : ℕ) (η η' : ∀ j : ℕ, Fin (2 ^ (j + 1)))
    (h : ∀ j < k, η j = η' j) : treeA k η = treeA k η' := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [treeA, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 1; ext j; exact treeSeq_congr h j.2

private lemma treeB_dep (k : ℕ) (η η' : ∀ j : ℕ, Fin (2 ^ (j + 1)))
    (h : ∀ j < k, η j = η' j) : treeB k η = treeB k η' := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [treeB, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 1; ext j; exact treeSeq_congr h j.2

private lemma mem_cylinder_of_mem_tree {η : ∀ j : ℕ, Fin (2 ^ (j + 1))} {x : ℝ}
    (hx : ∀ k : ℕ, x ∈ Icc (treeA k η) (treeB k η)) (n : ℕ) :
    x ∈ renyiMap.cylinder (prefixWord n (treeSeq η)) := by
  have hs_ge : 4 * (n + 1) ≤ stageStart (n + 1) := four_mul_le_stageStart (n + 1)
  set m := stageStart (n + 1) - 1
  have hm_val : treeSeq η m = 2 := by
    have hsm : m = stageStart n + ((n + 1) + (n + 1) ^ 2 + 1) := by
      simp only [stageStart, stageLen, m]; omega
    rw [hsm, treeSeq_stage n η (by dsimp [stageLen]; omega)]
    dsimp only [stageWord]; rw [dite_eq_right (by omega), ite_eq_right (by omega)]
  have hp_eq : prefixWord (stageStart (n + 1)) (treeSeq η) =
      Fin.snoc (prefixWord m (treeSeq η)) 2 := by
    have h1 : prefixWord (m + 1) (treeSeq η) = Fin.snoc (prefixWord m (treeSeq η)) 2 := by
      rw [prefixWord_succ, hm_val]
    exact h1
  have hxn1 : x ∈ Icc (renyiMap.cylLeft (Fin.snoc (prefixWord m (treeSeq η)) 2))
      (renyiMap.cylRight (Fin.snoc (prefixWord m (treeSeq η)) 2)) := by
    have h0 := hx (n + 1)
    simp only [treeA, treeB, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h0
    rwa [hp_eq] at h0
  exact cylinder_prefix_subset renyiMap (by omega : n ≤ m) (treeSeq η)
    (Icc_cyl_snoc_two_subset_cylinder (by omega : 1 ≤ m) (prefixWord m (treeSeq η)) hxn1)

private lemma exists_stageStart_interval (n : ℕ) :
    ∃ k : ℕ, stageStart k ≤ n ∧ n < stageStart (k + 1) := by
  have hex : ∃ m : ℕ, n < stageStart m :=
    ⟨n + 1, by have := four_mul_le_stageStart (n + 1); omega⟩
  classical
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by
    intro h0; have := Nat.find_spec hex; rw [h0, stageStart] at this; omega)
  have hk' : Nat.find hex = k + 1 := hk
  have hlt : n < stageStart (k + 1) := by have hspec := Nat.find_spec hex; rwa [← hk']
  exact ⟨k, by_contra fun h ↦ Nat.find_min hex (m := k) (by omega) (not_le.mp h), hlt⟩

private lemma log_prod_stageBound_le (k : ℕ) :
    Real.log (∏ j ∈ Finset.range (k + 1), stageBound j) ≤ 22 * ((k : ℝ) + 1) ^ 2 := by
  have hlog_stage_le : ∀ j ∈ Finset.range (k + 1),
      Real.log (stageBound j) ≤ 22 * ((k : ℝ) + 1) := fun j hj ↦ by
    have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : j + 1 ≤ k + 1 := by have := Finset.mem_range.mp hj; omega
      exact_mod_cast this
    have hlog4 : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlog4_mul : ((j : ℝ) + 1) * Real.log 4 ≤ 4 * ((k : ℝ) + 1) :=
      (mul_le_mul hj1 hlog4 (Real.log_nonneg (by norm_num)) (by positivity)).trans_eq (by ring)
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hlog_poly : Real.log (polyFactor j) ≤ 6 * ((k : ℝ) + 2) := by
      have hpoly_le : polyFactor j ≤ (3 * ((k : ℝ) + 2)) ^ 2 := by
        dsimp [polyFactor]; push_cast; nlinarith
      have h1 := Real.log_le_log (by dsimp [polyFactor]; positivity) hpoly_le
      rw [Real.log_pow, Nat.cast_ofNat] at h1
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 3 * ((k : ℝ) + 2))]
    have hsb_eq : stageBound j = 4 ^ (j + 1) * polyFactor j := by
      dsimp [stageBound]; rw [pow_mul]; norm_num
    rw [hsb_eq, Real.log_mul (by positivity) (by dsimp [polyFactor]; positivity), Real.log_pow]
    push_cast; linarith
  calc Real.log (∏ j ∈ Finset.range (k + 1), stageBound j)
      = ∑ j ∈ Finset.range (k + 1), Real.log (stageBound j) :=
          Real.log_prod fun j _ ↦ by dsimp [stageBound, polyFactor]; positivity
    _ ≤ ∑ _j ∈ Finset.range (k + 1), 22 * ((k : ℝ) + 1) := Finset.sum_le_sum hlog_stage_le
    _ = 22 * ((k : ℝ) + 1) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

private lemma mem_lyapunovLevelSet_zero_of_mem_tree {η : ∀ j : ℕ, Fin (2 ^ (j + 1))} {x : ℝ}
    (hx : ∀ k : ℕ, x ∈ Icc (treeA k η) (treeB k η)) :
    x ∈ renyiMap.lyapunovLevelSet 0 := by
  have hcyl : ∀ n : ℕ, x ∈ renyiMap.cylinder (prefixWord n (treeSeq η)) :=
    mem_cylinder_of_mem_tree hx
  have hrep : x ∈ renyiMap.repeller := (renyiMap.mem_repeller_iff).mpr fun n ↦
    (renyiMap.mem_openUnion_iff).mpr
      ⟨treeSeq η n, (renyiMap.mem_cylinder_iff).mp (hcyl (n + 1)) ⟨n, Nat.lt_succ_self n⟩⟩
  refine ⟨hrep, ?_⟩
  have hreal : Tendsto (fun n : ℕ ↦ Real.log |deriv (renyiMap.toFun^[n]) x| / (n : ℝ))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hε (by norm_num : (0 : ℝ) < 1056))
    refine ⟨max 4 (32 * (M + 1) ^ 3), fun n hn ↦ ?_⟩
    have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
    have hnM : 32 * (M + 1) ^ 3 ≤ n := (le_max_right _ _).trans hn
    obtain ⟨k, hsk_le, hn_lt_sk1⟩ := exists_stageStart_interval n
    have hk_pos : 1 ≤ k := by
      by_contra hk0; have hk0' : k = 0 := by omega
      subst hk0'; simp only [stageStart, stageLen, zero_add] at hn_lt_sk1; omega
    have hMk : M + 1 ≤ k := by
      by_contra hlt
      have h2 : (k + 1) ^ 3 ≤ (M + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h3 := stageStart_le_four_mul_cube (k + 1); omega
    set w := prefixWord n (treeSeq η)
    have hderiv := deriv_bounds_of_mobiusRep (by omega : 1 ≤ n)
      (lt_of_lt_of_le zero_lt_one (mobiusAB_bounds true n (extendWord w)).1)
      (mobiusAB_bounds true n (extendWord w)).2.1
      (renyiMap_mobius n w) (hcyl n)
    rw [mobiusAB_congr true (n := n) (η₁ := extendWord w) (η₂ := treeSeq η)
      fun i hi ↦ by simp [w, extendWord, prefixWord, hi]] at hderiv
    have h1_le : (1 : ℝ) ≤ |deriv (renyiMap.toFun^[n]) x| := by
      nlinarith [(mobiusAB_bounds true n (treeSeq η)).1]
    have hβ_pos : 0 < (mobiusAB true n (treeSeq η)).2 :=
      lt_of_lt_of_le zero_lt_one
        ((mobiusAB_bounds true n (treeSeq η)).1.trans (mobiusAB_bounds true n (treeSeq η)).2.1)
    have hlog_le : Real.log |deriv (renyiMap.toFun^[n]) x| ≤
        2 * Real.log (mobiusAB true n (treeSeq η)).2 := by
      have h := Real.log_le_log (by linarith) hderiv.2
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hlog_prod_le : Real.log (mobiusAB true n (treeSeq η)).2 ≤ 22 * ((k : ℝ) + 1) ^ 2 :=
      (Real.log_le_log hβ_pos ((mobiusAB_snd_mono true hn_lt_sk1.le (treeSeq η)).trans
        (renyiAB_stageStart_le (k + 1) η))).trans (log_prod_stageBound_le k)
    have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_low : (k : ℝ) ^ 3 / 6 ≤ (n : ℝ) := by
      have h1 : (k : ℝ) ^ 3 ≤ 6 * (stageStart k : ℝ) := by
        exact_mod_cast cube_le_six_mul_stageStart k
      have h2 : (stageStart k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsk_le
      linarith
    have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      linarith
    have hM_le : ((M : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hMk
    have hratio_le : Real.log |deriv (renyiMap.toFun^[n]) x| / (n : ℝ) ≤
        1056 * (1 / ((M : ℝ) + 1)) := by
      calc Real.log |deriv (renyiMap.toFun^[n]) x| / (n : ℝ)
          ≤ (2 * (22 * ((k : ℝ) + 1) ^ 2)) / ((k : ℝ) ^ 3 / 6) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hn_low
        _ = 264 * ((k : ℝ) + 1) ^ 2 / (k : ℝ) ^ 3 := by ring
        _ ≤ 264 * (2 * (k : ℝ)) ^ 2 / (k : ℝ) ^ 3 := by gcongr
        _ = 1056 * (1 / (k : ℝ)) := by field_simp [hk_rpos.ne']; ring
        _ ≤ 1056 * (1 / ((M : ℝ) + 1)) := by gcongr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg h1_le) hn_rpos.le)]
    exact hratio_le.trans_lt ((lt_div_iff₀' (by norm_num)).mp hM)
  simpa only [ENNReal.ofReal_zero, EReal.coe_ennreal_zero, EReal.coe_zero] using
    EReal.tendsto_coe.mpr hreal

/-- Zero belongs to the classical Lyapunov spectrum domain of `renyiMap`. -/
theorem zero_mem_renyiMap_lyapunovSpectrumDomain :
    (0 : ℝ) ∈ renyiMap.lyapunovSpectrumDomain := by
  refine ⟨le_rfl, ?_⟩
  rw [ENNReal.ofReal_zero]
  let η₀ : ∀ j : ℕ, Fin (2 ^ (j + 1)) := fun _ ↦ ⟨0, by positivity⟩
  exact ⟨MeasureTheory.cantorTreeLimit treeA η₀, mem_lyapunovLevelSet_zero_of_mem_tree fun k ↦
    MeasureTheory.cantorTreeLimit_mem_Icc treeA_le_treeB treeA_mono treeB_anti η₀ k⟩

/-! ### Section 4: Dimension lower bound `1 / 4` at `α = 0` (Theorem 1.5 boundary) -/

private noncomputable def treeEps (k : ℕ) : ℝ :=
  (3 * ∏ j ∈ Finset.range (k + 1), stageBound j)⁻¹ ^ 2

private lemma treeEps_pos (k : ℕ) : 0 < treeEps k := by
  dsimp [treeEps, stageBound, polyFactor]; positivity

private lemma treeEps_antitone (k : ℕ) : treeEps (k + 1) ≤ treeEps k := by
  dsimp [treeEps]
  have h1 : (1 : ℝ) ≤ stageBound (k + 1) := by
    dsimp [stageBound, polyFactor]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (k + 1 + 1)) := one_le_pow₀ (by norm_num)
    have h9 : (1 : ℝ) ≤ (((k + 1 + 1 : ℕ) : ℝ) ^ 2 + 1) * 9 := by
      linarith [sq_nonneg (((k + 1 + 1 : ℕ) : ℝ))]
    nlinarith
  have hprod_pos : 0 < 3 * ∏ j ∈ Finset.range (k + 1), stageBound j :=
    mul_pos (by norm_num) (Finset.prod_pos fun j _ ↦ by dsimp [stageBound, polyFactor]; positivity)
  have hprod_le : 3 * ∏ j ∈ Finset.range (k + 1), stageBound j ≤
      3 * ∏ j ∈ Finset.range (k + 2), stageBound j := by
    conv_rhs => rw [Finset.prod_range_succ, ← mul_assoc]
    exact le_mul_of_one_le_right hprod_pos.le h1
  exact pow_le_pow_left₀ (inv_nonneg.mpr (hprod_pos.le.trans hprod_le))
    (inv_anti₀ hprod_pos hprod_le) 2

private lemma tree_hsep_ordered (k : ℕ) (η₁ η₂ : ∀ j : ℕ, Fin (2 ^ (j + 1)))
    (hpre' : ∀ j < k, η₁ j = η₂ j) (t₀ : ℕ) (ht₀ : t₀ < k + 1)
    (hmin : ∀ s < t₀, ∀ hs : s < k + 1,
      digitChoice k (η₁ k) ⟨s, hs⟩ = digitChoice k (η₂ k) ⟨s, hs⟩)
    (h1 : digitChoice k (η₁ k) ⟨t₀, ht₀⟩ = 1)
    (h3 : digitChoice k (η₂ k) ⟨t₀, ht₀⟩ = 3)
    {x₁ : ℝ} (hx₁ : x₁ ∈ Icc (treeA (k + 1) η₁) (treeB (k + 1) η₁))
    {x₂ : ℝ} (hx₂ : x₂ ∈ Icc (treeA (k + 1) η₂) (treeB (k + 1) η₂)) :
    treeEps k ≤ |x₁ - x₂| := by
  set m := stageStart k + t₀
  set U : Fin m → ℕ+ := prefixWord m (treeSeq η₁)
  have hU_eq : prefixWord m (treeSeq η₂) = U := by
    ext j
    have hjm : j.1 < stageStart k + t₀ := j.2
    rcases lt_or_ge j.1 (stageStart k) with hlt | hge
    · exact (treeSeq_congr hpre' hlt).symm
    · obtain ⟨s, hs_eq⟩ := Nat.exists_eq_add_of_le hge
      have hst : s < t₀ := by omega
      have hsk : s < k + 1 := hst.trans ht₀
      have hsL : s < stageLen k := by dsimp [stageLen]; omega
      simp only [prefixWord, U, hs_eq]
      rw [treeSeq_stage k η₂ hsL, treeSeq_stage k η₁ hsL]
      simp only [stageWord, dite_eq_left hsk]
      exact (hmin s hst hsk).symm
  have htL0 : t₀ < stageLen k := by dsimp [stageLen]; omega
  have hval1 : treeSeq η₁ m = 1 := by
    simp only [m, treeSeq_stage k η₁ htL0, stageWord, dite_eq_left ht₀, h1]
  have hval2 : treeSeq η₂ m = 3 := by
    simp only [m, treeSeq_stage k η₂ htL0, stageWord, dite_eq_left ht₀, h3]
  have hm1_le : m + 1 ≤ stageStart (k + 1) := by rw [stageStart]; dsimp [m, stageLen]; omega
  have hs_k1 : 1 ≤ stageStart (k + 1) := by have := four_mul_le_stageStart (k + 1); omega
  have hx₁_cyl : x₁ ∈ closure (renyiMap.cylinder (Fin.snoc (α := fun _ ↦ ℕ+) U 1)) := by
    simp only [treeA, treeB, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hx₁
    rw [← renyiMap.closure_cylinder_eq_Icc hs_k1] at hx₁
    rw [show Fin.snoc (α := fun _ ↦ ℕ+) U 1 = prefixWord (m + 1) (treeSeq η₁) by
      rw [prefixWord_succ, hval1]]
    exact closure_mono (cylinder_prefix_subset renyiMap hm1_le (treeSeq η₁)) hx₁
  have hx₂_cyl : x₂ ∈ closure (renyiMap.cylinder (Fin.snoc (α := fun _ ↦ ℕ+) U 3)) := by
    simp only [treeA, treeB, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hx₂
    rw [← renyiMap.closure_cylinder_eq_Icc hs_k1] at hx₂
    rw [show Fin.snoc (α := fun _ ↦ ℕ+) U 3 = prefixWord (m + 1) (treeSeq η₂) by
      rw [← hU_eq, prefixWord_succ, hval2]]
    exact closure_mono (cylinder_prefix_subset renyiMap hm1_le (treeSeq η₂)) hx₂
  set V : Fin (m + 1) → ℕ+ := Fin.snoc U 2
  have hdiam_le : Metric.diam (renyiMap.cylinder V) ≤ |x₁ - x₂| :=
    renyiMap.cylinder_snoc_separated U (k₁ := 1) (k₂ := 3) (by norm_num) hx₁_cyl hx₂_cyl
  have habV : renyiMap.cylLeft V < renyiMap.cylRight V :=
    renyiMap.cylLeft_lt_cylRight (Nat.succ_pos m) V
  obtain ⟨_, _, hIcc_sub, hc1⟩ :=
    renyiMap.exists_isOpen_contDiffOn_branchComp (Nat.succ_pos m) V
  obtain ⟨c, hc_mem, hslope⟩ := exists_deriv_eq_slope (renyiMap.branchComp V) habV
    (hc1.continuousOn.mono hIcc_sub)
    ((hc1.differentiableOn one_ne_zero).mono (Ioo_subset_Icc_self.trans hIcc_sub))
  have hc_cyl : c ∈ renyiMap.cylinder V := by
    rw [renyiMap.cylinder_eq_Ioo (Nat.succ_pos m) V]; exact hc_mem
  have hderiv_eq : deriv (renyiMap.toFun^[m + 1]) c = deriv (renyiMap.branchComp V) c :=
    (Filter.eventuallyEq_of_mem ((renyiMap.isOpen_cylinder V).mem_nhds hc_cyl)
      (renyiMap.iterate_eqOn_branchComp V)).deriv_eq
  have hcomp_deriv :
      |deriv (renyiMap.branchComp V) c| = (Metric.diam (renyiMap.cylinder V))⁻¹ := by
    rw [hslope, abs_div, abs_branchComp_cylRight_sub_cylLeft (Nat.succ_pos m) V,
      abs_of_pos (sub_pos.mpr habV), renyiMap.diam_cylinder_eq (Nat.succ_pos m) V, one_div]
  have hc_bnd := deriv_bounds_of_mobiusRep (Nat.succ_pos m)
    (lt_of_lt_of_le zero_lt_one (mobiusAB_bounds true (m + 1) (extendWord V)).1)
    (mobiusAB_bounds true (m + 1) (extendWord V)).2.1
    (renyiMap_mobius (m + 1) V) hc_cyl
  rw [hderiv_eq, hcomp_deriv] at hc_bnd
  set ηV := extendWord V
  have hpreV : (mobiusAB true m ηV).2 = (mobiusAB true m (treeSeq η₁)).2 :=
    congrArg Prod.snd (mobiusAB_congr true fun i hi ↦ by
      simp only [ηV, extendWord, Nat.lt_succ_of_lt hi, ↓reduceDIte]; exact snoc_lt U 2 hi)
  have hm_bnd : (mobiusAB true m ηV).2 ≤ ∏ j ∈ Finset.range (k + 1), stageBound j :=
    hpreV ▸ (mobiusAB_snd_mono true (by omega : m ≤ stageStart (k + 1)) (treeSeq η₁)).trans
      (renyiAB_stageStart_le (k + 1) η₁)
  have hstep1 : (mobiusAB true (m + 1) ηV).2 ≤ 3 * (mobiusAB true m ηV).2 := by
    have hm_val : ηV m = 2 := by
      simp only [ηV, extendWord, Nat.lt_succ_self, ↓reduceDIte]
      exact Fin.snoc_last (α := fun _ ↦ ℕ+) 2 U
    have h := renyiAB_step_le m ηV 2 (by rw [hm_val]; norm_num)
    norm_num at h; exact h
  have hβV_le : (mobiusAB true (m + 1) ηV).2 ≤
      3 * ∏ j ∈ Finset.range (k + 1), stageBound j := by linarith
  have hβV_pos : 0 < (mobiusAB true (m + 1) ηV).2 :=
    lt_of_lt_of_le zero_lt_one ((mobiusAB_bounds true (m + 1) ηV).1.trans
      (mobiusAB_bounds true (m + 1) ηV).2.1)
  have hinv_pos : 0 < (Metric.diam (renyiMap.cylinder V))⁻¹ :=
    inv_pos.mpr (renyiMap.diam_cylinder_pos (Nat.succ_pos m) V)
  have hinv_le : treeEps k ≤ Metric.diam (renyiMap.cylinder V) := by
    have hle := inv_anti₀ hinv_pos (hc_bnd.2.trans (pow_le_pow_left₀ hβV_pos.le hβV_le 2))
    rwa [inv_inv, ← inv_pow] at hle
  exact hinv_le.trans hdiam_le

private lemma tree_hsep (k : ℕ) (η η' : ∀ j : ℕ, Fin (2 ^ (j + 1)))
    (hpre : ∀ j < k, η j = η' j) (hne : η k ≠ η' k)
    {x : ℝ} (hx : x ∈ Icc (treeA (k + 1) η) (treeB (k + 1) η))
    {y : ℝ} (hy : y ∈ Icc (treeA (k + 1) η') (treeB (k + 1) η')) :
    treeEps k ≤ |x - y| := by
  obtain ⟨t₀, ht₀, hne_dig⟩ := exists_ne_digitChoice hne
  have hex : ∃ s : ℕ, ∃ hs : s < k + 1,
      digitChoice k (η k) ⟨s, hs⟩ ≠ digitChoice k (η' k) ⟨s, hs⟩ := ⟨t₀, ht₀, hne_dig⟩
  classical
  let t := Nat.find hex
  have ht_spec := Nat.find_spec hex
  have ht_min : ∀ s < t, ∀ hs : s < k + 1,
      digitChoice k (η k) ⟨s, hs⟩ = digitChoice k (η' k) ⟨s, hs⟩ := fun s hs hsk ↦
    by_contra fun hne' ↦ Nat.find_min hex hs ⟨hsk, hne'⟩
  obtain h1_1 | h1_3 := digitChoice_one_or_three k (η k) ⟨t, ht_spec.1⟩ <;>
    obtain h2_1 | h2_3 := digitChoice_one_or_three k (η' k) ⟨t, ht_spec.1⟩
  · exact absurd (h1_1.trans h2_1.symm) ht_spec.2
  · exact tree_hsep_ordered k η η' hpre t ht_spec.1 ht_min h1_1 h2_3 hx hy
  · rw [abs_sub_comm]
    exact tree_hsep_ordered k η' η (fun j hj ↦ (hpre j hj).symm) t ht_spec.1
      (fun s hs hsk ↦ (ht_min s hs hsk).symm) h2_1 h1_3 hy hx
  · exact absurd (h1_3.trans h2_3.symm) ht_spec.2

private lemma prod_two_pow_two_mul_succ (k : ℕ) :
    ∏ j ∈ Finset.range k, (2 : ℝ) ^ (2 * (j + 1)) = (2 : ℝ) ^ (k * (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih, ← pow_add]; congr 1; ring

private lemma tree_ratio_tendsto :
    Tendsto (fun k : ℕ ↦
      Real.log (∏ j ∈ Finset.range k, ((2 ^ (j + 1) : ℕ) : ℝ)) /
        (-Real.log (((2 ^ (k + 1) : ℕ) : ℝ) * treeEps k))) atTop (𝓝 (1 / 4 : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let num : ℕ → ℝ := fun k ↦ (1 + 1 / (k : ℝ)) / 2
  let rem : ℕ → ℝ := fun k ↦
    (2 * Real.log 3 + 2 * ∑ j ∈ Finset.range (k + 1), Real.log (polyFactor j)) /
      ((k : ℝ) ^ 2 * Real.log 2)
  let den : ℕ → ℝ := fun k ↦
    2 * (1 + 1 / (k : ℝ)) * (1 + 2 / (k : ℝ)) - (1 / (k : ℝ) + 1 / (k : ℝ) ^ 2) + rem k
  have hev : ∀ᶠ k : ℕ in atTop,
      Real.log (∏ j ∈ Finset.range k, ((2 ^ (j + 1) : ℕ) : ℝ)) /
        (-Real.log (((2 ^ (k + 1) : ℕ) : ℝ) * treeEps k)) = num k / den k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hD_pos : 0 < (k : ℝ) ^ 2 * Real.log 2 := mul_pos (sq_pos_of_pos hk_pos) hlog2
    have hnum_sq : (∏ j ∈ Finset.range k, ((2 ^ (j + 1) : ℕ) : ℝ)) ^ 2 =
        (2 : ℝ) ^ (k * (k + 1)) := by
      simp only [Nat.cast_pow, Nat.cast_ofNat, ← Finset.prod_pow, ← prod_two_pow_two_mul_succ k]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
    have h2_log_num : 2 * Real.log (∏ j ∈ Finset.range k, ((2 ^ (j + 1) : ℕ) : ℝ)) =
        (k : ℝ) * ((k : ℝ) + 1) * Real.log 2 := by
      have h1 := congrArg Real.log hnum_sq
      rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one] at h1
      exact h1
    have hnum_eq : Real.log (∏ j ∈ Finset.range k, ((2 ^ (j + 1) : ℕ) : ℝ)) =
        num k * ((k : ℝ) ^ 2 * Real.log 2) := by
      dsimp [num]; field_simp [hk_pos.ne']; linarith
    have hprod_sb : ∏ j ∈ Finset.range (k + 1), stageBound j =
        (2 : ℝ) ^ ((k + 1) * (k + 2)) * ∏ j ∈ Finset.range (k + 1), polyFactor j := by
      simp only [stageBound, Finset.prod_mul_distrib, prod_two_pow_two_mul_succ (k + 1)]
    have hpoly_pos : ∀ j, 0 < polyFactor j := fun j ↦ by dsimp [polyFactor]; positivity
    have hlog_sb : Real.log (∏ j ∈ Finset.range (k + 1), stageBound j) =
        (((k + 1) * (k + 2) : ℕ) : ℝ) * Real.log 2 +
          ∑ j ∈ Finset.range (k + 1), Real.log (polyFactor j) := by
      rw [hprod_sb, Real.log_mul (by positivity) (Finset.prod_pos fun j _ ↦ hpoly_pos j).ne',
        Real.log_pow, Real.log_prod fun j _ ↦ (hpoly_pos j).ne']
    have hden_eq : -Real.log (((2 ^ (k + 1) : ℕ) : ℝ) * treeEps k) =
        den k * ((k : ℝ) ^ 2 * Real.log 2) := by
      have hprod_sb_pos : 0 < ∏ j ∈ Finset.range (k + 1), stageBound j :=
        Finset.prod_pos fun j _ ↦ by dsimp [stageBound, polyFactor]; positivity
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (treeEps_pos k).ne']
      dsimp [treeEps, den, rem]
      rw [Real.log_pow, Real.log_pow, Real.log_inv,
        Real.log_mul (by norm_num) hprod_sb_pos.ne', hlog_sb]
      push_cast; field_simp [hk_pos.ne', hlog2.ne']; ring
    rw [hnum_eq, hden_eq, mul_div_mul_right _ _ hD_pos.ne']
  have hinv1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hinv2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 2
  have hinv_sq : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      hinv1.pow 2
  have hnum_tend : Tendsto num atTop (𝓝 (1 / 2 : ℝ)) := by
    dsimp [num]; simpa only [add_zero] using (tendsto_const_nhds.add hinv1).div_const 2
  have hrem_tend : Tendsto rem atTop (𝓝 0) := by
    have hsqrt_tend :
        Tendsto (fun k : ℕ ↦ (102 / Real.log 2) * (Real.sqrt (k : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (102 / Real.log 2)
    refine squeeze_zero' ?_ ?_ hsqrt_tend
    · filter_upwards [eventually_ge_atTop 1] with k _
      dsimp [rem]
      refine div_nonneg (add_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦ Real.log_nonneg ?_)))
        (by positivity)
      dsimp [polyFactor]; linarith [sq_nonneg (((j + 1 : ℕ) : ℝ))]
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hterm : ∀ j ∈ Finset.range (k + 1),
          Real.log (polyFactor j) ≤ 8 * Real.sqrt (3 * ((k : ℝ) + 2)) := fun j hj ↦ by
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
          exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j + 1 ≤ k + 1)
        have h1 := Real.log_le_log (by dsimp [polyFactor]; positivity)
          (by dsimp [polyFactor]; nlinarith : polyFactor j ≤ (3 * ((k : ℝ) + 2)) ^ 2)
        rw [Real.log_pow, Nat.cast_ofNat] at h1
        linarith [log_le_four_sqrt (by positivity : (0 : ℝ) < 3 * ((k : ℝ) + 2))]
      have hsum_le : 2 * ∑ j ∈ Finset.range (k + 1), Real.log (polyFactor j) ≤
          16 * ((k : ℝ) + 1) * Real.sqrt (3 * ((k : ℝ) + 2)) := by
        have h := Finset.sum_le_sum hterm
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h; push_cast at h; linarith
      have hsqrt_le : Real.sqrt (3 * ((k : ℝ) + 2)) ≤ 3 * Real.sqrt (k : ℝ) := by
        calc Real.sqrt (3 * ((k : ℝ) + 2)) ≤ Real.sqrt (9 * (k : ℝ)) :=
              Real.sqrt_le_sqrt (by linarith)
          _ = 3 * Real.sqrt (k : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
      have h1_le_ks : (1 : ℝ) ≤ (k : ℝ) * Real.sqrt (k : ℝ) := by
        have : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk1
        nlinarith
      have hlog3 : Real.log 3 ≤ 3 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have h2 : 16 * ((k : ℝ) + 1) * Real.sqrt (3 * ((k : ℝ) + 2)) ≤
          96 * (k : ℝ) * Real.sqrt (k : ℝ) := by
        calc 16 * ((k : ℝ) + 1) * Real.sqrt (3 * ((k : ℝ) + 2))
            ≤ 16 * (2 * (k : ℝ)) * (3 * Real.sqrt (k : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hsqrt_le
                (Real.sqrt_nonneg _) (by positivity)
          _ = 96 * (k : ℝ) * Real.sqrt (k : ℝ) := by ring
      have hdiv_eq : Real.sqrt (k : ℝ) / (k : ℝ) = (Real.sqrt (k : ℝ))⁻¹ := by
        have hs : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
        rw [← one_div, div_eq_div_iff hk_pos.ne' hs.ne', one_mul, Real.mul_self_sqrt hk_pos.le]
      dsimp [rem]
      calc (2 * Real.log 3 + 2 * ∑ j ∈ Finset.range (k + 1), Real.log (polyFactor j)) /
              ((k : ℝ) ^ 2 * Real.log 2)
          ≤ (102 * (k : ℝ) * Real.sqrt (k : ℝ)) / ((k : ℝ) ^ 2 * Real.log 2) :=
              div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        _ = (102 / Real.log 2) * (Real.sqrt (k : ℝ))⁻¹ := by
              rw [← hdiv_eq]; field_simp [hk_pos.ne', hlog2.ne']
  have hden_tend : Tendsto den atTop (𝓝 2) := by
    dsimp [den]
    have hmain : Tendsto (fun k : ℕ ↦
        2 * (1 + 1 / (k : ℝ)) * (1 + 2 / (k : ℝ)) - (1 / (k : ℝ) + 1 / (k : ℝ) ^ 2))
        atTop (𝓝 (2 * (1 + 0) * (1 + 0) - (0 + 0))) :=
      ((tendsto_const_nhds.add hinv1).const_mul 2 |>.mul (tendsto_const_nhds.add hinv2)).sub
        (hinv1.add hinv_sq)
    simpa only [add_zero, mul_one, sub_zero] using hmain.add hrem_tend
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) / 2 by norm_num]
  exact hnum_tend.div hden_tend (by norm_num)

/-- The Hausdorff dimension of `renyiMap.lyapunovLevelSet 0` is at least `1 / 4`. -/
theorem renyiMap_lyapunovSpectrum_zero_pos :
    ENNReal.ofReal (1 / 4) ≤ renyiMap.lyapunovSpectrum 0 := by
  refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
  have hx_ne : x ≠ ⊤ := (hx.trans ENNReal.ofReal_lt_top).ne
  have hx_lt : x.toReal < 1 / 4 := by
    rw [← ENNReal.ofReal_toReal hx_ne] at hx
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hx
  have hle_s := MeasureTheory.ofReal_le_dimH_of_lt_liminf_cantor_tree_gaps
    (m := fun j ↦ 2 ^ (j + 1)) (a := treeA) (b := treeB) (ε := treeEps)
    (fun j ↦ Nat.one_lt_two_pow (Nat.succ_ne_zero j))
    treeA_le_treeB treeA_mono treeB_anti treeA_dep treeB_dep
    treeEps_pos treeEps_antitone tree_hsep
    (fun _ _ hmem ↦ mem_lyapunovLevelSet_zero_of_mem_tree hmem)
    (tree_ratio_tendsto.liminf_eq ▸ hx_lt)
  rwa [ENNReal.ofReal_toReal hx_ne] at hle_s

end Papers.arxiv_2506_16291
