module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Rezzouk, "Criticality of the abelian
   sandpile in dimension 1", arXiv:2509.03697 (v1), https://arxiv.org/abs/2509.03697. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Probability.MarkovChain.PotentialTheory
public import Papers.arxiv_2509_03697.Defs
public import TauCeti.Probability.Process.PathLaw.FiniteMarginals
/-! # Excursion Decomposition, Finite Trap Invariance, and the Half-Line Ratio $q_n / p_n$
Formalizes Sections 4.2 and 5.1 (`arXiv:2509.03697v1`, including `expectedStoppingTime_zero_step`
and `expectedStoppingTime_one_eq`). -/
@[expose] public section
namespace Papers.arxiv_2509_03697
open Filter Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology Matrix
private lemma mD {s : Set WalkState} : MeasurableSet s := MeasurableSet.of_discrete
private lemma three_mul_inv : (3 : ℝ≥0∞) * 3⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
private alias mC := measurable_of_countable
private alias hit_le_super := Kernel.meanSetHittingTime_le_of_superharmonic
private alias hit_eq_step := Kernel.meanSetHittingTime_eq_one_add_lintegral
private alias hit_eq_zero := Kernel.meanSetHittingTime_eq_zero_of_mem
private alias ent_le_dir := Kernel.entranceProb_le_of_exterior_dirichlet
private alias ent_eq_step := Kernel.entranceProb_eq_transitionOp_of_notMem
private alias ent_eq_one := Kernel.entranceProb_eq_one_of_mem
private alias ent_le_one := Kernel.entranceProb_le_one
private alias lint_mem := lintegral_trappedWalkKernel_site_of_mem
private alias lint_notMem := lintegral_trappedWalkKernel_site_of_notMem
private alias mem_posExit := siteState_mem_posHalfLineExitSet_iff
private alias mem_negExit := siteState_mem_negHalfLineExitSet_iff
private alias mem_intExit := siteState_mem_intervalExitSet_iff
private alias sink_posExit := sinkState_mem_posHalfLineExitSet
private alias sink_intExit := sinkState_mem_intervalExitSet
local notation "κW" => trappedWalkKernel
local notation "τPos" => expectedPosHalfLineTime
local notation "τNeg" => expectedNegHalfLineTime
local notation "τInt" => expectedIntervalStoppingTime
local notation "τE" => expectedStoppingTime
local notation "Apos" => posHalfLineExitSet
local notation "Aneg" => negHalfLineExitSet
local notation "Aint" => intervalExitSet
local notation "Dseq" => trapSetOfSeq
local notation "ofR" => ENNReal.ofReal
local notation "S₀" => ({siteState 0} : Set WalkState)
local notation "hitA" => hittingAfter (fun n ω ↦ ω n)
local notation "toE" => ENat.toENNReal
local notation "sS" => siteState
local notation "kS" => sinkState
/-- Extended trap sequence $x_0(k)$ with $x_0(0) = 0$ and $x_0(k) = x_k$ for $k \ge 1$. -/
def x₀ (x : ℕ → ℤ) (k : ℕ) : ℤ := if k = 0 then 0 else x k
@[simp, grind =] theorem x₀_zero (x) : x₀ x 0 = 0 := rfl
theorem x₀_of_ne_zero (x) {k} (hk : k ≠ 0) : x₀ x k = x k := ite_eq_right hk
theorem x₀_of_one_le (x) {k} (hk : 1 ≤ k) : x₀ x k = x k := x₀_of_ne_zero x (by omega)
@[simp] theorem x₀_succ (x k) : x₀ x (k + 1) = x (k + 1) := rfl
theorem IsTrapSeq.x₀_lt_succ {x} (hx : IsTrapSeq x) (k : ℕ) : x₀ x k < x₀ x (k + 1) := by
  cases k with | zero => simpa using hx.1 | succ k => exact hx.2 (k + 1) (by omega)
theorem IsTrapSeq.strictMono_x₀ {x} (hx : IsTrapSeq x) : StrictMono (x₀ x) :=
    strictMono_nat_of_lt_succ hx.x₀_lt_succ
theorem IsTrapSeq.x₀_nonneg {x} (hx : IsTrapSeq x) (k : ℕ) : 0 ≤ x₀ x k := by
  simpa using hx.strictMono_x₀.monotone (Nat.zero_le k)
/-- Affine trap value sequence $E_k(A) = p_k A - q_k$ for $k \ge 1$ and $E_0(A) = 0$. -/
noncomputable def trapValE (x : ℕ → ℤ) (A : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else seqP x k * A -
    seqQ x k
local notation "Etrap" => trapValE
@[simp, grind =] theorem trapValE_zero (x A) : Etrap x A 0 = 0 := rfl
theorem trapValE_of_one_le (x A) {k} (hk : 1 ≤ k) : Etrap x A k = seqP x k * A - seqQ x k :=
    ite_eq_right (by omega)
theorem trapValE_eq (x A k) : Etrap x A k = seqP x k * A - seqQ x k := by
  cases k <;> simp [trapValE]
/-- Linear coefficient $A_k = A + \sum_{i=1}^k (E_i - 1)$ on $[x_k, x_{k+1}]$. -/
noncomputable def coeffA (x : ℕ → ℤ) (A : ℝ) (k : ℕ) : ℝ := A + ∑ i ∈ Icc 1 k, (Etrap x A i - 1)
/-- Constant coefficient $B_k = -\sum_{i=1}^k x_i (E_i - 1)$ on $[x_k, x_{k+1}]$. -/
noncomputable def coeffB (x : ℕ → ℤ) (A : ℝ) (k : ℕ) : ℝ := - ∑ i ∈ Icc 1 k, ↑(x i) * (Etrap x A i -
    1)
local notation "cA" => coeffA
local notation "cB" => coeffB
@[simp, grind =] theorem coeffA_zero (x A) : cA x A 0 = A := (by simp [coeffA])
@[simp, grind =] theorem coeffB_zero (x A) : cB x A 0 = 0 := (by simp [coeffB])
private lemma sum_Icc_sub_pred (f : ℕ → ℝ) {k} (hk : 1 ≤ k) : (∑ i ∈ Icc 1 k, f i) - ∑ i ∈ Icc 1 (k
    - 1), f i = f k := by
  have hIcc : Icc 1 k = insert k (Icc 1 (k - 1)) :=
    (by ext i; simp only [mem_Icc, mem_insert]; omega); rw [hIcc, sum_insert
    (by simp only [mem_Icc]; omega), add_sub_cancel_right]
theorem coeffA_sub_pred (x A) {k} (hk : 1 ≤ k) : cA x A k - cA x A (k - 1) = Etrap x A k - 1 := by
  simp only [coeffA]; linarith [sum_Icc_sub_pred (fun i ↦ trapValE x A i - 1) hk]
theorem coeffB_sub_pred (x A) {k} (hk : 1 ≤ k) : cB x A k - cB x A (k - 1) = -↑(x k) * (Etrap x A k
    - 1) := by
  simp only [coeffB]; linarith [sum_Icc_sub_pred (fun i ↦ ↑(x i) * (trapValE x A i - 1)) hk]
theorem coeffA_mul_add_coeffB_eq_pred (x A) {k} (hk : 1 ≤ k) : coeffA x A k * ↑(x k) + cB x A k = cA
    x A (k - 1) * ↑(x k) + cB x A (k - 1) := by
  linarith [congrArg (· * (x k : ℝ)) (coeffA_sub_pred x A hk), coeffB_sub_pred x A hk]
theorem trapValE_eq_sum_Ico (x A) {k} (hk : 1 ≤ k) : Etrap x A k = -↑(x k) ^ 2 + A * ↑(x k) + ∑ i ∈
    Ico 1 k, (Etrap x A i - 1) * (↑(x k) - ↑(x i)) := by
  rw [trapValE_eq, seqP_eq x hk, seqQ_eq x hk]; have : (∑ i ∈ Ico 1 k, (↑(x k) - ↑(x i)) * seqP x i)
    * A - ∑ i ∈ Ico 1 k, (↑(x k) - ↑(x i)) * (seqQ x i + 1) = ∑ i ∈ Ico 1 k, (Etrap x A i - 1) *
    (↑(x k) - ↑(x i)) :=
    (by rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by rw [trapValE_eq]; ring);
  linarith
theorem trapValE_eq_quadratic_pred (x A) {k} (hk : 1 ≤ k) : Etrap x A k = -↑(x k) ^ 2 + cA x A (k -
    1) * ↑(x k) + cB x A (k - 1) := by
  rw [trapValE_eq_sum_Ico x A hk, coeffA, coeffB]; have h1 : Icc 1 (k - 1) = Ico 1 k :=
    (by ext i; simp only [mem_Icc, mem_Ico]; omega); have h2 : (∑ i ∈ Ico 1 k, (Etrap x A i - 1)) *
    ↑(x k) - ∑ i ∈ Ico 1 k, ↑(x i) * (Etrap x A i - 1) = ∑ i ∈ Ico 1 k, (Etrap x A i - 1) * (↑(x k)
    - ↑(x i)) := (by rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring); rw
    [h1]; linarith
theorem trapValE_eq_quadratic (x A) {k} (hk : 1 ≤ k) : trapValE x A k = -↑(x k) ^ 2 + cA x A k * ↑(x
    k) + cB x A k := by
  linarith [trapValE_eq_quadratic_pred x A hk, coeffA_mul_add_coeffB_eq_pred x A hk]
/-- Active interval index $k \ge 0$ such that $z \in \llbracket x_0(k), x_0(k+1) - 1 \rrbracket$. -/
def intervalIdx (x : ℕ → ℤ) (z : ℤ) : ℕ := ((Icc 1 z.toNat).filter fun k ↦ x k ≤ z).sup id
/-- Piecewise quadratic solution $E(z) = -z^2 + A_k z + B_k$ (`\eqref{eq:E(x)}`, line 768). -/
noncomputable def profileE (x : ℕ → ℤ) (A : ℝ) (z : ℤ) : ℝ := -↑z ^ 2 + cA x A (intervalIdx x z) *
    ↑z + cB x A (intervalIdx x z)
local notation "Eprof" => profileE
local notation "iIdx" => intervalIdx
theorem IsTrapSeq.intervalIdx_eq {x} (hx : IsTrapSeq x) {k z} (hlo : x₀ x k ≤ z) (hhi : z < x₀ x (k
    + 1)) : iIdx x z = k := by
  refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) ?_
  · rw [mem_filter, mem_Icc] at hj; change j ≤ k; by_contra hjk; have := hx.le_of_le (k := k + 1) (j
      := j) (by omega) (by omega); rw [x₀_succ] at hhi; omega
  · cases k with | zero => exact Nat.zero_le _ | succ k =>
      have := hx.le_self (k := k + 1) (by omega); have : x (k + 1) ≤ z := hlo; exact le_sup (f :=
        id) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (Int.le_toNat (by omega)).mpr (by omega)⟩, hlo⟩)
theorem IsTrapSeq.x₀_intervalIdx_le {x} (hx : IsTrapSeq x) {z} (hz : 0 ≤ z) : x₀ x (iIdx x z) ≤ z ∧
    z < x₀ x (iIdx x z + 1) := by
  set S := (Icc 1 z.toNat).filter fun k ↦ x k ≤ z; refine ⟨?_, ?_⟩
  · by_cases hS : S.Nonempty
    · obtain ⟨j, hj, hsup⟩ := exists_mem_eq_sup S hS id; change S.sup id = j at hsup; change x₀ x
        (S.sup id) ≤ z; rw [hsup]; rw [mem_filter, mem_Icc] at hj; rw [x₀_of_one_le x hj.1.1]; exact
        hj.2
    · rw [not_nonempty_iff_eq_empty] at hS; change x₀ x (S.sup id) ≤ z; rw [hS, sup_empty]; exact hz
  · rw [x₀_succ]; by_contra hle; push Not at hle; have hmem : iIdx x z + 1 ∈ S := (by
        rw [mem_filter, mem_Icc]; have := hx.le_self (k := iIdx x z + 1) (by omega); exact ⟨⟨by
          omega, (Int.le_toNat hz).mpr (by omega)⟩, hle⟩); have : iIdx x z + 1 ≤ iIdx x z := le_sup
      (f := id) hmem; omega
theorem IsTrapSeq.profileE_eq_of_mem_Icc {x} (hx : IsTrapSeq x) (A k) {z} (hlo : x₀ x k ≤ z) (hhi :
    z ≤ x₀ x (k + 1)) : Eprof x A z = -↑z ^ 2 + cA x A k * ↑z + cB x A k := by
  rcases lt_or_eq_of_le hhi with h | rfl; (· dsimp only [profileE]; rw [hx.intervalIdx_eq hlo h])
  · dsimp only [profileE]; rw [hx.intervalIdx_eq le_rfl (hx.x₀_lt_succ _), x₀_succ]; have h :=
      coeffA_mul_add_coeffB_eq_pred x A (Nat.le_add_left 1 k); rw [Nat.add_sub_cancel] at h;
    linarith
theorem IsTrapSeq.profileE_zero {x} (hx : IsTrapSeq x) (A) : Eprof x A 0 = 0 := by
  simpa using hx.profileE_eq_of_mem_Icc A 0 (z := 0) le_rfl (hx.x₀_nonneg 1)
theorem IsTrapSeq.profileE_trap {x} (h : IsTrapSeq x) (A k) : Eprof x A (x₀ x k) = Etrap x A k := by
  cases k with | zero => simp [h.profileE_zero] | succ k =>
    rw [h.profileE_eq_of_mem_Icc A (k + 1) le_rfl (h.x₀_lt_succ _).le, x₀_succ,
      trapValE_eq_quadratic x A (by omega)]
theorem IsTrapSeq.profileE_apply_trap {x} (hx : IsTrapSeq x) (A) {k} (hk : 1 ≤ k) : Eprof x A (x k)
    = Etrap x A k := by rw [← x₀_of_one_le x hk, hx.profileE_trap]
theorem IsTrapSeq.profileE_one {x} (hx : IsTrapSeq x) (A) : Eprof x A 1 = A - 1 := by
  have h := hx.profileE_eq_of_mem_Icc A 0 (z := 1) (by simp) (hx.le_self le_rfl); simp only
    [Int.cast_one, one_pow, mul_one, coeffA_zero, coeffB_zero, add_zero] at h; linarith
theorem IsTrapSeq.profileE_diff_of_notMem {x} (hx : IsTrapSeq x) (A) {z} (hz : 1 ≤ z) (hnot : z ∉
    Dseq x) : Eprof x A (z + 1) - 2 * Eprof x A z + Eprof x A (z - 1) = -2 := by
  obtain ⟨hlo, hhi⟩ := hx.x₀_intervalIdx_le (by omega : 0 ≤ z); set k := iIdx x z; have hstrict : x₀
    x k < z := lt_of_le_of_ne hlo fun heq ↦ by
    rcases eq_or_ne k 0 with hk0 | hk0; (· rw [hk0, x₀_zero] at heq; omega)
    · rw [x₀_of_ne_zero x hk0] at heq; exact hnot ⟨k, Nat.one_le_iff_ne_zero.mpr hk0, heq⟩
  rw [hx.profileE_eq_of_mem_Icc A k (by omega) (by omega : z + 1 ≤ x₀ x (k + 1)),
    hx.profileE_eq_of_mem_Icc A k hlo hhi.le, hx.profileE_eq_of_mem_Icc A k
    (by omega : x₀ x k ≤ z - 1) (by omega)]; push_cast; ring
theorem IsTrapSeq.profileE_trap_add_one_sub {x} (hx : IsTrapSeq x) (A) {k} (hk : 1 ≤ k) : Eprof x A
    (x k + 1) - Eprof x A (x k) = -2 * ↑(x k) - 1 + cA x A k := by
  have hlt : x₀ x k < x₀ x (k + 1) := hx.x₀_lt_succ k; rw [← x₀_of_one_le x hk,
    hx.profileE_eq_of_mem_Icc A k (by omega) (by omega : x₀ x k + 1 ≤ x₀ x (k + 1)),
    hx.profileE_eq_of_mem_Icc A k le_rfl hlt.le, x₀_of_one_le x hk]; push_cast; ring
theorem IsTrapSeq.profileE_trap_sub_one_sub {x} (hx : IsTrapSeq x) (A) {k} (hk : 1 ≤ k) : Eprof x A
    (x k - 1) - Eprof x A (x k) = 2 * ↑(x k) - 1 - cA x A (k - 1) := by
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk; have hlt : x₀ x (k - 1) < x₀ x k :=
    (by simpa [hk1] using hx.x₀_lt_succ (k - 1)); rw [← x₀_of_one_le x hk, hx.profileE_eq_of_mem_Icc
    A (k - 1) (by omega) (by rw [hk1]; omega), hx.profileE_eq_of_mem_Icc A (k - 1) hlt.le
    (by rw [hk1]), x₀_of_one_le x hk]; push_cast; ring
theorem IsTrapSeq.profileE_diff_of_mem {x} (hx : IsTrapSeq x) (A) {z} (hmem : z ∈ Dseq x) : Eprof x
    A (z + 1) - 3 * Eprof x A z + Eprof x A (z - 1) = -3 := by
  rcases hmem with ⟨k, hk, rfl⟩; linarith [hx.profileE_trap_add_one_sub A hk,
    hx.profileE_trap_sub_one_sub A hk, coeffA_sub_pred x A hk, hx.profileE_apply_trap A hk]
theorem IsTrapSeq.trapValE_seqA_self {x N} (hx : IsTrapSeq x) (hN : 1 ≤ N) : Etrap x (seqA x N) N =
    0 := by rw [trapValE_eq, seqA_def, mul_div_cancel₀ _ (hx.seqP_ne_zero hN), sub_self]
theorem IsTrapSeq.profileE_seqA_self {x N} (hx : IsTrapSeq x) (hN : 1 ≤ N) : Eprof x (seqA x N) (x
    N) = 0 := by rw [hx.profileE_apply_trap _ hN, hx.trapValE_seqA_self hN]
theorem IsTrapSeq.profileE_seqA_nonneg {x N} (hx : IsTrapSeq x) (hN : 1 ≤ N) {z} (hz0 : 0 ≤ z) (hzN
    : z ≤ x N) : 0 ≤ Eprof x (seqA x N) z := by
  set S := Icc 0 (x N); have hzS : z ∈ S := mem_Icc.mpr ⟨hz0, hzN⟩; obtain ⟨z₀, hz₀S, hmin⟩ :=
    S.exists_min_image (Eprof x (seqA x N)) ⟨z, hzS⟩; suffices h0 : 0 ≤ Eprof x (seqA x N) z₀ from
    le_trans h0 (hmin z hzS); by_contra hlt; push Not at hlt; rw [mem_Icc] at hz₀S; have : z₀ ≠ 0 :=
    (by rintro rfl; simp [hx.profileE_zero] at hlt); have : z₀ ≠ x N :=
    (by rintro rfl; simp [hx.profileE_seqA_self hN] at hlt); have := hmin (z₀ - 1) (mem_Icc.mpr
    ⟨by omega, by omega⟩); have := hmin (z₀ + 1) (mem_Icc.mpr ⟨by omega, by omega⟩); by_cases htrap
    : z₀ ∈ Dseq x; (· linarith [hx.profileE_diff_of_mem (seqA x N) htrap]);
  (· linarith [hx.profileE_diff_of_notMem (seqA x N) (by omega) htrap])
private noncomputable def intProf (x : ℕ → ℤ) (N : ℕ) : WalkState → ℝ≥0∞
  | .sink => 0 | .site z => if 1 ≤ z ∧ z < x N then ofR (Eprof x (seqA x N) z) else 0
private lemma intProf_site {x N} (hx : IsTrapSeq x) (hN : 1 ≤ N) {z} (hz0 : 0 ≤ z) (hzN : z ≤ x N) :
    intProf x N (sS z) = ofR (Eprof x (seqA x N) z) := by
  dsimp only [intProf]; by_cases h : 1 ≤ z ∧ z < x N; (· exact ite_eq_left h)
  · rw [ite_eq_right h]; rcases (by omega : z = 0 ∨ z = x N) with rfl | rfl <;>
      simp [hx.profileE_zero, hx.profileE_seqA_self hN]
private lemma intProf_poisson {x N} (hx : IsTrapSeq x) (hN : 1 ≤ N) {u : WalkState} (hu : u ∉ Aint
    (x N)) : intProf x N u = 1 + ∫⁻ y, intProf x N y ∂(κW (Dseq x) u) := by
  cases u with | sink => exact absurd (sink_intExit (x N)) hu | site z =>
    change sS z ∉ Aint (x N) at hu; rw [mem_intExit, not_not] at hu; have hzm1 := intProf_site hx hN
      (z := z - 1) (by omega) (by omega); have hzp1 := intProf_site hx hN (z := z + 1) (by omega)
      (by omega); have hz := intProf_site hx hN (z := z) (by omega) (by omega); have hnn_m1 :=
      hx.profileE_seqA_nonneg hN (z := z - 1) (by omega) (by omega); have hnn_p1 :=
      hx.profileE_seqA_nonneg hN (z := z + 1) (by omega) (by omega); have hof (c : ℝ) (hc : 0 ≤ c) :
      1 + (ofR c * ofR (Eprof x (seqA x N) (z - 1)) + ofR c * ofR (Eprof x (seqA x N) (z + 1))) =
      ofR (1 + (c * Eprof x (seqA x N) (z - 1) + c * Eprof x (seqA x N) (z + 1))) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hc, ←
        ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add zero_le_one
        (by positivity)]
    by_cases hmem : z ∈ Dseq x
    · rw [lint_mem hmem, hz, hzm1, hzp1]; change ofR (Eprof x (seqA x N) z) = 1 + ((3⁻¹ : ℝ≥0∞) *
        ofR (Eprof x (seqA x N) (z - 1)) + (3⁻¹ : ℝ≥0∞) * ofR (Eprof x (seqA x N) (z + 1)) + (3⁻¹ :
        ℝ≥0∞) * 0); rw [mul_zero, add_zero, show (3⁻¹ : ℝ≥0∞) = ofR 3⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat], hof 3⁻¹ (by norm_num)];
        congr 1; linarith [hx.profileE_diff_of_mem (seqA x N) hmem]
    · rw [lint_notMem hmem, hz, hzm1, hzp1, show (2⁻¹ : ℝ≥0∞) = ofR 2⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat], hof 2⁻¹ (by norm_num)];
        congr 1; linarith [hx.profileE_diff_of_notMem (seqA x N) hu.1 hmem]
theorem IsTrapSeq.expectedIntervalStoppingTime_eq_ofReal_profileE {x N} (hx : IsTrapSeq x) (hN : 1 ≤
    N) {z} (hz0 : 0 ≤ z) (hzN : z ≤ x N) : τInt (Dseq x) (x N) z = ofR (Eprof x (seqA x N) z) := by
  rw [expectedIntervalStoppingTime_def, ← intProf_site hx hN hz0 hzN]; set κ := κW (Dseq x); set A
    := Aint (x N); set g := intProf x N; let M : ℝ≥0∞ := ∑ w ∈ Icc 1 (x N), ofR (Eprof x (seqA x N)
    w); have hM : M ≠ ⊤ := ne_of_lt (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top); have
    hbdd : ∀ u : WalkState, g u ≤ M := fun u ↦ by cases u with | sink => exact zero_le | site w =>
      dsimp only [g, intProf]; split_ifs with hw
      · exact single_le_sum (fun a _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ ofR (Eprof x (seqA x N) a)))
          (mem_Icc.mpr ⟨hw.1, hw.2.le⟩)
      (· exact zero_le)
  have hzero : ∀ u ∈ A, g u = 0 := fun u hu ↦ by cases u with | sink => rfl | site w =>
      change sS w ∈ Aint (x N) at hu; rw [mem_intExit] at hu; exact ite_eq_right hu
  have heq : ∀ u ∉ A, g u = 1 + ∫⁻ y, g y ∂(κ u) := fun _ hu ↦ intProf_poisson hx hN hu; have hhit :
    ∀ u, ∀ᵐ ω ∂markovChainLaw (Measure.dirac u) κ, hitA A 0 ω ≠ ⊤ := fun u ↦ by
    have hle : κ.meanSetHittingTime A u ≤ M := (hit_le_super κ mD (mC g) (fun y hy ↦ (heq y
      hy).symm.le) u).trans (hbdd u); rw [Kernel.meanSetHittingTime_def] at hle; have hm :
      Measurable fun ω : ℕ → WalkState ↦ toE (hitA A 0 ω) := (mC _).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) mD).measurable'; filter_upwards
      [ae_lt_top hm (ne_top_of_le_ne_top hM hle)] with ω hω ht; rw [ht] at hω; exact hω.ne rfl
  exact (κ.eq_meanSetHittingTime_of_bounded mD (mC g) hM hbdd hzero heq hhit (sS z)).symm
theorem IsTrapSeq.one_le_seqA {x N} (hx : IsTrapSeq x) (hN : 1 ≤ N) : 1 ≤ seqA x N := by
  have h1 := hx.profileE_seqA_nonneg hN zero_le_one (le_trans (by exact_mod_cast hN) (hx.le_self
    hN)); rw [hx.profileE_one] at h1; linarith
theorem IsTrapSeq.expectedIntervalStoppingTime_one {x N} (hx : IsTrapSeq x) (hN : 1 ≤ N) : τInt
    (Dseq x) (x N) 1 = ofR (seqA x N - 1) := by
  rw [hx.expectedIntervalStoppingTime_eq_ofReal_profileE hN zero_le_one (le_trans
    (by exact_mod_cast hN) (hx.le_self hN)), hx.profileE_one]
theorem IsTrapSeq.expectedIntervalStoppingTime_one_add_one {x N} (hx : IsTrapSeq x) (hN : 1 ≤ N) :
    τInt (Dseq x) (x N) 1 + 1 = ofR (seqA x N) := by
  rw [hx.expectedIntervalStoppingTime_one hN, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add
    (sub_nonneg.mpr (hx.one_le_seqA hN)) zero_le_one, sub_add_cancel]
theorem IsTrapSeq.coeffA_seqA_pred_le {x N} (hx : IsTrapSeq x) (hN : 1 ≤ N) : cA x (seqA x N) (N -
    1) ≤ 2 * ↑(x N) - 1 := by
  have hxN1 : 1 ≤ x N := le_trans (by exact_mod_cast hN) (hx.le_self hN); have hnn :=
    hx.profileE_seqA_nonneg hN (z := x N - 1) (by omega) (by omega); have hdiff :=
    hx.profileE_trap_sub_one_sub (seqA x N) hN; rw [hx.profileE_seqA_self hN] at hdiff; linarith
theorem IsTrapSeq.coeffA_seqA_self_le {x N} (hx : IsTrapSeq x) (hN : 1 ≤ N) : cA x (seqA x N) N ≤ 2
    * ↑(x N) - 2 := by
  linarith [coeffA_sub_pred x (seqA x N) hN, hx.trapValE_seqA_self hN, hx.coeffA_seqA_pred_le hN]
theorem IsTrapSeq.trapValE_seqA_succ_eq {x N} (hx : IsTrapSeq x) (hN : 1 ≤ N) : Etrap x (seqA x N)
    (N + 1) = (↑(x (N + 1)) - ↑(x N)) * (cA x (seqA x N) N - (↑(x (N + 1)) + ↑(x N))) := by
  have h1 := trapValE_eq_quadratic_pred x (seqA x N) (Nat.le_add_left 1 N); rw [Nat.add_sub_cancel]
    at h1; have h0 := trapValE_eq_quadratic x (seqA x N) hN; rw [hx.trapValE_seqA_self hN] at h0;
  linarith
theorem IsTrapSeq.trapValE_seqA_succ_lt_zero {x N} (hx : IsTrapSeq x) (hN : 1 ≤ N) : Etrap x (seqA x
    N) (N + 1) < 0 := by
  rw [hx.trapValE_seqA_succ_eq hN]; have hlt : (x N : ℝ) < x (N + 1) :=
    (by exact_mod_cast hx.2 N hN); have hAle := hx.coeffA_seqA_self_le hN; exact
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
/-- **Theorem 2.6 (`\label{thm:q_np_n}`, strict step monotonicity)**: for any trap sequence $x$. -/
theorem seqA_lt_succ {x} (hx : IsTrapSeq x) {n} (hn : 1 ≤ n) : seqA x n < seqA x (n + 1) := by
  have hlt := hx.trapValE_seqA_succ_lt_zero hn; rw [trapValE_eq] at hlt; rw [seqA_def x (n + 1),
    lt_div_iff₀ (hx.seqP_pos (by omega)), mul_comm]; linarith
/-- **Theorem 2.6 (`\label{thm:q_np_n}`, strict monotonicity on $n \ge 1$)**: $a_n = q_n / p_n$. -/
theorem strictMonoOn_seqA {x} (hx : IsTrapSeq x) : StrictMonoOn (seqA x) (Set.Ici 1) := by
  intro m hm n _ hmn; induction n, hmn using Nat.le_induction with
  | base => exact seqA_lt_succ hx hm | succ k _ ih =>
    have h : 1 ≤ k := (by rw [Set.mem_Ici] at hm; omega); exact lt_trans (ih h) (seqA_lt_succ hx h)
private lemma not_hit_intExit_le {x} (hx : IsTrapSeq x) (ω : ℕ → WalkState) (m : ℕ) (hnot : ∀ j ≤ m,
    ω j ∉ Apos) : ∃ B : ℕ, ((m + 1 : ℕ) : WithTop ℕ) ≤ hitA (Aint (x (B + 1))) 0 ω := by
  let B := (Icc 0 m).sup fun j ↦ match ω j with | .site z => z.toNat | .sink => 0; refine ⟨B, ?_⟩
  have hnot_le : ¬ hitA (Aint (x (B + 1))) 0 ω ≤ WithTop.some m := by
    rw [hittingAfter_le_iff (i := m)]; rintro ⟨j, ⟨_, hjm⟩, hjmem⟩; have hjnot := hnot j hjm; cases
      hωj : ω j with | sink => rw [hωj] at hjnot; exact hjnot sink_posExit | site z =>
      rw [hωj] at hjnot hjmem; change sS z ∉ Apos at hjnot; change sS z ∈ Aint (x (B + 1)) at hjmem;
      rw [mem_posExit] at hjnot; rw [mem_intExit] at hjmem; have hzB : z.toNat ≤ B :=
        (by have := le_sup (s := Icc 0 m) (f := fun k ↦ match ω k with
          | .site w => w.toNat | .sink => 0) (mem_Icc.mpr ⟨Nat.zero_le j, hjm⟩); simpa [hωj] using
              this); have hxB :=
        hx.le_self (k := B + 1) (by omega); exact hjmem ⟨by omega, by omega⟩
  induction h : hitA (Aint (x (B + 1))) 0 ω using WithTop.recTopCoe with
  | top => exact le_top | coe k =>
    rw [h] at hnot_le; have hnot_le' : ¬ k ≤ m := fun hkm ↦ hnot_le (WithTop.coe_le_coe.mpr hkm);
    exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot_le'))
private lemma hit_posExit_eq_iSup {x} (hx : IsTrapSeq x) (ω : ℕ → WalkState) : toE (hitA Apos 0 ω) =
    ⨆ N, toE (hitA (Aint (x (N + 1))) 0 ω) := by
  refine le_antisymm ?_ (iSup_le fun N ↦ ENat.toENNReal_mono (hittingAfter_apply_anti _ 0 ω fun u hu
    ↦ ?_))
  · induction h : hitA Apos 0 ω using WithTop.recTopCoe with
    | top =>
      change (⊤ : ℝ≥0∞) ≤ _; rw [top_le_iff, iSup_eq_top]; intro b hb; obtain ⟨m, hm⟩ :=
        ENNReal.exists_nat_gt hb.ne; obtain ⟨B, hB⟩ := not_hit_intExit_le hx ω m fun j _ ↦
        hittingAfter_eq_top_iff.mp h j (Nat.zero_le j); exact ⟨B, hm.trans_le (ENat.toENNReal_mono
        (le_trans (WithTop.coe_le_coe.mpr (Nat.le_succ m)) hB))⟩
    | coe m =>
      rcases eq_or_ne m 0 with rfl | hm0;
      (· change toE 0 ≤ _; rw [ENat.toENNReal_zero]; exact zero_le)
      · obtain ⟨B, hB⟩ := not_hit_intExit_le hx ω (m - 1) fun j hj ↦ notMem_of_lt_hittingAfter
          (by rw [h]; exact WithTop.coe_lt_coe.mpr (by omega)) (Nat.zero_le j); rw
          [Nat.sub_add_cancel (by omega)] at hB; exact le_iSup_of_le B (ENat.toENNReal_mono hB)
  · cases u with | sink => exact sink_intExit _ | site z =>
      change sS z ∈ Apos at hu; rw [mem_posExit] at hu; exact mem_intExit.mpr (by omega)
theorem IsTrapSeq.expectedPosHalfLineTime_one_eq_iSup {x} (hx : IsTrapSeq x) : τPos (Dseq x) 1 = ⨆
    N, τInt (Dseq x) (x (N + 1)) 1 := by
  simp only [expectedPosHalfLineTime_def, expectedIntervalStoppingTime_def,
    Kernel.meanSetHittingTime_def]; rw [← lintegral_iSup];
  (· exact lintegral_congr fun ω ↦ hit_posExit_eq_iSup hx ω);
  (· intro N; exact (mC _).comp (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        mD).measurable')
  · intro i j hij ω; refine ENat.toENNReal_mono (hittingAfter_apply_anti _ 0 ω fun u hu ↦ ?_); cases
      u with | sink => exact sink_intExit _ | site z =>
        change sS z ∈ Aint (x (j + 1)) at hu; change sS z ∈ Aint (x (i + 1)); rw [mem_intExit]
          at hu ⊢; have := hx.le_of_le (k := i + 1) (j := j + 1) (by omega) (by omega); omega
/-- **Theorem 2.6 (`\label{thm:q_np_n}`, criticality criterion)**: the positive half-line walk. -/
theorem isHalfLineCritical_iff_tendsto_seqA_atTop {x} (hx : IsTrapSeq x) : IsHalfLineCritical x ↔
    Tendsto (seqA x) atTop atTop := by
  rw [isHalfLineCritical_iff, hx.expectedPosHalfLineTime_one_eq_iSup]; have hstep : ∀ N : ℕ, τInt
    (Dseq x) (x (N + 1)) 1 = ofR (seqA x (N + 1) - 1) := fun N ↦ hx.expectedIntervalStoppingTime_one
    (by omega); simp_rw [hstep, iSup_eq_top]; constructor
  · intro h; rw [tendsto_atTop_atTop]; intro b; obtain ⟨N, hN⟩ := h (ofR (max b 0))
      ENNReal.ofReal_lt_top; refine ⟨N + 1, fun n hn ↦ ?_⟩; have hlt : max b 0 < seqA x (N + 1) - 1
      := (ENNReal.ofReal_lt_ofReal_iff'.mp hN).1; have hmono : seqA x (N + 1) ≤ seqA x n :=
      (strictMonoOn_seqA hx).monotoneOn (by simp) (by simp; omega) hn; linarith [le_max_left b 0]
  · intro h b hb; lift b to ℝ≥0 using hb.ne; rw [tendsto_atTop_atTop] at h; obtain ⟨M, hM⟩ := h ((b
      : ℝ) + 2); have hle := hM (M + 1) (by omega); refine ⟨M, ?_⟩; rw [←
      ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff
      (by linarith [NNReal.coe_nonneg b])).mpr (by linarith)
/-- **Theorem 2.6 (`\label{thm:q_np_n}`, non-criticality / boundedness criterion)**: the. -/
theorem not_isHalfLineCritical_iff_bddAbove_seqA {x} (hx : IsTrapSeq x) : ¬ IsHalfLineCritical x ↔
    BddAbove (Set.range (seqA x)) := by
  rw [isHalfLineCritical_iff_tendsto_seqA_atTop hx]; constructor
  · intro hnot; by_contra hnbdd; apply hnot; rw [tendsto_atTop_atTop]; intro b; have hnot_ub : ¬ max
      b 1 ∈ upperBounds (Set.range (seqA x)) := fun hub ↦ hnbdd ⟨max b 1, hub⟩; rw [mem_upperBounds]
      at hnot_ub; push Not at hnot_ub; obtain ⟨_, ⟨N, rfl⟩, hgt⟩ := hnot_ub; have hN1 : 1 ≤ N := (by
        by_contra hN0; have h0 : N = 0 := (by omega); subst h0; rw [seqA_def, seqQ_zero, zero_div]
          at hgt; linarith [le_max_right b 1]); refine ⟨N, fun n hn ↦ ?_⟩; have hmono :=
      (strictMonoOn_seqA hx).monotoneOn hN1 (le_trans hN1 hn) hn; linarith [le_max_left b 1]
  · rintro ⟨B, hB⟩ htend; rw [tendsto_atTop_atTop] at htend; obtain ⟨N, hN⟩ := htend (B + 1);
    linarith [hN N le_rfl, hB ⟨N, rfl⟩]
private abbrev negSet (D : Set ℤ) : Set ℤ := (fun w : ℤ ↦ -w) ⁻¹' D
private lemma negSet_negSet (D) : negSet (negSet D) = D := (by ext w; simp [negSet])
/-- Probability $p_+ = 1 - \mathbb{P}_1(H_{\{0\}} < \infty)$ that the positive half-line walk. -/
noncomputable def posHalfLineSinkProb (D : Set ℤ) : ℝ≥0∞ := 1 - (κW D).entranceProb S₀ (sS 1)
/-- Probability $p_- = 1 - \mathbb{P}_{-1}(H_{\{0\}} < \infty)$ that the negative half-line. -/
noncomputable def negHalfLineSinkProb (D : Set ℤ) : ℝ≥0∞ := 1 - (κW D).entranceProb S₀ (sS (-1))
/-- Immediate absorption probability $p = \mathbb{P}_0(X_1 = s) \in \{0, 1/3\}$ at $0$. -/
noncomputable def originTrapProb (D : Set ℤ) : ℝ≥0∞ := by classical exact if 0 ∈ D then 3⁻¹ else 0
/-- Probability $q = p + \frac{1-p}{2} p_+ + \frac{1-p}{2} p_-$ that a single excursion from. -/
noncomputable def excursionSinkProb (D : Set ℤ) : ℝ≥0∞ := originTrapProb D + ((1 - originTrapProb D)
    / 2) * posHalfLineSinkProb D + ((1 - originTrapProb D) / 2) * negHalfLineSinkProb D
local notation "p₀" => originTrapProb
local notation "pPos" => posHalfLineSinkProb
local notation "pNeg" => negHalfLineSinkProb
local notation "qExc" => excursionSinkProb
local notation "c₀" D:max => ((1 - originTrapProb D) / 2)
theorem originTrapProb_of_mem {D} (h : 0 ∈ D) : p₀ D = 3⁻¹ := by classical simp [originTrapProb, h]
theorem originTrapProb_of_notMem {D} (h : 0 ∉ D) : p₀ D = 0 := by classical simp [originTrapProb, h]
theorem one_sub_originTrapProb_div_two_of_mem {D} (h : 0 ∈ D) : c₀ D = 3⁻¹ := by
  rw [originTrapProb_of_mem h]; have h1 : (1 : ℝ≥0∞) = 2 * 3⁻¹ + 3⁻¹ :=
    (by rw [← three_mul_inv]; ring); have hsub : (1 : ℝ≥0∞) - 3⁻¹ = 2 * 3⁻¹ :=
    (by nth_rw 1 [h1]; exact ENNReal.add_sub_cancel_right (by norm_num)); rw [hsub,
    ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
theorem one_sub_originTrapProb_div_two_of_notMem {D} (h : 0 ∉ D) : (1 - originTrapProb D) / 2 = 2⁻¹
    := by rw [originTrapProb_of_notMem h, tsub_zero, ENNReal.div_eq_inv_mul, mul_one]
theorem three_inv_le_one_sub_originTrapProb_div_two (D) : (3⁻¹ : ℝ≥0∞) ≤ c₀ D := by
  by_cases h : 0 ∈ D; (· rw [one_sub_originTrapProb_div_two_of_mem h]);
  (· rw [one_sub_originTrapProb_div_two_of_notMem h]; exact ENNReal.inv_le_inv.mpr (by norm_num))
private alias half_mem := one_sub_originTrapProb_div_two_of_mem
private alias half_notMem := one_sub_originTrapProb_div_two_of_notMem
private alias three_le_half := three_inv_le_one_sub_originTrapProb_div_two
theorem one_sub_posHalfLineSinkProb (D) : 1 - pPos D = (κW D).entranceProb S₀ (sS 1) :=
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (ent_le_one (κW D) _ _)
theorem one_sub_negHalfLineSinkProb (D) : 1 - pNeg D = (κW D).entranceProb S₀ (sS (-1)) :=
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (ent_le_one (κW D) _ _)
theorem entranceProb_zero_sink (D) : (κW D).entranceProb S₀ kS = 0 := by
  let v : WalkState → ℝ≥0∞ := fun u ↦ match u with | .sink => 0 | .site _ => 1
  refine le_antisymm ?_ zero_le; simpa [v] using ent_le_dir (κW D) (A := S₀) mD (v := v) (fun u hu
    ↦ by
      rw [Set.mem_singleton_iff.mp hu]) (fun u _ ↦ by
      change ∫⁻ y, v y ∂(κW D u) ≤ v u; cases u with | sink => simp [v] | site z =>
        exact (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun y ↦ by cases y <;> simp [v]).trans_eq
          (by simp [v])) kS
private lemma lint_site_congr (D z) {f₁ f₂ : WalkState → ℝ≥0∞} (hs : f₁ kS = f₂ kS) (hm : f₁ (sS (z
    - 1)) = f₂ (sS (z - 1))) (hp : f₁ (sS (z + 1)) = f₂ (sS (z + 1))) : ∫⁻ y, f₁ y ∂(κW D (sS z)) =
    ∫⁻ y, f₂ y ∂(κW D (sS z)) := by
  by_cases h : z ∈ D; (· rw [lint_mem h, lint_mem h, hs, hm, hp]);
  (· rw [lint_notMem h, lint_notMem h, hm, hp])
private lemma one_add_lint_zero (D) {g : WalkState → ℝ≥0∞} (hgs : g kS = 0) : 1 + ∫⁻ y, g y ∂(κW D
    (sS 0)) = 1 + c₀ D * g (sS 1) + c₀ D * g (sS (-1)) := by
  by_cases h0 : 0 ∈ D;
  (· rw [lint_mem h0, half_mem h0, hgs, mul_zero, add_zero, zero_sub, zero_add]; ring);
  (· rw [lint_notMem h0, half_notMem h0, zero_sub, zero_add]; ring)
private lemma meanHit_le_map {D₁ D₂} {A₁ A₂ : Set WalkState} (π : WalkState → WalkState) (hnot : ∀ u
    ∉ A₁, π u ∉ A₂) (hstep : ∀ u ∉ A₁, ∀ f : WalkState → ℝ≥0∞, ∫⁻ y, f (π y) ∂(κW D₁ u) = ∫⁻ y, f y
    ∂(κW D₂ (π u))) (u) : (κW D₁).meanSetHittingTime A₁ u ≤ (κW D₂).meanSetHittingTime A₂ (π u)
    := by
  let g : WalkState → ℝ≥0∞ := fun w ↦ (κW D₂).meanSetHittingTime A₂ (π w); refine hit_le_super (κW
    D₁) mD (mC g) (fun w hw ↦ ?_) u; change 1 + ∫⁻ y, (κW D₂).meanSetHittingTime A₂ (π y) ∂(κW D₁ w)
    ≤ (κW D₂).meanSetHittingTime A₂ (π w); rw [hstep w hw, ← hit_eq_step (κW D₂) mD (hnot w hw)]
private lemma entProb_le_map {D₁ D₂} {A₁ A₂ : Set WalkState} (π : WalkState → WalkState) (hmem : ∀ u
    ∈ A₁, π u ∈ A₂) (hnot : ∀ u ∉ A₁, π u ∉ A₂) (hstep : ∀ u ∉ A₁, ∀ f : WalkState → ℝ≥0∞, ∫⁻ y, f
    (π y) ∂(κW D₁ u) = ∫⁻ y, f y ∂(κW D₂ (π u))) (u) : (κW D₁).entranceProb A₁ u ≤ (κW
    D₂).entranceProb A₂ (π u) := by
  let v : WalkState → ℝ≥0∞ := fun w ↦ (κW D₂).entranceProb A₂ (π w); refine ent_le_dir (κW D₁) mD (v
    := v) (fun w hw ↦ by
      change 1 ≤ (κW D₂).entranceProb A₂ (π w); rw [ent_eq_one (κW D₂) mD (hmem w hw)])
    (fun w hw ↦ by
      change ∫⁻ y, (κW D₂).entranceProb A₂ (π y) ∂(κW D₁ w) ≤ (κW D₂).entranceProb A₂ (π w); rw
        [hstep w hw]; exact (ent_eq_step (κW D₂) mD (hnot w hw)).symm.le) u
theorem expectedPosHalfLineTime_congr {D₁ D₂} (h : ∀ x, 0 < x → (x ∈ D₁ ↔ x ∈ D₂)) (z) : τPos D₁ z =
    τPos D₂ z := by
  have hle : ∀ {E₁ E₂ : Set ℤ}, (∀ x : ℤ, 0 < x → (x ∈ E₁ ↔ x ∈ E₂)) → ∀ u, (κW
    E₁).meanSetHittingTime Apos u ≤ (κW E₂).meanSetHittingTime Apos u := fun {E₁ E₂} hE u ↦
    meanHit_le_map id (fun _ hw ↦ hw) (fun w hw f ↦ by cases w with
      | sink => exact absurd sink_posExit hw | site x =>
        change sS x ∉ Apos at hw; rw [mem_posExit, not_le] at hw; dsimp only [id]; by_cases hx1 : x
          ∈ E₁; (· rw [lint_mem hx1, lint_mem ((hE x hw).mp hx1)]);
        (· rw [lint_notMem hx1, lint_notMem (fun h2 ↦ hx1 ((hE x hw).mpr h2))])) u
  exact le_antisymm (hle h (sS z)) (hle (fun x hx ↦ (h x hx).symm) (sS z))
/-- Reflection map on `WalkState` sending `site z` to `site (-z)` and fixing `sink`. -/
def reflectWalkState : WalkState → WalkState | .sink => .sink | .site z => .site (-z)
local notation "rWS" => reflectWalkState
@[simp] theorem reflectWalkState_involutive (u) : rWS (rWS u) = u :=
      (by cases u <;> simp [reflectWalkState])
private lemma lint_reflect (D) (u) (f : WalkState → ℝ≥0∞) : ∫⁻ y, f (rWS y) ∂(κW D u) = ∫⁻ y, f y
    ∂(κW (negSet D) (rWS u)) := by
  cases u with | sink => simp [reflectWalkState] | site z =>
    change ∫⁻ y, f (rWS y) ∂(κW D (sS z)) = ∫⁻ y, f y ∂(κW (negSet D) (sS (-z))); by_cases h : z ∈ D
    · rw [lint_mem h, lint_mem (by simpa [negSet] using h)]; dsimp only [reflectWalkState]; rw [show
        -(z - 1) = -z + 1 by omega, show -(z + 1) = -z - 1 by omega]; ac_rfl
    · rw [lint_notMem h, lint_notMem (by simpa [negSet] using h)]; dsimp only [reflectWalkState]; rw
        [show -(z - 1) = -z + 1 by omega, show -(z + 1) = -z - 1 by omega]; ac_rfl
private lemma meanHit_le_reflect (E : Set ℤ) {A₁ A₂ : Set WalkState} (hnot : ∀ u ∉ A₁, rWS u ∉ A₂)
    (u) : (κW E).meanSetHittingTime A₁ u ≤ (κW (negSet E)).meanSetHittingTime A₂ (rWS u) :=
    meanHit_le_map rWS hnot (fun w _ f ↦ lint_reflect E w f) u
theorem expectedNegHalfLineTime_neg (D z) : τNeg D (-z) = τPos ((fun w : ℤ ↦ -w) ⁻¹' D) z := by
  have h1 : ∀ E : Set ℤ, ∀ u, (κW E).meanSetHittingTime Aneg u ≤ (κW (negSet E)).meanSetHittingTime
    Apos (rWS u) := fun E ↦ meanHit_le_reflect E fun w hw ↦ by cases w with
      | sink => exact absurd sinkState_mem_negHalfLineExitSet hw | site y =>
        change sS y ∉ Aneg at hw; rw [mem_negExit] at hw; exact mem_posExit.not.mpr (by omega)
  have h2 : ∀ E : Set ℤ, ∀ u, (κW E).meanSetHittingTime Apos u ≤ (κW (negSet E)).meanSetHittingTime
    Aneg (rWS u) := fun E ↦ meanHit_le_reflect E fun w hw ↦ by cases w with
      | sink => exact absurd sink_posExit hw | site y =>
        change sS y ∉ Apos at hw; rw [mem_posExit] at hw; exact mem_negExit.not.mpr (by omega)
  refine le_antisymm (by
      simpa [expectedNegHalfLineTime_def, expectedPosHalfLineTime_def, reflectWalkState] using h1 D
        (sS (-z))) ?_
  have h2' := h2 (negSet D) (sS z)
  rw [negSet_negSet D] at h2'
  simpa [expectedNegHalfLineTime_def, expectedPosHalfLineTime_def, reflectWalkState] using h2'
theorem expectedNegHalfLineTime_congr {D₁ D₂} (h : ∀ x, x < 0 → (x ∈ D₁ ↔ x ∈ D₂)) (z) : τNeg D₁ z =
    τNeg D₂ z := by
  rw [← neg_neg z, expectedNegHalfLineTime_neg D₁ (-z), expectedNegHalfLineTime_neg D₂ (-z)]; exact
    expectedPosHalfLineTime_congr (fun x hx ↦ h (-x) (by omega)) (-z)
theorem entranceProb_zero_neg (D z) : (κW D).entranceProb S₀ (sS (-z)) = (κW ((fun w : ℤ ↦ -w) ⁻¹'
    D)).entranceProb S₀ (sS z) := by
  have hle : ∀ E : Set ℤ, ∀ u, (κW E).entranceProb S₀ u ≤ (κW (negSet E)).entranceProb S₀ (rWS u) :=
    fun E ↦ entProb_le_map rWS (by rintro _ ⟨⟩; simp [reflectWalkState]) (fun w hw hmem ↦ hw
    (by cases w with | sink => simp [reflectWalkState] at hmem | site y =>
          change sS (-y) = sS 0 at hmem; have := WalkState.site.inj hmem; rw [show y = 0 by omega];
          rfl)) (fun w _ f ↦ lint_reflect E w f)
  refine le_antisymm (by simpa [reflectWalkState] using hle D (sS (-z))) ?_
  have hle' := hle (negSet D) (sS z)
  rw [negSet_negSet D] at hle'
  simpa [reflectWalkState] using hle'
theorem negHalfLineSinkProb_eq_posHalfLineSinkProb_neg (D) : pNeg D = pPos ((fun w : ℤ ↦ -w) ⁻¹' D)
    := by simp [negHalfLineSinkProb, posHalfLineSinkProb, entranceProb_zero_neg D 1]
theorem expectedStoppingTime_neg (D z) : τE D (-z) = τE ((fun w : ℤ ↦ -w) ⁻¹' D) z := by
  have hle : ∀ E : Set ℤ, ∀ u, (κW E).meanSetHittingTime sinkSet u ≤ (κW (negSet
    E)).meanSetHittingTime sinkSet (rWS u) := fun E ↦ meanHit_le_reflect E
    (by rintro (_ | _) hw; (· simp [reflectWalkState]); exact hw); rw [expectedStoppingTime_def,
    expectedStoppingTime_def]
  refine le_antisymm (by simpa [reflectWalkState] using hle D (sS (-z))) ?_
  have hle' := hle (negSet D) (sS z)
  rw [negSet_negSet D] at hle'
  simpa [reflectWalkState] using hle'
/-- Translation map on `WalkState` shifting `site z` to `site (z + c)` and fixing `sink`. -/
def translateWalkState (c : ℤ) : WalkState → WalkState | .sink => .sink | .site z => .site (z + c)
local notation "tWS" => translateWalkState
theorem expectedStoppingTime_preimage_add (D c x) : τE ((· + c) ⁻¹' D) x = τE D (x + c) := by
  have hle : ∀ (E : Set ℤ) (d : ℤ) (u : WalkState), (κW ((· + d) ⁻¹' E)).meanSetHittingTime sinkSet
    u ≤ (κW E).meanSetHittingTime sinkSet (tWS d u) := fun E d ↦ meanHit_le_map (tWS d)
    (by rintro (_ | _) hw; (· simp [translateWalkState]); exact hw) fun w _ f ↦ by cases w with
        | sink => simp [translateWalkState] | site z =>
          change ∫⁻ y, f (tWS d y) ∂(κW ((· + d) ⁻¹' E) (sS z)) = ∫⁻ y, f y ∂(κW E (sS (z + d)));
          by_cases hz : z + d ∈ E
          · rw [lint_mem (D := (· + d) ⁻¹' E) hz, lint_mem hz]; dsimp only [translateWalkState]; rw
              [show z - 1 + d = z + d - 1 by omega, show z + 1 + d = z + d + 1 by omega]
          · rw [lint_notMem (D := (· + d) ⁻¹' E) hz, lint_notMem hz]; dsimp only
              [translateWalkState]; rw [show z - 1 + d = z + d - 1 by omega, show z + 1 + d = z + d
              + 1 by omega]
  refine le_antisymm (hle D c (sS x)) ?_; have hpre : (· + -c) ⁻¹' ((· + c) ⁻¹' D) = D :=
    (by ext z; simp [add_assoc]); have := hle ((· + c) ⁻¹' D) (-c) (sS (x + c)); rw [hpre] at this;
  simpa [expectedStoppingTime_def, translateWalkState] using this
theorem expectedStoppingTime_step (D x) : τE D x = 1 + ∫⁻ y, (κW D).meanSetHittingTime sinkSet y
    ∂(κW D (sS x)) := hit_eq_step (κW D) mD (siteState_notMem_sinkSet x)
theorem expectedStoppingTime_zero_step (D) : τE D 0 = 1 + c₀ D * τE D 1 + c₀ D * τE D (-1) := by
  rw [expectedStoppingTime_step D 0, one_add_lint_zero D (hit_eq_zero (κW D) mD rfl)]; rfl
private lemma lt_top_of_mul_lt_top_left {a b : ℝ≥0∞} (ha : a ≠ 0) (hab : a * b < ⊤) : b < ⊤ := by
  by_contra h; rw [not_lt, top_le_iff] at h; simp [h, ha] at hab
private lemma three_inv_mul_neighbors_le (D x) : (3⁻¹ : ℝ≥0∞) * τE D (x - 1) + (3⁻¹ : ℝ≥0∞) * τE D
    (x + 1) ≤ τE D x := by
  rw [expectedStoppingTime_step D x]; refine le_trans ?_ le_add_self; by_cases hx : x ∈ D;
  (· rw [lint_mem hx]; exact le_self_add)
  · rw [lint_notMem hx]; have hle : (3⁻¹ : ℝ≥0∞) ≤ 2⁻¹ := ENNReal.inv_le_inv.mpr (by norm_num); simp
      only [← expectedStoppingTime_def]; exact add_le_add (mul_le_mul_of_nonneg_right hle zero_le)
      (mul_le_mul_of_nonneg_right hle zero_le)
theorem expectedStoppingTime_lt_top_iff_zero (D x) : τE D x < ⊤ ↔ τE D 0 < ⊤ := by
  have hsub1 : ∀ y : ℤ, τE D y < ⊤ → τE D (y - 1) < ⊤ := fun y h ↦ lt_top_of_mul_lt_top_left
    (by norm_num) ((le_self_add.trans (three_inv_mul_neighbors_le D y)).trans_lt h); have hadd1 : ∀
    y : ℤ, τE D y < ⊤ → τE D (y + 1) < ⊤ := fun y h ↦ lt_top_of_mul_lt_top_left (by norm_num)
    ((le_add_self.trans (three_inv_mul_neighbors_le D y)).trans_lt h); have hstep : ∀ (y : ℤ) (n :
    ℕ), (τE D y < ⊤ → τE D (y + n) < ⊤) ∧ (τE D y < ⊤ → τE D (y - n) < ⊤) := fun y n ↦ by
      induction n with | zero => simp | succ n ih =>
      refine ⟨fun h ↦ by simpa [add_assoc] using hadd1 _ (ih.1 h), fun h ↦ ?_⟩; rw [Nat.cast_add,
        Nat.cast_one, ← sub_sub]; exact hsub1 _ (ih.2 h)
  rcases le_total 0 x with hx | hx
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx; exact ⟨fun h ↦ by
        simpa using (hstep (n : ℤ) n).2 h, fun h ↦ by simpa using (hstep 0 n).1 h⟩
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hx); rw [show x = -(n : ℤ) by omega];
    exact ⟨fun h ↦ by simpa using (hstep (-(n : ℤ)) n).1 h, fun h ↦ by simpa using (hstep 0 n).2 h⟩
private lemma entProb_mul_zero_le (D) (u) : (κW D).entranceProb S₀ u * τE D 0 ≤ (κW
    D).meanSetHittingTime sinkSet u := by
  set e₀ := τE D 0; rcases eq_or_ne e₀ 0 with he0 | he0; (· simp [e₀, he0]); rcases eq_or_ne e₀ ⊤
    with htop | htop
  · cases u with | sink => simp [entranceProb_zero_sink] | site z =>
      have hfz : τE D z = ⊤ := not_lt_top_iff.mp fun hlt ↦ ((expectedStoppingTime_lt_top_iff_zero D
        z).mp hlt).ne htop; exact le_trans le_top hfz.symm.le
  · let w : WalkState → ℝ≥0∞ := fun y ↦ (κW D).meanSetHittingTime sinkSet y / e₀; have hw : (κW
      D).entranceProb S₀ u ≤ w u := ent_le_dir (κW D) mD (v := w) (fun y hy ↦ by
          rw [Set.mem_singleton_iff.mp hy]; change 1 ≤ e₀ / e₀; rw [ENNReal.div_self he0 htop])
        (fun y _ ↦ by
          change ∫⁻ v, w v ∂(κW D y) ≤ w y; cases y with
          | sink =>
            simp [w, hit_eq_zero (κW D) (A := sinkSet) (x := kS) mD rfl]
          | site z =>
            dsimp only [w]; simp_rw [ENNReal.div_eq_inv_mul]; rw [lintegral_const_mul _ ((κW
              D).measurable_meanSetHittingTime mD)]; refine mul_le_mul_of_nonneg_left ?_ zero_le; rw
              [hit_eq_step (κW D) mD (siteState_notMem_sinkSet z)]; exact le_add_self) u
    exact (ENNReal.le_div_iff_mul_le (Or.inl he0) (Or.inl htop)).mp hw
private lemma posTime_le (D z) : τPos D z + (κW D).entranceProb S₀ (sS z) * τE D 0 ≤ τE D z := by
  set κ := κW D; set e₀ := τE D 0; set h₀ := κ.entranceProb S₀; set f := κ.meanSetHittingTime
    sinkSet; rcases eq_or_ne e₀ ⊤ with htop | htop
  · have hfz : τE D z = ⊤ := not_lt_top_iff.mp fun hlt ↦ ((expectedStoppingTime_lt_top_iff_zero D
      z).mp hlt).ne htop; rw [hfz]; exact le_top
  · let v : WalkState → ℝ≥0∞ := fun u ↦ f u - h₀ u * e₀; have hv_add : ∀ u, v u + h₀ u * e₀ = f u :=
      fun u ↦ tsub_add_cancel_of_le (entProb_mul_zero_le D u); have hstep : ∀ u ∉ Apos, 1 + ∫⁻ y, v
      y ∂(κ u) ≤ v u := fun u hu ↦ by
      have hu_sink : u ∉ sinkSet := fun hs ↦ hu (Set.mem_singleton_iff.mp hs ▸ sink_posExit); have
        hu_zero : u ∉ S₀ := fun h0 ↦ hu (Set.mem_singleton_iff.mp h0 ▸ mem_posExit.mpr le_rfl); have
        hfin : h₀ u * e₀ ≠ ⊤ := ENNReal.mul_ne_top (lt_of_le_of_lt (ent_le_one κ _ u)
        ENNReal.one_lt_top).ne htop; rw [← ENNReal.add_le_add_iff_right hfin, hv_add u]; have hh₀ :
        h₀ u * e₀ = ∫⁻ y, (h₀ y * e₀) ∂(κ u) := (by
          have htr := ent_eq_step κ mD hu_zero; change h₀ u = ∫⁻ y, h₀ y ∂(κ u) at htr; rw [htr, ←
            lintegral_mul_const _ (mC h₀)]); rw [add_assoc, hh₀, ← lintegral_add_left (mC v)];
      simp_rw [hv_add]; exact (hit_eq_step κ mD hu_sink).symm.le
    exact (add_le_add_left (hit_le_super κ mD (mC v) hstep (sS z)) _).trans_eq (hv_add (sS z))
private lemma lint_posProfile (D) (c : ℝ≥0∞) {z} (hz : 1 ≤ z) (g : WalkState → ℝ≥0∞) (hgs : g kS =
    0) (hgw : ∀ {w : ℤ}, 0 ≤ w → g (sS w) = τPos D w + (κW D).entranceProb S₀ (sS w) * c) : 1 + ∫⁻
    y, g y ∂(κW D (sS z)) = g (sS z) := by
  set κ := κW D; set h₀ := κ.entranceProb S₀; have hnot_pos : sS z ∉ Apos :=
    (by rw [mem_posExit]; omega); have hnot_zero : sS z ∉ S₀ :=
    (by simp only [Set.mem_singleton_iff, WalkState.site.injEq]; omega); have hτz : τPos D z = 1 +
    ∫⁻ y, κ.meanSetHittingTime Apos y ∂(κ (sS z)) := hit_eq_step κ mD hnot_pos; have hh₀z : h₀ (sS
    z) * c = ∫⁻ y, (h₀ y * c) ∂(κ (sS z)) := (by
      have htr := ent_eq_step κ mD hnot_zero; change h₀ (sS z) = ∫⁻ y, h₀ y ∂(κ (sS z)) at htr; rw
        [htr, ← lintegral_mul_const _ (mC h₀)]); have hgs' : g kS = κ.meanSetHittingTime Apos kS +
    h₀ kS * c := (by
      have hh₀s : h₀ kS = 0 := entranceProb_zero_sink D; rw [hgs, hit_eq_zero κ mD sink_posExit,
        hh₀s, zero_mul, add_zero]); have hint : ∫⁻ y, g y ∂(κ (sS z)) = ∫⁻ y, (κ.meanSetHittingTime
    Apos y + h₀ y * c) ∂(κ (sS z)) := lint_site_congr D z hgs' (hgw (by omega)) (hgw (by omega)); rw
    [hgw (by omega : 0 ≤ z), hint, lintegral_add_left (mC _), ← add_assoc, ← hτz, ← hh₀z]
theorem expectedStoppingTime_eq_expectedPosHalfLineTime_add {D} {z} (hz : 0 ≤ z) : τE D z = τPos D z
    + (κW D).entranceProb S₀ (sS z) * τE D 0 := by
  refine le_antisymm ?_ (posTime_le D z); set κ := κW D; set e₀ := τE D 0; set h₀ := κ.entranceProb
    S₀; let g : WalkState → ℝ≥0∞
    | .sink => 0 | .site w => if 1 ≤ w then τPos D w + h₀ (sS w) * e₀ else τE D w
  have hg_pos : ∀ {w : ℤ}, 0 ≤ w → g (sS w) = τPos D w + h₀ (sS w) * e₀ := fun {w} hw ↦ by
    dsimp only [g]; by_cases hw1 : 1 ≤ w; (· exact ite_eq_left hw1)
    · rw [ite_eq_right hw1, show w = 0 by omega]; have h1 : τPos D 0 = 0 := hit_eq_zero κ mD
        (mem_posExit.mpr le_rfl); have h2 : h₀ (sS 0) = 1 := ent_eq_one κ mD rfl; simp [h1, h2, e₀]
  have hstep : ∀ u ∉ sinkSet, 1 + ∫⁻ y, g y ∂(κ u) ≤ g u := fun u hu ↦ by cases u with
    | sink => exact absurd rfl hu | site w =>
      by_cases hw1 : 1 ≤ w; (· exact (lint_posProfile D e₀ hw1 g rfl hg_pos).le)
      · rcases (by omega : w = 0 ∨ w ≤ -1) with rfl | hwn
        · dsimp only [g]; rw [ite_eq_right (by omega : ¬ (1 : ℤ) ≤ 0), expectedStoppingTime_step D
            0]; refine add_le_add_right (lintegral_mono fun y ↦ ?_) 1; cases y with
            | sink => exact zero_le | site v =>
              dsimp only [g]; split_ifs with hv1; (· exact posTime_le D v); (· exact le_rfl)
        · rw [show g (siteState w) = τE D w from ite_eq_right hw1, expectedStoppingTime_step D w];
          exact le_of_eq (congrArg (1 + ·) (lint_site_congr D w (hit_eq_zero κ mD rfl).symm
            (ite_eq_right (by omega)) (ite_eq_right (by omega))))
  rw [expectedStoppingTime_def]; simpa [hg_pos hz] using hit_le_super κ mD (mC g) hstep (sS z)
theorem expectedStoppingTime_one_eq (D) : τE D 1 = τPos D 1 + (1 - pPos D) * τE D 0 := by
  rw [expectedStoppingTime_eq_expectedPosHalfLineTime_add zero_le_one, one_sub_posHalfLineSinkProb]
theorem expectedStoppingTime_neg_one_eq (D) : τE D (-1) = τNeg D (-1) + (1 - pNeg D) * τE D 0 := by
  have h0 : τE D 0 = τE (negSet D) 0 := (by simpa using expectedStoppingTime_neg D 0); rw
    [expectedStoppingTime_neg D 1, expectedNegHalfLineTime_neg D 1,
    negHalfLineSinkProb_eq_posHalfLineSinkProb_neg D, h0]; exact expectedStoppingTime_one_eq _
theorem expectedStoppingTime_zero_eq_excursion_fixedPoint (D) : τE D 0 = (1 + c₀ D * τPos D 1 + c₀ D
    * τNeg D (-1)) + (c₀ D * (1 - pPos D) + c₀ D * (1 - pNeg D)) * τE D 0 := by
  nth_rw 1 [expectedStoppingTime_zero_step D]; rw [expectedStoppingTime_one_eq D,
    expectedStoppingTime_neg_one_eq D]; ring
private lemma excSink_add_ret (D) : qExc D + (c₀ D * (1 - pPos D) + c₀ D * (1 - pNeg D)) = 1 := by
  set c := c₀ D; have hp_add : pPos D + (1 - pPos D) = 1 :=
    (by rw [one_sub_posHalfLineSinkProb]; exact tsub_add_cancel_of_le (ent_le_one (κW D) _ _)); have
    hn_add : pNeg D + (1 - pNeg D) = 1 :=
    (by rw [one_sub_negHalfLineSinkProb]; exact tsub_add_cancel_of_le (ent_le_one (κW D) _ _)); have
    hring : qExc D + (c * (1 - pPos D) + c * (1 - pNeg D)) = p₀ D + (c * (pPos D + (1 - pPos D)) + c
    * (pNeg D + (1 - pNeg D))) := (by dsimp only [excursionSinkProb, c]; ring); rw [hring, hp_add,
    hn_add, mul_one]; by_cases h0 : 0 ∈ D;
  (· rw [originTrapProb_of_mem h0, show c = 3⁻¹ from half_mem h0, ← three_mul_inv]; ring);
  (· rw [originTrapProb_of_notMem h0, show c = 2⁻¹ from half_notMem h0, zero_add]; simpa [one_div]
        using ENNReal.add_halves (1 : ℝ≥0∞))
private lemma posTime_eq_top_of_zero {D} (hp : pPos D = 0) : τPos D 1 = ⊤ := by
  set κ := κW D; set h₀ := κ.entranceProb S₀; have hh1 : h₀ (sS 1) = 1 := le_antisymm (ent_le_one κ
    _ _) (tsub_eq_zero_iff_le.mp hp); have hh₀s : h₀ kS = 0 := entranceProb_zero_sink D; have hnotD
    : ∀ {z : ℤ}, 1 ≤ z → h₀ (sS z) = 1 → z ∉ D := fun {z} hz h1z hmem ↦ by
    have hnot0 : sS z ∉ S₀ := (by simp only [Set.mem_singleton_iff, WalkState.site.injEq]; omega);
    have heq := ent_eq_step κ mD hnot0; change h₀ (sS z) = ∫⁻ y, h₀ y ∂(κ (sS z)) at heq; rw [h1z,
      lint_mem hmem, hh₀s, mul_zero, add_zero] at heq; have hle : (3⁻¹ : ℝ≥0∞) * h₀ (sS (z - 1)) +
      (3⁻¹ : ℝ≥0∞) * h₀ (sS (z + 1)) ≤ 3⁻¹ * 1 + 3⁻¹ * 1 := add_le_add (mul_le_mul_of_nonneg_left
      (ent_le_one κ _ _) zero_le) (mul_le_mul_of_nonneg_left (ent_le_one κ _ _) zero_le); rw [← heq,
      mul_one] at hle; have h1 : (1 : ℝ≥0∞) = (3⁻¹ + 3⁻¹) + 3⁻¹ := (by rw [← three_mul_inv]; ring);
    exact (h1.symm ▸ ENNReal.lt_add_right (by simp) (by simp) : (3⁻¹ : ℝ≥0∞) + 3⁻¹ < 1).not_ge hle
  have hstep_all (m : ℕ) : h₀ (sS m) = 1 ∧ h₀ (sS ((m : ℤ) + 1)) = 1 := by
    induction m with | zero => exact ⟨ent_eq_one κ mD rfl, hh1⟩ | succ m ih =>
      have hnot0 : sS ((m : ℤ) + 1) ∉ S₀ :=
        (by simp only [Set.mem_singleton_iff, WalkState.site.injEq]; omega); have heq := ent_eq_step
        κ mD hnot0; change h₀ (sS ((m : ℤ) + 1)) = ∫⁻ y, h₀ y ∂(κ (sS ((m : ℤ) + 1))) at heq; rw
        [ih.2, lint_notMem (hnotD (by omega) ih.2), add_sub_cancel_right, ih.1, mul_one] at heq;
      have h2 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ * 1 = 1 :=
        (by rw [mul_one]; simpa [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)); have hm2 : h₀ (sS
        ((m : ℤ) + 1 + 1)) = 1 := (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp
        ((ENNReal.add_right_inj (by norm_num)).mp (h2.trans heq).symm); exact ⟨ by push_cast; exact
        ih.2, by push_cast; exact hm2⟩
  refine top_unique (le_of_forall_lt fun b hb ↦ ?_); obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hb.ne;
  let xSeq : ℕ → ℤ := fun k ↦ (N : ℤ) + (k : ℤ); have hxSeq : IsTrapSeq xSeq :=
    ⟨by dsimp [xSeq]; omega, fun k _ ↦ by dsimp [xSeq]; omega⟩; have hle : τInt (Dseq xSeq) (xSeq 1)
    1 ≤ τPos D 1 := by
    refine meanHit_le_map id (fun u hu ↦ by cases u with
      | sink => exact absurd (sink_intExit _) hu | site z =>
        change sS z ∉ Aint (xSeq 1) at hu; change sS z ∉ Apos; rw [mem_intExit, not_not] at hu; rw
          [mem_posExit]; omega) (fun w hw f ↦ ?_) (sS 1)
    cases w with | sink => exact absurd (sink_intExit _) hw | site z =>
      change sS z ∉ Aint (xSeq 1) at hw; rw [mem_intExit, not_not] at hw; have hz_not1 : z ∉ Dseq
        xSeq := (by rintro ⟨k, hk, rfl⟩; exact hw.2.not_ge (hxSeq.le_of_le le_rfl hk)); have hz_not2
        : z ∉ D := hnotD hw.1
        (by simpa [Int.toNat_of_nonneg (by omega : 0 ≤ z)] using (hstep_all z.toNat).1); dsimp only
        [id]; rw [lint_notMem hz_not1, lint_notMem hz_not2]
  have hval : τInt (Dseq xSeq) (xSeq 1) 1 = (N : ℝ≥0∞) := (by
      rw [hxSeq.expectedIntervalStoppingTime_one le_rfl]; have hA : seqA xSeq 1 - 1 = (N : ℝ) := (by
      rw [seqA_def, seqQ_one, seqP_one, sq, mul_div_cancel_right₀ _ (hxSeq.cast_pos le_rfl).ne'];
      dsimp [xSeq]; push_cast; ring); rw [hA, ENNReal.ofReal_natCast]); exact hN.trans_le (hval ▸
    hle)
theorem posHalfLineSinkProb_pos_of_expectedPosHalfLineTime_lt_top {D} (h : τPos D 1 < ⊤) : 0 < pPos
    D := pos_iff_ne_zero.mpr fun hp0 ↦ h.ne (posTime_eq_top_of_zero hp0)
theorem negHalfLineSinkProb_pos_of_expectedNegHalfLineTime_lt_top {D} (h : τNeg D (-1) < ⊤) : 0 <
    pNeg D := by
  rw [negHalfLineSinkProb_eq_posHalfLineSinkProb_neg]; rw [expectedNegHalfLineTime_neg D 1] at h;
  exact posHalfLineSinkProb_pos_of_expectedPosHalfLineTime_lt_top h
theorem excursionSinkProb_pos_of_expectedPosHalfLineTime_lt_top {D} (h : τPos D 1 < ⊤) : 0 < qExc D
    := by
  refine lt_of_lt_of_le ?_ ((le_add_self : c₀ D * pPos D ≤ p₀ D + c₀ D * pPos D).trans le_self_add);
  exact ENNReal.mul_pos (lt_of_lt_of_le (by norm_num) (three_le_half D)).ne'
    (posHalfLineSinkProb_pos_of_expectedPosHalfLineTime_lt_top h).ne'
theorem excursionSinkProb_le_one (D) : qExc D ≤ 1 := le_self_add.trans (excSink_add_ret D).le
/-- **Theorem 4.4 (`\label{thm:excursion_equivalence}`, finiteness equivalence)**. -/
theorem expectedStoppingTime_zero_lt_top_iff (D) : τE D 0 < ⊤ ↔ τPos D 1 < ⊤ ∧ τNeg D (-1) < ⊤ := by
  have hc_ne : c₀ D ≠ 0 := (lt_of_lt_of_le (by norm_num) (three_le_half D)).ne'; constructor
  · intro h0; have hL : 1 + c₀ D * τPos D 1 + c₀ D * τNeg D (-1) < ⊤ := le_self_add.trans_lt
      ((expectedStoppingTime_zero_eq_excursion_fixedPoint D).symm ▸ h0); exact
      ⟨lt_top_of_mul_lt_top_left hc_ne ((le_add_self.trans le_self_add).trans_lt hL),
      lt_top_of_mul_lt_top_left hc_ne (le_add_self.trans_lt hL)⟩
  · rintro ⟨hpos, hneg⟩; set κ := κW D; set h₀ := κ.entranceProb S₀; set L := 1 + c₀ D * τPos D 1 +
      c₀ D * τNeg D (-1); set q := qExc D; have hq_pos : 0 < q :=
      excursionSinkProb_pos_of_expectedPosHalfLineTime_lt_top hpos; have hq_top : q ≠ ⊤ :=
      (lt_of_le_of_lt (excursionSinkProb_le_one D) ENNReal.one_lt_top).ne; have hc_top : c₀ D < ⊤ :=
      (by by_cases h0 : 0 ∈ D; (· rw [half_mem h0]; norm_num); (· rw [half_notMem h0]; norm_num));
    have hL_top : L < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
      ENNReal.mul_lt_top hc_top hpos⟩, ENNReal.mul_lt_top hc_top hneg⟩; set c := L / q; have hc_fin
      : c < ⊤ := ENNReal.div_lt_top hL_top.ne hq_pos.ne'; let g : WalkState → ℝ≥0∞
      | .sink => 0 | .site z => (if 0 ≤ z then τPos D z else τNeg D z) + h₀ (sS z) * c
    have hg_pos : ∀ {z : ℤ}, 0 ≤ z → g (sS z) = τPos D z + h₀ (sS z) * c := fun hz ↦ by
        dsimp only [g]; rw [ite_eq_left hz]
    have hτ0 : τPos D 0 = 0 := hit_eq_zero κ mD (mem_posExit.mpr le_rfl); have hh0 : h₀ (sS 0) = 1
      := ent_eq_one κ mD rfl; have hg0 : g (sS 0) = c :=
      (by rw [hg_pos le_rfl, hτ0, hh0, zero_add, one_mul]); have hg_neg : ∀ {z : ℤ}, 0 ≤ z → g (rWS
      (sS z)) = τPos (negSet D) z + (κW (negSet D)).entranceProb S₀ (sS z) * c := fun {z} hz ↦ by
      rw [← expectedNegHalfLineTime_neg D z, ← entranceProb_zero_neg D z]; dsimp only
        [reflectWalkState, g]; by_cases hz0 : z = 0;
      (· subst hz0; have hτn0 : τNeg D 0 = 0 := hit_eq_zero κ mD (mem_negExit.mpr le_rfl); rw
            [neg_zero, ite_eq_left le_rfl, hτ0, hτn0]); (· rw [ite_eq_right (by omega)])
    have hstep : ∀ u ∉ sinkSet, 1 + ∫⁻ y, g y ∂(κ u) ≤ g u := fun u hu ↦ by cases u with
      | sink => exact absurd rfl hu | site z =>
        rcases lt_trichotomy z 0 with hzn | rfl | hzp
        · have hrefl := lint_reflect (negSet D) (sS (-z)) g; rw [negSet_negSet D] at hrefl; have h1
            := (lint_posProfile (negSet D) c (by omega : 1 ≤ -z) (fun y ↦ g (rWS y)) rfl hg_neg).le;
          have hrz : rWS (sS (-z)) = WalkState.site z := (by simp [reflectWalkState]); rw [hrz]
            at hrefl h1; rw [hrefl] at h1; exact h1
        · rw [hg0]; have hg1 : g (sS 1) = τPos D 1 + (1 - pPos D) * c :=
            (by rw [hg_pos zero_le_one, one_sub_posHalfLineSinkProb]); have hgm1 : g (sS (-1)) =
            τNeg D (-1) + (1 - pNeg D) * c :=
            (by dsimp only [g]; rw [ite_eq_right (by omega), one_sub_negHalfLineSinkProb]); have
            hint0 : 1 + ∫⁻ y, g y ∂(κ (sS 0)) = L + (c₀ D * (1 - pPos D) + c₀ D * (1 - pNeg D)) * c
            := (by rw [one_add_lint_zero D rfl, hg1, hgm1]; dsimp only [L]; ring); have hqc : q * c
            = L := ENNReal.mul_div_cancel hq_pos.ne' hq_top; rw [hint0, ← hqc, ← add_mul,
            excSink_add_ret D, one_mul]
        (· exact (lint_posProfile D c hzp g rfl hg_pos).le)
    exact ((hit_le_super κ mD (mC g) hstep (sS 0)).trans_eq hg0).trans_lt hc_fin
theorem excursionSinkProb_mul_expectedStoppingTime_zero {D} (hq : qExc D ≠ 0) : qExc D * τE D 0 = 1
    + c₀ D * τPos D 1 + c₀ D * τNeg D (-1) := by
  set e₀ := τE D 0; set L := 1 + c₀ D * τPos D 1 + c₀ D * τNeg D (-1); set r := c₀ D * (1 - pPos D)
    + c₀ D * (1 - pNeg D); by_cases hfin : e₀ < ⊤
  · have hfp : e₀ = L + r * e₀ := expectedStoppingTime_zero_eq_excursion_fixedPoint D; have hqr :
      qExc D * e₀ + r * e₀ = e₀ := (by rw [← add_mul, excSink_add_ret D, one_mul]); have hre_top : r
      * e₀ ≠ ⊤ := ENNReal.mul_ne_top (lt_of_le_of_lt (le_add_self.trans (excSink_add_ret D).le)
      ENNReal.one_lt_top).ne hfin.ne; exact (ENNReal.add_left_inj hre_top).mp (hqr.trans hfp)
  · have he_top : e₀ = ⊤ := not_lt_top_iff.mp hfin; have hL_top : L = ⊤ := (by
        by_contra hL_ne; have hL_lt : L < ⊤ := lt_top_iff_ne_top.mpr hL_ne; have hc_ne : c₀ D ≠ 0 :=
          (lt_of_lt_of_le (by norm_num) (three_le_half D)).ne'; exact hfin
          ((expectedStoppingTime_zero_lt_top_iff D).mpr ⟨lt_top_of_mul_lt_top_left hc_ne
          ((le_add_self.trans le_self_add).trans_lt hL_lt), lt_top_of_mul_lt_top_left hc_ne
          (le_add_self.trans_lt hL_lt)⟩)); rw [he_top, hL_top, ENNReal.mul_top hq]
/-- **Theorem 4.4 (`\label{thm:excursion_equivalence}`, repaired absorption formula (9))**. -/
theorem expectedStoppingTime_zero_eq_div (D) : τE D 0 = (1 + c₀ D * τPos D 1 + c₀ D * τNeg D (-1)) /
    qExc D := by
  have hq_top : qExc D ≠ ⊤ := (lt_of_le_of_lt (excursionSinkProb_le_one D) ENNReal.one_lt_top).ne;
  rcases eq_or_ne (qExc D) 0 with hq0 | hq
  · have hpos_top : τPos D 1 = ⊤ := (by
        by_contra hlt; exact (excursionSinkProb_pos_of_expectedPosHalfLineTime_lt_top
          (lt_top_iff_ne_top.mpr hlt)).ne' hq0); have he_top : τE D 0 = ⊤ := not_lt_top_iff.mp fun
      h0 ↦ ((expectedStoppingTime_zero_lt_top_iff D).mp h0).1.ne hpos_top; rw [he_top, hq0,
      ENNReal.div_zero]; exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_self_add.trans le_self_add))
  · rw [← excursionSinkProb_mul_expectedStoppingTime_zero hq, ENNReal.div_eq_inv_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel hq hq_top, one_mul]
/-- **Counterexample to the printed numerator of Equation (9) (`\eqref{eq:absorption_formula}`)**:
for the infinite trap set $D = \mathbb{Z} \setminus \{0\}$ ($p = 0$), $\mathbb{E}_0[T]$ strictly
exceeds $(p \cdot 1 + \frac{1-p}{2}\mathbb{E}_1[\tau] + \frac{1-p}{2}\mathbb{E}_{-1}[\tau]) / q$.
-/
theorem absorption_formula_paper_numerator_ne_for_compl_zero : let D : Set ℤ := {z : ℤ | z ≠ 0}; τE
    D 0 ≠ (p₀ D * 1 + c₀ D * τPos D 1 + c₀ D * τNeg D (-1)) / qExc D := by
  intro D; have hpos_le : τPos D 1 ≤ 3 := by
    let g : WalkState → ℝ≥0∞ | .sink => 0 | .site z => if z ≤ 0 then 0 else 3; refine (hit_le_super
      (κW D) mD (mC g) (fun u hu ↦ ?_) (sS 1)).trans (by dsimp [g]; rfl); cases u with
    | sink => exact absurd sink_posExit hu | site z =>
      change sS z ∉ Apos at hu; rw [mem_posExit] at hu; rw [lint_mem (by dsimp [D]; omega : z ∈ D)];
      have hle (w : ℤ) : g (sS w) ≤ 3 := (by dsimp [g]; split_ifs <;> norm_num); rw [show g
        (siteState z) = 3 from ite_eq_right hu, show g sinkState = 0 from rfl, mul_zero, add_zero];
      exact (add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left (hle _) zero_le)
        (mul_le_mul_of_nonneg_left (hle _) zero_le)) 1).trans_eq
        (by rw [ENNReal.inv_mul_cancel (by simp) (by simp)]; norm_num)
  have hpos_lt : τPos D 1 < ⊤ := hpos_le.trans_lt (by norm_num); have hpre : (fun w : ℤ ↦ -w) ⁻¹' D
    = D := (by ext w; simp [D]); have hneg_lt : τNeg D (-1) < ⊤ :=
    (by rw [expectedNegHalfLineTime_neg D 1, hpre]; exact hpos_lt); have h0_not : 0 ∉ D :=
    (by simp [D]); have hq_pos : 0 < qExc D :=
    excursionSinkProb_pos_of_expectedPosHalfLineTime_lt_top hpos_lt; have hq_top : qExc D ≠ ⊤ :=
    (lt_of_le_of_lt (excursionSinkProb_le_one D) ENNReal.one_lt_top).ne; rw
    [expectedStoppingTime_zero_eq_div D, half_notMem h0_not, originTrapProb_of_notMem h0_not,
    zero_mul, zero_add]; set S := (2⁻¹ : ℝ≥0∞) * τPos D 1 + (2⁻¹ : ℝ≥0∞) * τNeg D (-1); have hS_top
    : S ≠ ⊤ := (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hpos_lt, ENNReal.mul_lt_top
    (by norm_num) hneg_lt⟩).ne; rw [add_assoc 1]; intro heq; have h1S : 1 + S = S := (by
      rw [← ENNReal.div_mul_cancel hq_pos.ne' hq_top (b := 1 + S), heq, ENNReal.div_mul_cancel
        hq_pos.ne' hq_top]); exact one_ne_zero ((ENNReal.add_left_inj hS_top).mp
    (by rw [h1S, zero_add]))
/-- Explicit witness verifying that $D = \mathbb{Z} \setminus \{0\}$ satisfies all standing
($|D| = \infty$) and local hypotheses of Section 4.2 and Theorem 4.4 while refuting the printed
numerator in Equation (9) (`\label{eq:absorption_formula}`). -/
theorem exists_infinite_trapSet_absorption_formula_counterexample :
    ∃ D : Set ℤ, D.Infinite ∧ 0 ∉ D ∧ τPos D 1 < ⊤ ∧ τNeg D (-1) < ⊤ ∧ 0 < qExc D ∧
      τE D 0 ≠ (p₀ D * 1 + c₀ D * τPos D 1 + c₀ D * τNeg D (-1)) / qExc D := by
  let D : Set ℤ := {z : ℤ | z ≠ 0}
  have hinf : D.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ))
      (fun a b h ↦ by dsimp at h; omega) (fun n ↦ by dsimp [D]; omega)
  have hpos_le : τPos D 1 ≤ 3 := by
    let g : WalkState → ℝ≥0∞ | .sink => 0 | .site z => if z ≤ 0 then 0 else 3
    refine (hit_le_super (κW D) mD (mC g) (fun u hu ↦ ?_) (sS 1)).trans (by dsimp [g]; rfl)
    cases u with
    | sink => exact absurd sink_posExit hu
    | site z =>
      change sS z ∉ Apos at hu; rw [mem_posExit] at hu
      rw [lint_mem (by dsimp [D]; omega : z ∈ D)]
      have hle (w : ℤ) : g (sS w) ≤ 3 := by dsimp [g]; split_ifs <;> norm_num
      rw [show g (siteState z) = 3 from ite_eq_right hu, show g sinkState = 0 from rfl,
        mul_zero, add_zero]
      exact (add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left (hle _) zero_le)
        (mul_le_mul_of_nonneg_left (hle _) zero_le)) 1).trans_eq
        (by rw [ENNReal.inv_mul_cancel (by simp) (by simp)]; norm_num)
  have hpos_lt : τPos D 1 < ⊤ := hpos_le.trans_lt (by norm_num)
  have hpre : (fun w : ℤ ↦ -w) ⁻¹' D = D := by ext w; simp [D]
  have hneg_lt : τNeg D (-1) < ⊤ := by rw [expectedNegHalfLineTime_neg D 1, hpre]; exact hpos_lt
  exact ⟨D, hinf, by simp [D], hpos_lt, hneg_lt,
    excursionSinkProb_pos_of_expectedPosHalfLineTime_lt_top hpos_lt,
    absorption_formula_paper_numerator_ne_for_compl_zero⟩
/-- For $z \ge 0$, `expectedPosHalfLineTime D z` equals the expected hitting time of the exact
set $\{0, s\}$ ($\tau = \inf\{n \ge 0 : X_n \in \{0, s\}\}$, Theorem 4.4, line 613). -/
theorem expectedPosHalfLineTime_eq_meanSetHittingTime_zero_sink (D : Set ℤ) {z : ℤ} (hz : 0 ≤ z) :
    τPos D z = (κW D).meanSetHittingTime ({sS 0, kS} : Set WalkState) (sS z) := by
  set A₀ : Set WalkState := {sS 0, kS}
  have hsub : A₀ ⊆ Apos := by
    rintro u (rfl | rfl)
    · exact mem_posExit.mpr le_rfl
    · exact sink_posExit
  refine le_antisymm ((κW D).meanSetHittingTime_anti (sS z) hsub) ?_
  let g : WalkState → ℝ≥0∞
    | .sink => 0
    | .site w => if 0 ≤ w then τPos D w else ⊤
  have hstep : ∀ u ∉ A₀, 1 + ∫⁻ y, g y ∂(κW D u) ≤ g u := by
    intro u hu
    cases u with
    | sink => exact absurd (Or.inr rfl) hu
    | site w =>
      have hw0 : w ≠ 0 := fun h ↦ hu (Or.inl (by simp [h]))
      by_cases hw : 0 ≤ w
      · have hgw : g (sS w) = τPos D w := ite_eq_left hw
        have hgm : g (sS (w - 1)) = τPos D (w - 1) := ite_eq_left (by omega)
        have hgp : g (sS (w + 1)) = τPos D (w + 1) := ite_eq_left (by omega)
        have hgs : g kS = (κW D).meanSetHittingTime Apos kS :=
          (hit_eq_zero (κW D) mD sink_posExit).symm
        rw [hgw, lint_site_congr D w hgs hgm hgp,
          ← hit_eq_step (κW D) mD (mem_posExit.not.mpr (by omega))]
        exact le_rfl
      · rw [show g (sS w) = ⊤ from ite_eq_right hw]
        exact le_top
  simpa [g, ite_eq_left hz] using hit_le_super (κW D) mD (mC g) hstep (sS z)
/-- For $z \le 0$, `expectedNegHalfLineTime D z` equals the expected hitting time of the exact
set $\{0, s\}$ ($\tau = \inf\{n \ge 0 : X_n \in \{0, s\}\}$, Theorem 4.4, line 613). -/
theorem expectedNegHalfLineTime_eq_meanSetHittingTime_zero_sink (D : Set ℤ) {z : ℤ} (hz : z ≤ 0) :
    τNeg D z = (κW D).meanSetHittingTime ({sS 0, kS} : Set WalkState) (sS z) := by
  set A₀ : Set WalkState := {sS 0, kS}
  have hnot_rWS : ∀ u ∉ A₀, rWS u ∉ A₀ := by
    rintro (w | _) hu (h0 | hs)
    · exact hu (Or.inl (by
        have hw : -w = 0 := WalkState.site.inj h0
        simp [show w = 0 by omega]))
    · nomatch hs
    · nomatch h0
    · exact hu (Or.inr rfl)
  have hrefl : (κW D).meanSetHittingTime A₀ (sS z) =
      (κW (negSet D)).meanSetHittingTime A₀ (sS (-z)) := by
    refine le_antisymm
      (by simpa [reflectWalkState] using meanHit_le_reflect D hnot_rWS (sS z)) ?_
    have hle' := meanHit_le_reflect (negSet D) hnot_rWS (sS (-z))
    rw [negSet_negSet D] at hle'
    simpa [reflectWalkState] using hle'
  rw [hrefl, ← expectedPosHalfLineTime_eq_meanSetHittingTime_zero_sink (negSet D) (by omega),
    ← expectedNegHalfLineTime_neg D (-z), neg_neg]
/-- For every trap set $D$ and $z \ge 0$, the trapped walk hits $\{0, s\}$ almost surely:
$\mathbb{P}_z(\tau < \infty) = 1$. -/
theorem entranceProb_zero_sink_eq_one (D : Set ℤ) {z : ℤ} (hz : 0 ≤ z) :
    (κW D).entranceProb ({sS 0, kS} : Set WalkState) (sS z) = 1 := by
  set A₀ : Set WalkState := {sS 0, kS}
  set e : WalkState → ℝ≥0∞ := (κW D).entranceProb A₀
  have he_le (u : WalkState) : e u ≤ 1 := ent_le_one (κW D) A₀ u
  have he_ne (u : WalkState) : e u ≠ ⊤ := (lt_of_le_of_lt (he_le u) ENNReal.one_lt_top).ne
  have he0 : e (sS 0) = 1 := ent_eq_one (κW D) mD (Or.inl rfl)
  have hes : e kS = 1 := ent_eq_one (κW D) mD (Or.inr rfl)
  let u : ℕ → ℝ := fun n ↦ 1 - (e (sS (n : ℤ))).toReal
  have hu0 : u 0 = 0 := by simp [u, he0]
  have hu_nonneg (n : ℕ) : 0 ≤ u n := by
    dsimp only [u]; linarith [ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using he_le (sS (n : ℤ)))]
  have hu_le_one (n : ℕ) : u n ≤ 1 := by
    dsimp only [u]; linarith [ENNReal.toReal_nonneg (a := e (sS (n : ℤ)))]
  have hconv (n : ℕ) (hn : 1 ≤ n) : u n - u (n - 1) ≤ u (n + 1) - u n := by
    have hnot : sS (n : ℤ) ∉ A₀ := by
      rintro (h0 | hs)
      · have := WalkState.site.inj h0; omega
      · nomatch hs
    have hstep := ent_eq_step (κW D) mD hnot
    change e (sS (n : ℤ)) = ∫⁻ y, e y ∂(κW D (sS (n : ℤ))) at hstep
    have hsub1 : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
    have hadd1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by omega
    by_cases hmem : (n : ℤ) ∈ D
    · rw [lint_mem hmem, hes, mul_one, hsub1, hadd1] at hstep
      have h1 : (3⁻¹ : ℝ≥0∞) * e (sS ((n - 1 : ℕ) : ℤ)) ≠ ⊤ :=
        ENNReal.mul_ne_top (by norm_num) (he_ne _)
      have h2 : (3⁻¹ : ℝ≥0∞) * e (sS ((n + 1 : ℕ) : ℤ)) ≠ ⊤ :=
        ENNReal.mul_ne_top (by norm_num) (he_ne _)
      have hr := congrArg ENNReal.toReal hstep
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (by norm_num),
        ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hr
      have hu_eq : u n = 3⁻¹ * u (n - 1) + 3⁻¹ * u (n + 1) := by dsimp only [u]; linarith
      linarith [hu_nonneg (n - 1), hu_nonneg (n + 1)]
    · rw [lint_notMem hmem, hsub1, hadd1] at hstep
      have h1 : (2⁻¹ : ℝ≥0∞) * e (sS ((n - 1 : ℕ) : ℤ)) ≠ ⊤ :=
        ENNReal.mul_ne_top (by norm_num) (he_ne _)
      have h2 : (2⁻¹ : ℝ≥0∞) * e (sS ((n + 1 : ℕ) : ℤ)) ≠ ⊤ :=
        ENNReal.mul_ne_top (by norm_num) (he_ne _)
      have hr := congrArg ENNReal.toReal hstep
      rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hr
      dsimp only [u]; linarith
  have hdiff_mono (j r : ℕ) : u (j + 1) - u j ≤ u (j + 1 + r) - u (j + r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h := hconv (j + 1 + r) (by omega)
      rw [show j + 1 + r - 1 = j + r by omega, show j + 1 + r + 1 = j + 1 + (r + 1) by omega] at h
      rw [show j + (r + 1) = j + 1 + r by omega]
      exact ih.trans h
  have hdiff_le_zero (j : ℕ) : u (j + 1) - u j ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hlin (r : ℕ) : u j + (r : ℝ) * (u (j + 1) - u j) ≤ u (j + r) := by
      induction r with
      | zero => simp
      | succ r ih =>
        have hstep := hdiff_mono j r
        rw [show j + (r + 1) = j + 1 + r by omega, Nat.cast_add, Nat.cast_one]
        linarith
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / (u (j + 1) - u j))
    have hmul : 1 < (r : ℝ) * (u (j + 1) - u j) := (div_lt_iff₀ hpos).mp hr
    linarith [hlin r, hu_nonneg j, hu_le_one (j + r)]
  have hu_zero (n : ℕ) : u n = 0 := by
    induction n with
    | zero => exact hu0
    | succ n ih =>
      have hle := hdiff_le_zero n
      linarith [hu_nonneg (n + 1)]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  have htoReal : (e (sS (n : ℤ))).toReal = 1 := by linarith [hu_zero n]
  rw [← ENNReal.ofReal_toReal (he_ne (sS (n : ℤ))), htoReal, ENNReal.ofReal_one]
private lemma measure_leave_sink_eq_zero (D : Set ℤ) (u : WalkState) :
    markovChainLaw (Measure.dirac u) (κW D)
      {ω : ℕ → WalkState | ∃ k : ℕ, ω k = kS ∧ ω (k + 1) ≠ kS} = 0 := by
  have hstep (k : ℕ) : markovChainLaw (Measure.dirac u) (κW D)
      {ω : ℕ → WalkState | ω k = kS ∧ ω (k + 1) ≠ kS} = 0 := by
    let E : Set (ℕ → WalkState) := {ω | ω 0 = kS ∧ ω 1 ≠ kS}
    have hE_meas : MeasurableSet E :=
      ((measurableSet_singleton kS).preimage (measurable_pi_apply 0)).inter
        (((measurableSet_singleton kS).compl).preimage (measurable_pi_apply 1))
    have hpre : {ω : ℕ → WalkState | ω k = kS ∧ ω (k + 1) ≠ kS} = (shift WalkState)^[k] ⁻¹' E := by
      ext ω; simp [E, shift_iterate_apply, add_comm]
    rw [hpre, ← Measure.map_apply (measurable_shift_iterate k) hE_meas,
      Measure.markovChainLaw_map_shift_iterate, Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hE_meas (κW D).markovChainKernel.aemeasurable]
    refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hE_meas)).mpr ?_
    refine Filter.Eventually.of_forall fun v ↦ ?_
    dsimp only; rw [Kernel.markovChainKernel_apply, Pi.zero_apply]
    by_cases hv : v = kS
    · subst hv
      rw [measure_eq_zero_iff_ae_notMem]
      have h1 : markovChainLaw (Measure.dirac kS) (κW D) {ω | ω 1 ≠ kS} = 0 := by
        have hm1 : MeasurableSet ({ω : ℕ → WalkState | ω 0 ≠ kS}) :=
          ((measurableSet_singleton kS).compl).preimage (measurable_pi_apply 0)
        have hpre1 : {ω : ℕ → WalkState | ω 1 ≠ kS} = (shift WalkState)^[1] ⁻¹' {ω | ω 0 ≠ kS} := by
          ext ω; simp [shift_apply]
        rw [hpre1, ← Measure.map_apply (measurable_shift_iterate 1) hm1,
          Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind (κW D).measurable,
          trappedWalkKernel_apply, trappedWalkMeasure_sink, measure_eq_zero_iff_ae_notMem]
        filter_upwards [(κW D).ae_eval_zero_eq_self kS] with ω hω hne
        exact hne hω
      filter_upwards [compl_mem_ae_iff.mpr h1] with ω hω hmem
      exact hω hmem.2
    · rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [(κW D).ae_eval_zero_eq_self v] with ω hω hmem
      exact hv (hω.symm.trans hmem.1)
  have hun : {ω : ℕ → WalkState | ∃ k : ℕ, ω k = kS ∧ ω (k + 1) ≠ kS} =
      ⋃ k : ℕ, {ω : ℕ → WalkState | ω k = kS ∧ ω (k + 1) ≠ kS} := by
    ext ω; simp
  rw [hun]
  exact measure_iUnion_null hstep
private lemma mem_of_hitA_eq_coe {A : Set WalkState} {ω : ℕ → WalkState} {n : ℕ}
    (hn : hitA A 0 ω = (n : WithTop ℕ)) : ω n ∈ A := by
  obtain ⟨j, ⟨_, hjn⟩, hjA⟩ := (hittingAfter_le_iff (i := n)).mp hn.le
  have hle : (n : WithTop ℕ) ≤ (j : WithTop ℕ) := hn ▸ hittingAfter_le_of_mem (Nat.zero_le j) hjA
  have hnj : n ≤ j := WithTop.coe_le_coe.mp hle
  exact (show j = n by omega) ▸ hjA
/-- **Theorem 4.4 (`\label{thm:excursion_equivalence}`, line 621)**:
$p_+ = \mathbb{P}_1(X_\tau = s)$ where $\tau = \inf\{n \ge 0 : X_n \in \{0, s\}\}$. -/
theorem posHalfLineSinkProb_eq_measure_hit_sink (D : Set ℤ) :
    pPos D = markovChainLaw (Measure.dirac (sS 1)) (κW D)
      {ω : ℕ → WalkState | ∃ n : ℕ, hitA ({sS 0, kS} : Set WalkState) 0 ω = n ∧ ω n = kS} := by
  set A₀ : Set WalkState := {sS 0, kS}
  set μ := markovChainLaw (Measure.dirac (sS 1)) (κW D)
  set Ez : Set (ℕ → WalkState) := {ω | ∃ n : ℕ, hitA A₀ 0 ω = n ∧ ω n = sS 0}
  set Es : Set (ℕ → WalkState) := {ω | ∃ n : ℕ, hitA A₀ 0 ω = n ∧ ω n = kS}
  set Ehit : Set (ℕ → WalkState) := {ω | hitA A₀ 0 ω ≠ ⊤}
  have mHitA₀ : Measurable (hittingAfter (fun n (ω : ℕ → WalkState) ↦ ω n) A₀ 0) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) mD).measurable'
  have hEs_meas : MeasurableSet Es := by
    have : Es = ⋃ n : ℕ,
        ({ω : ℕ → WalkState | hitA A₀ 0 ω = (n : WithTop ℕ)} ∩
          {ω : ℕ → WalkState | ω n = kS}) := by
      ext ω; simp [Es]
    rw [this]
    exact MeasurableSet.iUnion fun n ↦
      ((measurableSet_singleton _).preimage mHitA₀).inter
        ((measurableSet_singleton kS).preimage (measurable_pi_apply n))
  have hdisj : Disjoint Ez Es := by
    rw [Set.disjoint_iff]
    rintro ω ⟨⟨n, hn, h0⟩, ⟨m, hm, hs⟩⟩
    have hnm : n = m := WithTop.coe_injective (hn.symm.trans hm)
    subst hnm; rw [h0] at hs; nomatch hs
  have hun : Ez ∪ Es = Ehit := by
    ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq, Ez, Es, Ehit]
    constructor
    · rintro (⟨n, hn, _⟩ | ⟨n, hn, _⟩) <;> simp [hn]
    · intro hne
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
      have hmem : ω n ∈ A₀ := mem_of_hitA_eq_coe hn.symm
      rcases hmem with h0 | hs
      · exact Or.inl ⟨n, hn.symm, h0⟩
      · exact Or.inr ⟨n, hn.symm, hs⟩
  have hhit1 : μ Ehit = 1 := by
    rw [← Kernel.entranceProb_def (κW D) A₀ (sS 1)]
    exact entranceProb_zero_sink_eq_one D zero_le_one
  have hEz_eq : μ Ez = (κW D).entranceProb S₀ (sS 1) := by
    rw [Kernel.entranceProb_def]
    refine measure_congr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_leave_sink_eq_zero D (sS 1))] with ω hstay
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hstay
    have hstay_all : ∀ {n m : ℕ}, n ≤ m → ω n = kS → ω m = kS := by
      intro n m hnm hns
      induction m, hnm using Nat.le_induction with
      | base => exact hns
      | succ m _ ih => exact hstay m ih
    constructor
    · rintro ⟨n, _, h0⟩
      exact ne_top_of_le_ne_top (WithTop.coe_ne_top (a := n))
        (hittingAfter_le_of_mem (Nat.zero_le n) h0)
    · intro hne
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have hωm : ω m = sS 0 := Set.mem_singleton_iff.mp (mem_of_hitA_eq_coe hm.symm)
      have hle : hitA A₀ 0 ω ≤ (m : WithTop ℕ) :=
        hittingAfter_le_of_mem (Nat.zero_le m) (Or.inl hωm)
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
      have hnm : n ≤ m := WithTop.coe_le_coe.mp (hn ▸ hle)
      rcases mem_of_hitA_eq_coe hn.symm with h0 | hs
      · exact ⟨n, hn.symm, h0⟩
      · have := hstay_all hnm hs; rw [hωm] at this; nomatch this
  have hsum : μ Ez + μ Es = 1 := by
    rw [← measure_union hdisj hEs_meas, hun, hhit1]
  have hEz_ne : μ Ez ≠ ⊤ := by
    rw [hEz_eq]; exact (lt_of_le_of_lt (ent_le_one (κW D) S₀ (sS 1)) ENNReal.one_lt_top).ne
  rw [posHalfLineSinkProb, ← hEz_eq, ← hsum, ENNReal.add_sub_cancel_left hEz_ne]
/-- **Theorem 4.4 (`\label{thm:excursion_equivalence}`, line 623)**:
$p_- = \mathbb{P}_{-1}(X_\tau = s)$ where $\tau = \inf\{n \ge 0 : X_n \in \{0, s\}\}$. -/
theorem negHalfLineSinkProb_eq_measure_hit_sink (D : Set ℤ) :
    pNeg D = markovChainLaw (Measure.dirac (sS (-1))) (κW D)
      {ω : ℕ → WalkState | ∃ n : ℕ, hitA ({sS 0, kS} : Set WalkState) 0 ω = n ∧ ω n = kS} := by
  set A₀ : Set WalkState := {sS 0, kS}
  set E : Set (ℕ → WalkState) := {ω | ∃ n : ℕ, hitA A₀ 0 ω = n ∧ ω n = kS}
  have hE_meas : MeasurableSet E := by
    have mHitA₀ : Measurable (hittingAfter (fun n (ω : ℕ → WalkState) ↦ ω n) A₀ 0) :=
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) mD).measurable'
    have : E = ⋃ n : ℕ,
        ({ω : ℕ → WalkState | hitA A₀ 0 ω = (n : WithTop ℕ)} ∩
          {ω : ℕ → WalkState | ω n = kS}) := by
      ext ω; simp [E]
    rw [this]
    exact MeasurableSet.iUnion fun n ↦
      ((measurableSet_singleton _).preimage mHitA₀).inter
        ((measurableSet_singleton kS).preimage (measurable_pi_apply n))
  let Φ : (ℕ → WalkState) → (ℕ → WalkState) := fun ω n ↦ rWS (ω n)
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun n ↦
    (measurable_of_countable rWS).comp (measurable_pi_apply n)
  have hlaw : (markovChainLaw (Measure.dirac (sS (-1))) (κW D)).map Φ =
      markovChainLaw (Measure.dirac (sS 1)) (κW (negSet D)) := by
    refine measure_eq_of_prefixProj_map_eq fun m ↦ ?_
    rw [Measure.map_map (measurable_prefixProj m) hΦ_meas]
    cases m with
    | zero =>
      refine Measure.ext_of_singleton fun w ↦ ?_
      have hw : ({w} : Set (Fin 0 → WalkState)) = Set.univ := by
        ext v; simp [Subsingleton.elim v w]
      have hprob : IsProbabilityMeasure
          ((markovChainLaw (Measure.dirac (sS (-1))) (κW D)).map (prefixProj WalkState 0 ∘ Φ)) :=
        (Measure.isProbabilityMeasure_map_iff
          ((measurable_prefixProj 0).comp hΦ_meas).aemeasurable).mpr inferInstance
      rw [hw, measure_univ, measure_univ]
    | succ n =>
      refine Measure.ext_of_singleton fun w ↦ ?_
      have hpre : (prefixProj WalkState (n + 1) ∘ Φ) ⁻¹' {w} =
          prefixProj WalkState (n + 1) ⁻¹' {fun i ↦ rWS (w i)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, funext_iff,
          prefixProj, Φ]
        constructor
        · intro h i; rw [← h i, reflectWalkState_involutive]
        · intro h i; rw [h i, reflectWalkState_involutive]
      rw [Measure.map_apply ((measurable_prefixProj (n + 1)).comp hΦ_meas)
          (measurableSet_singleton w),
        hpre, ← Measure.map_apply (measurable_prefixProj (n + 1)) (measurableSet_singleton _)]
      change (Measure.map (fun ω (i : Fin (n + 1)) ↦ ω i.1)
          (markovChainLaw (Measure.dirac (sS (-1))) (κW D))) {fun i ↦ rWS (w i)} =
        (Measure.map (fun ω (i : Fin (n + 1)) ↦ ω i.1)
          (markovChainLaw (Measure.dirac (sS 1)) (κW (negSet D)))) {w}
      rw [markovChainLaw_map_prefix_apply_singleton, markovChainLaw_map_prefix_apply_singleton]
      have h0 : (Measure.dirac (sS (-1)) : Measure WalkState) {rWS (w 0)} =
          (Measure.dirac (sS 1) : Measure WalkState) {w 0} := by
        rw [Measure.dirac_apply' _ mD, Measure.dirac_apply' _ mD]
        have hiff : sS (-1) ∈ ({rWS (w 0)} : Set WalkState) ↔ sS 1 ∈ ({w 0} : Set WalkState) := by
          cases h : w 0 <;> simp [reflectWalkState]
        by_cases hc : sS 1 ∈ ({w 0} : Set WalkState)
        · simp [hc, hiff.mpr hc]
        · simp [hc, mt hiff.mp hc]
      rw [h0]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hsing := lint_reflect D (rWS (w i.castSucc))
        (Set.indicator ({w i.succ} : Set WalkState) (1 : WalkState → ℝ≥0∞))
      rw [reflectWalkState_involutive, lintegral_indicator_one mD] at hsing
      have hind : (fun y ↦ Set.indicator ({w i.succ} : Set WalkState) (1 : WalkState → ℝ≥0∞)
            (rWS y)) =
          Set.indicator ({rWS (w i.succ)} : Set WalkState) (1 : WalkState → ℝ≥0∞) := by
        ext y
        by_cases hy : y = rWS (w i.succ)
        · subst hy; simp [reflectWalkState_involutive]
        · have hne : rWS y ≠ w i.succ := fun h ↦ hy (by rw [← h, reflectWalkState_involutive])
          simp [hy, hne]
      rw [hind, lintegral_indicator_one mD] at hsing
      exact hsing
  have hpreE : Φ ⁻¹' E = E := by
    ext ω
    have hhit : hitA A₀ 0 (Φ ω) = hitA A₀ 0 ω := by
      refine WithTop.eq_of_forall_le_coe_iff fun m ↦ ?_
      rw [hittingAfter_le_iff (i := m), hittingAfter_le_iff (i := m)]
      refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
      dsimp only [Φ, A₀]
      cases ω j with
      | sink => simp [reflectWalkState]
      | site w => simp [reflectWalkState]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, hhit]
    refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
    dsimp only [Φ]
    cases ω n <;> simp [reflectWalkState]
  rw [negHalfLineSinkProb_eq_posHalfLineSinkProb_neg, posHalfLineSinkProb_eq_measure_hit_sink,
    ← hlaw, Measure.map_apply hΦ_meas hE_meas, hpreE]
/-- **Remark 2.5**: for a symmetric trap set $D = -D$, finiteness of $\mathbb{E}_0(T)$ is
equivalent to finiteness of $\mathbb{E}_1(\tau_+)$. -/
theorem expectedStoppingTime_zero_lt_top_iff_of_symmetric {D} (hsym : ∀ x, x ∈ D ↔ -x ∈ D) : τE D 0
    < ⊤ ↔ τPos D 1 < ⊤ := by
  have hpre : (fun w : ℤ ↦ -w) ⁻¹' D = D := (by ext w; exact (hsym w).symm); rw
    [expectedStoppingTime_zero_lt_top_iff, expectedNegHalfLineTime_neg D 1, hpre, and_self]
theorem expectedStoppingTime_insert_zero_lt_top_iff (D) : τE (insert 0 D) 0 < ⊤ ↔ τE D 0 < ⊤ := by
  rw [expectedStoppingTime_zero_lt_top_iff, expectedStoppingTime_zero_lt_top_iff,
    expectedPosHalfLineTime_congr (D₁ := insert 0 D) (D₂ := D) (fun x hx ↦ by simp [hx.ne']),
    expectedNegHalfLineTime_congr (D₁ := insert 0 D) (D₂ := D) (fun x hx ↦ by simp [hx.ne])]
theorem expectedStoppingTime_insert_lt_top_iff (D c x) : τE (insert c D) x < ⊤ ↔ τE D x < ⊤ := by
  have hpre : (· + c) ⁻¹' insert c D = insert 0 ((· + c) ⁻¹' D) := (by ext z; simp [add_eq_right]);
  have h1 : τE (insert c D) c = τE ((· + c) ⁻¹' insert c D) 0 :=
    (by simpa using (expectedStoppingTime_preimage_add (insert c D) c 0).symm); have h2 : τE D c =
    τE ((· + c) ⁻¹' D) 0 := (by simpa using (expectedStoppingTime_preimage_add D c 0).symm); rw
    [expectedStoppingTime_lt_top_iff_zero (insert c D) x, ← expectedStoppingTime_lt_top_iff_zero
    (insert c D) c, expectedStoppingTime_lt_top_iff_zero D x, ← expectedStoppingTime_lt_top_iff_zero
    D c, h1, h2, hpre, expectedStoppingTime_insert_zero_lt_top_iff]
/-- **Corollary 4.6 (`\label{cor:trap_independence}`, finite symmetric difference)**:
modifying finitely many traps preserves finiteness of $\mathbb{E}_x(T)$. -/
theorem expectedStoppingTime_lt_top_iff_of_symmDiff_finite {D₁ D₂} (hfin : (symmDiff D₁ D₂).Finite)
    (x) : τE D₁ x < ⊤ ↔ τE D₂ x < ⊤ := by
  have hunion : ∀ {E F : Set ℤ}, F.Finite → (τE (E ∪ F) x < ⊤ ↔ τE E x < ⊤) := fun {E F} hF ↦ by
    induction F, hF using Set.Finite.induction_on with | empty => simp | @insert c S _ _ ih =>
      rw [Set.union_insert, expectedStoppingTime_insert_lt_top_iff, ih]
  have hL := hunion (E := D₁ ∩ D₂) (hfin.subset Set.subset_union_left); have hR := hunion (E := D₁ ∩
    D₂) (hfin.subset Set.subset_union_right); have heq2 : (D₁ ∩ D₂) ∪ (D₂ \ D₁) = D₂ :=
    (by rw [Set.inter_comm, Set.inter_union_sdiff]); rw [Set.inter_union_sdiff] at hL; rw [heq2]
    at hR; exact hL.trans hR.symm
/-- **Corollary 4.6 (`\label{cor:trap_independence}`, criticality form)**: modifying finitely
many traps preserves divergence of $\mathbb{E}_x(T)$. -/
theorem expectedStoppingTime_eq_top_iff_of_symmDiff_finite {D₁ D₂} (hfin : (symmDiff D₁ D₂).Finite)
    (x) : expectedStoppingTime D₁ x = ⊤ ↔ τE D₂ x = ⊤ := by
  rw [← not_lt_top_iff, ← not_lt_top_iff, expectedStoppingTime_lt_top_iff_of_symmDiff_finite hfin x]
end Papers.arxiv_2509_03697
