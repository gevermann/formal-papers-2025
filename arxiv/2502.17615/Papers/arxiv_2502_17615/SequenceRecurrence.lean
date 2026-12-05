module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Wenyi Su, Anastasios
   Kyrillidis, "Provable Model-Parallel Distributed Principal Component Analysis with Parallel
   Deflation", arXiv:2502.17615 (v1), https://arxiv.org/abs/2502.17615. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17615.LambertBounds

/-!
# Coupled Sequence Recurrences and Surrogate Upper Bounds

This module formalizes the geometric evolution step bound for the capped linear-exponential
surrogate, the auxiliary worker rate `auxGamma`, the coupled multi-worker surrogate sequences
`surrogateB` and `surrogateG`, the inductive comparison theorem bounding coupled deflation and
eigenvector recovery errors, and the direct single-worker coupled error-propagation recurrence
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_17615.surrogateB_step_le`: geometric decay bound for
  $\min\{2, m^{\ell - \hat{s}}(\ell - \hat{s} + 1) b_0\}$ beyond the delay threshold.
* `Papers.arxiv_2502_17615.auxGamma`, `convRate_succ_eq_max_auxGamma`, `auxGamma_mem_Ioo`:
  auxiliary worker rate $\gamma_k = \frac{1}{k + 2} + \frac{k + 1}{k + 2} m_k$.
* `Papers.arxiv_2502_17615.surrogateB`, `surrogateG`: coupled surrogate sequences
  $\{\hat{B}_{k,\ell}\}$ and $\{\hat{G}_{k,\ell}\}$ and their piecewise characterizations.
* `Papers.arxiv_2502_17615.ub_seq_conv`, `ub_seq_conv_six_bound`: multi-worker inductive upper
  bounds $B_{k,\ell} \le \hat{B}_{k,\ell}$, $G_{k,\ell} \le \hat{G}_{k,\ell}$, and
  $G_{k,\ell} \le 6(\ell - s_k + 2) m_k^{\ell + 1 - s_k}$.
* `Papers.arxiv_2502_17615.coupled_error_bound_of_ge_half_le`,
  `coupled_error_bound_of_ge_half`: finite- and infinite-horizon unrolling of the coupled
  single-worker error recurrence when $m \ge 1 / 2$.

## Source correspondence

* Appendix B.1 (`main.tex`, lines 520–580, `arXiv:2502.17615v1`):
  `\label{lem:ub_seq_conv}`, and lines 576–579
  (matching `\label{eq:conv_form}`; `ub_seq_conv` omits global monotonicity/positivity on
  $\hat{s}$ since $\hat{s}_{k+1} \ge s_k \ge s_{k'} \ge 1$ follows from `s` and `h_inter`).
* Appendix B.3 (`main.tex`, lines 694–801, `arXiv:2502.17615v1`):
  `\label{sec:proof_ub_seq_conv}` and `\label{lem:Bk_evolve}`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2502_17615

/-! ### Geometric evolution step bound for the capped surrogate sequence -/

private lemma add_one_le_ratio_pow_mul {a : ℕ} (ha : 1 ≤ a) (d : ℕ) :
    ((a + d : ℕ) + 1 : ℝ) ≤ (((a : ℝ) + 1) / (a : ℝ)) ^ d * ((a : ℝ) + 1) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : ((a + (d + 1) : ℕ) + 1 : ℝ) ≤
        (((a : ℝ) + 1) / (a : ℝ)) * ((a + d : ℕ) + 1 : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact hstep.trans <| (mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq
      (by rw [pow_succ']; ring)

private lemma mul_succ_div_le_convex_comb {k a : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hkm : ((k : ℝ) * m) / (1 - m) ≤ (a : ℝ)) :
    m * (((a : ℝ) + 1) / (a : ℝ)) ≤ 1 / (k : ℝ) + ((k - 1 : ℕ) : ℝ) / (k : ℝ) * m := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hkm' : (k : ℝ) * m ≤ (a : ℝ) * (1 - m) := (div_le_iff₀ (sub_pos.mpr hm.2)).mp hkm
  rw [show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.cast_sub hk, Nat.cast_one],
    show m * (((a : ℝ) + 1) / (a : ℝ)) = (m * ((a : ℝ) + 1)) / (a : ℝ) by ring,
    show 1 / (k : ℝ) + ((k : ℝ) - 1) / (k : ℝ) * m = (1 + ((k : ℝ) - 1) * m) / (k : ℝ) by ring,
    div_le_div_iff₀ ha_pos hk_pos]
  nlinarith [hm.1]

/-- For $k \ge 1$, $m \in (0, 1)$, $b_0 \in [0, 2]$, and natural indices $\hat{s}, s, \ell$
satisfying $\frac{k m}{1 - m} + \hat{s} \le s$, $m^{s - \hat{s}} \le \frac{1}{s - \hat{s} + 1}$,
and $s \le \ell$, the capped sequence $\min\{2, m^{\ell - \hat{s}}(\ell - \hat{s} + 1) b_0\}$
decays from round $s$ to round $\ell$ at rate $\frac{1}{k} + \frac{k - 1}{k} m$. -/
theorem surrogateB_step_le {k : ℕ} (hk : 1 ≤ k) {m bInit : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hb_nonneg : 0 ≤ bInit) (hb_le : bInit ≤ 2) {sHat s ℓ : ℕ}
    (hs_ge : ((k : ℝ) * m) / (1 - m) + (sHat : ℝ) ≤ (s : ℝ))
    (hm_pow : m ^ (s - sHat) ≤ 1 / ((s - sHat : ℕ) + 1 : ℝ)) (hsℓ : s ≤ ℓ) :
    min 2 (m ^ (ℓ - sHat) * ((ℓ - sHat : ℕ) + 1 : ℝ) * bInit) ≤
      (1 / (k : ℝ) + ((k - 1 : ℕ) : ℝ) / (k : ℝ) * m) ^ (ℓ - s) *
        min 2 (m ^ (s - sHat) * ((s - sHat : ℕ) + 1 : ℝ) * bInit) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hm_pos : 0 < m := hm.1
  have hm1_pos : 0 < 1 - m := sub_pos.mpr hm.2
  have hsHat_lt_s : sHat < s := by
    have : 0 < ((k : ℝ) * m) / (1 - m) := by positivity
    exact_mod_cast (by linarith : (sHat : ℝ) < (s : ℝ))
  set a := s - sHat
  set d := ℓ - s
  have ha : 1 ≤ a := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hma_le_one : m ^ a * ((a : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hm_pow
  have hmin_rhs : min 2 (m ^ a * ((a : ℝ) + 1) * bInit) = m ^ a * ((a : ℝ) + 1) * bInit :=
    min_eq_right (by nlinarith [pow_nonneg hm_pos.le a])
  have hkm : ((k : ℝ) * m) / (1 - m) ≤ (a : ℝ) := by
    linarith [Nat.cast_sub (R := ℝ) hsHat_lt_s.le]
  rw [show ℓ - sHat = a + d by omega, hmin_rhs]
  calc
    min 2 (m ^ (a + d) * ((a + d : ℕ) + 1 : ℝ) * bInit)
      ≤ m ^ d * ((a + d : ℕ) + 1 : ℝ) * (m ^ a * bInit) :=
        (min_le_right 2 _).trans_eq (by rw [pow_add]; ring)
    _ ≤ (m * (((a : ℝ) + 1) / (a : ℝ))) ^ d * (m ^ a * ((a : ℝ) + 1) * bInit) :=
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_one_le_ratio_pow_mul ha d) (by positivity))
          (by positivity)).trans_eq (by rw [mul_pow]; ring)
    _ ≤ (1 / (k : ℝ) + ((k - 1 : ℕ) : ℝ) / (k : ℝ) * m) ^ d *
          (m ^ a * ((a : ℝ) + 1) * bInit) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (mul_succ_div_le_convex_comb hk ha hm hkm) d)
          (by positivity)

private lemma pow_succ_le_inv_succ_succ {k a : ℕ} (hk : 2 ≤ k) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hkm : ((k : ℝ) * m) / (1 - m) ≤ (a : ℝ))
    (hm_pow : m ^ a ≤ 1 / ((a : ℝ) + 1)) :
    m ^ (a + 1) ≤ 1 / ((a + 1 : ℕ) + 1 : ℝ) := by
  have hk_two : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm' : (k : ℝ) * m ≤ (a : ℝ) * (1 - m) := (div_le_iff₀ (sub_pos.mpr hm.2)).mp hkm
  have hma : m ^ a * ((a : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hm_pow
  have hstep : m * (((a + 1 : ℕ) : ℝ) + 1) ≤ (a : ℝ) + 1 := by push_cast; nlinarith [hm.1]
  rw [le_div_iff₀ (by positivity), pow_succ, show m ^ a * m * (((a + 1 : ℕ) : ℝ) + 1) =
    m ^ a * (m * (((a + 1 : ℕ) : ℝ) + 1)) by ring]
  exact (mul_le_mul_of_nonneg_left hstep (pow_nonneg hm.1.le a)).trans hma

/-! ### Auxiliary rate `auxGamma` and surrogate sequences `surrogateB`, `surrogateG` -/

/-- Auxiliary contraction rate
$\gamma_k = \frac{1}{k + 2} + \frac{k + 1}{k + 2} m_k$ associated with $0$-indexed worker $k$. -/
noncomputable def auxGamma {K : ℕ} (F : Fin K → ℝ) (k : Fin K) : ℝ :=
  1 / (k.1 + 2 : ℝ) + ((k.1 + 1 : ℝ) / (k.1 + 2 : ℝ)) * convRate F k

theorem auxGamma_def {K : ℕ} (F : Fin K → ℝ) (k : Fin K) :
    auxGamma F k = 1 / (k.1 + 2 : ℝ) + ((k.1 + 1 : ℝ) / (k.1 + 2 : ℝ)) * convRate F k := by rfl

/-- Next-worker convergence rate expressed as the maximum of the local contraction factor and
`auxGamma` of the preceding worker. -/
theorem convRate_succ_eq_max_auxGamma {K : ℕ} (F : Fin K → ℝ) {j : ℕ} (hj : j + 1 < K) :
    convRate F ⟨j + 1, hj⟩ = max (F ⟨j + 1, hj⟩) (auxGamma F ⟨j, Nat.lt_of_succ_lt hj⟩) := by
  rw [convRate_succ, auxGamma_def]

/-- Whenever every local contraction factor $F_k$ lies in $(0, 1)$, every auxiliary rate
`auxGamma F k` also lies in $(0, 1)$. -/
theorem auxGamma_mem_Ioo {K : ℕ} {F : Fin K → ℝ}
    (hF : ∀ k, F k ∈ Set.Ioo (0 : ℝ) 1) (k : Fin K) :
    auxGamma F k ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [auxGamma_def]
  obtain ⟨hm_pos, hm_lt⟩ := convRate_mem_Ioo hF k
  have hcoef : 0 < ((k.1 : ℝ) + 1) / ((k.1 : ℝ) + 2) := by positivity
  have hsum : 1 / ((k.1 : ℝ) + 2) + ((k.1 : ℝ) + 1) / ((k.1 : ℝ) + 2) * 1 = 1 := by
    field_simp; ring
  exact ⟨by positivity, by linarith [mul_lt_mul_of_pos_left hm_lt hcoef]⟩

private noncomputable def surrogateAux {K : ℕ} (F C lam D0 : Fin K → ℝ)
    (sHat s : Fin K → ℕ) : Bool → Fin K → ℕ → ℝ
  | false, k, ℓ =>
      let bInit := C k * ∑ k' ∈ (Finset.univ.filter (· < k)).attach,
        lam k'.1 * surrogateAux F C lam D0 sHat s true k'.1 (sHat k - 1)
      if ℓ < sHat k then 0
      else if ℓ = sHat k then bInit
      else
        let mPrev := if hk : 0 < k.1 then
          convRate F ⟨k.1 - 1, Nat.lt_trans (Nat.sub_lt hk Nat.one_pos) k.2⟩ else -1
        min 2 (mPrev ^ (ℓ - sHat k) * ((ℓ - sHat k : ℕ) + 1 : ℝ) * bInit)
  | true, k, ℓ =>
      let gInit := D0 k + surrogateAux F C lam D0 sHat s false k (s k - 1) +
        (if 2 ≤ s k then surrogateAux F C lam D0 sHat s false k (s k - 2) else 0)
      if ℓ < s k - 1 then 0 else if ℓ = s k - 1 then gInit
      else (convRate F k) ^ (ℓ - s k + 1) * ((ℓ - s k : ℕ) + 2 : ℝ) * gInit
termination_by tag k _ => 2 * k.1 + if tag then 1 else 0
decreasing_by
  all_goals simp_wf
  · have hk' : k'.1.1 < k.1 := (Finset.mem_filter.mp k'.2).2; omega

/-- Surrogate deflation-perturbation upper-bound sequence $\hat{B}_{k,\ell}$ indexed by worker
`k : Fin K` and communication round `ℓ : ℕ`. -/
noncomputable def surrogateB {K : ℕ} (F C lam D0 : Fin K → ℝ)
    (sHat s : Fin K → ℕ) (k : Fin K) (ℓ : ℕ) : ℝ :=
  surrogateAux F C lam D0 sHat s false k ℓ

/-- Surrogate eigenvector-error upper-bound sequence $\hat{G}_{k,\ell}$ indexed by worker
`k : Fin K` and communication round `ℓ : ℕ`. -/
noncomputable def surrogateG {K : ℕ} (F C lam D0 : Fin K → ℝ)
    (sHat s : Fin K → ℕ) (k : Fin K) (ℓ : ℕ) : ℝ :=
  surrogateAux F C lam D0 sHat s true k ℓ

theorem surrogateB_def {K : ℕ} (F C lam D0 : Fin K → ℝ) (sHat s : Fin K → ℕ)
    (k : Fin K) (ℓ : ℕ) :
    surrogateB F C lam D0 sHat s k ℓ =
      if ℓ < sHat k then 0
      else if ℓ = sHat k then
        C k * ∑ k' ∈ Finset.univ.filter (· < k),
          lam k' * surrogateG F C lam D0 sHat s k' (sHat k - 1)
      else
        min 2 ((if hk : 0 < k.1 then
            convRate F ⟨k.1 - 1, Nat.lt_trans (Nat.sub_lt hk Nat.one_pos) k.2⟩ else -1) ^
          (ℓ - sHat k) * ((ℓ - sHat k : ℕ) + 1 : ℝ) *
          (C k * ∑ k' ∈ Finset.univ.filter (· < k),
            lam k' * surrogateG F C lam D0 sHat s k' (sHat k - 1))) := by
  dsimp only [surrogateB]; rw [surrogateAux.eq_def]
  simp only [surrogateG, Finset.sum_attach (Finset.univ.filter (· < k))
    (fun k' ↦ lam k' * surrogateAux F C lam D0 sHat s true k' (sHat k - 1))]

theorem surrogateG_def {K : ℕ} (F C lam D0 : Fin K → ℝ) (sHat s : Fin K → ℕ)
    (k : Fin K) (ℓ : ℕ) :
    surrogateG F C lam D0 sHat s k ℓ =
      if ℓ < s k - 1 then 0
      else if ℓ = s k - 1 then
        D0 k + surrogateB F C lam D0 sHat s k (s k - 1) +
          (if 2 ≤ s k then surrogateB F C lam D0 sHat s k (s k - 2) else 0)
      else
        (convRate F k) ^ (ℓ - s k + 1) * ((ℓ - s k : ℕ) + 2 : ℝ) *
          (D0 k + surrogateB F C lam D0 sHat s k (s k - 1) +
            (if 2 ≤ s k then surrogateB F C lam D0 sHat s k (s k - 2) else 0)) := by
  dsimp only [surrogateG]; rw [surrogateAux.eq_def]; rfl

/-- Before the inter-worker threshold $\hat{s}_k$, `surrogateB` vanishes. -/
theorem surrogateB_eq_of_lt {K : ℕ} (F C lam D0 : Fin K → ℝ) (sHat s : Fin K → ℕ)
    (k : Fin K) {ℓ : ℕ} (hℓ : ℓ < sHat k) :
    surrogateB F C lam D0 sHat s k ℓ = 0 := by
  rw [surrogateB_def, ite_eq_left_iff.mpr fun h ↦ absurd hℓ h]

/-- At the inter-worker threshold $\ell = \hat{s}_k$, `surrogateB` equals the weighted sum of
preceding workers' `surrogateG` values at round $\hat{s}_k - 1$. -/
theorem surrogateB_eq_of_eq {K : ℕ} (F C lam D0 : Fin K → ℝ) (sHat s : Fin K → ℕ)
    (k : Fin K) {ℓ : ℕ} (hℓ : ℓ = sHat k) :
    surrogateB F C lam D0 sHat s k ℓ =
      C k * ∑ k' ∈ Finset.univ.filter (· < k),
        lam k' * surrogateG F C lam D0 sHat s k' (sHat k - 1) := by
  subst hℓ; rw [surrogateB_def]; simp

/-- Strictly after the threshold $\hat{s}_k$, `surrogateB` is given by the capped
linear-exponential formula seeded by its value at $\hat{s}_k$. -/
theorem surrogateB_eq_of_gt {K : ℕ} (F C lam D0 : Fin K → ℝ) (sHat s : Fin K → ℕ)
    (k : Fin K) {ℓ : ℕ} (hℓ : sHat k < ℓ) :
    surrogateB F C lam D0 sHat s k ℓ =
      min 2 ((if hk : 0 < k.1 then
          convRate F ⟨k.1 - 1, Nat.lt_trans (Nat.sub_lt hk Nat.one_pos) k.2⟩ else -1) ^
        (ℓ - sHat k) * ((ℓ - sHat k : ℕ) + 1 : ℝ) *
        surrogateB F C lam D0 sHat s k (sHat k)) := by
  rw [surrogateB_eq_of_eq F C lam D0 sHat s k rfl, surrogateB_def]
  simp only [show ¬ℓ < sHat k by omega, show ¬ℓ = sHat k by omega, ↓reduceIte]

private lemma surrogateB_eq_of_gt_pos {K : ℕ} (F C lam D0 : Fin K → ℝ) (sHat s : Fin K → ℕ)
    {k : Fin K} (hk : 0 < k.1) {ℓ : ℕ} (hℓ : sHat k < ℓ) :
    surrogateB F C lam D0 sHat s k ℓ =
      min 2 ((convRate F ⟨k.1 - 1, Nat.lt_trans (Nat.sub_lt hk Nat.one_pos) k.2⟩) ^
          (ℓ - sHat k) * ((ℓ - sHat k : ℕ) + 1 : ℝ) *
        surrogateB F C lam D0 sHat s k (sHat k)) := by
  rw [surrogateB_eq_of_gt F C lam D0 sHat s k hℓ]; simp only [hk, ↓reduceDIte]

/-- For the leading worker $k = 0$, `surrogateB` vanishes at every communication round. -/
@[simp]
theorem surrogateB_worker_zero {K : ℕ} (F C lam D0 : Fin K → ℝ) (sHat s : Fin K → ℕ)
    (hK : 0 < K) (ℓ : ℕ) :
    surrogateB F C lam D0 sHat s ⟨0, hK⟩ ℓ = 0 := by
  have hempty : Finset.univ.filter (· < (⟨0, hK⟩ : Fin K)) = ∅ := by ext k'; simp [Fin.lt_def]
  rw [surrogateB_def, hempty]; split_ifs <;> simp

/-- If `surrogateB` is at most $2$ at $\hat{s}_k$, then `surrogateB` is at most $2$ at every
round $\ell \in \mathbb{N}$. -/
theorem surrogateB_le_two {K : ℕ} {F C lam D0 : Fin K → ℝ} {sHat s : Fin K → ℕ}
    {k : Fin K} (hpeak : surrogateB F C lam D0 sHat s k (sHat k) ≤ 2) (ℓ : ℕ) :
    surrogateB F C lam D0 sHat s k ℓ ≤ 2 := by
  rcases lt_trichotomy ℓ (sHat k) with hlt | rfl | hgt
  · rw [surrogateB_eq_of_lt F C lam D0 sHat s k hlt]; norm_num
  · exact hpeak
  · rw [surrogateB_eq_of_gt F C lam D0 sHat s k hgt]; exact min_le_left 2 _

/-- Before round $s_k - 1$, `surrogateG` vanishes. -/
theorem surrogateG_eq_of_lt {K : ℕ} (F C lam D0 : Fin K → ℝ) (sHat s : Fin K → ℕ)
    (k : Fin K) {ℓ : ℕ} (hℓ : ℓ < s k - 1) :
    surrogateG F C lam D0 sHat s k ℓ = 0 := by
  rw [surrogateG_def, ite_eq_left_iff.mpr fun h ↦ absurd hℓ h]

/-- At the initialization round $\ell = s_k - 1$, `surrogateG` equals $D_0(k)$ plus the active
`surrogateB` terms at $s_k - 1$ and $s_k - 2$. -/
theorem surrogateG_eq_base {K : ℕ} (F C lam D0 : Fin K → ℝ) (sHat s : Fin K → ℕ)
    (k : Fin K) {ℓ : ℕ} (hℓ : ℓ = s k - 1) :
    surrogateG F C lam D0 sHat s k ℓ =
      D0 k + surrogateB F C lam D0 sHat s k (s k - 1) +
        (if 2 ≤ s k then surrogateB F C lam D0 sHat s k (s k - 2) else 0) := by
  subst hℓ; rw [surrogateG_def]; simp

/-- For $s_k \ge 1$ and $\ell \ge s_k$, `surrogateG` evolves as
$m_k^{\ell - s_k + 1} (\ell - s_k + 2) \hat{G}_{k, s_k - 1}$. -/
theorem surrogateG_eq_of_ge {K : ℕ} (F C lam D0 : Fin K → ℝ) (sHat s : Fin K → ℕ)
    {k : Fin K} (hs : 1 ≤ s k) {ℓ : ℕ} (hℓ : s k ≤ ℓ) :
    surrogateG F C lam D0 sHat s k ℓ =
      (convRate F k) ^ (ℓ - s k + 1) * ((ℓ - s k : ℕ) + 2 : ℝ) *
        surrogateG F C lam D0 sHat s k (s k - 1) := by
  rw [surrogateG_eq_base F C lam D0 sHat s k rfl, surrogateG_def]
  simp only [show ¬ℓ < s k - 1 by omega, show ¬ℓ = s k - 1 by omega, ↓reduceIte]

/-- Uniform representation of `surrogateG` across all rounds $\ell \ge s_k - 1$ when $s_k \ge 1$:
$\hat{G}_{k,\ell} = m_k^{\ell + 1 - s_k} (\ell + 2 - s_k) \hat{G}_{k, s_k - 1}$. -/
theorem surrogateG_eq_of_ge_pred {K : ℕ} (F C lam D0 : Fin K → ℝ) (sHat s : Fin K → ℕ)
    {k : Fin K} (hs : 1 ≤ s k) {ℓ : ℕ} (hℓ : s k - 1 ≤ ℓ) :
    surrogateG F C lam D0 sHat s k ℓ =
      (convRate F k) ^ (ℓ + 1 - s k) * ((ℓ + 1 - s k : ℕ) + 1 : ℝ) *
        surrogateG F C lam D0 sHat s k (s k - 1) := by
  rcases eq_or_lt_of_le hℓ with rfl | hgt
  · rw [show s k - 1 + 1 - s k = 0 by omega]; simp
  · rw [surrogateG_eq_of_ge F C lam D0 sHat s hs (by omega),
      show ℓ + 1 - s k = ℓ - s k + 1 by omega]; push_cast; ring

private lemma surrogateBG_nonneg_aux {K : ℕ} {F C lam D0 : Fin K → ℝ}
    (hF : ∀ k, F k ∈ Set.Ioo (0 : ℝ) 1) (hC : ∀ k, 0 ≤ C k)
    (hlam : ∀ k, 0 ≤ lam k) (hD0 : ∀ k, 0 ≤ D0 k) (sHat s : Fin K → ℕ) (k : Fin K) :
    (∀ ℓ, 0 ≤ surrogateB F C lam D0 sHat s k ℓ) ∧
      (∀ ℓ, 0 ≤ surrogateG F C lam D0 sHat s k ℓ) := by
  suffices ∀ (n : ℕ) (hn : n < K),
      (∀ ℓ, 0 ≤ surrogateB F C lam D0 sHat s ⟨n, hn⟩ ℓ) ∧
        (∀ ℓ, 0 ≤ surrogateG F C lam D0 sHat s ⟨n, hn⟩ ℓ) from this k.1 k.2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hB : ∀ ℓ, 0 ≤ surrogateB F C lam D0 sHat s ⟨n, hn⟩ ℓ := fun ℓ ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · have hbInit : 0 ≤ surrogateB F C lam D0 sHat s ⟨n, hn⟩ (sHat ⟨n, hn⟩) := by
          rw [surrogateB_eq_of_eq F C lam D0 sHat s ⟨n, hn⟩ rfl]
          exact mul_nonneg (hC _) (Finset.sum_nonneg fun k' hk' ↦
            mul_nonneg (hlam k') ((ih k'.1 (Finset.mem_filter.mp hk').2 k'.2).2 _))
        rcases lt_trichotomy ℓ (sHat ⟨n, hn⟩) with hlt | rfl | hgt
        · rw [surrogateB_eq_of_lt F C lam D0 sHat s ⟨n, hn⟩ hlt]
        · exact hbInit
        · rw [surrogateB_eq_of_gt_pos F C lam D0 sHat s (k := ⟨n, hn⟩) hn_pos hgt]
          have := (convRate_mem_Ioo hF ⟨n - 1, Nat.lt_trans (Nat.sub_lt hn_pos Nat.one_pos) hn⟩).1
          exact le_min (by norm_num) (by positivity)
    refine ⟨hB, fun ℓ ↦ ?_⟩
    set g0 := D0 ⟨n, hn⟩ + surrogateB F C lam D0 sHat s ⟨n, hn⟩ (s ⟨n, hn⟩ - 1) +
      (if 2 ≤ s ⟨n, hn⟩ then surrogateB F C lam D0 sHat s ⟨n, hn⟩ (s ⟨n, hn⟩ - 2) else 0)
    have hg0 : 0 ≤ g0 := by
      have : 0 ≤ if 2 ≤ s ⟨n, hn⟩ then
          surrogateB F C lam D0 sHat s ⟨n, hn⟩ (s ⟨n, hn⟩ - 2) else 0 := by
        split_ifs; exacts [hB _, le_rfl]
      linarith [hD0 ⟨n, hn⟩, hB (s ⟨n, hn⟩ - 1)]
    rw [surrogateG_def]
    change 0 ≤ if ℓ < s ⟨n, hn⟩ - 1 then 0 else if ℓ = s ⟨n, hn⟩ - 1 then g0
      else (convRate F ⟨n, hn⟩) ^ (ℓ - s ⟨n, hn⟩ + 1) * ((ℓ - s ⟨n, hn⟩ : ℕ) + 2 : ℝ) * g0
    have hm_pos := (convRate_mem_Ioo hF ⟨n, hn⟩).1
    split_ifs; exacts [le_rfl, hg0, by positivity]

/-- Under nonnegative weights and local contraction factors in $(0, 1)$, `surrogateB` is
everywhere nonnegative. -/
theorem surrogateB_nonneg {K : ℕ} {F C lam D0 : Fin K → ℝ}
    (hF : ∀ k, F k ∈ Set.Ioo (0 : ℝ) 1) (hC : ∀ k, 0 ≤ C k)
    (hlam : ∀ k, 0 ≤ lam k) (hD0 : ∀ k, 0 ≤ D0 k) (sHat s : Fin K → ℕ) (k : Fin K) (ℓ : ℕ) :
    0 ≤ surrogateB F C lam D0 sHat s k ℓ :=
  (surrogateBG_nonneg_aux hF hC hlam hD0 sHat s k).1 ℓ

/-- Under nonnegative weights and local contraction factors in $(0, 1)$, `surrogateG` is
everywhere nonnegative. -/
theorem surrogateG_nonneg {K : ℕ} {F C lam D0 : Fin K → ℝ}
    (hF : ∀ k, F k ∈ Set.Ioo (0 : ℝ) 1) (hC : ∀ k, 0 ≤ C k)
    (hlam : ∀ k, 0 ≤ lam k) (hD0 : ∀ k, 0 ≤ D0 k) (sHat s : Fin K → ℕ) (k : Fin K) (ℓ : ℕ) :
    0 ≤ surrogateG F C lam D0 sHat s k ℓ :=
  (surrogateBG_nonneg_aux hF hC hlam hD0 sHat s k).2 ℓ

/-! ### Coupled multi-worker recurrence comparison -/

private lemma nat_add_one_le_mul_add_one (a b : ℕ) :
    ((a + b : ℕ) + 1 : ℝ) ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) := by
  push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]

private lemma surrogateG_shift_bound {K : ℕ} {F C lam D0 : Fin K → ℝ}
    (hF : ∀ k, F k ∈ Set.Ioo (0 : ℝ) 1) (hC : ∀ k, 0 ≤ C k)
    (hlam : ∀ k, 0 ≤ lam k) (hD0 : ∀ k, 0 ≤ D0 k)
    {sHat s : Fin K → ℕ} {k k' : Fin K} (hk : 0 < k.1) (hk' : k' < k)
    (hs_k' : 1 ≤ s k') (hsk'_le : s k' ≤ sHat k) {ℓ : ℕ} (hℓ : sHat k < ℓ) :
    surrogateG F C lam D0 sHat s k' (ℓ - 1) ≤
      (convRate F ⟨k.1 - 1, Nat.lt_trans (Nat.sub_lt hk Nat.one_pos) k.2⟩) ^ (ℓ - sHat k) *
        ((ℓ - sHat k : ℕ) + 1 : ℝ) * surrogateG F C lam D0 sHat s k' (sHat k - 1) := by
  set kPrev : Fin K := ⟨k.1 - 1, Nat.lt_trans (Nat.sub_lt hk Nat.one_pos) k.2⟩
  have hk'_le : k' ≤ kPrev := by
    rw [Fin.le_def]; change k'.1 ≤ k.1 - 1; have : k'.1 < k.1 := hk'; omega
  have hm_le : convRate F k' ≤ convRate F kPrev := (convRate_strictMono hF).monotone hk'_le
  have hm_nn : 0 ≤ convRate F k' := (convRate_mem_Ioo hF k').1.le
  have hmPrev_nn : 0 ≤ convRate F kPrev := (convRate_mem_Ioo hF kPrev).1.le
  have hg0_nn : 0 ≤ surrogateG F C lam D0 sHat s k' (s k' - 1) :=
    surrogateG_nonneg hF hC hlam hD0 sHat s k' (s k' - 1)
  rw [surrogateG_eq_of_ge_pred F C lam D0 sHat s hs_k' (ℓ := ℓ - 1) (by omega),
    surrogateG_eq_of_ge_pred F C lam D0 sHat s hs_k' (ℓ := sHat k - 1) (by omega),
    show ℓ - 1 + 1 - s k' = (ℓ - sHat k) + (sHat k - s k') by omega,
    show sHat k - 1 + 1 - s k' = sHat k - s k' by omega]
  have hpow : (convRate F k') ^ ((ℓ - sHat k) + (sHat k - s k')) ≤
      (convRate F kPrev) ^ (ℓ - sHat k) * (convRate F k') ^ (sHat k - s k') := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm_nn hm_le _) (by positivity)
  have hpoly := nat_add_one_le_mul_add_one (ℓ - sHat k) (sHat k - s k')
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hpow hpoly (by positivity) (by positivity))
    hg0_nn).trans_eq (by ring)

private lemma sum_Icc_pred_add_last {a b : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc a (b - 1), f i) + f b = ∑ i ∈ Finset.Icc a b, f i := by
  have hmem : b ∉ Finset.Icc a (b - 1) := by simp; omega
  have hins : insert b (Finset.Icc a (b - 1)) = Finset.Icc a b := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [← hins, Finset.sum_insert hmem, add_comm]

private lemma surrogateB_succ_gamma_bounds {K : ℕ} {F C lam D0 : Fin K → ℝ}
    (hF : ∀ k, F k ∈ Set.Ioo (0 : ℝ) 1) (hC : ∀ k, 0 ≤ C k)
    (hlam : ∀ k, 0 ≤ lam k) (hD0 : ∀ k, 0 ≤ D0 k) {sHat s : Fin K → ℕ} {j : ℕ} (hn : j + 1 < K)
    (hpeak : surrogateB F C lam D0 sHat s ⟨j + 1, hn⟩ (sHat ⟨j + 1, hn⟩) ≤ 2)
    (h_pow : (convRate F ⟨j, Nat.lt_of_succ_lt hn⟩) ^ (s ⟨j + 1, hn⟩ - sHat ⟨j + 1, hn⟩ - 2) ≤
      1 / ((s ⟨j + 1, hn⟩ - sHat ⟨j + 1, hn⟩ - 1 : ℕ) : ℝ))
    (h_gap : (((j + 1 : ℕ) + 1 : ℝ) * convRate F ⟨j, Nat.lt_of_succ_lt hn⟩) /
        (1 - convRate F ⟨j, Nat.lt_of_succ_lt hn⟩) + (sHat ⟨j + 1, hn⟩ : ℝ) + 2 ≤
      (s ⟨j + 1, hn⟩ : ℝ)) :
    sHat ⟨j + 1, hn⟩ + 3 ≤ s ⟨j + 1, hn⟩ ∧
      (∀ t : ℕ, s ⟨j + 1, hn⟩ - 2 ≤ t → surrogateB F C lam D0 sHat s ⟨j + 1, hn⟩ t ≤
        (auxGamma F ⟨j, Nat.lt_of_succ_lt hn⟩) ^ (t - (s ⟨j + 1, hn⟩ - 2)) *
          surrogateB F C lam D0 sHat s ⟨j + 1, hn⟩ (s ⟨j + 1, hn⟩ - 2)) ∧
      (∀ t : ℕ, s ⟨j + 1, hn⟩ - 1 ≤ t → surrogateB F C lam D0 sHat s ⟨j + 1, hn⟩ t ≤
        (auxGamma F ⟨j, Nat.lt_of_succ_lt hn⟩) ^ (t - (s ⟨j + 1, hn⟩ - 1)) *
          surrogateB F C lam D0 sHat s ⟨j + 1, hn⟩ (s ⟨j + 1, hn⟩ - 1)) := by
  set hj_lt : j < K := Nat.lt_of_succ_lt hn
  have hj1_pos : 0 < (⟨j + 1, hn⟩ : Fin K).1 := Nat.succ_pos j
  set mPrev := convRate F ⟨j, hj_lt⟩
  have hmPrev : mPrev ∈ Set.Ioo (0 : ℝ) 1 := convRate_mem_Ioo hF ⟨j, hj_lt⟩
  push_cast at h_gap
  have hgap2 : ((j : ℝ) + 2) * mPrev / (1 - mPrev) =
      ((j : ℝ) + 1 + 1) * mPrev / (1 - mPrev) := by ring
  have hsHat_add3 : sHat ⟨j + 1, hn⟩ + 3 ≤ s ⟨j + 1, hn⟩ := by
    have : 0 < ((j : ℝ) + 1 + 1) * mPrev / (1 - mPrev) := by
      have := hmPrev.1; have := sub_pos.mpr hmPrev.2; positivity
    exact_mod_cast (by linarith : (sHat ⟨j + 1, hn⟩ : ℝ) + 2 < (s ⟨j + 1, hn⟩ : ℝ))
  have hbInit_nn : 0 ≤ surrogateB F C lam D0 sHat s ⟨j + 1, hn⟩ (sHat ⟨j + 1, hn⟩) :=
    surrogateB_nonneg hF hC hlam hD0 sHat s ⟨j + 1, hn⟩ _
  have hγ_eq : 1 / ((j + 2 : ℕ) : ℝ) + (((j + 2 - 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ)) * mPrev =
      auxGamma F ⟨j, hj_lt⟩ := by simp only [mPrev, auxGamma_def]; push_cast; ring
  set a := s ⟨j + 1, hn⟩ - sHat ⟨j + 1, hn⟩ - 2
  have ha_cast : ((s ⟨j + 1, hn⟩ - sHat ⟨j + 1, hn⟩ - 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by
    rw [show s ⟨j + 1, hn⟩ - sHat ⟨j + 1, hn⟩ - 1 = a + 1 by omega]; push_cast; ring
  refine ⟨hsHat_add3, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [surrogateB_eq_of_gt_pos F C lam D0 sHat s hj1_pos (ℓ := t) (by omega),
      surrogateB_eq_of_gt_pos F C lam D0 sHat s hj1_pos (ℓ := s ⟨j + 1, hn⟩ - 2) (by omega),
      ← hγ_eq]
    refine surrogateB_step_le (by omega) hmPrev hbInit_nn hpeak ?_ ?_ ht
    · rw [Nat.cast_sub (by omega : 2 ≤ s ⟨j + 1, hn⟩)]; push_cast; linarith
    · rw [show s ⟨j + 1, hn⟩ - 2 - sHat ⟨j + 1, hn⟩ = a by omega]
      exact ha_cast ▸ h_pow
  · rw [surrogateB_eq_of_gt_pos F C lam D0 sHat s hj1_pos (ℓ := t) (by omega),
      surrogateB_eq_of_gt_pos F C lam D0 sHat s hj1_pos (ℓ := s ⟨j + 1, hn⟩ - 1) (by omega),
      ← hγ_eq]
    refine surrogateB_step_le (by omega) hmPrev hbInit_nn hpeak ?_ ?_ ht
    · rw [Nat.cast_sub (by omega : 1 ≤ s ⟨j + 1, hn⟩)]; push_cast; linarith
    · have ha_gap : (((j + 2 : ℕ) : ℝ) * mPrev) / (1 - mPrev) ≤ (a : ℝ) := by
        have : (a : ℝ) = (s ⟨j + 1, hn⟩ : ℝ) - (sHat ⟨j + 1, hn⟩ : ℝ) - 2 := by
          rw [show a = s ⟨j + 1, hn⟩ - (sHat ⟨j + 1, hn⟩ + 2) by omega, Nat.cast_sub (by omega)]
          push_cast; ring
        push_cast; linarith
      rw [show s ⟨j + 1, hn⟩ - 1 - sHat ⟨j + 1, hn⟩ = a + 1 by omega]
      exact pow_succ_le_inv_succ_succ (k := j + 2) (by omega) hmPrev ha_gap (ha_cast ▸ h_pow)

/-- Inductive surrogate comparison for coupled multi-worker error recurrences: under monotone
starting schedules, inter-worker and intra-worker communication delays, bounded initial surrogate
peaks $\hat{B}_{k, \hat{s}_k} \le 2$, and zero deflation error on worker $0$, the sequences
$B_{k,\ell}$ and $G_{k,\ell}$ are bounded above by `surrogateB` and `surrogateG`. -/
theorem ub_seq_conv {K : ℕ} {F C lam D0 : Fin K → ℝ} {B G : Fin K → ℕ → ℝ} {sHat s : Fin K → ℕ}
    (hF : ∀ k, F k ∈ Set.Ioo (0 : ℝ) 1) (hC : ∀ k, 0 ≤ C k)
    (hlam : ∀ k, 0 ≤ lam k) (hD0 : ∀ k, 0 ≤ D0 k)
    (hB_bounds : ∀ k ℓ, 0 ≤ B k ℓ ∧ B k ℓ ≤ 2) (hs_pos : ∀ k, 1 ≤ s k) (hs_mono : Monotone s)
    (h_inter : ∀ (k : Fin K) (hk1 : k.1 + 1 < K), s k ≤ sHat ⟨k.1 + 1, hk1⟩)
    (h_intra : ∀ (k : Fin K) (hk : 0 < k.1),
      let mPrev := convRate F ⟨k.1 - 1, Nat.lt_trans (Nat.sub_lt hk Nat.one_pos) k.2⟩
      mPrev ^ (s k - sHat k - 2) ≤ 1 / ((s k - sHat k - 1 : ℕ) : ℝ) ∧
        ((k.1 + 1 : ℝ) * mPrev) / (1 - mPrev) + (sHat k : ℝ) + 2 ≤ (s k : ℝ))
    (hBhat_peak : ∀ k, surrogateB F C lam D0 sHat s k (sHat k) ≤ 2)
    (hB0 : ∀ (hK : 0 < K) (ℓ : ℕ), B ⟨0, hK⟩ ℓ ≤ 0)
    (hB_rec : ∀ k ℓ, sHat k ≤ ℓ →
      B k ℓ ≤ C k * ∑ k' ∈ Finset.univ.filter (· < k), lam k' * G k' (ℓ - 1))
    (hG_init : ∀ k, G k (s k - 1) ≤ D0 k + B k (s k - 1))
    (hG_rec : ∀ k ℓ, s k ≤ ℓ →
      G k ℓ ≤ (F k) ^ (ℓ - s k + 1) * D0 k +
        (∑ ℓ' ∈ Finset.Icc (s k - 1) (ℓ - 1),
          (F k) ^ (ℓ - ℓ') * (B k ℓ' + (if 1 ≤ ℓ' then B k (ℓ' - 1) else 0))) + B k ℓ)
    (k : Fin K) :
    (∀ ℓ, sHat k ≤ ℓ → B k ℓ ≤ surrogateB F C lam D0 sHat s k ℓ) ∧
      (∀ ℓ, s k - 1 ≤ ℓ → G k ℓ ≤ surrogateG F C lam D0 sHat s k ℓ) := by
  suffices ∀ (n : ℕ) (hn : n < K),
      (∀ ℓ, sHat ⟨n, hn⟩ ≤ ℓ → B ⟨n, hn⟩ ℓ ≤ surrogateB F C lam D0 sHat s ⟨n, hn⟩ ℓ) ∧
        (∀ ℓ, s ⟨n, hn⟩ - 1 ≤ ℓ → G ⟨n, hn⟩ ℓ ≤ surrogateG F C lam D0 sHat s ⟨n, hn⟩ ℓ) from
    this k.1 k.2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | j
    · refine ⟨fun ℓ _ ↦ by simpa using hB0 hn ℓ, fun ℓ hℓ ↦ ?_⟩
      rcases eq_or_lt_of_le hℓ with rfl | hgt
      · rw [surrogateG_eq_base F C lam D0 sHat s ⟨0, hn⟩ rfl]
        simp only [surrogateB_worker_zero, ite_self, add_zero]
        linarith [hG_init ⟨0, hn⟩, hB0 hn (s ⟨0, hn⟩ - 1)]
      · have hs0 : 1 ≤ s ⟨0, hn⟩ := hs_pos ⟨0, hn⟩
        have hge : s ⟨0, hn⟩ ≤ ℓ := by omega
        rw [surrogateG_eq_of_ge F C lam D0 sHat s hs0 hge,
          surrogateG_eq_base F C lam D0 sHat s ⟨0, hn⟩ rfl]
        simp only [surrogateB_worker_zero, ite_self, add_zero, convRate_zero]
        have hsum_np : (∑ ℓ' ∈ Finset.Icc (s ⟨0, hn⟩ - 1) (ℓ - 1), (F ⟨0, hn⟩) ^ (ℓ - ℓ') *
            (B ⟨0, hn⟩ ℓ' + (if 1 ≤ ℓ' then B ⟨0, hn⟩ (ℓ' - 1) else 0))) ≤ 0 := by
          refine Finset.sum_nonpos fun ℓ' _ ↦ mul_nonpos_of_nonneg_of_nonpos
            (pow_nonneg (hF ⟨0, hn⟩).1.le _) ?_
          have : (if 1 ≤ ℓ' then B ⟨0, hn⟩ (ℓ' - 1) else 0) ≤ 0 := by
            split_ifs; exacts [hB0 hn (ℓ' - 1), le_rfl]
          linarith [hB0 hn ℓ']
        have : (1 : ℝ) ≤ ((ℓ - s ⟨0, hn⟩ : ℕ) + 2 : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) (ℓ - s ⟨0, hn⟩)]
        nlinarith [hG_rec ⟨0, hn⟩ ℓ hge, hB0 hn ℓ,
          mul_nonneg (pow_nonneg (hF ⟨0, hn⟩).1.le (ℓ - s ⟨0, hn⟩ + 1)) (hD0 ⟨0, hn⟩)]
    · have hj_lt : j < K := Nat.lt_of_succ_lt hn
      have hj1_pos : 0 < (⟨j + 1, hn⟩ : Fin K).1 := Nat.succ_pos j
      have ihG : ∀ k' < ⟨j + 1, hn⟩, ∀ ℓ, s k' - 1 ≤ ℓ → G k' ℓ ≤
          surrogateG F C lam D0 sHat s k' ℓ := fun k' hk' ↦ (ih k'.1 hk' k'.2).2
      have hsk'_le_sHat : ∀ k' < ⟨j + 1, hn⟩, s k' ≤ sHat ⟨j + 1, hn⟩ := fun k' hk' ↦
        (hs_mono (Fin.le_def.mpr (Nat.lt_succ_iff.mp hk'))).trans (h_inter ⟨j, hj_lt⟩ hn)
      have hB_kw : ∀ ℓ, sHat ⟨j + 1, hn⟩ ≤ ℓ →
          B ⟨j + 1, hn⟩ ℓ ≤ surrogateB F C lam D0 sHat s ⟨j + 1, hn⟩ ℓ := fun ℓ hℓ ↦ by
        rcases eq_or_lt_of_le hℓ with rfl | hgt
        · rw [surrogateB_eq_of_eq F C lam D0 sHat s ⟨j + 1, hn⟩ rfl]
          refine (hB_rec ⟨j + 1, hn⟩ _ le_rfl).trans
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k' hk' ↦ ?_) (hC _))
          have hk'_lt : k' < ⟨j + 1, hn⟩ := (Finset.mem_filter.mp hk').2
          have := hsk'_le_sHat k' hk'_lt
          exact mul_le_mul_of_nonneg_left (ihG k' hk'_lt _ (by omega)) (hlam k')
        · rw [surrogateB_eq_of_gt_pos F C lam D0 sHat s hj1_pos hgt]
          refine le_min (hB_bounds ⟨j + 1, hn⟩ ℓ).2 ?_
          rw [surrogateB_eq_of_eq F C lam D0 sHat s ⟨j + 1, hn⟩ rfl]
          set factor := (convRate F ⟨j, hj_lt⟩) ^ (ℓ - sHat ⟨j + 1, hn⟩) *
            ((ℓ - sHat ⟨j + 1, hn⟩ : ℕ) + 1 : ℝ)
          have hsum_shift : ∑ k' ∈ Finset.univ.filter (· < ⟨j + 1, hn⟩), lam k' * G k' (ℓ - 1) ≤
              factor * ∑ k' ∈ Finset.univ.filter (· < ⟨j + 1, hn⟩),
                lam k' * surrogateG F C lam D0 sHat s k' (sHat ⟨j + 1, hn⟩ - 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k' hk' ↦ ?_
            have hk'_lt : k' < ⟨j + 1, hn⟩ := (Finset.mem_filter.mp hk').2
            have hsk' := hsk'_le_sHat k' hk'_lt
            have hshift := (ihG k' hk'_lt (ℓ - 1) (by omega)).trans
              (surrogateG_shift_bound hF hC hlam hD0 hj1_pos hk'_lt (hs_pos k') hsk' hgt)
            exact (mul_le_mul_of_nonneg_left hshift (hlam k')).trans_eq (by dsimp [factor]; ring)
          exact ((hB_rec ⟨j + 1, hn⟩ ℓ hgt.le).trans
            (mul_le_mul_of_nonneg_left hsum_shift (hC _))).trans_eq (by dsimp [factor]; ring)
      refine ⟨hB_kw, fun ℓ hℓ ↦ ?_⟩
      obtain ⟨h_pow_intra, h_gap_intra⟩ := h_intra ⟨j + 1, hn⟩ hj1_pos
      dsimp only at h_pow_intra h_gap_intra
      obtain ⟨hsHat_add3, hstep_s2, hstep_s1⟩ :=
        surrogateB_succ_gamma_bounds hF hC hlam hD0 hn (hBhat_peak _) h_pow_intra h_gap_intra
      rcases eq_or_lt_of_le hℓ with rfl | hgt
      · rw [surrogateG_eq_base F C lam D0 sHat s ⟨j + 1, hn⟩ rfl,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 ≤ s ⟨j + 1, hn⟩) h]
        linarith [hG_init ⟨j + 1, hn⟩, hB_kw (s ⟨j + 1, hn⟩ - 1) (by omega),
          surrogateB_nonneg hF hC hlam hD0 sHat s ⟨j + 1, hn⟩ (s ⟨j + 1, hn⟩ - 2)]
      · have hs_le_ℓ : s ⟨j + 1, hn⟩ ≤ ℓ := by omega
        rw [surrogateG_eq_of_ge F C lam D0 sHat s (hs_pos ⟨j + 1, hn⟩) hs_le_ℓ,
          surrogateG_eq_base F C lam D0 sHat s ⟨j + 1, hn⟩ rfl,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 ≤ s ⟨j + 1, hn⟩) h]
        set γ := auxGamma F ⟨j, hj_lt⟩
        set b1 := surrogateB F C lam D0 sHat s ⟨j + 1, hn⟩ (s ⟨j + 1, hn⟩ - 1)
        set b2 := surrogateB F C lam D0 sHat s ⟨j + 1, hn⟩ (s ⟨j + 1, hn⟩ - 2)
        set mk := convRate F ⟨j + 1, hn⟩
        have hγ_nn : 0 ≤ γ := (auxGamma_mem_Ioo hF ⟨j, hj_lt⟩).1.le
        have hmk_nn : 0 ≤ mk := (convRate_mem_Ioo hF ⟨j + 1, hn⟩).1.le
        have hF_le_m : F ⟨j + 1, hn⟩ ≤ mk := by
          dsimp only [mk]; rw [convRate_succ_eq_max_auxGamma]; exact le_max_left _ _
        have hγ_le_m : γ ≤ mk := by
          dsimp only [mk, γ]; rw [convRate_succ_eq_max_auxGamma]; exact le_max_right _ _
        have hB_tail : B ⟨j + 1, hn⟩ ℓ ≤ (F ⟨j + 1, hn⟩) ^ (ℓ - ℓ) *
            (B ⟨j + 1, hn⟩ ℓ + (if 1 ≤ ℓ then B ⟨j + 1, hn⟩ (ℓ - 1) else 0)) := by
          have : 0 ≤ if 1 ≤ ℓ then B ⟨j + 1, hn⟩ (ℓ - 1) else 0 := by
            split_ifs; exacts [(hB_bounds ⟨j + 1, hn⟩ (ℓ - 1)).1, le_rfl]
          simp only [Nat.sub_self, pow_zero, one_mul]; linarith
        have hrec_ext : G ⟨j + 1, hn⟩ ℓ ≤ (F ⟨j + 1, hn⟩) ^ (ℓ - s ⟨j + 1, hn⟩ + 1) *
            D0 ⟨j + 1, hn⟩ + ∑ ℓ' ∈ Finset.Icc (s ⟨j + 1, hn⟩ - 1) ℓ,
              (F ⟨j + 1, hn⟩) ^ (ℓ - ℓ') *
                (B ⟨j + 1, hn⟩ ℓ' + (if 1 ≤ ℓ' then B ⟨j + 1, hn⟩ (ℓ' - 1) else 0)) := by
          linarith [hG_rec ⟨j + 1, hn⟩ ℓ hs_le_ℓ,
            sum_Icc_pred_add_last (a := s ⟨j + 1, hn⟩ - 1) (b := ℓ) (by omega) (by omega)
              (fun ℓ' ↦ (F ⟨j + 1, hn⟩) ^ (ℓ - ℓ') *
                (B ⟨j + 1, hn⟩ ℓ' + (if 1 ≤ ℓ' then B ⟨j + 1, hn⟩ (ℓ' - 1) else 0)))]
        have hterm_le : ∀ ℓ' ∈ Finset.Icc (s ⟨j + 1, hn⟩ - 1) ℓ,
            (F ⟨j + 1, hn⟩) ^ (ℓ - ℓ') *
              (B ⟨j + 1, hn⟩ ℓ' + (if 1 ≤ ℓ' then B ⟨j + 1, hn⟩ (ℓ' - 1) else 0)) ≤
              mk ^ (ℓ - s ⟨j + 1, hn⟩ + 1) * (b1 + b2) := fun ℓ' hℓ' ↦ by
          obtain ⟨hℓ'_lo, _⟩ := Finset.mem_Icc.mp hℓ'
          have hb_pair : B ⟨j + 1, hn⟩ ℓ' + (if 1 ≤ ℓ' then B ⟨j + 1, hn⟩ (ℓ' - 1) else 0) ≤
              γ ^ (ℓ' - (s ⟨j + 1, hn⟩ - 1)) * (b1 + b2) := by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 ≤ ℓ') h]
            have hu1 := (hB_kw ℓ' (by omega)).trans (hstep_s1 ℓ' hℓ'_lo)
            have hu2 := (hB_kw (ℓ' - 1) (by omega)).trans (hstep_s2 (ℓ' - 1) (by omega))
            rw [show ℓ' - 1 - (s ⟨j + 1, hn⟩ - 2) = ℓ' - (s ⟨j + 1, hn⟩ - 1) by omega] at hu2
            linarith
          have hrate : (F ⟨j + 1, hn⟩) ^ (ℓ - ℓ') * γ ^ (ℓ' - (s ⟨j + 1, hn⟩ - 1)) ≤
              mk ^ (ℓ - s ⟨j + 1, hn⟩ + 1) := by
            rw [← show (ℓ - ℓ') + (ℓ' - (s ⟨j + 1, hn⟩ - 1)) =
              ℓ - s ⟨j + 1, hn⟩ + 1 by omega, pow_add]
            exact mul_le_mul (pow_le_pow_left₀ (hF _).1.le hF_le_m _)
              (pow_le_pow_left₀ hγ_nn hγ_le_m _) (pow_nonneg hγ_nn _) (by positivity)
          have hb12_nn : 0 ≤ b1 + b2 := add_nonneg
            (surrogateB_nonneg hF hC hlam hD0 sHat s _ _)
            (surrogateB_nonneg hF hC hlam hD0 sHat s _ _)
          exact ((mul_le_mul_of_nonneg_left hb_pair (pow_nonneg (hF _).1.le _)).trans_eq
            (by ring)).trans (mul_le_mul_of_nonneg_right hrate hb12_nn)
        have hsum_le : (∑ ℓ' ∈ Finset.Icc (s ⟨j + 1, hn⟩ - 1) ℓ,
            (F ⟨j + 1, hn⟩) ^ (ℓ - ℓ') *
              (B ⟨j + 1, hn⟩ ℓ' + (if 1 ≤ ℓ' then B ⟨j + 1, hn⟩ (ℓ' - 1) else 0))) ≤
              ((ℓ - s ⟨j + 1, hn⟩ : ℕ) + 2 : ℝ) * (mk ^ (ℓ - s ⟨j + 1, hn⟩ + 1) * (b1 + b2)) := by
          refine (Finset.sum_le_sum hterm_le).trans_eq ?_
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
            show ℓ + 1 - (s ⟨j + 1, hn⟩ - 1) = (ℓ - s ⟨j + 1, hn⟩) + 2 by omega]
          push_cast; ring
        have hpow := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hF ⟨j + 1, hn⟩).1.le hF_le_m (ℓ - s ⟨j + 1, hn⟩ + 1))
          (hD0 ⟨j + 1, hn⟩)
        have : (1 : ℝ) ≤ ((ℓ - s ⟨j + 1, hn⟩ : ℕ) + 2 : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) (ℓ - s ⟨j + 1, hn⟩)]
        nlinarith [mul_nonneg (pow_nonneg hmk_nn (ℓ - s ⟨j + 1, hn⟩ + 1)) (hD0 ⟨j + 1, hn⟩)]

/-- Uniform factor-of-$6$ bound derived from `ub_seq_conv`: when $D_0(k) \le 2$ for every worker
$k$, the error sequence satisfies $G_{k,\ell} \le 6(\ell - s_k + 2) m_k^{\ell + 1 - s_k}$ for all
$\ell \ge s_k - 1$. -/
theorem ub_seq_conv_six_bound {K : ℕ} {F C lam D0 : Fin K → ℝ} {B G : Fin K → ℕ → ℝ}
    {sHat s : Fin K → ℕ} (hF : ∀ k, F k ∈ Set.Ioo (0 : ℝ) 1) (hC : ∀ k, 0 ≤ C k)
    (hlam : ∀ k, 0 ≤ lam k) (hD0 : ∀ k, 0 ≤ D0 k) (hD0_le : ∀ k, D0 k ≤ 2)
    (hB_bounds : ∀ k ℓ, 0 ≤ B k ℓ ∧ B k ℓ ≤ 2) (hs_pos : ∀ k, 1 ≤ s k) (hs_mono : Monotone s)
    (h_inter : ∀ (k : Fin K) (hk1 : k.1 + 1 < K), s k ≤ sHat ⟨k.1 + 1, hk1⟩)
    (h_intra : ∀ (k : Fin K) (hk : 0 < k.1),
      let mPrev := convRate F ⟨k.1 - 1, Nat.lt_trans (Nat.sub_lt hk Nat.one_pos) k.2⟩
      mPrev ^ (s k - sHat k - 2) ≤ 1 / ((s k - sHat k - 1 : ℕ) : ℝ) ∧
        ((k.1 + 1 : ℝ) * mPrev) / (1 - mPrev) + (sHat k : ℝ) + 2 ≤ (s k : ℝ))
    (hBhat_peak : ∀ k, surrogateB F C lam D0 sHat s k (sHat k) ≤ 2)
    (hB0 : ∀ (hK : 0 < K) (ℓ : ℕ), B ⟨0, hK⟩ ℓ ≤ 0)
    (hB_rec : ∀ k ℓ, sHat k ≤ ℓ →
      B k ℓ ≤ C k * ∑ k' ∈ Finset.univ.filter (· < k), lam k' * G k' (ℓ - 1))
    (hG_init : ∀ k, G k (s k - 1) ≤ D0 k + B k (s k - 1))
    (hG_rec : ∀ k ℓ, s k ≤ ℓ →
      G k ℓ ≤ (F k) ^ (ℓ - s k + 1) * D0 k +
        (∑ ℓ' ∈ Finset.Icc (s k - 1) (ℓ - 1),
          (F k) ^ (ℓ - ℓ') * (B k ℓ' + (if 1 ≤ ℓ' then B k (ℓ' - 1) else 0))) + B k ℓ)
    (k : Fin K) {ℓ : ℕ} (hℓ : s k - 1 ≤ ℓ) :
    G k ℓ ≤ 6 * ((ℓ : ℝ) - (s k : ℝ) + 2) * (convRate F k) ^ (ℓ + 1 - s k) := by
  have hG_le := (ub_seq_conv hF hC hlam hD0 hB_bounds hs_pos hs_mono h_inter h_intra
    hBhat_peak hB0 hB_rec hG_init hG_rec k).2 ℓ hℓ
  rw [surrogateG_eq_of_ge_pred F C lam D0 sHat s (hs_pos k) hℓ,
    surrogateG_eq_base F C lam D0 sHat s k rfl] at hG_le
  have hb1 : surrogateB F C lam D0 sHat s k (s k - 1) ≤ 2 :=
    surrogateB_le_two (hBhat_peak k) (s k - 1)
  have hb2 : (if 2 ≤ s k then surrogateB F C lam D0 sHat s k (s k - 2) else 0) ≤ 2 := by
    split_ifs; exacts [surrogateB_le_two (hBhat_peak k) (s k - 2), by norm_num]
  have hg0_le : D0 k + surrogateB F C lam D0 sHat s k (s k - 1) +
      (if 2 ≤ s k then surrogateB F C lam D0 sHat s k (s k - 2) else 0) ≤ 6 := by
    linarith [hD0_le k]
  have hcast : ((ℓ + 1 - s k : ℕ) + 1 : ℝ) = (ℓ : ℝ) - (s k : ℝ) + 2 := by
    rw [Nat.cast_sub (by omega : s k ≤ ℓ + 1)]; push_cast; ring
  have hm_nn : 0 ≤ (convRate F k) ^ (ℓ + 1 - s k) := pow_nonneg (convRate_mem_Ioo hF k).1.le _
  have hlin_nn : 0 ≤ (ℓ : ℝ) - (s k : ℝ) + 2 := by rw [← hcast]; positivity
  rw [hcast] at hG_le
  exact (hG_le.trans (mul_le_mul_of_nonneg_left hg0_le (mul_nonneg hm_nn hlin_nn))).trans_eq
    (by ring)

/-! ### Direct coupled single-worker error-propagation recurrence -/

private lemma two_mul_pow_le_four_mul_pow_succ {m : ℝ} (hm : 1 / 2 ≤ m) (r : ℕ) :
    2 * m ^ r ≤ 4 * m ^ (r + 1) := by
  have hm_nn : 0 ≤ m := by linarith
  exact (( by ring : 2 * m ^ r = 1 * (2 * m ^ r)).symm ▸
    mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * m) (by positivity)).trans_eq
    (by rw [pow_succ]; ring)

/-- Finite-horizon coupled single-worker error-propagation bound: when $1 \le s$,
$0 \le F \le m$, $1 / 2 \le m$, the initial errors at round $s - 1$ satisfy $D_{s-1} \le 2$,
$B_{s-1} \le 2$, $G_{s-1} \le 6$, and for rounds up to $L$ the perturbation decays as
$B_{s + i} \le 2 m^i$ while $D_\ell \le F (D_{\ell - 1} + B_\ell + B_{\ell - 1})$ and
$G_\ell \le D_\ell + B_\ell$, one has $G_\ell \le 6(\ell - s + 2) m^{\ell + 1 - s}$ for all
$s - 1 \le \ell \le L$. -/
theorem coupled_error_bound_of_ge_half_le {D B G : ℕ → ℝ} {F m : ℝ} {s L : ℕ}
    (hs : 1 ≤ s) (hF_nonneg : 0 ≤ F) (hF_le : F ≤ m) (hm_half : 1 / 2 ≤ m)
    (hD_init : D (s - 1) ≤ 2) (hB_init : B (s - 1) ≤ 2) (hG_init : G (s - 1) ≤ 6)
    (hB_decay : ∀ i : ℕ, s + i ≤ L → B (s + i) ≤ 2 * m ^ i)
    (hD_step : ∀ ℓ : ℕ, s ≤ ℓ → ℓ ≤ L → D ℓ ≤ F * (D (ℓ - 1) + B ℓ + B (ℓ - 1)))
    (hG_step : ∀ ℓ : ℕ, s ≤ ℓ → ℓ ≤ L → G ℓ ≤ D ℓ + B ℓ) :
    ∀ ℓ : ℕ, s - 1 ≤ ℓ → ℓ ≤ L →
      G ℓ ≤ 6 * ((ℓ : ℝ) - (s : ℝ) + 2) * m ^ (ℓ + 1 - s) := by
  have hm_nn : 0 ≤ m := by linarith
  have hD_bound : ∀ n : ℕ, s + n ≤ L → D (s + n) ≤ 6 * ((n : ℝ) + 1) * m ^ (n + 1) := fun n ↦ by
    induction n with
    | zero =>
      intro hL
      have hBs : B s ≤ 2 := by simpa using hB_decay 0 hL
      have hsum : D (s - 1) + B s + B (s - 1) ≤ 6 := by linarith
      exact ((hD_step s le_rfl (by simpa using hL)).trans
        ((mul_le_mul_of_nonneg_left hsum hF_nonneg).trans
          (mul_le_mul_of_nonneg_right hF_le (by norm_num)))).trans_eq (by simp; ring)
    | succ n ih =>
      intro hL
      have hDn := ih (by omega)
      have hBn1 := hB_decay (n + 1) hL
      have hBn := hB_decay n (by omega)
      have hstep := hD_step (s + (n + 1)) (by omega) hL
      rw [show s + (n + 1) - 1 = s + n by omega] at hstep
      set U := 6 * ((n : ℝ) + 1) * m ^ (n + 1) + 2 * m ^ (n + 1) + 2 * m ^ n
      have hU : D (s + n) + B (s + (n + 1)) + B (s + n) ≤ U := by dsimp [U]; linarith
      have hFU : D (s + (n + 1)) ≤ (6 * (n : ℝ) + 8) * m ^ (n + 2) + 2 * m ^ (n + 1) :=
        ((hstep.trans (mul_le_mul_of_nonneg_left hU hF_nonneg)).trans
          (mul_le_mul_of_nonneg_right hF_le (by positivity))).trans_eq
          (by dsimp [U]; rw [pow_succ]; ring)
      push_cast; linarith [two_mul_pow_le_four_mul_pow_succ hm_half (n + 1)]
  intro ℓ hℓ hℓL
  rcases eq_or_lt_of_le hℓ with rfl | hgt
  · rw [show s - 1 + 1 - s = 0 by omega,
      show ((s - 1 : ℕ) : ℝ) - (s : ℝ) + 2 = 1 by rw [Nat.cast_sub hs]; ring]
    simpa using hG_init
  · set n := ℓ - s
    rw [show ℓ = s + n by omega] at hℓL ⊢
    rw [show s + n + 1 - s = n + 1 by omega,
      show ((s + n : ℕ) : ℝ) - (s : ℝ) + 2 = (n : ℝ) + 2 by push_cast; ring]
    nlinarith [hG_step (s + n) (by omega) hℓL, hD_bound n hℓL, hB_decay n hℓL,
      two_mul_pow_le_four_mul_pow_succ hm_half n, pow_nonneg hm_nn (n + 1)]

/-- Infinite-horizon coupled single-worker error-propagation bound: when $1 \le s$,
$0 \le F \le m$, $1 / 2 \le m$, $D_{s-1} \le 2$, $B_{s-1} \le 2$, $G_{s-1} \le 6$, and for all
rounds $\ell \ge s$ one has $B_{s + i} \le 2 m^i$,
$D_\ell \le F (D_{\ell - 1} + B_\ell + B_{\ell - 1})$, and $G_\ell \le D_\ell + B_\ell$, the
bound $G_\ell \le 6(\ell - s + 2) m^{\ell + 1 - s}$ holds for every $\ell \ge s - 1$. -/
theorem coupled_error_bound_of_ge_half {D B G : ℕ → ℝ} {F m : ℝ} {s : ℕ}
    (hs : 1 ≤ s) (hF_nonneg : 0 ≤ F) (hF_le : F ≤ m) (hm_half : 1 / 2 ≤ m)
    (hD_init : D (s - 1) ≤ 2) (hB_init : B (s - 1) ≤ 2) (hG_init : G (s - 1) ≤ 6)
    (hB_decay : ∀ i : ℕ, B (s + i) ≤ 2 * m ^ i)
    (hD_step : ∀ ℓ : ℕ, s ≤ ℓ → D ℓ ≤ F * (D (ℓ - 1) + B ℓ + B (ℓ - 1)))
    (hG_step : ∀ ℓ : ℕ, s ≤ ℓ → G ℓ ≤ D ℓ + B ℓ) :
    ∀ ℓ : ℕ, s - 1 ≤ ℓ →
      G ℓ ≤ 6 * ((ℓ : ℝ) - (s : ℝ) + 2) * m ^ (ℓ + 1 - s) := fun ℓ hℓ ↦
  coupled_error_bound_of_ge_half_le hs hF_nonneg hF_le hm_half hD_init hB_init hG_init
    (fun i _ ↦ hB_decay i) (fun t ht _ ↦ hD_step t ht) (fun t ht _ ↦ hG_step t ht) ℓ hℓ le_rfl

end Papers.arxiv_2502_17615
